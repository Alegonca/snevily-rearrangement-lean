import Mathlib

/-!
# Realizations and the reflection operation

A *realization* of inputs `a i` on a label set `S` assigns pairwise distinct positions `p i`
such that the outputs `p i + a i` are pairwise distinct. The reflection lemma moves one
occupied position to an unused one; it is proved by induction on the label set instead of
through the reflection digraph of the paper.
-/

open Finset

namespace Snevily

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

/-- `p` realizes the inputs `a` on the label set `S`. -/
def Realizes (a : ι → G) (S : Finset ι) (p : ι → G) : Prop :=
  Set.InjOn p S ∧ Set.InjOn (fun i => p i + a i) S

/-- The set of used outputs. -/
def outs (a : ι → G) (S : Finset ι) (p : ι → G) : Finset G := S.image (fun i => p i + a i)

omit [DecidableEq ι] [DecidableEq G] in
lemma Realizes.mono {a : ι → G} {S S' : Finset ι} {p : ι → G} (h : Realizes a S p)
    (hS : S' ⊆ S) : Realizes a S' p :=
  ⟨h.1.mono (coe_subset.mpr hS), h.2.mono (coe_subset.mpr hS)⟩

/-- Adding one new label at a free position with a free output. -/
lemma Realizes.extend {a : ι → G} {S : Finset ι} {p : ι → G} (h : Realizes a S p) {i : ι}
    (hi : i ∉ S) {x : G} (hx : x ∉ S.image p) (hxo : x + a i ∉ outs a S p) :
    Realizes a (insert i S) (Function.update p i x) ∧
      (insert i S).image (Function.update p i x) = insert x (S.image p) ∧
      outs a (insert i S) (Function.update p i x) = insert (x + a i) (outs a S p) := by
  have hcongr : ∀ j ∈ S, Function.update p i x j = p j :=
    fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  have him1 : S.image (Function.update p i x) = S.image p := image_congr (fun j hj => hcongr j hj)
  have him2 : S.image (fun j => Function.update p i x j + a j) = S.image (fun j => p j + a j) :=
    image_congr (fun j hj => by simp only [hcongr j hj])
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coe_insert, Set.injOn_insert (by simpa using hi)]
    refine ⟨fun j hj j' hj' hjj' => h.1 hj hj' ?_, ?_⟩
    · rw [hcongr j hj, hcongr j' hj'] at hjj'
      exact hjj'
    · rw [Function.update_self]
      rintro ⟨j, hj, hjx⟩
      rw [hcongr j hj] at hjx
      exact hx (mem_image.mpr ⟨j, hj, hjx⟩)
  · rw [coe_insert, Set.injOn_insert (by simpa using hi)]
    refine ⟨fun j hj j' hj' hjj' => h.2 hj hj' ?_, ?_⟩
    · simp only [hcongr j hj, hcongr j' hj'] at hjj'
      exact hjj'
    · simp only [Function.update_self]
      rintro ⟨j, hj, hjx⟩
      simp only [hcongr j hj] at hjx
      exact hxo (mem_image.mpr ⟨j, hj, hjx⟩)
  · rw [image_insert, Function.update_self, him1]
  · unfold outs
    rw [image_insert, Function.update_self, him2]

/-- **Reflection lemma** (Lemma 1(iii) of the paper). Given an occupied position `v` and an
unused output `z`, there is a realization of the same inputs in which `v` is free, one
formerly unused position `s` is occupied, `z` is used and the output `z + v - s` is free. -/
theorem reflect (a : ι → G) : ∀ (m : ℕ) (S : Finset ι), S.card = m → ∀ p : ι → G,
    Realizes a S p → ∀ v ∈ S.image p, ∀ z, z ∉ outs a S p →
    ∃ (p' : ι → G) (s : G), Realizes a S p' ∧ s ∉ S.image p ∧
      S.image p' = insert s ((S.image p).erase v) ∧ z + v - s ∈ outs a S p ∧
      outs a S p' = insert z ((outs a S p).erase (z + v - s)) := by
  intro m
  induction m with
  | zero =>
    intro S hS p _ v hv
    rw [card_eq_zero.mp hS] at hv
    simp at hv
  | succ m ih =>
    intro S hS p hp v hv z hz
    obtain ⟨i, hiS, rfl⟩ := mem_image.mp hv
    obtain ⟨S', hi, rfl⟩ : ∃ S', i ∉ S' ∧ S = insert i S' :=
      ⟨S.erase i, notMem_erase i S, (insert_erase hiS).symm⟩
    have hcard : S'.card = m := by
      rw [card_insert_of_notMem hi] at hS
      omega
    have hp' : Realizes a S' p := hp.mono (subset_insert _ _)
    have hvP : p i ∉ S'.image p := by
      intro h
      obtain ⟨j, hj, hji⟩ := mem_image.mp h
      have := hp.1 (mem_coe.mpr (mem_insert_of_mem hj)) (mem_coe.mpr (mem_insert_self i S')) hji
      exact hi (this ▸ hj)
    have hqQ : p i + a i ∉ outs a S' p := by
      intro h
      obtain ⟨j, hj, hji⟩ := mem_image.mp h
      have := hp.2 (mem_coe.mpr (mem_insert_of_mem hj)) (mem_coe.mpr (mem_insert_self i S')) hji
      exact hi (this ▸ hj)
    have hP : (insert i S').image p = insert (p i) (S'.image p) := image_insert _ _ _
    have hQ : outs a (insert i S') p = insert (p i + a i) (outs a S' p) := image_insert _ _ _
    rw [hQ, mem_insert, not_or] at hz
    obtain ⟨hzq, hzQ⟩ := hz
    rw [hP, hQ]
    by_cases hu : z - a i ∈ S'.image p
    · -- the new position is occupied: recurse on the remaining labels
      obtain ⟨p'', s, hreal, hs, hPim, hy, hQim⟩ :=
        ih S' hcard p hp' (z - a i) hu (p i + a i) hqQ
      have hyeq : p i + a i + (z - a i) - s = z + p i - s := by abel
      rw [hyeq] at hy hQim
      have hus : z - a i ≠ s := fun h => hs (h ▸ hu)
      have hx1 : z - a i ∉ S'.image p'' := by
        rw [hPim, mem_insert, not_or]
        exact ⟨hus, notMem_erase _ _⟩
      have hx2 : z - a i + a i ∉ outs a S' p'' := by
        rw [hQim, sub_add_cancel, mem_insert, not_or]
        exact ⟨hzq, fun h => hzQ (mem_of_mem_erase h)⟩
      obtain ⟨hreal', hPim', hQim'⟩ := hreal.extend hi hx1 hx2
      refine ⟨Function.update p'' i (z - a i), s, hreal', ?_, ?_, mem_insert_of_mem hy, ?_⟩
      · rw [mem_insert, not_or]
        refine ⟨fun h => ?_, hs⟩
        rw [h] at hy
        have : z + p i - p i = z := by abel
        rw [this] at hy
        exact hzQ hy
      · rw [hPim', hPim, erase_insert hvP, insert_comm, insert_erase hu]
      · rw [hQim', hQim, sub_add_cancel,
          erase_insert_of_ne (fun h => hqQ (by rw [h]; exact hy))]
    · -- the new position is free
      have hx2 : z - a i + a i ∉ outs a S' p := by rw [sub_add_cancel]; exact hzQ
      obtain ⟨hreal', hPim', hQim'⟩ := hp'.extend hi hu hx2
      have hyeq : z + p i - (z - a i) = p i + a i := by abel
      refine ⟨Function.update p i (z - a i), z - a i, hreal', ?_, ?_, ?_, ?_⟩
      · rw [mem_insert, not_or]
        refine ⟨fun h => hzq ?_, hu⟩
        rw [← h]; abel
      · rw [hPim', erase_insert hvP]
      · rw [hyeq]; exact mem_insert_self _ _
      · rw [hQim', hyeq, sub_add_cancel, erase_insert hqQ]

/-- **Dual reflection.** Given a used output `y` and an unused position `s`, there is a
realization in which `s` is occupied, one formerly occupied position is free, and `y` is free. -/
theorem reflect_dual (a : ι → G) (S : Finset ι) (p : ι → G) (hp : Realizes a S p)
    (y : G) (hy : y ∈ outs a S p) (s : G) (hs : s ∉ S.image p) :
    ∃ (p' : ι → G) (x y' : G), Realizes a S p' ∧ x ∈ S.image p ∧
      S.image p' = insert s ((S.image p).erase x) ∧ y' ∉ outs a S p ∧
      outs a S p' = insert y' ((outs a S p).erase y) := by
  have hcancel : ∀ (f : ι → G) (i : ι), f i + a i + -a i = f i := fun f i => by abel
  have hcancel' : ∀ (f : ι → G) (i : ι), f i + -a i + a i = f i := fun f i => by abel
  have hdual : Realizes (fun i => -a i) S (fun i => p i + a i) :=
    ⟨hp.2, fun j hj j' hj' h => hp.1 hj hj' (by simpa only [hcancel] using h)⟩
  have hout : outs (fun i => -a i) S (fun i => p i + a i) = S.image p :=
    image_congr (fun j _ => hcancel p j)
  obtain ⟨p₁, s₁, hreal, hs₁, hPim, hx, hQim⟩ :=
    reflect (fun i => -a i) S.card S rfl (fun i => p i + a i) hdual y hy s (by rw [hout]; exact hs)
  rw [hout] at hx hQim
  refine ⟨fun i => p₁ i + -a i, s + y - s₁, s₁, ⟨hreal.2, fun j hj j' hj' h => hreal.1 hj hj'
    (by simpa only [hcancel'] using h)⟩, hx, hQim, hs₁, ?_⟩
  have : outs a S (fun i => p₁ i + -a i) = S.image p₁ := image_congr (fun j _ => hcancel' p₁ j)
  rw [this, hPim]
  rfl

/-- **Insertion lemma** (Lemma 2 of the paper). Any inputs indexed by `S` can be realized with
all positions inside a prescribed set of more than `|S|` positions. -/
theorem exists_realization_in (a : ι → G) (I : Finset G) : ∀ S : Finset ι,
    S.card + 1 ≤ I.card → ∃ p : ι → G, Realizes a S p ∧ S.image p ⊆ I := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => 0, ⟨by simp, by simp⟩, by simp⟩
  | insert i S hi ih =>
    intro hcard
    rw [card_insert_of_notMem hi] at hcard
    obtain ⟨p, hp, hpI⟩ := ih (by omega)
    have hfree : 1 < (I \ S.image p).card := by
      have h1 := card_sdiff_of_subset hpI
      have h2 : (S.image p).card ≤ S.card := card_image_le
      omega
    obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp hfree
    obtain ⟨hsI, hsP⟩ := mem_sdiff.mp hs
    obtain ⟨htI, htP⟩ := mem_sdiff.mp ht
    by_cases hy : t + a i ∈ outs a S p
    · obtain ⟨p', x, y', hreal, hx, hPim, hy', hQim⟩ := reflect_dual a S p hp (t + a i) hy s hsP
      have ht1 : t ∉ S.image p' := by
        rw [hPim, mem_insert, not_or]
        exact ⟨fun h => hst h.symm, fun h => htP (mem_of_mem_erase h)⟩
      have ht2 : t + a i ∉ outs a S p' := by
        rw [hQim, mem_insert, not_or]
        exact ⟨fun h => hy' (h ▸ hy), notMem_erase _ _⟩
      obtain ⟨hreal', hPim', -⟩ := hreal.extend hi ht1 ht2
      refine ⟨_, hreal', ?_⟩
      rw [hPim', hPim]
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact htI
      · rcases mem_insert.mp hu with rfl | hu
        · exact hsI
        · exact hpI (mem_of_mem_erase hu)
    · obtain ⟨hreal', hPim', -⟩ := hp.extend hi htP hy
      refine ⟨_, hreal', ?_⟩
      rw [hPim']
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact htI
      · exact hpI hu

end Snevily
