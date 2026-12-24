import Snevily.PrivateRidge
import Snevily.Reflection

/-!
# Snevily's rearrangement conjecture (Di–Peng, arXiv 2612.26628)
-/

open Finset

open scoped Classical

namespace Snevily

lemma exists_eq_insert_of_card {α : Type*} [DecidableEq α] {T H : Finset α} (hsub : T ⊆ H)
    (hcard : H.card = T.card + 1) : ∃ w, w ∉ T ∧ H = insert w T := by
  have h1 : (H \ T).card = 1 := by rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨w, hw⟩ := card_eq_one.mp h1
  have hwm : w ∈ H \ T := by rw [hw]; exact mem_singleton_self w
  refine ⟨w, (mem_sdiff.mp hwm).2, ?_⟩
  rw [← sdiff_union_of_subset hsub, hw]
  rfl

lemma compl_insert_erase {α : Type*} [Fintype α] [DecidableEq α] {P : Finset α} {s v : α}
    (hv : v ∈ P) (hs : s ∉ P) : (insert s (P.erase v))ᶜ = insert v (Pᶜ.erase s) := by
  ext x
  simp only [mem_compl, mem_insert, mem_erase, not_or, not_and]
  by_cases hxv : x = v <;> by_cases hxs : x = s <;> simp_all

variable {n k : ℕ} [NeZero n]

omit [NeZero n] in
lemma natCast_injOn : Set.InjOn (Nat.cast : ℕ → ZMod n) (range n : Finset ℕ) := by
  intro x hx y hy h
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hx)),
    ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hy))] at this

/-- Unused positions of a realization. -/
def holes (p : Fin k → ZMod n) : Finset (ZMod n) := (univ.image p)ᶜ

/-- Unused outputs of a realization. -/
def free (a p : Fin k → ZMod n) : Finset (ZMod n) := (outs a univ p)ᶜ

lemma sum_free (a p : Fin k → ZMod n) (hp : Realizes a univ p) :
    ∑ x ∈ free a p, x = ∑ x ∈ holes p, x - ∑ i, a i := by
  have h1 : ∑ x ∈ univ.image p, x = ∑ i, p i :=
    sum_image (fun i _ j _ h => hp.1 (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) h)
  have h2 : ∑ x ∈ outs a univ p, x = ∑ i, (p i + a i) :=
    sum_image (fun i _ j _ h => hp.2 (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) h)
  have h3 := sum_add_sum_compl (univ.image p) (fun x : ZMod n => x)
  have h4 := sum_add_sum_compl (outs a univ p) (fun x : ZMod n => x)
  rw [sum_add_distrib] at h2
  unfold free holes
  linear_combination h4 - h3 - h2 + h1

lemma card_holes (a p : Fin k → ZMod n) (hp : Realizes a univ p) : (holes p).card = n - k := by
  unfold holes
  rw [card_compl, ZMod.card, card_image_of_injOn hp.1, card_univ, Fintype.card_fin]

lemma card_free (a p : Fin k → ZMod n) (hp : Realizes a univ p) : (free a p).card = n - k := by
  unfold free outs
  rw [card_compl, ZMod.card, card_image_of_injOn hp.2, card_univ, Fintype.card_fin]

/-- The window `{0, …, r-1}` inside `ZMod n`. -/
def window (n r : ℕ) : Finset (ZMod n) := (range r).image (Nat.cast : ℕ → ZMod n)

/-- Removing the extra hole: the heart of the proof. -/
theorem exists_realization_holes_window (hk : k < n) (a : Fin k → ZMod n) (w : ZMod n)
    (hw : w ∉ window n (n - k))
    (hex : ∃ p, Realizes a univ p ∧ ∃ v ∈ window n (n - k),
      holes p = insert w ((window n (n - k)).erase v)) :
    ∃ p, Realizes a univ p ∧ holes p = window n (n - k) := by
  set r := n - k with hr
  set U := window n r with hU
  have hnpos : 0 < n := by omega
  -- the family of sets of unused outputs
  set F : Finset (Finset (ZMod n)) := univ.filter (fun R => ∃ p, Realizes a univ p ∧
    ∃ v ∈ U, holes p = insert w (U.erase v) ∧ free a p = R) with hF
  have hFne : F.Nonempty := by
    obtain ⟨p, hp, v, hv, hH⟩ := hex
    exact ⟨free a p, mem_filter.mpr ⟨mem_univ _, p, hp, v, hv, hH, rfl⟩⟩
  set σ : ZMod n := w + ∑ x ∈ U, x - ∑ i, a i with hσ
  set c : ℤ := ((σ - ((r - 1 : ℕ) : ZMod n)).val : ℤ) with hc
  have hccast : ((c : ℤ) : ZMod n) = σ - ((r - 1 : ℕ) : ZMod n) := by
    rw [hc, Int.cast_natCast, ZMod.natCast_zmod_val]
  set F' : Finset (Finset ℕ) := F.image (fun R => R.image ZMod.val) with hF'
  have hvalinj := ZMod.val_injective n
  obtain ⟨S, hS, z, hzS, hpriv⟩ := exists_private_ridge n r hnpos c F' (hFne.image _)
    (by
      intro S hS
      obtain ⟨R, -, rfl⟩ := mem_image.mp hS
      intro t ht
      obtain ⟨x, -, rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (ZMod.val_lt x))
    (by
      intro S hS
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
      obtain ⟨-, p, hp, v, hv, hH, rfl⟩ := mem_filter.mp hR
      rw [card_image_of_injective _ hvalinj, card_free a p hp])
    (by
      intro S hS
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
      obtain ⟨-, p, hp, v, hv, hH, rfl⟩ := mem_filter.mp hR
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      have hj' : j < r := mem_range.mp hj
      have hwt : wt ((free a p).image ZMod.val) = ∑ x ∈ free a p, ((x.val : ℕ) : ℤ) := by
        unfold wt
        rw [sum_image (fun x _ y _ h => hvalinj h)]
      have hsumH : ∑ x ∈ holes p, x = w + ∑ x ∈ U, x - (j : ZMod n) := by
        rw [hH, sum_insert (fun h => hw (mem_of_mem_erase h)), sum_erase_eq_sub hv]
        ring
      have hcast : ((wt ((free a p).image ZMod.val) - c : ℤ) : ZMod n)
          = (((r - 1 - j : ℕ) : ℤ) : ZMod n) := by
        have hrhs : ((r - 1 - j : ℕ) : ZMod n)
            = ((r - 1 : ℕ) : ZMod n) - (j : ZMod n) := Nat.cast_sub (by omega : j ≤ r - 1)
        rw [Int.cast_sub, hccast, hwt, Int.cast_sum]
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [sum_free a p hp, hsumH, hrhs, hσ]
        ring
      have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
      rw [hmod, Int.emod_eq_of_lt (by positivity) (by omega)]
      omega)
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
  obtain ⟨-, p, hp, v, hv, hH, rfl⟩ := mem_filter.mp hR
  obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hzS
  have hz₀out : z₀ ∉ outs a univ p := mem_compl.mp hz₀
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  have hvP : v ∈ univ.image p := by
    by_contra h
    have h0 : v ∈ holes p := mem_compl.mpr h
    rw [hH, mem_insert] at h0
    rcases h0 with h1 | h1
    · exact hvw h1
    · exact (notMem_erase v U) h1
  obtain ⟨p', s, hreal, hs, hPim, hy, hQim⟩ := reflect a _ univ rfl p hp v hvP z₀ hz₀out
  have hsH : s ∈ holes p := mem_compl.mpr hs
  have hH' : holes p' = insert v ((holes p).erase s) := by
    unfold holes
    rw [hPim, compl_insert_erase hvP hs]
  have hR' : free a p' = insert (z₀ + v - s) ((free a p).erase z₀) := by
    unfold free
    rw [hQim, compl_insert_erase hy hz₀out]
  by_cases hsw : s = w
  · refine ⟨p', hreal, ?_⟩
    rw [hH', hH, hsw, erase_insert (fun h => hw (mem_of_mem_erase h)), insert_erase hv]
  · exfalso
    rw [hH, mem_insert] at hsH
    have hsU : s ∈ U.erase v := hsH.resolve_left hsw
    obtain ⟨hsv, hsU'⟩ := mem_erase.mp hsU
    have hH'' : holes p' = insert w (U.erase s) := by
      rw [hH', hH]
      ext x
      simp only [mem_insert, mem_erase]
      by_cases hxv : x = v
      · subst hxv
        simp only [true_or, true_iff]
        exact Or.inr ⟨fun h => hsv h.symm, hv⟩
      · by_cases hxs : x = s
        · subst hxs
          simp only [hxv, ne_eq, not_true_eq_false, false_and, or_false, false_iff]
          exact hsw
        · simp only [hxv, hxs, ne_eq, not_false_eq_true, true_and, false_or]
    have hR'F : free a p' ∈ F := mem_filter.mpr ⟨mem_univ _, p', hreal, s, hsU', hH'', rfl⟩
    have hsubr : ((free a p).image ZMod.val).erase z₀.val ⊆ (free a p').image ZMod.val := by
      intro t ht
      obtain ⟨htne, ht⟩ := mem_erase.mp ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨x, ?_, rfl⟩
      rw [hR']
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => htne (by rw [h]), hx⟩)
    have heq := hpriv _ (mem_image.mpr ⟨_, hR'F, rfl⟩) hsubr
    have heq' : free a p' = free a p := image_injective hvalinj heq
    have hmem : z₀ + v - s ∈ free a p := by
      rw [← heq', hR']
      exact mem_insert_self _ _
    exact (mem_compl.mp hmem) hy

/-- A realization whose unused positions are exactly `{0, …, n-k-1}`. -/
theorem exists_realization_top (hk : k < n) (a : Fin k → ZMod n) :
    ∃ p, Realizes a univ p ∧ holes p = window n (n - k) := by
  set r := n - k with hr
  set U := window n r with hU
  set I : Finset (ZMod n) := (Ico (r - 1) n).image (Nat.cast : ℕ → ZMod n) with hI
  have hIcard : I.card = k + 1 := by
    rw [hI, card_image_of_injOn (natCast_injOn.mono (by
      intro x hx
      exact mem_coe.mpr (mem_range.mpr (mem_Ico.mp (mem_coe.mp hx)).2))), Nat.card_Ico]
    omega
  obtain ⟨p₀, hp₀, hpI⟩ := exists_realization_in a I (univ : Finset (Fin k))
    (by rw [card_univ, Fintype.card_fin, hIcard])
  have hUcard : U.card = r := by
    rw [hU, window, card_image_of_injOn (natCast_injOn.mono (by
      intro x hx
      exact mem_coe.mpr (mem_range.mpr (by have := mem_range.mp (mem_coe.mp hx); omega)))),
      card_range]
  have hc₀U : ((r - 1 : ℕ) : ZMod n) ∈ U := mem_image.mpr ⟨r - 1, mem_range.mpr (by omega), rfl⟩
  have hsub : U.erase ((r - 1 : ℕ) : ZMod n) ⊆ holes p₀ := by
    intro x hx
    obtain ⟨hxne, hxU⟩ := mem_erase.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hxU
    have hj' := mem_range.mp hj
    refine mem_compl.mpr (fun hmem => ?_)
    obtain ⟨j', hj', hjj'⟩ := mem_image.mp (hpI hmem)
    obtain ⟨h1, h2⟩ := mem_Ico.mp hj'
    have := natCast_injOn (n := n) (mem_coe.mpr (mem_range.mpr h2))
      (mem_coe.mpr (mem_range.mpr (by omega : j < n))) hjj'
    have hjr : j = r - 1 := by omega
    exact hxne (by rw [hjr])
  obtain ⟨w, hwT, hHeq⟩ := exists_eq_insert_of_card hsub (by
    rw [card_holes a p₀ hp₀, card_erase_of_mem hc₀U, hUcard]
    omega)
  by_cases hwU : w ∈ U
  · refine ⟨p₀, hp₀, ?_⟩
    have hwc : w = ((r - 1 : ℕ) : ZMod n) := by
      by_contra hne
      exact hwT (mem_erase.mpr ⟨hne, hwU⟩)
    rw [hHeq, hwc, insert_erase hc₀U]
  · exact exists_realization_holes_window hk a w hwU ⟨p₀, hp₀, _, hc₀U, hHeq⟩

end Snevily

/-- **Snevily's rearrangement conjecture** (theorem of Di–Peng and of Hou–Hu–Wang, 2026).
For `k < n` and any `a₁, …, a_k` in `ℤ/n`, some rearrangement makes
`1 + a_{π(1)}, …, k + a_{π(k)}` pairwise distinct. -/
theorem snevily_rearrangement (n k : ℕ) (hk : k < n) (a : Fin k → ZMod n) :
    ∃ π : Equiv.Perm (Fin k),
      Function.Injective (fun i : Fin k => (((i : ℕ) + 1 : ℕ) : ZMod n) + a (π i)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp, hH⟩ := Snevily.exists_realization_top hk a
  have hpos : ∀ j : Fin k, ∃ i, p i = (((j : ℕ) + 1 + (n - k - 1) : ℕ) : ZMod n) := by
    intro j
    have hnot : (((j : ℕ) + 1 + (n - k - 1) : ℕ) : ZMod n) ∉ Snevily.holes p := by
      rw [hH]
      intro hmem
      obtain ⟨j', hj', hjj'⟩ := mem_image.mp hmem
      have h1 := mem_range.mp hj'
      have := Snevily.natCast_injOn (n := n) (mem_coe.mpr (mem_range.mpr (by omega : j' < n)))
        (mem_coe.mpr (mem_range.mpr (by have := j.2; omega : (j : ℕ) + 1 + (n - k - 1) < n))) hjj'
      omega
    have hmem : (((j : ℕ) + 1 + (n - k - 1) : ℕ) : ZMod n) ∈ univ.image p := by
      by_contra h
      exact hnot (mem_compl.mpr h)
    obtain ⟨i, -, hi⟩ := mem_image.mp hmem
    exact ⟨i, hi⟩
  choose f hf using hpos
  have hfinj : Function.Injective f := by
    intro j j' h
    have h1 : (((j : ℕ) + 1 + (n - k - 1) : ℕ) : ZMod n)
        = (((j' : ℕ) + 1 + (n - k - 1) : ℕ) : ZMod n) := by rw [← hf j, ← hf j', h]
    have := Snevily.natCast_injOn (n := n)
      (mem_coe.mpr (mem_range.mpr (by have := j.2; omega : (j : ℕ) + 1 + (n - k - 1) < n)))
      (mem_coe.mpr (mem_range.mpr (by have := j'.2; omega : (j' : ℕ) + 1 + (n - k - 1) < n))) h1
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  intro j j' h
  simp only [Equiv.ofBijective_apply] at h
  have e : ∀ j : Fin k, (((j : ℕ) + 1 : ℕ) : ZMod n) = p (f j) - ((n - k - 1 : ℕ) : ZMod n) := by
    intro j
    rw [hf j]
    push_cast
    ring
  rw [e j, e j'] at h
  have h2 : p (f j) + a (f j) = p (f j') + a (f j') := by linear_combination h
  exact hfinj (hp.2 (mem_coe.mpr (mem_univ _)) (mem_coe.mpr (mem_univ _)) h2)
