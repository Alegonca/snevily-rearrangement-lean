import Mathlib

/-!
# The private ridge lemma (Carter–Montoya–Staic, arXiv 2506.23238, Lemma 4.7)

Every nonempty family of `k`-subsets of `{0, …, n-1}` whose sums lie in a window of `k`
consecutive residues modulo `n` has a member with a ridge contained in no other member.
-/

open Finset

namespace Snevily

/-- Integer weight of a finite set of naturals. -/
def wt (S : Finset ℕ) : ℤ := ∑ x ∈ S, (x : ℤ)

/-- Binary key; comparing keys is the colexicographic order. -/
def key (S : Finset ℕ) : ℕ := ∑ x ∈ S, 2 ^ x

lemma wt_insert_erase {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) (hx : x ∉ S) :
    wt (insert x (S.erase y)) = wt S + x - y := by
  unfold wt
  rw [sum_insert (fun h => hx (mem_of_mem_erase h)), ← add_sum_erase S _ hy]
  ring

lemma sum_two_pow_range (y : ℕ) : ∑ i ∈ range y, 2 ^ i + 1 = 2 ^ y := by
  induction y with
  | zero => simp
  | succ y ih => rw [sum_range_succ, pow_succ]; omega

lemma sum_two_pow_lt {A : Finset ℕ} {y : ℕ} (h : ∀ t ∈ A, t < y) : ∑ x ∈ A, 2 ^ x < 2 ^ y := by
  have hsub : A ⊆ range y := fun t ht => mem_range.mpr (h t ht)
  have := sum_le_sum_of_subset (f := fun x => 2 ^ x) hsub
  have := sum_two_pow_range y
  omega

lemma key_lt {A B : Finset ℕ} {y : ℕ} (hyB : y ∈ B) (hyA : y ∉ A)
    (h : ∀ t, y < t → (t ∈ A ↔ t ∈ B)) : key A < key B := by
  unfold key
  rw [← sum_filter_add_sum_filter_not A (fun t => y < t),
    ← sum_filter_add_sum_filter_not B (fun t => y < t)]
  have h1 : A.filter (fun t => y < t) = B.filter (fun t => y < t) := by
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h t h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h t h2).mpr h1, h2⟩
  rw [h1]
  have h2 : ∑ x ∈ A.filter (fun t => ¬ y < t), 2 ^ x < 2 ^ y := by
    refine sum_two_pow_lt (fun t ht => ?_)
    simp only [mem_filter, not_lt] at ht
    exact lt_of_le_of_ne ht.2 (fun h => hyA (h ▸ ht.1))
  have h3 : 2 ^ y ≤ ∑ x ∈ B.filter (fun t => ¬ y < t), 2 ^ x :=
    single_le_sum (f := fun x => 2 ^ x) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hyB, lt_irrefl y⟩)
  omega

lemma exists_swap {S S' : Finset ℕ} {z : ℕ} (hcard : S'.card = S.card)
    (hz : z ∈ S) (hsub : S.erase z ⊆ S') (hne : S' ≠ S) :
    ∃ x, x ∉ S ∧ S' = insert x (S.erase z) := by
  have h1 : (S' \ S.erase z).card = 1 := by
    rw [card_sdiff_of_subset hsub, hcard, card_erase_of_mem hz]
    have := card_pos.mpr ⟨z, hz⟩
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hxm : x ∈ S' \ S.erase z := by rw [hx]; exact mem_singleton_self x
  have hS' : S' = insert x (S.erase z) := by
    rw [← sdiff_union_of_subset hsub, hx]
    rfl
  refine ⟨x, fun hxS => ?_, hS'⟩
  have hxz : x = z := by
    by_contra hxz
    exact (mem_sdiff.mp hxm).2 (mem_erase.mpr ⟨hxz, hxS⟩)
  apply hne
  rw [hS', hxz, insert_erase hz]

/-- **Private ridge lemma.** -/
theorem exists_private_ridge (n k : ℕ) (hnpos : 0 < n) (c : ℤ) (F : Finset (Finset ℕ)) (hF : F.Nonempty)
    (hsub : ∀ S ∈ F, S ⊆ range n) (hcard : ∀ S ∈ F, S.card = k)
    (hsum : ∀ S ∈ F, (wt S - c) % n < k) :
    ∃ S ∈ F, ∃ z ∈ S, ∀ S' ∈ F, S.erase z ⊆ S' → S' = S := by
  by_contra hno
  push Not at hno
  -- every ridge is shared, so removing any element allows a swap
  have hswap : ∀ S ∈ F, ∀ z ∈ S, ∃ x, x ∉ S ∧ insert x (S.erase z) ∈ F := by
    intro S hS z hz
    obtain ⟨S', hS', hsubS, hne⟩ := hno S hS z hz
    obtain ⟨x, hx, rfl⟩ := exists_swap ((hcard S' hS').trans (hcard S hS).symm) hz hsubS hne
    exact ⟨x, hx, hS'⟩
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hnpos
  -- top level
  obtain ⟨Smax, hSmax, hmax⟩ := exists_max_image F (fun S => (wt S - c) / n) hF
  set q : ℤ := (wt Smax - c) / n with hq
  set Q := F.filter (fun S => (wt S - c) / n = q) with hQ
  have hQne : Q.Nonempty := ⟨Smax, mem_filter.mpr ⟨hSmax, rfl⟩⟩
  obtain ⟨θ₀, hθ₀Q, hθ₀min⟩ := exists_min_image Q key hQne
  have hθ₀F : θ₀ ∈ F := (mem_filter.mp hθ₀Q).1
  have hlev : ∀ S ∈ Q, q * n ≤ wt S - c ∧ wt S - c ≤ q * n + k - 1 := by
    intro S hS
    obtain ⟨hSF, hSq⟩ := mem_filter.mp hS
    have h1 := Int.emod_add_mul_ediv (wt S - c) n
    have h2 := Int.emod_nonneg (wt S - c) hn0.ne'
    have h3 := hsum S hSF
    rw [hSq] at h1
    constructor <;> nlinarith
  have hinQ : ∀ S ∈ F, q * n - n + k ≤ wt S - c → S ∈ Q := by
    intro S hSF hw
    refine mem_filter.mpr ⟨hSF, le_antisymm (hmax S hSF) ?_⟩
    by_contra hlt
    have hlt' : (wt S - c) / n ≤ q - 1 := by omega
    have h1 := Int.emod_add_mul_ediv (wt S - c) n
    have h3 := hsum S hSF
    nlinarith
  -- the walk
  have key_claim : ∀ d : ℕ, ∀ c₀ : ℕ, (θ₀.filter (fun t => c₀ ≤ t)).card = d →
      ∀ θ ∈ Q, θ.filter (fun t => c₀ ≤ t) = θ₀.filter (fun t => c₀ ≤ t) →
      wt θ₀ + (θ₀.filter (fun t => t < c₀)).card ≤ wt θ → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro c₀ hd θ hθQ hfilt hw
    have hsplit : (θ₀.filter (fun t => t < c₀)).card + (θ₀.filter (fun t => c₀ ≤ t)).card = k := by
      rw [← hcard θ₀ hθ₀F, ← card_filter_add_card_filter_not (s := θ₀) (fun t => t < c₀)]
      congr 2
      exact filter_congr (fun t _ => by simp)
    rcases (θ₀.filter (fun t => c₀ ≤ t)).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, card_empty, add_zero] at hsplit
      rw [hsplit] at hw
      have h1 := (hlev θ hθQ).2
      have h2 := (hlev θ₀ hθ₀Q).1
      linarith
    · set T := θ₀.filter (fun t => c₀ ≤ t) with hT
      have hyT : T.min' hne ∈ T := min'_mem _ _
      set y := T.min' hne with hy
      have hyθ₀ : y ∈ θ₀ := (mem_filter.mp hyT).1
      have hcy : c₀ ≤ y := (mem_filter.mp hyT).2
      have hmemiff : ∀ t, c₀ ≤ t → (t ∈ θ ↔ t ∈ θ₀) := by
        intro t ht
        have h := Finset.ext_iff.mp hfilt t
        simp only [hT, mem_filter, ht, and_true] at h
        exact h
      have hyθ : y ∈ θ := (hmemiff y hcy).mpr hyθ₀
      have hymin : ∀ t ∈ θ₀, c₀ ≤ t → y ≤ t :=
        fun t ht hct => min'_le _ _ (mem_filter.mpr ⟨ht, hct⟩)
      obtain ⟨x, hxθ, hθ'F⟩ := hswap θ (mem_filter.mp hθQ).1 y hyθ
      have hwθ' : wt (insert x (θ.erase y)) = wt θ + x - y := wt_insert_erase hyθ hxθ
      have hTsub : T ⊆ Ico y n := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
        exact mem_Ico.mpr ⟨hymin t ht1 ht2, mem_range.mp (hsub θ₀ hθ₀F ht1)⟩
      have hTcard : y + T.card ≤ n := by
        have h1 := card_le_card hTsub
        rw [Nat.card_Ico] at h1
        have h2 : y < n := mem_range.mp (hsub θ₀ hθ₀F hyθ₀)
        omega
      have hTcard' : (y : ℤ) + (T.card : ℤ) ≤ n := by exact_mod_cast hTcard
      have hsplit' : ((θ₀.filter (fun t => t < c₀)).card : ℤ) + (T.card : ℤ) = k := by
        exact_mod_cast hsplit
      have hθ'Q : insert x (θ.erase y) ∈ Q := by
        refine hinQ _ hθ'F ?_
        have h2 := (hlev θ₀ hθ₀Q).1
        have h3 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
        rw [hwθ']
        linarith
      have hxy : y < x := by
        by_contra hnot
        have hxne : x ≠ y := fun h => hxθ (h ▸ hyθ)
        have hlt : x < y := lt_of_le_of_ne (not_lt.mp hnot) hxne
        have hkey : key (insert x (θ.erase y)) < key θ₀ := by
          refine key_lt hyθ₀ ?_ ?_
          · simp only [mem_insert, mem_erase, not_or, not_and]
            exact ⟨fun h => hxne h.symm, fun h => absurd rfl h⟩
          · intro t ht
            simp only [mem_insert, mem_erase]
            rw [← hmemiff t (hcy.trans ht.le)]
            constructor
            · rintro (h | h)
              · omega
              · exact h.2
            · intro h
              exact Or.inr ⟨by omega, h⟩
        have := hθ₀min _ hθ'Q
        omega
      have hxθ₀ : x ∉ θ₀ := fun h => hxθ ((hmemiff x (hcy.trans hxy.le)).mpr h)
      refine ih (θ₀.filter (fun t => x + 1 ≤ t)).card ?_ (x + 1) rfl _ hθ'Q ?_ ?_
      · have h1 : θ₀.filter (fun t => x + 1 ≤ t) ⊆ T.erase y := by
          intro t ht
          obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
          exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨ht1, by omega⟩⟩
        have h2 := card_le_card h1
        rw [card_erase_of_mem hyT] at h2
        have h3 := card_pos.mpr ⟨y, hyT⟩
        omega
      · ext t
        simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | h, ht⟩
          · omega
          · exact ⟨(hmemiff t (by omega)).mp h.2, ht⟩
        · rintro ⟨h, ht⟩
          exact ⟨Or.inr ⟨by omega, (hmemiff t (by omega)).mpr h⟩, ht⟩
      · have h1 : θ₀.filter (fun t => t < x + 1) ⊆ θ₀.filter (fun t => t < c₀) ∪ Ico y x := by
          intro t ht
          obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
          by_cases htc : t < c₀
          · exact mem_union_left _ (mem_filter.mpr ⟨ht1, htc⟩)
          · have h3 := hymin t ht1 (not_lt.mp htc)
            have h4 : t ≠ x := fun h => hxθ₀ (h ▸ ht1)
            exact mem_union_right _ (mem_Ico.mpr ⟨h3, by omega⟩)
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        rw [Nat.card_Ico] at h2
        have h3 : ((θ₀.filter (fun t => t < x + 1)).card : ℤ)
            ≤ (θ₀.filter (fun t => t < c₀)).card + ((x : ℤ) - y) := by
          have : (θ₀.filter (fun t => t < x + 1)).card
              ≤ (θ₀.filter (fun t => t < c₀)).card + (x - y) := h2
          omega
        rw [hwθ']
        linarith
  exact key_claim _ 0 rfl θ₀ hθ₀Q rfl (by simp)

end Snevily
