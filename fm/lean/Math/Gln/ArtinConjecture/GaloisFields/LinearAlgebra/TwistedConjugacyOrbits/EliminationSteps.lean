import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.SettledIndices
set_option autoImplicit false
open Matrix ArtinGalois.KA
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

lemma exists_unitriangular_row_eq_single (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) {i p : Fin N} (hpi : p < i)
    (hi : ¬ Settled s i) (hmin : ∀ x, x < p → s i x = 0) (hd : s i p ≠ 0) :
    ∃ u v, IsUnitriangularInversePair u v ∧ (∀ j, Settled s j → Settled (v * s * bar c u) j) ∧
      (∀ x, (v * s * bar c u) i x = if x = p then s i p else 0) ∧
      (∀ h, Settled s h → (v * s * bar c u) h p = 0) := by
  have hpu : ¬ Settled s p := fun hp => hd (zero_of_settled_col c hs hp hi)
  let a : Fin N → k := fun x => if x = p then 1 else 0
  let b : Fin N → k := fun y => if p < y then -(c.σ (s i y) / c.σ (s i p)) else 0
  have hab : ∀ x, Settled s x → a x = 0 ∧ b x = 0 := by
    intro x hx
    have hxp : x ≠ p := fun e => hpu (e ▸ hx)
    have : s i x = 0 := zero_of_settled_col c hs hx hi
    exact ⟨by simp [a, hxp], by simp [b, this]⟩
  refine ⟨1 + vecMulVec a b, 1 - vecMulVec a b, isUnitriangularInversePair_vecMulVec a b ?_, fun j hj => settled_rankOne_twistedConj c hs a b hab hj, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = p
    · by_cases hy : p < y
      · rw [hx]; exact hy
      · simp [a, b, hy] at hxy
    · simp [a, hx] at hxy
  · intro x
    rw [rankOne_twistedConj_apply]
    have hai : a i = 0 := by simp [a, (ne_of_lt hpi).symm]
    have hsum : ∑ l, s i l * c.σ (a l) = s i p := by
      rw [Finset.sum_eq_single p]
      · simp [a]
      · intro l _ hl; simp [a, hl]
      · simp
    rw [hai, hsum]
    rcases lt_trichotomy x p with h | h | h
    · simp [b, hmin x h, not_lt.mpr h.le, ne_of_lt h]
    · subst h; simp [b]
    · simp only [b, if_pos h, if_neg (ne_of_gt h), map_neg, map_div₀, c.inv]
      field_simp
      ring
  · intro h hh
    have hhp : h ≠ p := fun e => hpu (e ▸ hh)
    rw [rankOne_twistedConj_apply]
    simp [a, b, hhp, zero_of_settled_row c hs hh hpu]

lemma exists_unitriangular_settled_of_col_eq_zero (c : Conj F k) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) {i p : Fin N} (hpi : p < i)
    (hi : ¬ Settled s i) (hrow : ∀ x, s i x = if x = p then s i p else 0) (hd : s i p ≠ 0)
    (hbelow : ∀ h, i < h → s h p = 0) :
    ∃ u v, IsUnitriangularInversePair u v ∧ (∀ j, Settled s j → Settled (v * s * bar c u) j) ∧ Settled (v * s * bar c u) i := by
  have hpu : ¬ Settled s p := fun hp => hd (zero_of_settled_col c hs hp hi)
  have hrow' : ∀ x, s i x ≠ 0 ↔ x = p := by
    intro x; rw [hrow x]; constructor
    · intro h; by_contra hx; simp [hx] at h
    · rintro rfl; simpa using hd
  have hpp : s p p = 0 := by
    have e := sum_mul_conj_entry_eq_ite c hs i p
    rw [row_sum hrow', if_neg (ne_of_gt hpi)] at e
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h hd
    · simpa using h
  let a : Fin N → k := fun h => if h < i then s h p / s i p else 0
  let b : Fin N → k := fun y => if y = i then 1 else 0
  have hab : ∀ x, Settled s x → a x = 0 ∧ b x = 0 := by
    intro x hx
    have hxi : x ≠ i := fun e => hi (e ▸ hx)
    exact ⟨by simp [a, zero_of_settled_row c hs hx hpu], by simp [b, hxi]⟩
  have hap : a p = 0 := by simp [a, hpp]
  refine ⟨1 + vecMulVec a b, 1 - vecMulVec a b, isUnitriangularInversePair_vecMulVec a b ?_, fun j hj => settled_rankOne_twistedConj c hs a b hab hj, ?_⟩
  · intro x y hxy
    by_cases hy : y = i
    · by_cases hx : x < i
      · rw [hy]; exact hx
      · simp [a, hx] at hxy
    · simp [b, hy] at hxy
  · have hbs : ∀ v, ∑ l, b l * s l v = s i v := by
      intro v; rw [Finset.sum_eq_single i]
      · simp [b]
      · intro l _ hl; simp [b, hl]
      · simp
    have hrs : ∑ l, s i l * c.σ (a l) = 0 := by rw [row_sum hrow', hap]; simp
    have hrow2 : ∀ x, ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) i x
        = s i x := by
      intro x
      rw [rankOne_twistedConj_apply, hrs]
      simp [a]
    have hcol2 : ∀ r, ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) r p
        = if r = i then s i p else 0 := by
      intro r
      rw [rankOne_twistedConj_apply, hbs]
      have hbp : b p = 0 := by simp [b, ne_of_lt hpi]
      rw [hbp]
      rcases lt_trichotomy r i with h | h | h
      · simp only [a, if_pos h, if_neg (ne_of_lt h), map_zero, mul_zero, sub_zero, add_zero]
        field_simp; ring
      · subst h; simp [a]
      · simp [a, not_lt.mpr h.le, ne_of_gt h, hbelow r h]
    refine ⟨p, fun x => by rw [hrow2 x]; exact hrow' x, fun r => ?_⟩
    rw [hcol2 r]; constructor
    · intro h; by_contra hr; simp [hr] at h
    · rintro rfl; simpa using hd

lemma exists_unitriangular_settled_of_settled_gt (c : Conj F k) (h2 : (2 : k) ≠ 0) {s : Matrix (Fin N) (Fin N) k} (hs : InSymmetricSpace c s) {i : Fin N}
    (hi : ¬ Settled s i) (hrow : ∀ x, s i x = if x = i then s i i else 0) (hd : s i i ≠ 0)
    (hgt : ∀ h, i < h → Settled s h) :
    ∃ u v, IsUnitriangularInversePair u v ∧ (∀ j, Settled s j → Settled (v * s * bar c u) j) ∧ Settled (v * s * bar c u) i := by
  have hrow' : ∀ x, s i x ≠ 0 ↔ x = i := by
    intro x; rw [hrow x]; constructor
    · intro h; by_contra hx; simp [hx] at h
    · rintro rfl; simpa using hd
  have hdd : s i i * c.σ (s i i) = 1 := by
    have e := sum_mul_conj_entry_eq_ite c hs i i
    rwa [row_sum hrow', if_pos rfl] at e
  have hsd : c.σ (s i i) ≠ 0 := by intro h0; rw [h0, mul_zero] at hdd; exact zero_ne_one hdd
  let a : Fin N → k := fun h => if h < i then s h i / (2 * s i i) else 0
  let b : Fin N → k := fun y => if y = i then 1 else 0
  have hab : ∀ x, Settled s x → a x = 0 ∧ b x = 0 := by
    intro x hx
    have hxi : x ≠ i := fun e => hi (e ▸ hx)
    exact ⟨by simp [a, zero_of_settled_row c hs hx hi], by simp [b, hxi]⟩
  have hai : a i = 0 := by simp [a]
  have key : ∀ x, c.σ (a x) = (c.σ (s x i) - if x = i then c.σ (s i i) else 0) / (2 * c.σ (s i i)) := by
    intro x
    rcases lt_trichotomy x i with h | h | h
    · simp only [a, if_pos h, if_neg (ne_of_lt h), sub_zero, map_div₀, map_mul, map_ofNat]
    · subst h; simp [a]
    · have h0 : s x i = 0 := zero_of_settled_row c hs (hgt x h) hi
      simp [a, not_lt.mpr h.le, ne_of_gt h, h0]
  have hsum : ∀ r, ∑ l, s r l * c.σ (a l) =
      ((if r = i then 1 else 0) - s r i * c.σ (s i i)) / (2 * c.σ (s i i)) := by
    intro r
    have e : ∀ x, s r x * c.σ (a x) = s r x * c.σ (s x i) / (2 * c.σ (s i i)) -
        (if x = i then s r i * c.σ (s i i) / (2 * c.σ (s i i)) else 0) := by
      intro x; rw [key x]; split_ifs with h
      · subst h; ring
      · ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_mul_conj_entry_eq_ite c hs r i, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, if_true]
    ring
  refine ⟨1 + vecMulVec a b, 1 - vecMulVec a b, isUnitriangularInversePair_vecMulVec a b ?_, fun j hj => settled_rankOne_twistedConj c hs a b hab hj, ?_⟩
  · intro x y hxy
    by_cases hy : y = i
    · by_cases hx : x < i
      · rw [hy]; exact hx
      · simp [a, hx] at hxy
    · simp [b, hy] at hxy
  · have hbs : ∀ v, ∑ l, b l * s l v = s i v := by
      intro v; rw [Finset.sum_eq_single i]
      · simp [b]
      · intro l _ hl; simp [b, hl]
      · simp
    have hbs2 : ∑ l, b l * (∑ l', s l l' * c.σ (a l')) = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [b, row_sum hrow', hai]
      · intro l _ hl; simp [b, hl]
      · simp
    have hrs : ∑ l, s i l * c.σ (a l) = 0 := by rw [row_sum hrow', hai]; simp
    have hrow2 : ∀ x, ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) i x
        = s i x := by
      intro x
      rw [rankOne_twistedConj_apply, hrs, hai]
      simp
    have hcol2 : ∀ r, ((1 - vecMulVec a b) * s * bar c (1 + vecMulVec a b) : Matrix (Fin N) (Fin N) k) r i
        = if r = i then s i i else 0 := by
      intro r
      rw [rankOne_twistedConj_apply, hbs, hbs2, hsum r]
      have hbi : b i = 1 := by simp [b]
      rw [hbi, map_one]
      rcases lt_trichotomy r i with h | h | h
      · simp only [a, if_pos h, if_neg (ne_of_lt h)]
        field_simp; ring
      · subst h; simp only [hai, if_true]
        field_simp; linear_combination (-1 : k) * hdd
      · have h0 : s r i = 0 := zero_of_settled_row c hs (hgt r h) hi
        simp [a, not_lt.mpr h.le, ne_of_gt h, h0]
    refine ⟨i, fun x => by rw [hrow2 x]; exact hrow' x, fun r => ?_⟩
    rw [hcol2 r]; constructor
    · intro h; by_contra hr; simp [hr] at h
    · rintro rfl; simpa using hd

end ArtinGaloisProofs.ka1
