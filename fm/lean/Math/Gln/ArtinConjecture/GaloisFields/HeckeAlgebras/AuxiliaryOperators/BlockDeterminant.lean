import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.UnitCongruence
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator

section blk
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {N : ℕ} (k0 : ℕ)

def bS (g : Matrix (Fin N) (Fin N) L) : Matrix {i : Fin N // k0 ≤ i.val} {i : Fin N // k0 ≤ i.val} L :=
  fun i j => g i j

theorem bS_mul_apply_eq_add_sum (g h : Matrix (Fin N) (Fin N) L) (i j : {i : Fin N // k0 ≤ i.val}) :
    bS k0 (g * h) i j = (bS k0 g * bS k0 h) i j + ∑ l : {l : Fin N // ¬ k0 ≤ l.val}, g i l * h l j := by
  simp only [bS, Matrix.mul_apply]
  exact (Fintype.sum_subtype_add_sum_subtype (fun l : Fin N => k0 ≤ l.val) (fun l => g i l * h l j)).symm

theorem valuation_bS_le_one (g : Matrix (Fin N) (Fin N) L) (hg : ∀ i j, v (g i j) ≤ 1) (i j : {i : Fin N // k0 ≤ i.val}) :
    v (bS k0 g i j) ≤ 1 := hg _ _

theorem blk_cong (g h : Matrix (Fin N) (Fin N) L) (hg : ∀ i j, v (g i j) ≤ 1) (hh : ∀ i j, v (h i j) ≤ 1)
    (hs : (∀ i l : Fin N, k0 ≤ i.val → ¬ k0 ≤ l.val → v (g i l) < 1) ∨
      (∀ l j : Fin N, ¬ k0 ≤ l.val → k0 ≤ j.val → v (h l j) < 1)) :
    v ((bS k0 (g * h)).det - (bS k0 g).det * (bS k0 h).det) < 1 := by
  rw [← Matrix.det_mul]
  refine det_cong v _ _ (fun i j => mul_int v g h hg hh _ _)
    (fun i j => mul_int v _ _ (valuation_bS_le_one v k0 g hg) (valuation_bS_le_one v k0 h hh) i j) fun i j => ?_
  rw [bS_mul_apply_eq_add_sum, add_sub_cancel_left]
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rcases hs with hs | hs
  · exact v_mul_lt v (hs _ _ i.2 l.2) (hh _ _)
  · exact v_mul_lt' v (hg _ _) (hs _ _ l.2 j.2)

theorem exists_prod_eq_pow_of_eq_or_eq_one (ϖ : L) {α : Type} (s : Finset α) (f : α → L) (hf : ∀ l, f l = ϖ ∨ f l = 1) :
    ∃ m : ℕ, ∏ l ∈ s, f l = ϖ ^ m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, hm⟩ := ih
    rw [Finset.prod_insert ha, hm]
    rcases hf a with hp | hp
    · exact ⟨m + 1, by rw [hp, pow_succ, mul_comm]⟩
    · exact ⟨m, by rw [hp, one_mul]⟩

theorem blk_d (ϖ : L) (hϖ : v ϖ ≤ 1) (k : ℕ) (g h : Matrix (Fin N) (Fin N) L) (hg : ∀ i j, v (g i j) ≤ 1)
    (hh : ∀ i j, v (h i j) ≤ 1) (hs : ∀ i l : Fin N, k0 ≤ i.val → ¬ k0 ≤ l.val → v (g i l) < 1)
    (hd : v (bS k0 h).det = 1) :
    ∃ m : ℕ, ∃ E : L, (bS k0 (g * Matrix.diagonal (fun l : Fin N => if l.val < k then ϖ else 1) * h)).det = ϖ ^ m * E ∧
      v (E - (bS k0 g).det * (bS k0 h).det) < 1 := by
  set d : Fin N → L := fun l => if l.val < k then ϖ else 1 with hdd
  have hdv : ∀ l, v (d l) ≤ 1 := fun l => by simp only [hdd]; split_ifs; exacts [hϖ, by simp]
  by_cases hk : k ≤ k0
  · refine ⟨0, _, (one_mul _).symm.trans (by rw [pow_zero]), ?_⟩
    have e : bS k0 (g * Matrix.diagonal d) = bS k0 g := by
      ext i j
      simp only [bS, Matrix.mul_diagonal, hdd]
      rw [if_neg (by have := j.2; omega), mul_one]
    rw [← e]
    refine blk_cong v k0 _ h (fun i j => ?_) hh (Or.inl fun i l hi hl => ?_)
    · rw [Matrix.mul_diagonal]; exact v_mul_le1 v (hg _ _) (hdv _)
    · rw [Matrix.mul_diagonal]; exact v_mul_lt v (hs _ _ hi hl) (hdv _)
  · push Not at hk
    set H := bS k0 h with hH
    have hdet : IsUnit H.det := by
      rw [isUnit_iff_ne_zero]; intro h0; rw [h0, Valuation.map_zero] at hd; exact zero_ne_one hd
    set Hi := H⁻¹ with hHi
    have hHi_int : ∀ i j, v (Hi i j) ≤ 1 := inv_int v H (valuation_bS_le_one v k0 h hh) hd
    set Q : Matrix {i : Fin N // k0 ≤ i.val} {i : Fin N // k0 ≤ i.val} L :=
      fun i j => ∑ l : {l : Fin N // ¬ k0 ≤ l.val}, g i l * h l j with hQ
    have hQs : ∀ i j, v (Q i j) < 1 := fun i j =>
      Valuation.map_sum_lt _ one_ne_zero fun l _ => v_mul_lt v (hs _ _ i.2 l.2) (hh _ _)
    have hQH : ∀ i j, v ((Q * Hi) i j) < 1 := valuation_mul_apply_lt_one v Q Hi hQs hHi_int
    set dS : {i : Fin N // k0 ≤ i.val} → L := fun l => d l with hdS
    have e1 : bS k0 (g * Matrix.diagonal d * h) = bS k0 g * Matrix.diagonal dS * H + ϖ • Q := by
      ext i j
      rw [bS_mul_apply_eq_add_sum, Matrix.add_apply, Matrix.smul_apply, hQ, smul_eq_mul, Finset.mul_sum]
      congr 1
      · rw [show bS k0 (g * Matrix.diagonal d) = bS k0 g * Matrix.diagonal dS from by
          ext a b; simp only [bS, Matrix.mul_diagonal, hdS]]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.mul_diagonal]
        simp only [hdd]
        rw [if_pos (by have := l.2; omega)]
        ring
    set M' : Matrix {i : Fin N // k0 ≤ i.val} {i : Fin N // k0 ≤ i.val} L :=
      fun i l => if l.1.val < k then bS k0 g i l + (Q * Hi) i l else bS k0 g i l + ϖ * (Q * Hi) i l with hM'
    have e2 : M' * Matrix.diagonal dS = bS k0 g * Matrix.diagonal dS + ϖ • (Q * Hi) := by
      ext i l
      rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      simp only [hM', hdS, hdd]
      split_ifs <;> ring
    have e3 : bS k0 (g * Matrix.diagonal d * h) = M' * Matrix.diagonal dS * H := by
      rw [e1, e2, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc Q Hi H, hHi,
        Matrix.nonsing_inv_mul H hdet, Matrix.mul_one]
    obtain ⟨m, hm⟩ := exists_prod_eq_pow_of_eq_or_eq_one ϖ (Finset.univ : Finset {i : Fin N // k0 ≤ i.val}) dS
      (fun l => by simp only [hdS, hdd]; split_ifs <;> simp)
    refine ⟨m, M'.det * H.det, ?_, ?_⟩
    · rw [e3, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have : ∏ l, dS l = ϖ ^ m := hm
      rw [this]; ring
    · have e4 : M'.det * H.det - (bS k0 g).det * H.det = (M'.det - (bS k0 g).det) * H.det := by ring
      rw [e4, map_mul, hd, mul_one]
      refine det_cong v _ _ (fun i l => ?_) (valuation_bS_le_one v k0 g hg) fun i l => ?_
      · simp only [hM']
        split_ifs
        · exact le_trans (Valuation.map_add _ _ _) (max_le (hg _ _) (le_of_lt (hQH _ _)))
        · exact le_trans (Valuation.map_add _ _ _) (max_le (hg _ _) (le_of_lt (v_mul_lt' v hϖ (hQH _ _))))
      · simp only [hM']
        split_ifs
        · rw [add_sub_cancel_left]; exact hQH _ _
        · rw [add_sub_cancel_left]; exact v_mul_lt' v hϖ (hQH _ _)

end blk
end ArtinGaloisProofs.AuxiliaryPlaceOperator
