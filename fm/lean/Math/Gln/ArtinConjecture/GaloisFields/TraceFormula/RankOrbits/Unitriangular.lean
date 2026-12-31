import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.CharacterConjugate
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
section ring
variable {R : Type} [CommRing R] {N : ℕ}

def IsUnitriangularOverRing (M : Matrix (Fin N) (Fin N) R) : Prop := (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0

def sd (M : Matrix (Fin N) (Fin N) R) : R := ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then M i j else 0

theorem isUnitriangularOverRing_mul {A B : Matrix (Fin N) (Fin N) R} (hA : IsUnitriangularOverRing A) (hB : IsUnitriangularOverRing B) : IsUnitriangularOverRing (A * B) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [mul_apply, Finset.sum_eq_single i]
    · rw [hA.1, hB.1, mul_one]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hA.2 i l h, zero_mul]
      · rw [hB.2 l i h, mul_zero]
    · simp
  · rw [mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : l < i
    · rw [hA.2 i l h, zero_mul]
    · rw [hB.2 l j (lt_of_lt_of_le hij (not_lt.mp h)), mul_zero]

theorem sd_mul {A B : Matrix (Fin N) (Fin N) R} (hA : IsUnitriangularOverRing A) (hB : IsUnitriangularOverRing B) : sd (A * B) = sd A + sd B := by
  unfold sd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hij : i ≠ j := fun e => by subst e; omega
    rw [mul_apply, Finset.sum_eq_add i j hij]
    · rw [hA.1, hB.1, one_mul, mul_one, add_comm]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl.1 with h1 | h1
      · rw [hA.2 i l h1, zero_mul]
      · have : j < l := by
          have h2 := hl.2
          rw [Fin.lt_def] at h1 ⊢
          rcases lt_or_gt_of_ne h2 with h3 | h3
          · rw [Fin.lt_def] at h3; omega
          · exact h3
        rw [hB.2 l j this, mul_zero]
    · simp
    · simp
  · simp

theorem det_eq_one_of_isUnitriangularOverRing {M : Matrix (Fin N) (Fin N) R} (h : IsUnitriangularOverRing M) : M.det = 1 := by
  rw [det_of_isUpperTriangular (fun i j hij => h.2 i j hij)]
  exact Finset.prod_eq_one fun i _ => h.1 i

theorem sd_one : sd (1 : Matrix (Fin N) (Fin N) R) = 0 := by
  unfold sd
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [one_apply_ne (fun e => by subst e; omega)]
  · rfl

theorem isUnitriangularOverRing_of_left_inverse {M M' : Matrix (Fin N) (Fin N) R} (h : IsUnitriangularOverRing M) (h1 : M' * M = 1) : IsUnitriangularOverRing M' := by
  have hu : IsUnit M.det := by rw [det_eq_one_of_isUnitriangularOverRing h]; exact isUnit_one
  have hM' : M' = M⁻¹ := (inv_eq_left_inv h1).symm
  have : Invertible M := invertibleOfLeftInverse M M' h1
  have hbt : M'.BlockTriangular id := by
    rw [hM']
    exact blockTriangular_inv_of_blockTriangular (fun i j hij => h.2 i j hij)
  refine ⟨fun i => ?_, fun i j hij => hbt hij⟩
  have e : (M' * M) i i = 1 := by rw [h1, one_apply_eq]
  rw [mul_apply, Finset.sum_eq_single i] at e
  · rwa [h.1, mul_one] at e
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h2 | h2
    · rw [hbt (show id l < id i from h2), zero_mul]
    · rw [h.2 l i h2, mul_zero]
  · simp

theorem sd_inv {M M' : Matrix (Fin N) (Fin N) R} (h : IsUnitriangularOverRing M) (h1 : M' * M = 1) : sd M' = -sd M := by
  have := sd_mul (isUnitriangularOverRing_of_left_inverse h h1) h
  rw [h1, sd_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

end ring
end ArtinGaloisProofs.RankOrbits
