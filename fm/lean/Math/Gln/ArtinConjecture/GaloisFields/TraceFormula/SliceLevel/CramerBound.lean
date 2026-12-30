import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound

variable {F : Type} [NormedField F] [IsUltrametricDist F] {r : ℕ}

theorem det_le (M : Matrix (Fin r) (Fin r) F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i j, ‖M i j‖ ≤ B) : ‖M.det‖ ≤ B ^ r := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hB r) fun σ _ => ?_
  have hp : ‖∏ i, M (σ i) i‖ ≤ B ^ r := by
    rw [norm_prod]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : Fin r, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = B ^ r := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · rw [e, one_smul]; exact hp
  · rw [e, Units.neg_smul, one_smul, norm_neg]; exact hp

theorem cramer_le (A : Matrix (Fin r) (Fin r) F) (x y : Fin r → F) (hxy : A *ᵥ x = y) (hA : A.det ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hAB : ∀ i j, ‖A i j‖ ≤ B) (hyB : ∀ i, ‖y i‖ ≤ B) (m : Fin r) :
    ‖x m‖ ≤ B ^ r / ‖A.det‖ := by
  have hc : A.det • x = cramer A y := by
    rw [cramer_eq_adjugate_mulVec, ← hxy, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have e : A.det * x m = (A.updateCol m y).det := by
    have := congrFun hc m
    rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at this
    exact this
  have hd : ‖(A.updateCol m y).det‖ ≤ B ^ r := by
    refine det_le _ B hB fun i j => ?_
    rw [updateCol_apply]
    split_ifs
    · exact hyB i
    · exact hAB i j
  have hpos : 0 < ‖A.det‖ := norm_pos_iff.2 hA
  rw [le_div_iff₀ hpos, mul_comm, ← norm_mul, e]
  exact hd

end ArtinGaloisProofs.SliceLevelBound
