import Gln.ForMathlib.LinearAlgebra.Nilpotent.MatrixExponential
import Gln.ForMathlib.Growth.Scale

theorem norm_sum_smul_le_card_mul {ι 𝕜 E : Type*} [Fintype ι] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {v : ι → E} {C : ℝ} (hv : ∀ j, ‖v j‖ ≤ C)
    (t : ι → 𝕜) : ‖∑ j, t j • v j‖ ≤ Fintype.card ι * C * ‖t‖ :=
  calc ‖∑ j, t j • v j‖ ≤ ∑ _j : ι, C * ‖t‖ := norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, norm_le_pi_norm t j, hv j, mul_comm]
    _ = Fintype.card ι * C * ‖t‖ := by simp [mul_assoc]

namespace Matrix

variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}

variable [Fintype ι] [Fintype κ]

theorem norm_dotProduct_le_card_mul {u v : ι → R} (hu : ∀ i, ‖u i‖ ≤ a) (hv : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)

theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) :=
  norm_dotProduct_le_card_mul (R := ℝ) hu hv

theorem norm_mulVec_le_card_mul {A : Matrix ι κ R} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C)
    (v : κ → R) : ‖A *ᵥ v‖ ≤ Fintype.card κ * C * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), mul_assoc]
  exact fun i => norm_dotProduct_le_card_mul (hA i) (norm_le_pi_norm v)

open scoped Matrix.Norms.Operator in
theorem linfty_opNorm_le_card_mul {A : Matrix ι κ R} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card κ * C := by
  lift C to NNReal using hC
  rw [linfty_opNorm_def]
  norm_cast
  exact Finset.sup_le fun i _ => by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => ‖A i j‖₊) C fun j _ => hA i j

open scoped Matrix.Norms.Operator in
theorem linfty_opNorm_one_le [NormOneClass R] [DecidableEq ι] : ‖(1 : Matrix ι ι R)‖ ≤ 1 := by
  grw [← diagonal_one, linfty_opNorm_diagonal, pi_norm_const_le, norm_one]

theorem dotProduct_mulVec_self_le {A : Matrix ι ι ℝ} {v : ι → ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (hv : ∀ i, |v i| ≤ a) : v ⬝ᵥ A *ᵥ v ≤ (Fintype.card ι * a) ^ 2 * C := by
  have row_le (i) := abs_dotProduct_le_card_mul (hA i) hv
  exact (le_of_abs_le (abs_dotProduct_le_card_mul hv row_le)).trans_eq (by ring)

end Matrix
