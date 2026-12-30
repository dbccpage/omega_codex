import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MinimalPolynomialKernel.DimensionBound
noncomputable section
open Polynomial IntermediateField

namespace PadicSections.G.LocalCurveModels

theorem minpolyKernelDimensionBound_holds : MinpolyKernelDimensionBound := by
  intro l _ n A θ hθ h2
  have h1 := PadicSections.G.LtL_CNF.finrank_ker_aeval_minpoly_le A θ hθ
  have h3 := PadicSections.G.LtL_CNF.finrank_eigenspace_le_baseChange (L := ℂ_[l]) (A.map (algebraMap ℚ_[l] ℚ_[l]⟮θ⟯))
    (AdjoinSimple.gen ℚ_[l] θ)
  have e1 : (A.map (algebraMap ℚ_[l] ℚ_[l]⟮θ⟯)).map (algebraMap ℚ_[l]⟮θ⟯ ℂ_[l]) =
      A.map (algebraMap ℚ_[l] ℂ_[l]) := by
    rw [Matrix.map_map]
    congr 1
  rw [e1, AdjoinSimple.algebraMap_gen] at h3
  calc _ ≤ (minpoly ℚ_[l] θ).natDegree * _ := h1
    _ ≤ (minpoly ℚ_[l] θ).natDegree * 2 := Nat.mul_le_mul_left _ (h3.trans h2)
    _ = 2 * (minpoly ℚ_[l] θ).natDegree := Nat.mul_comm _ _

end PadicSections.G.LocalCurveModels
