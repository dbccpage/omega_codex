import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectorLemmas

open Filter Complex MeasureTheory Metric
open scoped Classical ContDiff Topology

namespace GeneralLinearForms.Proofs₂.UnitaritySecondPart
open GeneralLinearForms.ArchimedeanParameters

theorem main : SmoothAnnulusBumpExists := by
  intro 𝕜 _ n
  let E := Fin n → 𝕜
  let b₁ : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun y => b₁ y * (1 - b₂ y), b₁.contDiff.mul (contDiff_const.sub b₂.contDiff), b₁.hasCompactSupport.mul_right, ?_, fun y => ?_, fun y h1 h2 => ?_⟩
  · have : b₂ (0 : E) = 1 := b₂.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp only [this, sub_self, mul_zero]
  · exact mul_nonneg b₁.nonneg (sub_nonneg.2 b₂.le_one)
  · have e1 : b₁ y = 1 := b₁.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact h2)
    have e2 : b₂ y = 0 := b₂.zero_of_le_dist (by rw [dist_zero_right]; show (1 / 2 : ℝ) ≤ ‖y‖; linarith)
    simp only [e1, e2, sub_zero, mul_one, le_refl]

end GeneralLinearForms.Proofs₂.UnitaritySecondPart
