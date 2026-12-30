import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace Science.CharacterRegularity

noncomputable def expGL {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [NormedCommRing 𝕜] [NormedAlgebra ℚ 𝕜]
    [CompleteSpace 𝕜] (a : Matrix n n 𝕜) : GL n 𝕜 :=
  ⟨NormedSpace.exp a, NormedSpace.exp (-a),
    by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl a).neg_right]; simp,
    by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl a).neg_left]; simp⟩

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
def trForm : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  (LinearMap.mul ℝ (Matrix n n ℝ)).compr₂ (Matrix.traceLinearMap n ℝ ℝ)

theorem trForm_apply (x y : Matrix n n ℝ) : trForm n x y = (x * y).trace := rfl

end

end Science.CharacterRegularity
