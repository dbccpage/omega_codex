module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.ThetaConstantHeight

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial AbcNumberFields.ThetaHeights

def FrameJacobianIntegral : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (frameDegree g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0

def FrameAlgebraicOutOf : Prop :=
  FrameJacobianIntegral → FrameAlgebraicOut

end AbcNumberFields.ThetaHeights.Ring
