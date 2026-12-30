import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.ModelCopyAndTwist

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ExistsModelCopy : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → ∃ (C' : Cv k Ω) (θ : C.F →ₐ[Ω] C'.F), C'.IsCurveModelWithThetaCharacteristic ∧ IsFrobeniusTwistMap k p 0 C C' θ

def TwM : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → ∀ i : ℕ,
  (∃ (C₁ : Cv k Ω) (j : C.F →ₐ[Ω] C₁.F), C₁.IsCurveModelWithThetaCharacteristic ∧ IsFrobeniusTwistMap k p i C C₁ j) ∧
  ∃ (C₁ : Cv k Ω) (j : C₁.F →ₐ[Ω] C.F), C₁.IsCurveModelWithThetaCharacteristic ∧ IsFrobeniusTwistMap k p i C₁ C j

end PadicSections.G.ModelCopyAndTwist
