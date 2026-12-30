import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.Z
def PullbackHasSum : Prop := ForallSetups fun K _ _ N X => (∃ P, X.IsPol P) ∧ ∀ P φ a a' v' v, X.IsPol P → X.IsTest φ →
  Good (X.frac P φ a a' v' v) ∧ ∀ x ∈ X.cone, ∀ x' ∈ X.cone, X.form x x' ∈ Dom X.ι ∧ ∀ w : X.ι → X.H × X.H,
    HasSum (fun l : GL (Fin N) K => φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v))
    ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)) * theta (X.frac P φ a a' v' v) (X.form x x') fun i => X.formDerivative x x' (w i))
def PullbackHasSumOfTheta : Prop := T1a → PullbackHasSum
def S1M : Prop := T1a → ThetaDecayAtZero → PullbackHasSum → Quo → QuotientUnfoldingLintegral → S1
def DualCycleIntegralOfHasSum : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → Quo → QuotientUnfoldingLintegral → StY → DualCycleIntegral
def LinearConeReplacementOfHasSum : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → LinearConeReplacement
end ArtinGalois.Z
