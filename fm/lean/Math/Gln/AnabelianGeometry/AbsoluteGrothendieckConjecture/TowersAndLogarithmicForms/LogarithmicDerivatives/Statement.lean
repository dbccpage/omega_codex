import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

def Core (k : Type) [NormedField k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : Prop :=
  ∀ S : Finset (Place k M), ∃ (W : Submodule k M) (ξ : M → M), FiniteDimensional k W ∧
    (∀ h ∈ W, ∀ Q : Place k M, ¬ LiesOverInfty Q → -1 ≤ formOrder₂ Q h ∧ (Q ∉ S → 0 ≤ formOrder₂ Q h)) ∧
    (∀ f : M, f ≠ 0 → ξ f ∈ W ∧ ∀ b ∈ S, ¬ LiesOverInfty b → placeResidue b (ξ f) = (ord b f : k)) ∧
    ∀ (CC : Type) [NormedField CC] [IsUltrametricDist CC] (φ : M →+* CC), (∀ c : k, ‖φ (algebraMap k M c)‖ = ‖c‖) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ c : k, δ ≤ ‖φ (algebraMap (RatFunc k) M RatFunc.X) - φ (algebraMap k M c)‖) →
      ∃ C : ℝ, ∀ (f : M) (ε : ℝ), f ≠ 0 → 0 ≤ ε → (∀ Q ∉ S, ¬ LiesOverInfty Q → ‖(ord Q f : k)‖ ≤ ε) →
        ‖φ (dx k M f / f - ξ f)‖ ≤ C * ε

end
end AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
