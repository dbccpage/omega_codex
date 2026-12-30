import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
def GaussValueGroup : Prop := ForAllValuationResidueMaps fun K _ _ _ O _ => ∀ (M : CoordinatisedFunctionField K) (c ρ : K) (R : ValuationSubring M.F), IsGaussValuation₂ O M c ρ R →
  (∀ A : Polynomial K, (∀ i, A.coeff i ∈ O) → (∃ i, O.valuation (A.coeff i) = 1) → R.valuation (Polynomial.aeval ((M.x - M.κ c) / M.κ ρ) A) = 1) ∧
  ∀ f : M.F, f ≠ 0 → ∃ a, R.valuation (M.κ a * f) = 1
def GaussValuationApproximation : Prop := ForAllValuationResidueMaps fun K _ _ _ O _ => ∀ (M : CoordinatisedFunctionField K) (V : Type) [Finite V] (R : V → ValuationSubring M.F), R.Injective →
  (∀ v, (∀ a, M.κ a ∈ R v ↔ a ∈ O) ∧ ∀ f : M.F, f ≠ 0 → ∃ a, (R v).valuation (M.κ a * f) = 1) →
  ∀ g : V → M.F, (∀ v, g v ∈ R v) → ∃ f, ∀ v, f ∈ R v ∧ (R v).valuation (f - g v) < 1
def DegreesAndIntegralBasis : Prop := ForAllGaussFamilies fun K _ _ _ O π M _ c ρ Φ => ∀ j, ∑ v with Φ.i v = j, (Φ.F v).deg = M.deg ∧ (∀ u v, Φ.i v = j → algebraMap (RatFunc K) M.F u ∈ Φ.R v → ∃ u', G0 O π (c j) (ρ j) u u') ∧
  ∃ b : Module.Basis (Fin M.deg) (RatFunc K) M.F, ∀ f, ((∀ v, Φ.i v = j → f ∈ Φ.R v) ↔ ∀ l, ∃ u', G0 O π (c j) (ρ j) (b.repr f l) u') ∧ ((∀ v, Φ.i v = j → sm (Φ.R v) f) ↔ ∀ l, G0 O π (c j) (ρ j) (b.repr f l) 0)
def ResiduesInResidueClass : Prop := ForAllValuationResidueMaps fun K k _ _ O π => ∀ (c ρ : K) (u : RatFunc K) (u' : RatFunc k) (ξ : Option k), ρ ≠ 0 → G0 O π c ρ (RatFunc.C ρ * u) u' →
  ∑ᶠ (x) (_ : cl O π c ρ x = ξ), rs u x ∈ O ∧ π (∑ᶠ (x) (_ : cl O π c ρ x = ξ), rs u x) = rs u' ξ
def ValuesInResidueClass : Prop := ForAllValuationResidueMaps fun K k _ _ O π => ∀ (c ρ : K) (u : RatFunc K) (u' : RatFunc k) (ξ : Option k), ρ ≠ 0 → G0 O π c ρ u u' → (∀ x, cl O π c ρ x = ξ → ∃ a, RatFuncHasValueAt u x a) →
  ∃ b, RatFuncHasValueAt u' ξ b ∧ ∀ x a, cl O π c ρ x = ξ → RatFuncHasValueAt u x a → a ∈ O ∧ π a = b
def ValuesInAnnulus : Prop := ForAllValuationResidueMaps fun K k _ _ O π => ∀ (c ρ c' ρ' : K) (u : RatFunc K) (u₁ u₂ : RatFunc k), ρ ≠ 0 → ρ' ≠ 0 → sm O (ρ' / ρ) → (c' - c) / ρ ∈ O → G0 O π c ρ u u₁ → G0 O π c' ρ' u u₂ →
  (∀ x, cl O π c ρ x = some (π ((c' - c) / ρ)) → cl O π c' ρ' x = none → ∃ a, RatFuncHasValueAt u x a) →
  ∃ b, RatFuncHasValueAt u₁ (some (π ((c' - c) / ρ))) b ∧ RatFuncHasValueAt u₂ none b ∧ ∀ x a, cl O π c ρ x = some (π ((c' - c) / ρ)) → cl O π c' ρ' x = none → RatFuncHasValueAt u x a → a ∈ O ∧ π a = b
def RationalResidueSumZero : Prop := ForAllBaseFields fun k _ => ∀ u : RatFunc k, (Function.support (rs u)).Finite ∧ ∑ᶠ x, rs u x = 0
end ProPGrothendieck.NodalCurveReduction
