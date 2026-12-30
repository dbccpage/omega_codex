import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']
structure QuadraticExtensionData₂ (κ : Pl k → ℂ) (σ : Gal(k'/k)) (S : Finset (Pl k)) (S' : Finset (Pl k')) : Prop where
  law : QuadLaw k' κ S
  liesOverPlaces : Over S S'
  und : ∀ w : Pl k', (Hk.gal σ w).under (𝓞 k) = w.under (𝓞 k)
  inv : ∀ w : Pl k', Hk.gal σ (Hk.gal σ w) = w
  sp : ∀ w ∉ S', κ (w.under (𝓞 k)) = 1 → Hk.gal σ w ≠ w
  ram : ∀ w ∉ S', w.asIdeal.ramificationIdx (𝓞 k) = 1
  cusp : satakeSystemTheory.Cusp S (ch κ)
end

def QuadraticExtensionDataOffLargeSets : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → ∃ (κ : Pl k → ℂ) (σ : Gal(k'/k)) (T : Finset (Pl k)), ∀ S ⊇ T, ∀ S' : Finset (Pl k'), Over S S' → QuadraticExtensionData₂ κ σ S S'
def QuadraticBaseChangeHeckeCharacter : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → ∀ (S : Finset (Pl k)) (l : Pl k → ℂ), satakeSystemTheory.Cusp S (ch l) →
  ∃ T : Finset (Pl k), ∀ S₁ ⊇ T, ∀ S₁' : Finset (Pl k'), Over S₁ S₁' → satakeSystemTheory.Cusp S₁' (ch (characterBaseChange k' l))

end GeneralLinearForms.JacquetShalikaBound
