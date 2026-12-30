import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def LeftVerticalLineFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (i l n : ℕ) (c : k) (S : Finset (Pl k)) a b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (ω ω' : (Ad k)ˣ → ℂ), n = i + l → S.Nonempty → IsUnramifiedCharacterOff c S → AA c S a Φ → AA c S b Φ' →
  (∀ t g, Φ (blockScalarDiagonal i t * g) = ω t * Φ g) → (∀ t g, Φ' (blockScalarDiagonal l t * g) = ω' t * Φ' g) → ∃ (M : (Ad k)ˣ) (ε₀ : ℝ) (Wf : ℂ → GL (Fin n) (EE k) → ℂ) (R₀ : ℕ), IsModulus₂ S M ∧ WhittakerFamilyData ε₀ Wf ∧
    ∀ R : ℕ, R₀ ≤ R → ∃ (C : ℝ) (r : ℕ) (E : ℂ → G k n → ℂ) (cc : ℂ → ℂ), VerticalLineFamilyData c S a b l ω ω' M ε₀ Wf (-R) C r E cc

end GeneralLinearForms.EisensteinSums
