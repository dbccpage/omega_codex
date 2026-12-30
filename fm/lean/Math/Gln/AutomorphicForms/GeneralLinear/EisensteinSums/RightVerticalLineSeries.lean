import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.LeftVerticalLine

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def RightLineFamilyIsEisensteinSum : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) a b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (ω ω' : (Ad k)ˣ → ℂ), S.Nonempty → IsUnramifiedCharacterOff c S → AA c S a Φ → AA c S b Φ' →
  (∀ t g, Φ (blockScalarDiagonal i t * g) = ω t * Φ g) → (∀ t g, Φ' (blockScalarDiagonal l t * g) = ω' t * Φ' g) → ∃ (M : (Ad k)ˣ) (b₀ : (Blk (i + l) l → EE k) → ℝ) (ε₀ : ℝ) (R₀ : ℕ), EisensteinWhittakerCoefficientData c S M b₀ Φ Φ' ∧ EisensteinWhittakerCoefficientData c S M b₀ (co c 0 Φ) (co c 0 Φ') ∧
    WhittakerFamilyData ε₀ (wF c S M b₀ (co c 0 Φ) (co c 0 Φ')) ∧ ∀ R : ℕ, R₀ ≤ R → ∃ (C : ℝ) (r : ℕ) (V : (Blk (i + l) l → k) → ℝ), Summable V ∧
      (∀ (z : ℂ) ξ h, z.re = R → ‖sec S M b₀ Φ Φ' z (rat (wb i l * uni ξ) * h)‖ ≤ V ξ * hh h ^ r) ∧
      VerticalLineFamilyData c S a b l ω ω' (M ^ 2) ε₀ (wF c S M b₀ (co c 0 Φ) (co c 0 Φ')) R C r (fun z => eis (sec S M b₀ Φ Φ' z)) (cF c S M b₀ (co c 0 Φ) (co c 0 Φ'))
def RightLineEisensteinSumExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) a b (Φ : G k i → ℂ) (Φ' : G k l → ℂ), S.Nonempty → IsUnramifiedCharacterOff c S → AA c S a Φ → AA c S b Φ' →
  ∃ (M : (Ad k)ˣ) (b₀ : (Blk (i + l) l → EE k) → ℝ) (R₀ : ℕ), EisensteinWhittakerCoefficientData c S M b₀ Φ Φ' ∧ EisensteinWhittakerCoefficientData c S M b₀ (co c 0 Φ) (co c 0 Φ') ∧ ∀ R : ℕ, R₀ ≤ R → AA c S (aZ a b R) (eis (sec S M b₀ Φ Φ' R)) ∧
    ∃ (V : (Blk (i + l) l → k) → ℝ) (r : ℕ), Summable V ∧ ∀ ξ h, ‖sec S M b₀ Φ Φ' R (rat (wb i l * uni ξ) * h)‖ ≤ V ξ * hh h ^ r

end GeneralLinearForms.EisensteinSums
