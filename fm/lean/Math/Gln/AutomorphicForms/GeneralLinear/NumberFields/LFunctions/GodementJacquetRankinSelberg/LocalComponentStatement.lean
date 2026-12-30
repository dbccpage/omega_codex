import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}
def IsStandard (μ : Measure (v.adicCompletion K)) (ψ : AddChar (v.adicCompletion K) ℂ) : Prop := (∀ x, ψ x = psi (ev v x)) ∧ ∃ δ, WeightedShifting.IsSelfDual μ ψ δ
def IsRankinQuotient (μ : Measure (v.adicCompletion K)) (β : Multiset ℂ) (j : ℕ) (W : GLv v n → ℂ) (F : ℂ → ℂ) : Prop := F ∈ laurent v ∧
  ∀ᶠ s in comap re atTop, Integrable (WeightedShifting.weighted W s ∘ WeightedShifting.firstCol n) (WeightedShifting.vec μ (j + 1)) ∧ F s = eulerFactorPolynomial β (qs v s) * WeightedShifting.rankin μ j (WeightedShifting.weighted W s)
def IsRankinFactor {V : Type} (μ : Measure (v.adicCompletion K)) (β : Multiset ℂ) (j : ℕ) (W : V → GLv v n → ℂ) : Prop :=
  (∀ x, ∃ F, IsRankinQuotient μ β j (W x) F) ∧ ∀ F ∈ laurent v, ∃ x, IsRankinQuotient μ β j (W x) F

variable (K)
def RankinFactors : Prop := ∀ v : Pl K, (∃ μ ψ, IsStandard (v := v) μ ψ) ∧
  ∀ μ ψ (f : Form K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsStandard μ ψ → IsComponent f π i → (∃ Λ, WeightedShifting.IsModel π ψ Λ) ∧
    ∀ Λ j, WeightedShifting.IsModel π ψ Λ → j + 2 ≤ f.n → IsRankinFactor μ (lr (FunctorialLifts₂.sat f) v) j (WeightedShifting.coef π Λ) ∧
      IsRankinFactor μ ((lr (FunctorialLifts₂.sat f) v).map conj) j fun x => WeightedShifting.dualWhittaker (WeightedShifting.coef π Λ x)
def RankinEpsilon [AdeleTopologyProperties K] : Prop := ∀ (v : Pl K) μ ψ (f : Form K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i Λ j j' D x F F',
  IsStandard μ ψ → IsComponent f π i → WeightedShifting.IsModel π ψ Λ → j + j' + 2 = f.n → IsDif D → IsRankinQuotient μ (lr (FunctorialLifts₂.sat f) v) j (WeightedShifting.coef π Λ x) F →
  IsRankinQuotient μ ((lr (FunctorialLifts₂.sat f) v).map conj) j' (WeightedShifting.dualWhittaker (WeightedShifting.coef π Λ x)) F' →
  ∀ s : ℂ, F' (1 - s) = (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 * ((q v ^ (EpsilonFactors₂.epsilonExponentAndRootNumber v f).1 * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (1 / 2 - s) * F s
def St_rankin : Prop := ∀ [AdeleTopologyProperties K], RankinFactors K ∧ (EpsilonFactors K → RankinEpsilon K)

end GeneralLinearForms.GodementJacquetLocalFactors
