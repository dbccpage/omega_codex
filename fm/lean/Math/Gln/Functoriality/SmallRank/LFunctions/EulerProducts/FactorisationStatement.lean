import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
def Mid : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DN (ν : Measure (ArchimedeanGL₃ K n)),
  μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → IsSec ν → ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ F : G K n → ℝ≥0∞, Measurable F → IsAdelicUnipotentInvariant F →
    ∫⁻ g in DN, F g ∂μ = c * ∫⁻ x, ∑' a : Eu.IwasawaCellIndex K n, Eu.dA a *
      ∫⁻ k, F (x, Eu.tA a * k.1) ∂normalizedHaar (Kf K (Fin n)) univ ∂ν
end RankinSelbergTheory.IntegralFactorisation
