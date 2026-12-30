import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def AutomorphicForSumOfParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i l : ℕ) (S : Finset (Pl k)) a b β β' (Φ : G k i → ℂ) (Φ' : G k l → ℂ), 0 < i + l → (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) →
  S.Nonempty → IsUnramifiedCharacterOff (1 : k) S → HasLocalGodementJacquetData A S a β Φ → HasLocalGodementJacquetData A S b β' Φ' → ∃ Θ : G k (i + l) → ℂ, HasLocalGodementJacquetData A S (a + b) (fun τ => β τ ++ β' τ) Θ

end GeneralLinearForms.ArchimedeanConverse
