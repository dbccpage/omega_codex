import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.HarishChandraFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def ExistsArchimedeanHarishChandraXi : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ), ∃ Ξ : GL (Fin (m + 1)) 𝕜 → ℝ, HarishChandraFunctionProperties (ArchimedeanWhittaker.dd 𝕜) Ξ
def ExistsNonarchimedeanHarishChandraXi : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (m : ℕ), ∃ Ξ : GL (Fin (m + 1)) (v.adicCompletion k) → ℝ, HarishChandraFunctionProperties 1 Ξ
def CuspFormCoefficientBoundedByXi : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (K : Type) [NormedField K] (m d : ℕ) (j : GL (Fin (m + 1)) K →* G k (m + 1)) Ξ ψ, Continuous j → HarishChandraFunctionProperties d Ξ → IsCuspForm ψ →
  AdaptedFunctions.XiB Ξ (fun h => ip (fun g => ψ (g * j h)) ψ) → HasAlmostSquareIntegrableCoefficient j ψ

end GeneralLinearForms.HarishChandraFunction
