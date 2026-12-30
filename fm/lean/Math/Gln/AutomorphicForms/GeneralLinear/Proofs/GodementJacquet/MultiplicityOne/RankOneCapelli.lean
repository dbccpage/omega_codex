import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.TwistsTranslateSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 1) 𝕜 →* H)

theorem capelli_rank_one_eq_dE_add_mul (u : ℂ) (φ : H → ℂ) (g : H) : capelli j u φ g = elementaryLieDerivative j 0 0 φ g + u * φ g := by
  unfold capelli
  simp [List.finRange_succ]

end

end GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne
