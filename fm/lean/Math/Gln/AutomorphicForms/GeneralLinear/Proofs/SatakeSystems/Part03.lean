import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.AnalyticProperties
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeSystemsThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.SatakeSystems

theorem main : RankinSelbergIntegrals.St_ok0 → RankinSelbergIntegrals.St_g5 → RankinSelbergIntegrals.SatakeSystemGrowth → SatakeSystemAnalyticProperties := by
  intro h0 h5 hg
  exact ⟨h0, hg, h5, fun k _ _ hr => ⟨fun S a L ⟨f, hf⟩ => hr f S a L hf, hg⟩⟩

end GeneralLinearForms.Proofs₂.SatakeSystemsThirdPart
