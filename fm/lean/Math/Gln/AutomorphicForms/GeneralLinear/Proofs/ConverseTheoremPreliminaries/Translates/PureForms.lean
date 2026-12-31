import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.FiniteSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PureFormTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → St_pure := by
  intro B k _ _ m h φ hφ v ι s c x hP
  have := B.adl k
  obtain ⟨hE, ⟨M, -, hL⟩, hfd⟩ := hP
  refine ⟨open_stab (B.cmp k m) (B.bas k) v M φ hL, fun ψ hψ hne => ?_⟩
  have e : ψ = tr v s c x φ := funext hψ
  subst e
  refine ⟨cusp_tr v s c x B.avg B.cusp φ hφ hne, ?_, lev_tr v s c x (B.cmp k m) φ M hL, fd_tr v s c x (B.cmp k m) φ hfd⟩
  exact (hE.and (Filter.eventually_cofinite_ne v)).mono fun w ⟨⟨a, ha⟩, hw⟩ => ⟨a, sat_tr v s c x (B.cmp k m) B.cos hw φ a ha⟩

end GeneralLinearForms.Proofs₂.PureFormTranslates
