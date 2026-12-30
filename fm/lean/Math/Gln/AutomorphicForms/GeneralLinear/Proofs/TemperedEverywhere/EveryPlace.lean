import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_ev
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : AdelicAnalysis.AdelesLocallyCompact → TemperedEverywhere.FlatTypesOfWeakProducts → TemperedEverywhere.St_core → TemperedEverywhere.St_ev := by
  intro adl typ core k _ _ hw h1 hi
  have := adl k
  have rb : Rb k 0 := fun f u α hf hr => h1 u f 0 α (hf.mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hr
  refine ⟨fun f hf => core k hw rb hi f (typ k _ hw h1) fun g _ _ h => ?_, fun f hf => core k hw rb hi f (typ k _ hw h1) fun g hn hE _ => hf g hn hE⟩
  filter_upwards [hf, h] with v ⟨a, ha, h1⟩ h2 using ⟨a, h2 a ha, h1⟩

end GeneralLinearForms.Proofs₂.TemperedEverywhere_ev
