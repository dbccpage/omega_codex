import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.UltrametricNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TateLocalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem q_gt (hsim : ConverseTheoremPreliminaries.St_sim) {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  obtain ⟨l, f, h⟩ := (hsim k).1
  obtain ⟨hp, hf, hq, -⟩ := h v
  rw [hq]
  exact one_lt_pow₀ (by exact_mod_cast hp.one_lt) hf.ne'

end GeneralLinearForms.GodementJacquet.TateLocalIntegral
