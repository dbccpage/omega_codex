import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InvariantIntegral.Finiteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.BorelIntegrationFormula GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

theorem main : ReductionTheory.St_mat → St_lin → BorelIwasawaIntegration → St_inv := by
  intro _ hlin hibor K _ _ _ _ μ Kp Ts hL _ n ν F hν hFm hF g
  have := hν.prob
  obtain ⟨c, -, hc⟩ := (hibor K μ Kp Ts hL n).2 ν hν
  obtain ⟨N, hN⟩ := pos hL hν
  exact (ENNReal.mul_right_inj hN (fin' hL hν N N.cast_nonneg)).1
    (key hlin hL hν c hc F _ hFm (measurable_ph ν (measurableSet_boundedEntriesSet _)) hF (fun x κ hκ => ph_mul_right_of_mem_Kp hν (measurableSet_boundedEntriesSet _) x κ hκ) g)

end GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
