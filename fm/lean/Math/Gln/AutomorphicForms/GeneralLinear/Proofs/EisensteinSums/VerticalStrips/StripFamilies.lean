import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.StripFamilyStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.HolomorphicFourierStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_box → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → FourierCoefficientsOfFamily := by
  intro hp hbx ha _ _ hh' k _ _ _ n R Θ c p hR h
  have key : ∀ j : ℕ, IsHolomorphicStripFamily R fun g z => coF c (fun y => Θ y z) j g := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact one_step hp hbx ha hh' R _ c (n - 1 - j) hR ih
  exact key (n - 1 - p)

end GeneralLinearForms.Proofs₂.HolomorphicFourierStep
