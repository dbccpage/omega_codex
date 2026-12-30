import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.SymmetricOperators

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory

namespace GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces
open GeneralLinearForms.ArchimedeanModels

theorem main : ConverseTheoremPreliminaries.St_hs → ConverseTheoremPreliminaries.SliceMeasureIntegration → AdelicAnalysis.St_avg → BumpOperatorPreservesCuspidalSpace → BumpOperatorLinear → BumpOperatorsCommute → GodementBoundForBumpProducts → BumpOperatorSymmetric → St_adE := by
  intro hhs hslz ha hA hN hC hH hS k _ _ _ _ 𝕜 _ _ _ μ ι _ A n M u β hμ hn hβ c hc
  exact GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces.core hhs hslz ha hA hN hC hμ hn β hβ (hH k 𝕜 μ ι A n M u β hμ hn hβ)
    (fun i => hS k 𝕜 μ ι A n M u i (β i) hμ hn (hβ i)) c hc

end GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces
