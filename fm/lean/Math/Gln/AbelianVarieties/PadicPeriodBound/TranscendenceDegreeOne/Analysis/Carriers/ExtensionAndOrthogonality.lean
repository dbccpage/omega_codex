import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.Orthogonality
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.UnimodularInvariance

open Filter
namespace TranscendenceDegreeOne.E.Ca
open Cx
theorem carrier_extension_holds : ExtStmt := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ e h _ i =>
  ⟨fun O L L' B h _ p _ _ u => tameness_of_order O L L' B (fun j σ => .lin (h j σ)) p u, fun z => (c.Ω_gr z).2, θ_unit,
    fun _ _ _ y t u => (unimodular_action_mem_low_iff (e ▸ h) i t u y).2⟩
theorem carrierOrthogonality_of_jets_and_lifts : JetProperty → BasicLawsStatement → CarrierOrthogonalityProperty → CarrierOrthogonality := carrierOrthogonality_of_statements carrier_extension_holds

end TranscendenceDegreeOne.E.Ca
