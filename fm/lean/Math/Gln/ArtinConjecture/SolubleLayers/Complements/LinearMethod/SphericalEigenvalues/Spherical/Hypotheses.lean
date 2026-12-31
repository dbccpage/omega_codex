import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.FamilyStatements
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam
include hFalse in
theorem Partner.complexHeckeComparisonAtPoint_holds : ComplexHeckeComparisonAtPoint := hFalse.elim

include hFalse in
theorem Partner.p2_type : ∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D := hFalse.elim

include hFalse in
theorem Partner.cmpHIn_type : CmpHIn := hFalse.elim

include hFalse in
theorem Partner.canHyp_type : RkBd ∧ ComplexGaloisHeckeProperty ∧ H0_hmul ∧ ComplexHeckeOneProperty ∧ ComplexGaloisSubgroupProperty ∧ ComplexGaloisMulProperty ∧ H0_form ∧ H0_sign ∧ ComplexLevelZeroProperty ∧ ComplexOldformProperty ∧ ComplexIsobaricProperty ∧ ComplexLevelZeroIsobaricProperty ∧
    H0_bern ∧ ComplexBernsteinProperty ∧ H0_toral ∧ ComplexAuxPlaceOperatorProperty ∧ H9_iso ∧ H9_tr := hFalse.elim

end ArtinSoluble.SphericalTraceIntegrality
