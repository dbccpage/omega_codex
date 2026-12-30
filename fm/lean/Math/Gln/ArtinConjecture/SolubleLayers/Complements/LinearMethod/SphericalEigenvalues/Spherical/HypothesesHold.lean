import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam
theorem hyp {B : Base} {D : Datum B} {c W} {C : ArtinGalois.Fam.Cx D c (RamifiedHeckeFunction D c W)} (ok : D.SatisfiesStandingConditions) (s : C.Spec2 W) : C.FamilyComplexHypotheses ∧ C.OperatorEigenvalueHypotheses :=
  have ⟨r, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := Partner.canHyp
  ⟨⟨r B D c W ok.2 ok.1 C s, h0 B D c W C ok s, h1 B D c W C ok s, h2 B D c W C ok s, h3 B D c W C ok s, 
    h4 B D c W C ok s, h5 B D c W C ok s, h6 B D c W C ok s, h7 B D c W C ok s, h8 B D c W C ok s, 
    h9 B D c W C ok s, h10 B D c W C ok s, h11 B D c W C ok s, h12 B D c W C ok s, h13 B D c W C ok s⟩,
    h14 B D c W C ok s, h15 B D c W C ok s, h16 B D c W C ok s⟩
end ArtinSoluble.SphericalTraceIntegrality
