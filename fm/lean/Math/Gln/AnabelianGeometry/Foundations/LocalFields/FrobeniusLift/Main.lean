import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.OnRootsOfUnity
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.ResidueTorsion
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard

theorem frobeniusLift_fb_of_g0 (hG0 : PadicSections.G.SectionDatumSenTheory.G0) : FrobeniusLiftExists₂ := FrobeniusLiftReduction.glue ResidueTorsion.rs (OnRootsOfUnity.fu hG0)

end PadicSections.G.ArtinSchreierPicard
