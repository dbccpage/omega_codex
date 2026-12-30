import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.Main
namespace PadicSections.G.LocalCurveModels
theorem sourceDataMember_of_hypotheses
    (mp_holds₂ : PadicSections.G.ArtinSchreierPicard.CyclotomicMinimalPolynomial) :
    PadicSections.G.LocalCurveModels.SourceDataMember := by
  exact PadicSections.G.LocalCurveModels.MC_of mp_holds₂
end PadicSections.G.LocalCurveModels
