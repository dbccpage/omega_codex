import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransformStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegralStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def HGammaTate : Prop := TateHat → TateZeta → PsiStd → ArtinAllFieldsProofs.Z.X.HeadTateFE → GammaTate

end ArtinAllFieldsProofs.Z.G
