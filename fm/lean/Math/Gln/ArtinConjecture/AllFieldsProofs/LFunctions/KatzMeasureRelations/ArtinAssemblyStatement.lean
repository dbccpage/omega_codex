import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ArtinCharactersStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAboveStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ModulusSubgroupStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.PullbackNormStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.KatzIntegralReadingStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def ArtinFormalismReduction : Prop := HeadArtinChars (p := p) → HeadLevelAbove → HeadModulusSub (p := p) → HeadPullNorm (p := p) →
  HeadKatzRead (p := p) → KatzMeasureArtinFormalism (p := p)

end ArtinAllFieldsProofs.Z.G
