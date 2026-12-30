import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.GammaOffZeroStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNormStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartProductStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothQuasiCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.LocalCharacterCountStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.FiniteIndexOpenStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.RestrictionCountStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.PlacesAboveStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.NormIndexStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.TotallyComplexExtensionStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LevelAboveStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadGammaProdJoin : Prop :=
  InputLocIndex → U.HeadProfinite → TotallyComplexExtension → HeadAboveLevel → HeadGammaOff0 → SmoothPartNormComp → SmoothPartMul → SmoothPartQuasiCharacter →
    HeadFinIndexOpen → HeadBetaCount → HeadResCount → HeadPAbove → HeadNormIndex → HeadCrit → HeadGammaProd

end ArtinAllFieldsProofs.Z.B
