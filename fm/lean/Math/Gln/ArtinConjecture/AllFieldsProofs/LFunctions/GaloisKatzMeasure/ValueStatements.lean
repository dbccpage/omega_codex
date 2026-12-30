import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AlgebraicityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AvatarReciprocityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.GaloisCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.CriticalityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.UniformiserDensityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ComplexEmbeddingsStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.FrobeniusValueStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.CongruenceStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.ShiftStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.HeckeCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatarStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateReduction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.TrivialCharacter
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.NormCharacterEulerPolynomial
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.NormCharacterAdelic
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ModulusAbovePStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PeriodComparison
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.PeriodComparison.PeriodFactorStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.RankOneTwistAvatarStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.LocalComponentStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartOpenKernelStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransformStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegralStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.TrivialWeightZeroStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.WeightUniquenessStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.G
variable {p : ℕ} [Fact p.Prime]

def CriticalWeightsReduction : Prop := CriticalTwistAvatar (p := p) → LevelAbove (p := p) → HeckePadic (p := p) → FrobVal (p := p) →
  DenseRec (p := p) → AlgOfEq (p := p) → CritIff (p := p) → PerEq (p := p) → OmegaEq (p := p) → ExtensionOfBaseTotallyComplex (p := p) →
  ModulusIsLevel (p := p) → CriticalWeightsAgree (p := p)

def CriticalTwistReduction : Prop := CharOfRec (p := p) → SmoothPartOpenKernel (p := p) → HeckeOfSmoothPart (p := p) → AvatarOfReciprocity (p := p) → TrivW0 →
  EmbSurj → CritIff (p := p) → ExtensionOfBaseTotallyComplex (p := p) → ModulusIsLevel (p := p) → CriticalCharFromTwist (p := p)

def GammaFactorsReduction : Prop := CriticalWeightsAgree (p := p) → WtUnique (p := p) → SmoothPartLocalEq (p := p) → GammaCongr →
  HeckeGammaLocalLanglands → GammaTate → GammaShift → GammaFactorsAgree (p := p)

def CriticalWeightsReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalWeightsReduction (p := p)
def CriticalTwistReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalTwistReduction (p := p)
def GammaFactorsReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], GammaFactorsReduction (p := p)

end ArtinAllFieldsProofs.Z.G
