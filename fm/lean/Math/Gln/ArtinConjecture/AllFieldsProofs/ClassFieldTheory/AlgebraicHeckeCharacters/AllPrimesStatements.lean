import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.UniformiserDensityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.FrobeniusValueStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatarStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AlgebraicityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.WeightUniquenessStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ModulusAbovePStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.RankOneTwistAvatarStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.CriticalityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PeriodComparison
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.PeriodComparison.PeriodFactorStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.GaloisCharacterStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartOpenKernelStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AvatarReciprocityStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.LocalComponentStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.NormCharacterAdelic
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.NormCharacterEulerPolynomial
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.G

def DenseRecAll : Prop := ∀ (p : ℕ) [Fact p.Prime], DenseRec (p := p)

def FrobValAll : Prop := ∀ (p : ℕ) [Fact p.Prime], FrobVal (p := p)

def HeckePadicAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeckePadic (p := p)

def AlgOfEqAll : Prop := ∀ (p : ℕ) [Fact p.Prime], AlgOfEq (p := p)

def WtUniqueAll : Prop := ∀ (p : ℕ) [Fact p.Prime], WtUnique (p := p)

def LevelAboveAll : Prop := ∀ (p : ℕ) [Fact p.Prime], LevelAbove (p := p)

def CriticalTwistAvatarAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalTwistAvatar (p := p)

def CritIffAll : Prop := ∀ (p : ℕ) [Fact p.Prime], CritIff (p := p)

def OmegaEqAll : Prop := ∀ (p : ℕ) [Fact p.Prime], OmegaEq (p := p)

def PerEqAll : Prop := ∀ (p : ℕ) [Fact p.Prime], PerEq (p := p)

def CharOfRecAll : Prop := ∀ (p : ℕ) [Fact p.Prime], CharOfRec (p := p)

def SmoothPartOpenKernelAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], SmoothPartOpenKernel (p := p)

def HeckeOfSmoothPartAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], HeckeOfSmoothPart (p := p)

def AvatarOfReciprocityAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], AvatarOfReciprocity (p := p)

def SmoothPartLocalEqAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], SmoothPartLocalEq (p := p)

def NormCharacterAdelicAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], NormCharacterAdelic (p := p)

def NormCharacterFormAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], NormCharacterForm (p := p)

end ArtinAllFieldsProofs.Z.G
