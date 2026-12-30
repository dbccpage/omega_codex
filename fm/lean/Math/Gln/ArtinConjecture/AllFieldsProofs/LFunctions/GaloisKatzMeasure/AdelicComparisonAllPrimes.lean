import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.G
def BaseIsNumberFieldAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], BaseIsNumberField (p := p)
def StdOfBaseAll : Prop := ∀ (p : ℕ) [Fact p.Prime], StdOfBase (p := p)
def ExtensionOfBaseTotallyComplexAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], ExtensionOfBaseTotallyComplex (p := p)
def ModulusIsLevelAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], ModulusIsLevel (p := p)
def AdelicCharOfGaloisCharAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], AdelicCharOfGaloisChar (p := p)
def CharIntegralEqValueAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CharIntegralEqValue (p := p)
def MeasureGivesBoundedFormAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], MeasureGivesBoundedForm (p := p)
def EulerFactorsAgreeAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], EulerFactorsAgree (p := p)
def CriticalCharsDetermineAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalCharsDetermine (p := p)
def IntPushAll : Prop := ∀ (p : ℕ) [Fact p.Prime], IntPush (p := p)
def IntDiracAll : Prop := ∀ (p : ℕ) [Fact p.Prime], IntDirac (p := p)
def CriticalValuesReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalValuesReduction (p := p)
def KatzMeasureReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], KatzMeasureReduction (p := p)
def KatzMeasureExistsAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], KatzMeasureExists (p := p)
def KatzMeasureUniqueAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], KatzMeasureUnique (p := p)
def KatzMeasureIntegralAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], KatzMeasureIntegral (p := p)
def KatzMeasureNormRelationAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], KatzMeasureNormRelation (p := p)
def KatzMeasureArtinFormalismAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], KatzMeasureArtinFormalism (p := p)
def CriticalWeightsAgreeAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalWeightsAgree (p := p)
def GammaFactorsAgreeAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], GammaFactorsAgree (p := p)
def CriticalCharFromTwistAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], CriticalCharFromTwist (p := p)
end ArtinAllFieldsProofs.Z.G
