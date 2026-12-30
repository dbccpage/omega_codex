import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.CharacterRestriction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.IntegralValue
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ModulusLevel
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.TotallyComplexField
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ReciprocityTransport
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.FiniteOrderTwistDensity
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.EulerProduct
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.KatzValues
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.TwistedForms
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.GammaFactors
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Weights
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Values
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Existence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Integrality
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Uniqueness
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.FunctionalEquation
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.DiracIntegralTranslate
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.IntegralPushforward
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.FixedFieldFinite
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.StandardData
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.Algebraicity
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AvatarReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.GaloisCharacter
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.Criticality
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.UniformiserDensity
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ComplexEmbeddings
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.FrobeniusValue
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.Congruence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.Shift
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateReduction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTate
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.HeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPart
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatar
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ModulusAboveP
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.PeriodComparison.PeriodEquality
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.PeriodComparison.PeriodFactor
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacter
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.RankOneTwistAvatar
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.LocalComponent
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.SmoothPartOpenKernel
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegral
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.TrivialWeightZero
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.WeightUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ArtinAssemblyStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.NormAssemblyStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ArtinCharacters
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.FrobeniusTranslation
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.KatzIntegralReading
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAbove
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelInsert
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ModulusInsert
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ModulusSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ProjectionExistence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.GaloisProjection
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.PullbackContinuity
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.PullbackNorm
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Main
namespace ArtinAllFields.RankOneForms
open ArtinAllFieldsProofs.Z.G

theorem bridge (p : ℕ) [Fact p.Prime] (hN : NormRelationReduction (p := p)) (hA : ArtinFormalismReduction (p := p)) : Bridge (p := p) := by
  have h0 := hSExistAll_holds p
  have h1 := nFEAll_holds p
  have h2 := stdOfBaseAll_holds p
  have h3 := extensionOfBaseTotallyComplexAllPrimes_holds p
  have h4 := modulusIsLevelAllPrimes_holds p
  have h5 := measureGivesBoundedFormAllPrimes_holds p
  have h6 := katzMeasureReductionAllPrimes_holds p
  have h7 := adelicCharOfGaloisCharAllPrimes_holds p
  have h8 := charIntegralEqValueAllPrimes_holds p
  have h9 := criticalWeightsReductionAllPrimes_holds p
  have h10 := criticalTwistAvatarAllPrimes_holds p
  have h11 := levelAboveAll_holds p
  have h12 := heckePadicAll_holds p
  have h13 := frobValAll_holds p
  have h14 := denseRecAll_holds p
  have h15 := algOfEqAll_holds p
  have h16 := critIffAll_holds p
  have h17 := perEqAll_holds p
  have h18 := omegaEqAll_holds p
  have h19 := h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h3 h4
  have h20 := criticalValuesReductionAllPrimes_holds p
  have h21 := eulerFactorsAgreeAllPrimes_holds p
  have h22 := gammaFactorsReductionAllPrimes_holds p
  have h23 := wtUniqueAll_holds p
  have h24 := smoothPartLocalEqAllPrimes_holds p
  have h25 := gammaCongr_holds
  have h26 := heckeGammaLocalLanglands_holds
  have h27 := hGammaTate_holds
  have h28 := tateHat_holds
  have h29 := tateZeta_holds
  have h30 := psiStd_holds
  have h31 := ArtinAllFieldsProofs.Z.X.headTateFE_holds
  have h32 := h27 h28 h29 h30 h31
  have h33 := gammaShift_holds
  have h34 := h22 h19 h23 h24 h25 h26 h32 h33
  have h35 := h20 h21 h34
  have h36 := h6 h3 h4 h7 h8 h19 h35
  have h37 := h0 h1 h2 h3 h4 h5 h36
  have h38 := hSUniqueAll_holds p
  have h39 := criticalTwistReductionAllPrimes_holds p
  have h40 := charOfRecAll_holds p
  have h41 := smoothPartOpenKernelAllPrimes_holds p
  have h42 := heckeOfSmoothPartAllPrimes_holds p
  have h43 := avatarOfReciprocityAllPrimes_holds p
  have h44 := trivW0_holds
  have h45 := embSurj_holds
  have h46 := h39 h40 h41 h42 h43 h44 h45 h16 h3 h4
  have h47 := criticalCharsDetermineAllPrimes_holds p
  have h48 := h38 h37 h1 h3 h46 h47
  have h49 := hSIntegralAll_holds p
  have h50 := h49 h37 h48 h1 h3 h4 h5 h36
  have h51 := hN
  have h52 := h51
  have h53 := headProjGalAll_holds p
  have h54 := headLevelInsert_holds
  have h55 := headModulusInsertAll_holds p
  have h56 := headFrobUnifAll_holds p
  have h57 := headPullContAll_holds p
  have h58 := headProjExists_holds
  have h59 := headKatzReadAll_holds p
  have h60 := h52 h53 h54 h55 h56 h57 h58 h59
  have h61 := h60
  have h62 := intPushAll_holds p
  have h63 := intDiracAll_holds p
  have h64 := h61 h37 h48 h1 h2 h3 h4 h5 h36 h62 h63
  have h65 := hA
  have h66 := h65
  have h67 := headArtinCharsAll_holds p
  have h68 := headLevelAbove_holds
  have h69 := headModulusSubAll_holds p
  have h70 := headPullNormAll_holds p
  have h71 := h66 h67 h68 h69 h70 h59
  have h72 := h71
  have h73 := h72 h37 h48 h1 h2 h3 h4 h7 h8 h5 h36
  have h74 := bridge_holds h37 h48 h50 h64 h73
  exact h74

end ArtinAllFields.RankOneForms
