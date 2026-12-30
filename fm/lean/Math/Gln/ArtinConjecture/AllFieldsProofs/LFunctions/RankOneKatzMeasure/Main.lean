import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.SpecialisedTheorem
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.Sigma
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.SigmaBar
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.UniquenessSigma
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.UniquenessSigmaBar
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.Rationality
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.EulerFactorDegree
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.NormRelationSigma
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.NormRelationSigmaBar
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.Twist
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.FieldExtension
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.Conjugation
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.TrivialFormExists
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.AvatarQuotient
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.ConjugateExists
set_option autoImplicit false

namespace ArtinAllFieldsProofs.C
open ArtinSoluble ArtinSoluble.Z

theorem rankOneKatzMeasure_of_katzMeasureTheorem (hL : LocalCorrespondence.LLC) (hF : ArtinAllFieldsProofs.Z.G.GlobalClassFieldTheory) (hAv : KatzMeasureRankOne.PadicAvatarExists) {p : ℕ} [Fact p.Prime] (B : Base p)
    (hs : B.IsStd) (h : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) : RankOneKatzMeasure B :=
  KatzMeasureRankOne.rankOneKatzMeasure_of_katzMeasureTheorem₂ KatzMeasureRankOne.katzInterpolationSigma_holds KatzMeasureRankOne.katzInterpolationSigmaBar_holds KatzMeasureRankOne.uniqueF_holds KatzMeasureRankOne.uniqueT_holds KatzMeasureRankOne.rational_holds KatzMeasureRankOne.natDegree_holds KatzMeasureRankOne.katzNormRelationSigma_holds KatzMeasureRankOne.katzNormRelationSigmaBar_holds KatzMeasureRankOne.twist_holds KatzMeasureRankOne.extension_holds KatzMeasureRankOne.conj_holds
    hL hF KatzMeasureRankOne.trivExists_holds hAv KatzMeasureRankOne.padicAvatarDiv_holds KatzMeasureRankOne.conjExists_holds B hs h

theorem main_of_katzMeasureTheorem (hL : LocalCorrespondence.LLC) (hF : ArtinAllFieldsProofs.Z.G.GlobalClassFieldTheory) (hAv : KatzMeasureRankOne.PadicAvatarExists)
    (hZ : ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) : Main :=
  main_of_rankOneKatzMeasure fun B hs => rankOneKatzMeasure_of_katzMeasureTheorem hL hF hAv B hs (hZ B hs)

end ArtinAllFieldsProofs.C
