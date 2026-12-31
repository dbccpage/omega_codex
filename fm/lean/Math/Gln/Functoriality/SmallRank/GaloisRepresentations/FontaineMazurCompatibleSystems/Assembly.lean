import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.RationalityOfReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.LocalTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity

namespace DworkFamily

theorem fontaineMazur_compatible_system_of_character (fam : DworkFamilyAndJacobiCharsExist) (big2 : BigMonodromyGoursatTwoPrimes) (sw : PrimeSwitch) (desc : Desc) (towerDescent_of_steps : TowerDescent₂) (descF : DescentFromBiquadraticCM)
    (quad : QuadraticStepRamification) (psi : Z.PsiEx) : FontaineMazurCompatibleSystem₂ :=
  fontaineMazur_compatible_system_reduction fam big2 goursat_of_big_monodromy res sw desc towerDescent_of_steps descF quad
    (step0_of Z.existsSplitPrime_holds Z.splitPrN Z.omNeg Z.cycTwr Z.typePersistsUnramified_holds Z.tyConj Z.cType psi Z.rhoL Z.polM big2 goursat_of_big_monodromy im0 localRepsDifferByTwist_holds
      PolarisedDeformation.flMain PolarisedDeformation.K.tyIrr TotallyRealFunctoriality.v4)

theorem fontaineMazur_compatible_system_of_stickelberger (fam : DworkFamilyAndJacobiCharsExist) (big2 : BigMonodromyGoursatTwoPrimes) (sw : PrimeSwitch) (desc : Desc) (towerDescent_of_steps : TowerDescent₂) (descF : DescentFromBiquadraticCM)
    (quad : QuadraticStepRamification) (stk : Z.StickelbergerHodgeTateWeights) : FontaineMazurCompatibleSystem₂ :=
  fontaineMazur_compatible_system_of_character fam big2 sw desc towerDescent_of_steps descF quad (Z.psiEx_of stk Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity))

theorem fontaineMazur_compatible_system_of_descent (fam : DworkFamilyAndJacobiCharsExist) (big2 : BigMonodromyGoursatTwoPrimes) (sw : PrimeSwitch) (desc : Desc) (towerDescent_of_steps : TowerDescent₂) (descF : DescentFromBiquadraticCM)
    (quad : QuadraticStepRamification) : FontaineMazurCompatibleSystem₂ :=
  fontaineMazur_compatible_system_of_stickelberger fam big2 sw desc towerDescent_of_steps descF quad Z.stk

end DworkFamily
