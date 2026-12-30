import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.IndependenceOfRoot
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.FixedPointSubgroup
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.AbstractKernel
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WellDefined
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Kernel
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.SemilinearInvariance
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.CharacterSumSymmetry
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Lines
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FixedPlacesFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Finiteness
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.CharacterSumCoefficient

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V PadicSections.Z

structure FrobeniusCharacterHyps (q : ℕ) : Prop where
  lg : LangSemilinearFixedSpan.{u} q
  canon : CanonicalClassThetaSymmetry.{u} q
  tors : PicZeroPrimeToCharTorsionFinite.{u}
  pair : WeilPairingExists₂.{u}
  perf : WeilPairingPerfect₂.{u}
  wr : WeilReciprocity₂.{u}
  move : DivisorMovingLemma₂.{u}
  div : PicZeroDivisible.{u}
  divEx : ExistsPrincipalDivisor.{u} q
  base : CurveBasicProperties.{u}
  deg1 : PlacesHaveDegreeOne.{u}
  degreePrincipal : PrincipalDivisorDegreeZero₄.{u}

variable {q : ℕ}

theorem fixedLinesCountEqOne_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : FixedLinesCountCastEqOne.{u} q := fixedLinesCountCastEqOne_of_lang q h.lg h.base

theorem frobeniusCharacter_fixed_places (h : FrobeniusCharacterHyps.{u} q) : FrobeniusFixedPlacesFinite₃.{u} q := frobeniusFixedPlacesFinite_of_curveFacts q h.base

theorem frobeniusFixedClassesFinite_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : FrobeniusFixedClassesFinite.{u} q :=
  frobeniusFixedClassesFinite_of_fixedPlaces q (fixedLinesCountEqOne_of_characterHyps h) (frobeniusCharacter_fixed_places h) h.deg1 h.degreePrincipal

theorem torsionFixedOfCoprimePowFixed_holds₂ : TorsionFixedOfCoprimePowFixed.{u} := torsionFixedOfCoprimePowFixed_holds

theorem fixedPointsCoprimePartOrder_holds₂ : FixedPointsCoprimePartOrder.{u} := fixedPointsCoprimePartOrder_holds

theorem pairingCharBimultiplicative_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : PairingCharBimultiplicative.{u} q :=
  pairingCharBimultiplicative_of_pairing q h.pair fixedPointsCoprimePartOrder_holds h.div

theorem pairingCharKernel_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : PairingCharKernel.{u} q :=
  character_kernel_of_perfect_pairing q h.pair h.perf h.tors h.div character_kernel_abstract fixedPointsCoprimePartOrder_holds

theorem pairingCharSemilinearTrivial_of_frobeniusCharacterHyps (h : FrobeniusCharacterHyps.{u} q) : PairingCharSemilinearTrivial.{u} q := character_frobenius_twist q h.pair fixedPointsCoprimePartOrder_holds h.div

theorem pairingCharEqEval_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : PairingCharEqEval.{u} q :=
  pairingCharEqEval_of_weilReciprocity q (pairingCharBimultiplicative_of_characterHyps h) h.wr h.move h.pair h.div h.divEx h.deg1 h.degreePrincipal fixedPointsCoprimePartOrder_holds

theorem charSumNsmulCharEqPow_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : CharSumNsmulCharEqPow.{u} q := charSumNsmulCharEqPow_of_pairing q h.pair fixedPointsCoprimePartOrder_holds h.div

theorem frobeniusCharacter_coeff_neg (h : FrobeniusCharacterHyps.{u} q) : CharSumNegEqUnitMul.{u} q :=
  charSumNegEqUnitMul_of_pairing q h.pair fixedPointsCoprimePartOrder_holds h.div h.canon

theorem charSumEqEffectiveDivisorSum_of_characterHyps (h : FrobeniusCharacterHyps.{u} q) : CharSumEqEffectiveDivisorSum.{u} q :=
  charSumEqEffectiveDivisorSum_of_lines q h.deg1 h.degreePrincipal (pairingCharEqEval_of_characterHyps h) (fixedLinesCountEqOne_of_characterHyps h)

end O
end PadicSections
