import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Assembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.KernelFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WellDefinedFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.SemilinearInvarianceFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.FiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.CharacterSumSymmetryFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.FrobeniusFixedCanonicalClass
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearFixedVectorsSpan
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.EquivalentHypotheses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace O
open PadicSections.B

structure CharacterHypsAlgebraic : Prop where
  base : PadicSections.V.CurveBasicProperties.{0}
  rr : PadicSections.V.RiemannRochAlgClosed.{0}
  deg1 : PadicSections.V.PlacesHaveDegreeOne.{0}
  degreePrincipal : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}
  move : PadicSections.V.DivisorMovingLemma₂.{0}
  pair : PadicSections.V.WeilPairingExists₂.{0}
  wr : PadicSections.V.WeilReciprocity₂.{0}
  divP : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite
  perf : PadicSections.V.PairingPerfectCharZeroOrAlgOverFinite
  fin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite

variable (q : ℕ)

theorem frobeniusFixedClassesFinite_of_hypsAlgebraic (h : CharacterHypsAlgebraic) : FrobeniusFixedClassesFinite.{0} q :=
  frobeniusFixedClassesFinite_of_fixedPlaces q (fixedLinesCountCastEqOne_of_lang q (langSemilinearFixedSpan_holds q) h.base) (frobeniusFixedPlacesFinite_of_curveFacts q h.base) h.deg1 h.degreePrincipal

theorem pairingCharBimultiplicative_of_hypsAlgebraic (h : CharacterHypsAlgebraic) : PairingCharBimultiplicative.{0} q := pairingCharBimultiplicative_of_weilPairing q h.pair fixedPointsCoprimePartOrder_holds h.divP

theorem pairingCharKernel_of_hypsAlgebraic (h : CharacterHypsAlgebraic) : PairingCharKernel.{0} q :=
  pairingCharKernel_of_skewPairingKernel q h.pair h.perf h.fin h.divP character_kernel_abstract fixedPointsCoprimePartOrder_holds

theorem pairingCharSemilinearTrivial_of_algebraic (h : CharacterHypsAlgebraic) : PairingCharSemilinearTrivial.{0} q := pairingCharSemilinearTrivial_of_weilPairing q h.pair fixedPointsCoprimePartOrder_holds h.divP

theorem pairingCharEqEval_of_hypsAlgebraic (h : CharacterHypsAlgebraic) : PairingCharEqEval.{0} q :=
  pairingCharEqEval_of_fixedPointsCoprimePartOrder q (pairingCharBimultiplicative_of_hypsAlgebraic q h) h.wr h.move h.pair h.divP (existsPrincipalDivisor_of_base q h.base) h.deg1 h.degreePrincipal
    fixedPointsCoprimePartOrder_holds

theorem charSumNsmulCharEqPow_of_hypsAlgebraic (h : CharacterHypsAlgebraic) : CharSumNsmulCharEqPow.{0} q := charSumNsmulCharEqPow_of_weilPairing q h.pair fixedPointsCoprimePartOrder_holds h.divP

theorem characterAlgebraic_coeff_neg (h : CharacterHypsAlgebraic) : CharSumNegEqUnitMul.{0} q :=
  charSumNegEqUnitMul_of_thetaSymmetry q h.pair fixedPointsCoprimePartOrder_holds h.divP (canonicalSym_of_riemannRoch q h.base h.rr)

theorem charSumEqEffectiveDivisorSum_of_hypsAlgebraic (h : CharacterHypsAlgebraic) : CharSumEqEffectiveDivisorSum.{0} q :=
  charSumEqEffectiveDivisorSum_of_lines q h.deg1 h.degreePrincipal (pairingCharEqEval_of_hypsAlgebraic q h) (fixedLinesCountCastEqOne_of_lang q (langSemilinearFixedSpan_holds q) h.base)

end O
end PadicSections
