import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Uniformizer
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FiniteFibres
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.RemovingPoints
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingFrobeniusPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.SinglePoleFunction
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.TorsionFinitenessStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.TorsionPlacesFinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem functionZerosFinite_holds : FunctionZerosFinite.{u} := by
  intro k F _ _ _ _ hF f hf
  exact nonzeroFunctionZerosFinite_holds k F hF f hf

theorem placeHasUniformizer_holds : PlaceHasUniformizer₂.{u} := by
  intro k F _ _ _ _ hF V
  exact uniformizersExist_holds k F hF V

theorem place_degree_of_degree_one (h : PadicSections.V.PlacesHaveDegreeOne.{u}) : PlaceDegreeEqOne.{u} := by
  intro k F _ _ _ _ hF V
  exact h k F hF V

theorem placesDegreeOne_of_degreeOne (q : ℕ) (h : PadicSections.V.PlacesHaveDegreeOne.{u}) : PlacesDegreeOne.{u} q := by
  intro k F _ _ _ _ _ _ _ hF _ _ _ _ _ V
  exact h k F hF V

theorem principal_degree_of_degPrin (q : ℕ) (h : PadicSections.V.PrincipalDivisorDegreeZero₄.{u}) : PrincipalDivisorDegreeZero₅.{u} q := by
  intro k F _ _ _ _ _ _ _ hF _ _ _ _ _ f D hf hD
  exact h k F hF D ⟨f, hf, hD⟩

theorem movingLemma_of_divisorMovingLemma (q : ℕ) (h : PadicSections.V.DivisorMovingLemma₂.{u}) : MovingLemma.{u} q := by
  intro k F _ _ _ _ _ _ _ hF _ _ _ _ _ M T hT
  obtain ⟨g, E, hg, hE, hz⟩ := h k F hF M hT.toFinset
  refine ⟨M + E, ?_, fun V hV => hz V (by simpa using hV)⟩
  rw [add_sub_cancel_left]
  exact ⟨g, hg, hE⟩

theorem existsPrincipalDivisor_of_base (q : ℕ) (h : PadicSections.V.CurveBasicProperties.{u}) : PadicSections.Z.ExistsPrincipalDivisor.{u} q := by
  intro k F _ _ _ _ _ _ hF f hf
  exact (h k F hF).2.2.1 f hf

theorem picZeroPrimeToCharTorsionFinite_of_picTorsionFinite (h : PadicSections.V.PicTorsionFinite.{u}) : PicZeroPrimeToCharTorsionFinite.{u} := by
  intro k F _ _ _ _ hF N hN hN0
  have := h k F hF N hN hN0
  exact Set.finite_coe_iff.mp this

theorem picZeroCharTorsionFinite_of_picZeroCharTorsionFinite (h : PicZeroCharTorsionFinite.{u}) : PicZeroCharQTorsionFinite.{u} := by
  intro q k F _ _ _ _ _ hq hF
  have : Finite (Pic0Tors k F q) := h k F hF q hq inferInstance
  exact Set.finite_coe_iff.mp this

end O
end PadicSections
