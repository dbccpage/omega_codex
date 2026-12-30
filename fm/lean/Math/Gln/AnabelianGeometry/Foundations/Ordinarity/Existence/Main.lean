import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Assembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.SinglePoleFunction
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.RemovingPoints
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Assembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Sum
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.BasePoints
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FiniteFibres
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.SemilinearDivisor
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingFrobeniusPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.DegreeGenusMinusOne
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.Existence
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.ChoiceOfPlaces

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem placeDegreeEqOne_of_degreeOne (h : PlacesHaveDegreeOne.{u}) : PlaceDegreeEqOne.{u} := by
  intro k F _ _ _ _ hF V
  exact h k F hF V

theorem semilinearFixedVectorsSpan_of_lang (h : ∀ q : ℕ, LangSemilinearFixedSpan.{u} q) : LangSemilinearFixedVectorsSpan.{u} := by
  intro q k W _ _ _ _ _ _ hq s hs φ hφ
  obtain ⟨n, b, hb⟩ := h q k hq W s hs φ.toAddMonoidHom φ.bijective hφ
  rw [eq_top_iff, ← b.span_eq]
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hb i)

structure EigenclassExistenceHypotheses (q : ℕ) : Prop where
  ch : FrobeniusCharacterHyps.{u} q
  lg : ∀ q' : ℕ, LangSemilinearFixedSpan.{u} q'
  rr : RiemannRochAlgClosed.{u}
  riemannRochCanonical₃ : RiemannRochCanonical₂.{u}
  unif : PlaceHasUniformizer₂.{u}
  res : PlaceResidueFieldConstant.{u}
  zero : FunctionZerosFinite.{u}
  imp : FunctionFieldImperfect.{u}
  formZeros : DifferentialZerosFinite.{u}
  torsQ : PicZeroCharQTorsionFinite.{u}

theorem eigenclassExistence_of_hypotheses {q : ℕ} (h : EigenclassExistenceHypotheses.{u} q) : EigenclassExistence.{u} q := by
  have hPts : CoprimePeriodPlacesExist.{u} := TExPts_of h.ch.base h.rr (semilinearFixedVectorsSpan_of_lang h.lg)
  have hHK : NonprincipalSpecialityIndex.{u} := nonprincipalSpecialityIndex_of_riemannRoch h.ch.base h.riemannRochCanonical₃
  have hRR1 : RiemannRochGenusSubOne.{u} := riemannRochGenusSubOne_of_riemannRoch h.ch.base h.riemannRochCanonical₃
  have hBase : DifferentialBasePointsFinite.{u} := TExBase_of h.formZeros
  have hMove : EffectiveDivisorPointRemoval.{u} := TExMove_of (placeDegreeEqOne_of_degreeOne h.ch.deg1) hPts hHK hBase hRR1
  have hFib : DifferenceClassFibresFinite.{u} := TExFib_of h.unif h.res h.zero h.imp
  exact eigenclassExistence_of_pairingChar_properties (frobeniusPowCommutesFixesTorsion_of_finite q h.ch.tors h.torsQ)
    (TEx3Geo_of q hPts hFib hMove torsionFixedOfCoprimePowFixed_holds₂ (frobeniusFixedClassesFinite_of_characterHyps h.ch) h.unif)
    TExSum_holds (TExBetaCl_holds q) h.ch.div h.ch.tors (frobeniusFixedClassesFinite_of_characterHyps h.ch) fixedPointsCoprimePartOrder_holds₂
    (pairingCharBimultiplicative_of_characterHyps h.ch) (pairingCharKernel_of_characterHyps h.ch) (pairingCharSemilinearTrivial_of_frobeniusCharacterHyps h.ch) (charSumEqEffectiveDivisorSum_of_characterHyps h.ch)

end O
end PadicSections
