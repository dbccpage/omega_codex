import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.InertiaOrder
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M]
  (V : HPlace k L) [Algebra V.1 M] [IsScalarTower V.1 L M] [IsDiscreteValuationRing V.1]

set_option linter.unusedSectionVars false

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ finite_integralClosure_place₃ isTorsionFree_integralClosure_place

def maximalIdealHeightOne : HeightOneSpectrum V.1 :=
  ⟨IsLocalRing.maximalIdeal V.1, inferInstance, IsDiscreteValuationRing.not_a_field _⟩

theorem intValuation_uniformizer_eq_exp_neg_one {t : L} (ht : IsUnif V t) :
    (maximalIdealHeightOne V).intValuation ⟨t, LNormB_mem V ht⟩ = WithZero.exp (-1 : ℤ) := by
  have hirr := LNormB_irr V ht
  exact (maximalIdealHeightOne V).intValuation_singleton hirr.ne_zero hirr.maximalIdeal_eq

theorem ramificationIdxOne_wt (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V) {t : L} (ht : IsUnif V t) :
    (HeightOnePrimeOfPlaceAbove₂ V Q hQ).valuation M (algebraMap L M t) =
      WithZero.exp (-((HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.ramificationIdx V.1 : ℤ)) := by
  have := LNormC_liesOver (O := V.1) (HeightOnePrimeOfPlaceAbove₂ V Q hQ)
  have hl : (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.LiesOver (maximalIdealHeightOne V).asIdeal := this
  have h1 := HeightOneSpectrum.intValuation_liesOver (maximalIdealHeightOne V)
    (HeightOnePrimeOfPlaceAbove₂ V Q hQ) ⟨t, LNormB_mem V ht⟩
  have e1 : algebraMap L M t = algebraMap (integralClosure V.1 M) M
      (algebraMap V.1 (integralClosure V.1 M) ⟨t, LNormB_mem V ht⟩) := algebraMap_eq_via_integralClosure V t _
  rw [e1, HeightOneSpectrum.valuation_of_algebraMap, ← h1, intValuation_uniformizer_eq_exp_neg_one V ht,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (maximalIdealHeightOne V).ne_bot, ← WithZero.exp_nsmul]
  congr 1
  simp

theorem isUnif_iff_ramificationIdx_eq_one (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V) {t : L} (ht : IsUnif V t) :
    IsUnif Q (algebraMap L M t) ↔ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.ramificationIdx V.1 = 1 := by
  have he := place_above_equiv_heightOnePrime V Q hQ
  have hlt : ∀ x : M, (HeightOnePrimeOfPlaceAbove₂ V Q hQ).valuation M x < 1 ↔ Q.1.valuation x < 1 :=
    fun x => Valuation.isEquiv_iff_val_lt_one.1 he
  have hwt := ramificationIdxOne_wt V Q hQ ht
  have := LNormC_liesOver (O := V.1) (HeightOnePrimeOfPlaceAbove₂ V Q hQ)
  have hpos : 0 < (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.ramificationIdx V.1 := Ideal.ramificationIdx_pos _ _
  set e := (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.ramificationIdx V.1 with he_def
  constructor
  · intro hu
    obtain ⟨π, hπ⟩ := (HeightOnePrimeOfPlaceAbove₂ V Q hQ).valuation_exists_uniformizer M
    have hπ1 : (HeightOnePrimeOfPlaceAbove₂ V Q hQ).valuation M π < 1 := by
      rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have h2 : Q.1.valuation π ≤ Q.1.valuation (algebraMap L M t) := hu.2 _ ((hlt π).1 hπ1)
    have h3 := (he π (algebraMap L M t)).2 h2
    rw [hπ, hwt, WithZero.exp_le_exp] at h3
    omega
  · intro h1
    rw [h1] at hwt
    refine ⟨(hlt _).1 (by rw [hwt, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num), fun a ha => ?_⟩
    refine (he a (algebraMap L M t)).1 ?_
    have hwa := (hlt a).2 ha
    rw [hwt]
    by_cases ha0 : (HeightOnePrimeOfPlaceAbove₂ V Q hQ).valuation M a = 0
    · rw [ha0]; exact zero_le
    · rw [← WithZero.exp_log ha0] at hwa ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hwa
      rw [WithZero.exp_le_exp]
      simp only [Nat.cast_one]
      omega

end

end G
end PadicSections
