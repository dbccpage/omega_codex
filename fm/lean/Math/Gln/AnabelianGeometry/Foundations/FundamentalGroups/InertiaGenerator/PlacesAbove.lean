import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.IntegralClosurePrimes
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.PrincipalIdealNorm
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

theorem isDedekindDomain_integralClosure_place : IsDedekindDomain (integralClosure P.1 F) :=
  IsIntegralClosure.isDedekindDomain P.1 F' F _

theorem isFractionRing_integralClosure_place : IsFractionRing (integralClosure P.1 F) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension P.1 F' F _

attribute [local instance] isDedekindDomain_integralClosure_place isFractionRing_integralClosure_place

def heightOnePrimeOfPlaceAbove (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    HeightOneSpectrum (integralClosure P.1 F) :=
  ⟨LNormD_m P Q hQ, inferInstance, LNormD_ne_bot P Q hQ⟩

theorem heightOnePrimeOfPlaceAbove_valuationSubring (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    ((heightOnePrimeOfPlaceAbove P Q hQ).valuation F).valuationSubring = Q.1 := by
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ Q.2.2
  rintro x ⟨a, s, hs, rfl⟩
  have hs1 : Q.1.valuation (s : F) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (LNormD_le P Q hQ s)
  have hs2 : ¬ Q.1.valuation (s : F) < 1 := fun h => hs ((LNormD_mem_m P Q hQ s).2 h)
  have hs3 : Q.1.valuation (s : F) = 1 := le_antisymm hs1 (not_lt.1 hs2)
  apply Q.1.mul_mem _ _ (LNormD_le P Q hQ a)
  rw [← Q.1.valuation_le_one_iff, map_inv₀]
  change (Q.1.valuation (s : F))⁻¹ ≤ 1
  rw [hs3, inv_one]

theorem heightOnePrimeOfPlaceAbove_isEquiv (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    ((heightOnePrimeOfPlaceAbove P Q hQ).valuation F).IsEquiv Q.1.valuation :=
  (Valuation.isEquiv_iff_valuationSubring _ _).2 (by
    rw [heightOnePrimeOfPlaceAbove_valuationSubring, ValuationSubring.valuationSubring_valuation])

theorem algebraMap_eq_integralClosure_place (a : F') (ha : a ∈ P.1) :
    algebraMap F' F a = algebraMap (integralClosure P.1 F) F
      (algebraMap P.1 (integralClosure P.1 F) ⟨a, ha⟩) := by
  rw [← IsScalarTower.algebraMap_apply P.1 (integralClosure P.1 F) F,
    IsScalarTower.algebraMap_apply P.1 F' F]
  rfl

theorem algebraMap_mem_valuationSubring_of_mem_place (v : HeightOneSpectrum (integralClosure P.1 F)) (a : F') (ha : a ∈ P.1) :
    algebraMap F' F a ∈ (v.valuation F).valuationSubring := by
  have h := v.valuation_le_one (K := F) (algebraMap P.1 (integralClosure P.1 F) ⟨a, ha⟩)
  rw [Valuation.mem_valuationSubring_iff, algebraMap_eq_integralClosure_place P a ha]
  exact h

noncomputable def placeAboveOfHeightOnePrime (v : HeightOneSpectrum (integralClosure P.1 F)) : HPlace K F :=
  ⟨(v.valuation F).valuationSubring, fun c => by
      rw [IsScalarTower.algebraMap_apply K F' F]; exact algebraMap_mem_valuationSubring_of_mem_place P v _ (P.2.1 c),
    by simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]; infer_instance⟩

theorem placeAboveOfHeightOnePrime_restrict (v : HeightOneSpectrum (integralClosure P.1 F)) :
    LNormA_res (F' := F') (placeAboveOfHeightOnePrime P v) = P := by
  apply Subtype.ext
  symm
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ (LNormA_res (F' := F') (placeAboveOfHeightOnePrime P v)).2.2
  intro a ha
  exact (LNormA_mem_res _ a).2 (algebraMap_mem_valuationSubring_of_mem_place P v a ha)

theorem heightOnePrimeOfPlaceAbove_Q (v : HeightOneSpectrum (integralClosure P.1 F)) :
    heightOnePrimeOfPlaceAbove P (placeAboveOfHeightOnePrime P v) (placeAboveOfHeightOnePrime_restrict P v) = v := by
  apply HeightOneSpectrum.ext
  ext r
  change r ∈ LNormD_m P (placeAboveOfHeightOnePrime P v) (placeAboveOfHeightOnePrime_restrict P v) ↔ _
  rw [LNormD_mem_m, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
  exact (Valuation.isEquiv_iff_val_lt_one.1
    (Valuation.isEquiv_valuation_valuationSubring (v.valuation F))).symm

theorem placeAboveOfHeightOnePrime_v (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    placeAboveOfHeightOnePrime P (heightOnePrimeOfPlaceAbove P Q hQ) = Q :=
  Subtype.ext (heightOnePrimeOfPlaceAbove_valuationSubring P Q hQ)

theorem finite_integralClosure_place : Module.Finite P.1 (integralClosure P.1 F) := IsIntegralClosure.finite P.1 F' F _

theorem isTorsionFree_place_extension : Module.IsTorsionFree P.1 F :=
  .of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    refine h.imp (fun h => ?_) id
    rw [IsScalarTower.algebraMap_apply P.1 F' F, map_eq_zero_iff _ (algebraMap F' F).injective] at h
    exact Subtype.ext h

theorem isTorsionFree_integralClosure : Module.IsTorsionFree P.1 (integralClosure P.1 F) :=
  have := isTorsionFree_place_extension P (F := F)
  IsIntegralClosure.isTorsionFree P.1 F

attribute [local instance] finite_integralClosure_place isTorsionFree_integralClosure

theorem inertiaDeg_place_eq_one [IsAlgClosed K] (hF : IsFunField K F)
    (v : HeightOneSpectrum (integralClosure P.1 F)) : v.asIdeal.inertiaDeg P.1 = 1 := by
  have := v.isMaximal
  have := LNormC_liesOver (O := P.1) v
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal P.1) v.asIdeal]
  letI : Field (P.1 ⧸ IsLocalRing.maximalIdeal P.1) := Ideal.Quotient.field _
  letI : Field (integralClosure P.1 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  rw [finrank_eq_one_iff_of_nonzero' (1 : integralClosure P.1 F ⧸ v.asIdeal) one_ne_zero]
  intro w
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hr : (placeAboveOfHeightOnePrime P v).1.valuation (r : F) ≤ 1 :=
    ((placeAboveOfHeightOnePrime P v).1.valuation_le_one_iff _).2 (LNormD_le P (placeAboveOfHeightOnePrime P v) (placeAboveOfHeightOnePrime_restrict P v) r)
  obtain ⟨c, hc⟩ := PadicSections.Y.exists_const_valuation_sub_lt_one₅ hF (placeAboveOfHeightOnePrime P v) hr
  refine ⟨Ideal.Quotient.mk _ ⟨algebraMap K F' c, P.2.1 c⟩, ?_⟩
  have e1 : ((algebraMap P.1 (integralClosure P.1 F) ⟨algebraMap K F' c, P.2.1 c⟩ :
      integralClosure P.1 F) : F) = algebraMap K F c := by
    rw [IsScalarTower.algebraMap_apply K F' F, algebraMap_eq_integralClosure_place P _ (P.2.1 c)]
    rfl
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.eq]
  have hmem : (algebraMap P.1 (integralClosure P.1 F) ⟨algebraMap K F' c, P.2.1 c⟩ - r) ∈
      (heightOnePrimeOfPlaceAbove P (placeAboveOfHeightOnePrime P v) (placeAboveOfHeightOnePrime_restrict P v)).asIdeal := by
    change _ ∈ LNormD_m P (placeAboveOfHeightOnePrime P v) (placeAboveOfHeightOnePrime_restrict P v)
    rw [LNormD_mem_m, Subalgebra.coe_sub, Valuation.map_sub_swap, e1]
    exact hc
  rw [heightOnePrimeOfPlaceAbove_Q P v] at hmem
  exact hmem


theorem order_place_above (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) {tQ : F} (ht : IsUnif Q tQ)
    (r : integralClosure P.1 F) (hr : r ≠ 0) :
    Q.1.valuation (algebraMap (integralClosure P.1 F) F r) =
      Q.1.valuation tQ ^ LNormC_c (heightOnePrimeOfPlaceAbove P Q hQ) r := by
  have e := heightOnePrimeOfPlaceAbove_isEquiv P Q hQ
  have hvr : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F (algebraMap (integralClosure P.1 F) F r) =
      WithZero.exp (-(LNormC_c (heightOnePrimeOfPlaceAbove P Q hQ) r : ℤ)) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hr]
    rfl
  have ht0 : tQ ≠ 0 := fun h => Voc_unif_ne_zero Q ht (by rw [h, map_zero])
  have hvt : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F tQ = WithZero.exp (-1) := by
    obtain ⟨π, hπ⟩ := (heightOnePrimeOfPlaceAbove P Q hQ).valuation_exists_uniformizer F
    have h1 : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F tQ < 1 := (Valuation.isEquiv_iff_val_lt_one.1 e).2 ht.1
    have hπ1 : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F π < 1 := by
      rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have h2 : Q.1.valuation π ≤ Q.1.valuation tQ := ht.2 _ ((Valuation.isEquiv_iff_val_lt_one.1 e).1 hπ1)
    have h3 : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F π ≤ (heightOnePrimeOfPlaceAbove P Q hQ).valuation F tQ := (e π tQ).2 h2
    have hne : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F tQ ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
    rw [← WithZero.exp_log hne] at h1 h3 ⊢
    rw [hπ, WithZero.exp_le_exp] at h3
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
    congr 1
    omega
  have key : (heightOnePrimeOfPlaceAbove P Q hQ).valuation F (algebraMap (integralClosure P.1 F) F r) =
      (heightOnePrimeOfPlaceAbove P Q hQ).valuation F (tQ ^ LNormC_c (heightOnePrimeOfPlaceAbove P Q hQ) r) := by
    rw [hvr, map_pow, hvt, ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [← map_pow]
  exact le_antisymm ((e _ _).1 key.le) ((e _ _).1 key.ge)

theorem Rne_bot : IsLocalRing.maximalIdeal P.1 ≠ ⊥ := IsDiscreteValuationRing.not_a_field _

def placeMaximalHeightOnePrime : HeightOneSpectrum P.1 := ⟨IsLocalRing.maximalIdeal P.1, inferInstance, Rne_bot P⟩

theorem intValuation_uniformizer_place {y : F'} (hy : IsUnif P y) :
    (placeMaximalHeightOnePrime P).intValuation ⟨y, PadicSections.H.LNormB_mem P hy⟩ = WithZero.exp (-1 : ℤ) := by
  have hne : (⟨y, PadicSections.H.LNormB_mem P hy⟩ : P.1) ≠ 0 := fun h =>
    PadicSections.B.Voc_unif_ne_zero P hy (by
      rw [show y = ((⟨y, PadicSections.H.LNormB_mem P hy⟩ : P.1) : F') from rfl, h]; simp)
  exact HeightOneSpectrum.intValuation_singleton _ hne (PadicSections.H.LNormB_irr P hy).maximalIdeal_eq

theorem valuation_uniformizer_eq_pow_ramificationIdx {y : F'} (hy : IsUnif P y) (w : HeightOneSpectrum (integralClosure P.1 F))
    {tQ : F} (ht : IsUnif (placeAboveOfHeightOnePrime P w) tQ) :
    (placeAboveOfHeightOnePrime P w).1.valuation (algebraMap F' F y) =
      (placeAboveOfHeightOnePrime P w).1.valuation tQ ^
        (IsLocalRing.maximalIdeal P.1).ramificationIdx' w.asIdeal := by
  have := finite_integralClosure_place P (F := F)
  have := isTorsionFree_integralClosure P (F := F)
  have : w.asIdeal.LiesOver (placeMaximalHeightOnePrime P).asIdeal := PadicSections.H.LNormC_liesOver (O := P.1) w
  have h1 := HeightOneSpectrum.intValuation_liesOver (placeMaximalHeightOnePrime P) w ⟨y, PadicSections.H.LNormB_mem P hy⟩
  rw [intValuation_uniformizer_place P hy, show (placeMaximalHeightOnePrime P).asIdeal = IsLocalRing.maximalIdeal P.1 from rfl] at h1
  set e := (IsLocalRing.maximalIdeal P.1).ramificationIdx' w.asIdeal
  have hyF : algebraMap F' F y = algebraMap (integralClosure P.1 F) F
      (algebraMap P.1 (integralClosure P.1 F) ⟨y, PadicSections.H.LNormB_mem P hy⟩) :=
    algebraMap_eq_integralClosure_place P y _
  have hvr : w.valuation F (algebraMap F' F y) = WithZero.exp (-(e : ℤ)) := by
    rw [hyF, HeightOneSpectrum.valuation_of_algebraMap, ← h1, ← WithZero.exp_nsmul]
    congr 1; simp
  have eqv : (w.valuation F).IsEquiv (placeAboveOfHeightOnePrime P w).1.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]; rfl
  have ht0 : tQ ≠ 0 := fun h => PadicSections.B.Voc_unif_ne_zero _ ht (by rw [h, map_zero])
  have hvt : w.valuation F tQ = WithZero.exp (-1) := by
    obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer F
    have g1 : w.valuation F tQ < 1 := (Valuation.isEquiv_iff_val_lt_one.1 eqv).2 ht.1
    have hπ1 : w.valuation F π < 1 := by
      rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have g2 : (placeAboveOfHeightOnePrime P w).1.valuation π ≤ (placeAboveOfHeightOnePrime P w).1.valuation tQ :=
      ht.2 _ ((Valuation.isEquiv_iff_val_lt_one.1 eqv).1 hπ1)
    have g3 : w.valuation F π ≤ w.valuation F tQ := (eqv π tQ).2 g2
    have hne : w.valuation F tQ ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
    rw [← WithZero.exp_log hne] at g1 g3 ⊢
    rw [hπ, WithZero.exp_le_exp] at g3
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at g1
    congr 1
    omega
  have key : w.valuation F (algebraMap F' F y) = w.valuation F (tQ ^ e) := by
    rw [hvr, map_pow, hvt, ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [← map_pow]
  exact le_antisymm ((eqv _ _).1 key.le) ((eqv _ _).1 key.ge)

end

end G
end PadicSections
