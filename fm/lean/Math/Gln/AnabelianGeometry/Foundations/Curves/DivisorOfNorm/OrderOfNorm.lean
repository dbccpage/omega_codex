import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.OrderOfNormSeparable

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ finite_integralClosure_place₃ isTorsionFree_integralClosure_place fractionRingAlgebraOverValuationRing

omit [IsDiscreteValuationRing P.1] in
theorem restrict_eq_of_residueDegreeAbove_ne_zero {Q : HPlace K F} (h : ResidueDegreeAbovePlace P Q ≠ 0) : LNormA_res (F' := F') Q = P := by
  classical
  by_contra hc
  apply h
  unfold ResidueDegreeAbovePlace
  rw [dif_neg hc]

omit [IsDiscreteValuationRing P.1] in
theorem residueDegreeAbove_eq_of_restrict_eq {Q : HPlace K F} (h : LNormA_res (F' := F') Q = P) :
    ResidueDegreeAbovePlace P Q = (HeightOnePrimeOfPlaceAbove₂ P Q h).asIdeal.inertiaDeg P.1 := by
  classical
  unfold ResidueDegreeAbovePlace
  rw [dif_pos h]

theorem valuation_norm_eq_pow_sum_residueDegree (hU : ∀ Q : HPlace K F, ∃ t : F, IsUnif Q t) {t : F'} (ht : IsUnif P t)
    (f : F) (hf : f ≠ 0) (D : HDiv K F) (hD : IsDivOf K F f D) :
    P.1.valuation (Algebra.norm F' f) =
      P.1.valuation t ^ (∑ Q ∈ D.support, D Q * (ResidueDegreeAbovePlace P Q : ℤ)) := by
  classical
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure P.1 F) f
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hf (by simp)
  have hy0' : algebraMap (integralClosure P.1 F) F y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (integralClosure P.1 F) F)).2 hy0
  have hvt0 : P.1.valuation t ≠ 0 := Voc_unif_ne_zero P ht
  have hIx : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hIy : Ideal.span {y} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  set T := (Ideal.finite_factors hIx).toFinset ∪ (Ideal.finite_factors hIy).toFinset with hT
  have hTx : ∀ v, LNormC_c v x ≠ 0 → v ∈ T := fun v hv =>
    Finset.mem_union_left _ (LNormC_supp hx0 v hv)
  have hTy : ∀ v, LNormC_c v y ≠ 0 → v ∈ T := fun v hv =>
    Finset.mem_union_right _ (LNormC_supp hy0 v hv)
  have sx : ∑ᶠ v : HeightOneSpectrum (integralClosure P.1 F), v.asIdeal.inertiaDeg P.1 * LNormC_c v x =
      ∑ v ∈ T, v.asIdeal.inertiaDeg P.1 * LNormC_c v x :=
    finsum_eq_sum_of_support_subset _ (fun v hv => hTx v (fun h0 => hv (by simp [h0])))
  have sy : ∑ᶠ v : HeightOneSpectrum (integralClosure P.1 F), v.asIdeal.inertiaDeg P.1 * LNormC_c v y =
      ∑ v ∈ T, v.asIdeal.inertiaDeg P.1 * LNormC_c v y :=
    finsum_eq_sum_of_support_subset _ (fun v hv => hTy v (fun h0 => hv (by simp [h0])))
  have hsum : ∑ Q ∈ D.support, D Q * (ResidueDegreeAbovePlace P Q : ℤ) =
      ∑ v ∈ T, (v.asIdeal.inertiaDeg P.1 : ℤ) * ((LNormC_c v x : ℤ) - LNormC_c v y) := by
    apply Finset.sum_bij_ne_zero (fun (Q : HPlace K F) _ h0 =>
      HeightOnePrimeOfPlaceAbove₂ (F := F) P Q (restrict_eq_of_residueDegreeAbove_ne_zero P (fun he => h0 (by rw [he]; simp))))
    · intro Q hQ h0
      have hr := restrict_eq_of_residueDegreeAbove_ne_zero P (fun he => h0 (by rw [he]; simp))
      have e := divisor_div_apply_of_place_above P hU D x y hx0 hy0 hD Q hr
      have hD0 : D Q ≠ 0 := Finsupp.mem_support_iff.1 hQ
      rw [e] at hD0
      by_cases hc : LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hr) x = 0
      · apply hTy
        intro hc'
        apply hD0
        rw [hc, hc']
        simp
      · exact hTx _ hc
    · intro Q1 _ _ Q2 _ _ heq
      exact (placeAboveOfHeightOnePrime₂_v P Q1 _).symm.trans ((congrArg (PlaceAboveOfHeightOnePrime₂ P) heq).trans (placeAboveOfHeightOnePrime₂_v P Q2 _))
    · intro v _ hv
      have hQ := restrict_heightOne_valuationSubring (F := F) P v
      have e := divisor_div_apply_of_place_above P hU D x y hx0 hy0 hD (PlaceAboveOfHeightOnePrime₂ P v) hQ
      rw [heightOnePrimeOfPlaceAbove₂_Q P v] at e
      have hev := residueDegreeAbovePlace_v P v
      have hne : D (PlaceAboveOfHeightOnePrime₂ P v) * (ResidueDegreeAbovePlace P (PlaceAboveOfHeightOnePrime₂ P v) : ℤ) ≠ 0 := by
        rw [e, hev, mul_comm]; exact hv
      refine ⟨PlaceAboveOfHeightOnePrime₂ P v, Finsupp.mem_support_iff.2 (fun h0 => hne (by rw [h0, zero_mul])), hne, ?_⟩
      exact heightOnePrimeOfPlaceAbove₂_Q P v
    · intro Q _ h0
      have hr := restrict_eq_of_residueDegreeAbove_ne_zero P (fun he => h0 (by rw [he]; simp))
      have key : D Q * (ResidueDegreeAbovePlace P Q : ℤ) = ((HeightOnePrimeOfPlaceAbove₂ P Q hr).asIdeal.inertiaDeg P.1 : ℤ) *
          ((LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hr) x : ℤ) - LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hr) y) := by
        rw [divisor_div_apply_of_place_above P hU D x y hx0 hy0 hD Q hr, residueDegreeAbove_eq_of_restrict_eq P hr, mul_comm]
      exact key
  have hmul : Algebra.norm F' (algebraMap _ F x / algebraMap _ F y) *
      Algebra.norm F' (algebraMap (integralClosure P.1 F) F y) =
      Algebra.norm F' (algebraMap (integralClosure P.1 F) F x) := by
    rw [← map_mul, div_mul_cancel₀ _ hy0']
  have h2 := congrArg P.1.valuation hmul
  rw [map_mul, valuation_norm_eq_pow_finsum_inertiaDeg P ht x hx0, valuation_norm_eq_pow_finsum_inertiaDeg P ht y hy0, sx, sy] at h2
  have hs2 : ∑ v ∈ T, (v.asIdeal.inertiaDeg P.1 : ℤ) * ((LNormC_c v x : ℤ) - LNormC_c v y) =
      ((∑ v ∈ T, v.asIdeal.inertiaDeg P.1 * LNormC_c v x : ℕ) : ℤ) -
        ((∑ v ∈ T, v.asIdeal.inertiaDeg P.1 * LNormC_c v y : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsum, hs2, zpow_sub₀ hvt0, zpow_natCast, zpow_natCast]
  exact eq_div_of_mul_eq (pow_ne_zero _ hvt0) h2

end

end G
end PadicSections
