import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.OrdersAsMultiplicities
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.MaximalIdealNorm
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

noncomputable local instance fractionRingAlgebraOverValuationRing {O R : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing R] [IsDedekindDomain R] [Algebra O R]
    [Module.Finite O R] [Module.IsTorsionFree O R] : Algebra (FractionRing O) (FractionRing R) :=
  FractionRing.liftAlgebra _ _

section
variable {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [IsDedekindDomain R] [Algebra O R] [Module.Finite O R]
  [Module.IsTorsionFree O R]

theorem span_intNorm_eq_maximalIdeal_pow [Algebra.IsSeparable (FractionRing O) (FractionRing R)] {x : R}
    (hx : x ≠ 0) (h1 : ∀ v : HeightOneSpectrum R, v.asIdeal.inertiaDeg O = 1) :
    Ideal.span {Algebra.intNorm O R x} = IsLocalRing.maximalIdeal O ^ (∑ᶠ v, LNormC_c v x) := by
  have hI : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  set s := (Ideal.finite_factors hI).toFinset
  rw [← Ideal.relNorm_singleton, ← Ideal.finprod_heightOneSpectrum_factorization hI]
  have e1 := MonoidHom.map_finprod (Ideal.relNorm O (S := R)).toMonoidHom (Ideal.hasFiniteMulSupport hI)
  erw [e1]
  have e2 : ∀ v : HeightOneSpectrum R,
      Ideal.relNorm O (v.maxPowDividing (Ideal.span {x})) = IsLocalRing.maximalIdeal O ^ LNormC_c v x := by
    intro v
    have := v.isMaximal
    have := LNormC_liesOver (O := O) v
    rw [HeightOneSpectrum.maxPowDividing, map_pow,
      relNorm_eq_pow_inertiaDeg O R v.asIdeal (IsLocalRing.maximalIdeal O), h1 v, pow_one]
    rfl
  have e3 : ∀ v : HeightOneSpectrum R, (Ideal.relNorm O (S := R)).toMonoidHom
      (v.maxPowDividing (Ideal.span {x})) = IsLocalRing.maximalIdeal O ^ LNormC_c v x := e2
  rw [finprod_congr e3]
  rw [finprod_eq_prod_of_mulSupport_subset (s := s), finsum_eq_sum_of_support_subset (s := s),
    Finset.prod_pow_eq_pow_sum]
  · intro v hv
    exact LNormC_supp hx v hv
  · intro v hv
    apply LNormC_supp hx v
    intro h0
    apply hv
    simp [h0]

theorem exists_pow_mul_unit_eq_intNorm [Algebra.IsSeparable (FractionRing O) (FractionRing R)] {x : R}
    (hx : x ≠ 0) (h1 : ∀ v : HeightOneSpectrum R, v.asIdeal.inertiaDeg O = 1) {ϖ : O}
    (hϖ : Irreducible ϖ) :
    ∃ u : Oˣ, ϖ ^ (∑ᶠ v, LNormC_c v x) * u = Algebra.intNorm O R x := by
  have h := span_intNorm_eq_maximalIdeal_pow hx h1
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, eq_comm,
    Ideal.span_singleton_eq_span_singleton] at h
  exact h

end

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ finite_integralClosure_place₃ isTorsionFree_integralClosure_place

open Classical in
theorem divisor_norm_apply (D : HDiv K F) :
    DivisorRestrictionPushforward (F' := F') D P =
      ∑ Q ∈ D.support.filter (fun Q => LNormA_res (F' := F') Q = P), D Q := by
  classical
  rw [Finset.sum_filter]
  simp only [DivisorRestrictionPushforward, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.single_apply]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro Q _
  congr 1

theorem valuation_norm_eq_pow_finsum [IsAlgClosed K] (hF : IsFunField K F) {t : F'} (ht : IsUnif P t)
    (z : integralClosure P.1 F) (hz : z ≠ 0) :
    P.1.valuation (Algebra.norm F' (algebraMap (integralClosure P.1 F) F z)) =
      P.1.valuation t ^ (∑ᶠ v, LNormC_c v z) := by
  have : Algebra.IsSeparable (FractionRing P.1) (FractionRing (integralClosure P.1 F)) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv P.1 F').symm.toRingEquiv
      (FractionRing.algEquiv (integralClosure P.1 F) F).symm.toRingEquiv ?_
    ext _
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv P.1 F').symm
      (FractionRing.algEquiv (integralClosure P.1 F) F).symm _
  obtain ⟨u, hu⟩ := exists_pow_mul_unit_eq_intNorm (O := P.1) (R := integralClosure P.1 F) hz
    (inertiaDeg_eq_one_of_isAlgClosed P hF) (LNormB_irr P ht)
  rw [← Algebra.algebraMap_intNorm (A := P.1) (K := F') (L := F), ← hu, map_mul, map_pow,
    map_mul, map_pow]
  have hu1 : P.1.valuation (algebraMap P.1 F' (u : P.1)) = 1 := ValuationSubring.valuation_unit _ u
  rw [hu1, mul_one]
  rfl

theorem div_apply_of_quotient_integralClosure [IsAlgClosed K] (hF : IsFunField K F) (D : HDiv K F)
    (x y : integralClosure P.1 F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hD : IsDivOf K F (algebraMap (integralClosure P.1 F) F x / algebraMap (integralClosure P.1 F) F y) D)
    (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    D Q = (LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hQ) x : ℤ) - LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hQ) y := by
  obtain ⟨tQ, htQ⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF Q
  have h1 := hD Q tQ htQ
  have hv0 : Q.1.valuation tQ ≠ 0 := Voc_unif_ne_zero Q htQ
  rw [map_div₀, order_eq_multiplicity_at_place_above P Q hQ htQ x hx, order_eq_multiplicity_at_place_above P Q hQ htQ y hy, ← zpow_natCast,
    ← zpow_natCast, ← zpow_sub₀ hv0] at h1
  exact (zpow_right_injective₀ (zero_lt_iff.2 hv0) (ne_of_lt htQ.1) h1).symm


theorem valuation_norm_eq_pow_divisor_norm [IsAlgClosed K] (hF : IsFunField K F) {t : F'} (ht : IsUnif P t) (f : F)
    (hf : f ≠ 0) (D : HDiv K F) (hD : IsDivOf K F f D) :
    P.1.valuation (Algebra.norm F' f) = P.1.valuation t ^ (DivisorRestrictionPushforward (F' := F') D P) := by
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
  have sx : ∑ᶠ v, LNormC_c v x = ∑ v ∈ T, LNormC_c v x :=
    finsum_eq_sum_of_support_subset _ (fun v hv => hTx v hv)
  have sy : ∑ᶠ v, LNormC_c v y = ∑ v ∈ T, LNormC_c v y :=
    finsum_eq_sum_of_support_subset _ (fun v hv => hTy v hv)
  have hsum : DivisorRestrictionPushforward (F' := F') D P = ∑ v ∈ T, ((LNormC_c v x : ℤ) - LNormC_c v y) := by
    rw [divisor_norm_apply P D]
    apply Finset.sum_bij_ne_zero (fun (Q : HPlace K F) hQ _ => HeightOnePrimeOfPlaceAbove₂ (F := F) P Q (Finset.mem_filter.1 hQ).2)
    · intro Q hQ h0
      have e := div_apply_of_quotient_integralClosure P hF D x y hx0 hy0 hD Q (Finset.mem_filter.1 hQ).2
      rw [e] at h0
      by_cases hc : LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q (Finset.mem_filter.1 hQ).2) x = 0
      · apply hTy
        intro hc'
        apply h0
        rw [hc, hc']
        simp
      · exact hTx _ hc
    · intro Q1 h11 h12 Q2 h21 h22 heq
      exact (placeAboveOfHeightOnePrime₂_v P Q1 _).symm.trans ((congrArg (PlaceAboveOfHeightOnePrime₂ P) heq).trans (placeAboveOfHeightOnePrime₂_v P Q2 _))
    · intro v _ hv
      have hQ := restrict_heightOne_valuationSubring (F := F) P v
      have e := div_apply_of_quotient_integralClosure P hF D x y hx0 hy0 hD (PlaceAboveOfHeightOnePrime₂ P v) hQ
      rw [heightOnePrimeOfPlaceAbove₂_Q P v] at e
      exact ⟨PlaceAboveOfHeightOnePrime₂ P v, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by rw [e]; exact hv), hQ⟩,
        by rw [e]; exact hv, heightOnePrimeOfPlaceAbove₂_Q P v⟩
    · intro Q hQ _
      exact div_apply_of_quotient_integralClosure P hF D x y hx0 hy0 hD Q (Finset.mem_filter.1 hQ).2
  have hmul : Algebra.norm F' (algebraMap _ F x / algebraMap _ F y) *
      Algebra.norm F' (algebraMap (integralClosure P.1 F) F y) =
      Algebra.norm F' (algebraMap (integralClosure P.1 F) F x) := by
    rw [← map_mul, div_mul_cancel₀ _ hy0']
  have h2 := congrArg P.1.valuation hmul
  rw [map_mul, valuation_norm_eq_pow_finsum P hF ht x hx0, valuation_norm_eq_pow_finsum P hF ht y hy0] at h2
  rw [hsum, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← sx, ← sy, zpow_sub₀ hvt0,
    zpow_natCast, zpow_natCast]
  exact eq_div_of_mul_eq (pow_ne_zero _ hvt0) h2

end

end G
end PadicSections
