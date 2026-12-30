import Gln.ForMathlib.Valuation.Basic

open Polynomial

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}

theorem isIntegral_iff_forall_mem_valuationSubring :
    IsIntegral A x ↔ ∀ V : ValuationSubring L, V.IsOver A → x ∈ V := by
  refine ⟨fun hx V hV ↦ V.map_mem_of_isIntegral (.id L) hV hx, fun hx ↦ ?_⟩
  by_contra not_integral
  have : IsIntegrallyClosedIn (integralClosure A L).toSubring L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  obtain ⟨V, le_V, notMem_V⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A L).toSubring) not_integral
  exact notMem_V (hx V fun a ↦ le_V ((integralClosure A L).algebraMap_mem a))

theorem isIntegral_adjoin_iff_forall_valuationSubring {s : Set L} :
    IsIntegral (Algebra.adjoin A s) x ↔
      ∀ V : ValuationSubring L, (∀ r, algebraMap A L r ∈ V) → s ⊆ V → x ∈ V := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine forall_congr' fun V => ⟨fun h const sub => h fun b => ?_, fun h mem => h ?_ ?_⟩
  · exact Algebra.adjoin_le (S := { V.toSubring with algebraMap_mem' := const }) sub b.2
  · exact fun r => mem (algebraMap A _ r)
  · exact fun b hb => mem ⟨b, Algebra.subset_adjoin hb⟩

theorem IsIntegral.of_mul_of_mem_adjoin {q : L} (integral : IsIntegral A (q * x))
    (mem : q ∈ Algebra.adjoin A {x}) : IsIntegral A q := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ ?_
  by_cases hx : x ∈ V
  · exact Algebra.adjoin_singleton_le (S := hV.toSubalgebra) hx mem
  · rw [← mul_inv_cancel_right₀ (ne_of_mem_of_not_mem V.zero_mem hx).symm q]
    exact mul_mem (isIntegral_iff_forall_mem_valuationSubring.1 integral V hV)
      ((V.mem_or_inv_mem x).resolve_left hx)

namespace ValuationSubring

theorem exists_isIntegral_mul_of_aeval_lt_one (hA : O.IsOver A) (hx : x ∈ O)
    {P : A[X]} {j : ℕ}
    (unit : O.valuation (algebraMap A L (P.coeff j)) = 1) (integral : IsIntegral A (aeval x P))
    (small : O.valuation (aeval x P) < 1) : ∃ b, O.valuation b = 1 ∧ IsIntegral A b ∧
      IsIntegral A (b * x) := by
  induction j using Nat.strong_induction_on generalizing P with | _ j ih
  set q := aeval x P.divX
  have mul_eq : q * x = aeval x P - algebraMap A L (P.coeff 0) := by
    simpa [eq_sub_iff_add_eq] using congr(aeval x $P.divX_mul_X_add)
  have hqx : IsIntegral A (q * x) := mul_eq ▸ integral.sub isIntegral_algebraMap
  have hq : IsIntegral A q := hqx.of_mul_of_mem_adjoin (aeval_mem_adjoin_singleton A x)
  have le : O.valuation q ≤ 1 :=
    O.valuation_le_one ⟨q, isIntegral_iff_forall_mem_valuationSubring.1 hq O hA⟩
  obtain one | lt := le.eq_or_lt
  · exact ⟨q, one, hq, hqx⟩
  obtain _ | j := j
  ·
    have mul_lt : O.valuation (q * x) < 1 := by
      simpa using mul_lt_one_of_lt_of_le lt (O.valuation_le_one ⟨x, hx⟩)
    simpa [mul_eq, unit] using O.valuation.map_sub_lt small mul_lt
  · exact ih j j.lt_succ_self (by rwa [coeff_divX]) hq lt

end ValuationSubring

instance instIsPrincipalIdealRingSubtypeMemSubalgebraAdjoinSingletonSet {K B : Type*} [Field K] [CommRing B] [Algebra K B] {b : B} :
    IsPrincipalIdealRing (Algebra.adjoin K {b}) :=
  Algebra.adjoin_singleton_eq_range_aeval K b ▸
    .of_surjective _ (aeval (R := K) b).rangeRestrict_surjective

namespace IsAlgebraic

variable [IsDomain A] [IsBezout A] [FaithfulSMul A L] (algebraic : IsAlgebraic A x)
include algebraic

theorem exists_coeff_notMem {𝔭 : Ideal A} (ne : 𝔭 ≠ ⊤) :
    ∃ (Q : A[X]) (m : ℕ), Q.coeff m ∉ 𝔭 ∧ aeval x Q = 0 := by
  obtain ⟨P, hP, root⟩ := algebraic
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid A) := inferInstance
  have top : P.primPart.contentIdeal = ⊤ :=
    (isPrimitive_iff_contentIdeal_eq_top _).1 P.isPrimitive_primPart
  obtain ⟨c, mem, notMem⟩ : ∃ c ∈ P.primPart.coeffs, c ∉ 𝔭 := by
    by_contra! mem
    exact ne (eq_top_mono (Ideal.span_le.2 mem) top)
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 mem
  exact ⟨_, m, notMem, aeval_primPart_eq_zero hP root⟩

theorem exists_isIntegral_mul (hA : O.IsOver A) (hx : x ∈ O) :
    ∃ b, O.valuation b = 1 ∧ IsIntegral A b ∧ IsIntegral A (x * b) := by
  let 𝔭 := (IsLocalRing.maximalIdeal O).comap ((algebraMap A L).codRestrict O hA)
  obtain ⟨Q, m, notMem, root⟩ := algebraic.exists_coeff_notMem (𝔭 := 𝔭) Ideal.IsPrime.ne_top'
  have unit : O.valuation (algebraMap A L (Q.coeff m)) = 1 :=
    (O.valuation_eq_one_iff _).1 (not_not.1 notMem)
  simpa only [mul_comm x] using O.exists_isIntegral_mul_of_aeval_lt_one hA hx unit
    (root ▸ isIntegral_zero) (by simp [root])

end IsAlgebraic

theorem ValuationSubring.exists_isIntegral_mul_of_isAlgebraic {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (O : ValuationSubring Ω) [Algebra.IsAlgebraic K Ω] {x : Ω} (hx : x ∈ O) :
    ∃ b : Ω, O.valuation b = 1 ∧ IsIntegral (O.comap (algebraMap K Ω)) b ∧
      IsIntegral (O.comap (algebraMap K Ω)) (x * b) :=
  ((IsFractionRing.isAlgebraic_iff _ K Ω).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_isIntegral_mul
    Subtype.prop hx
