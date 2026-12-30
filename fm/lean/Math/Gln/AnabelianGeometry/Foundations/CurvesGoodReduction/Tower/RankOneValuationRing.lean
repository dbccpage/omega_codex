import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.FixedDivisibleClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldOfClosedField

noncomputable section

namespace PadicSections
namespace V

section Rk
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {p : ℕ}

theorem TowCl_unit (hp : p.Prime) (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (m : ℤ)
    (h : ¬ (p : ℤ) ∣ m) : IsUnit (m : O) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 hp).irreducible
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.2 h
  by_contra hu
  have hm : (m : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu)
  have h1 : ((a * p + b * m : ℤ) : O) ∈ IsLocalRing.maximalIdeal O := by
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hm)
  rw [hab, Int.cast_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem aeval_valuationSubring_eq_zero (z : O) (P : Polynomial ℤ) (h : Polynomial.aeval (z : Ω) P = 0) :
    Polynomial.aeval z P = 0 := by
  have h0 : algebraMap O Ω (Polynomial.aeval z P) = 0 := by
    rw [← Polynomial.aeval_algebraMap_apply]
    exact h
  exact Subtype.ext h0

theorem TowCl_powMem (hp : p.Prime) (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (x : O)
    (hx : x ≠ 0) (halg : IsAlgebraic ℤ (x : Ω)) : ∃ a : ℕ, (p : O) ^ a ∈ Ideal.span {x} := by
  classical
  obtain ⟨P, hP0, hPx⟩ := halg
  have hPx' := aeval_valuationSubring_eq_zero O x P hPx
  set k := P.natTrailingDegree with hk
  have hc0 : P.coeff k ≠ 0 := by
    have := mt Polynomial.trailingCoeff_eq_zero.1 hP0
    exact this
  have hkmem : k ∈ Finset.range (P.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree P))
  have hsum := hPx'
  rw [Polynomial.aeval_eq_sum_range, ← Finset.add_sum_erase _ _ hkmem] at hsum
  have hrest : ∑ i ∈ (Finset.range (P.natDegree + 1)).erase k, P.coeff i • x ^ i ∈
      Ideal.span {x ^ (k + 1)} := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_smul]
      exact Ideal.zero_mem _
    · rw [Algebra.smul_def, show x ^ i = x ^ (i - (k + 1)) * x ^ (k + 1) by
        rw [← pow_add]; congr 1; omega]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hck : algebraMap ℤ O (P.coeff k) * x ^ k ∈ Ideal.span {x ^ (k + 1)} := by
    rw [← Algebra.smul_def, eq_neg_of_add_eq_zero_left hsum]
    exact (Ideal.neg_mem_iff _).2 hrest
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hck
  have hcx : algebraMap ℤ O (P.coeff k) = w * x := by
    apply mul_right_cancel₀ (pow_ne_zero k hx)
    rw [← hw, mul_assoc, ← pow_succ']
  have hcmem : ((P.coeff k : ℤ) : O) ∈ Ideal.span {x} := by
    rw [← eq_intCast (algebraMap ℤ O), hcx]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hn0 : (P.coeff k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc0
  obtain ⟨e, n', hn', hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.one_lt.ne'
  have hnmem : (((P.coeff k).natAbs : ℕ) : O) ∈ Ideal.span {x} := by
    have h2 : ((((P.coeff k).natAbs : ℕ) : ℤ) : O) ∈ Ideal.span {x} := by
      rw [Int.natCast_natAbs]
      rcases abs_choice (P.coeff k) with h | h
      · rw [h]
        exact hcmem
      · rw [h, Int.cast_neg]
        exact (Ideal.neg_mem_iff _).2 hcmem
    rwa [Int.cast_natCast] at h2
  have hu : IsUnit ((n' : ℤ) : O) :=
    TowCl_unit O hp hpm (n' : ℤ) (fun hd => hn' (Int.natCast_dvd_natCast.1 hd))
  rw [Int.cast_natCast] at hu
  refine ⟨e, ?_⟩
  have hcast : (((P.coeff k).natAbs : ℕ) : O) = (p : O) ^ e * (n' : O) := by
    rw [hn]
    push_cast
    ring
  have : (p : O) ^ e = (((P.coeff k).natAbs : ℕ) : O) * ↑(hu.unit⁻¹) := by
    rw [hcast, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ hnmem


theorem TowCl_maxPow [CharZero Ω] (hp : p.Prime) (y : O) (hy : y ∈ IsLocalRing.maximalIdeal O)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (halg : IsAlgebraic ℤ (y : Ω)) :
    ∃ r : ℕ, y ^ r ∈ Ideal.span {(p : O)} := by
  classical
  obtain ⟨P, hP0, hPy⟩ := halg
  have hPy' := aeval_valuationSubring_eq_zero O y P hPy
  set Q := P.primPart with hQdef
  have hQ : Q.IsPrimitive := Polynomial.isPrimitive_primPart P
  have hQy : Polynomial.aeval y Q = 0 := by
    have hPe := Polynomial.eq_C_content_mul_primPart P
    rw [hPe, map_mul, Polynomial.aeval_C] at hPy'
    have hc : algebraMap ℤ O P.content ≠ 0 := by
      intro h0
      have h1 : ((algebraMap ℤ O P.content : O) : Ω) = 0 := by rw [h0]; rfl
      rw [eq_intCast] at h1
      have h2 : ((P.content : ℤ) : Ω) = 0 := by exact_mod_cast h1
      exact (Polynomial.content_eq_zero_iff.not.2 hP0) (Int.cast_eq_zero.1 h2)
    exact (mul_eq_zero.1 hPy').resolve_left hc
  have hex : ∃ r, ¬ (p : ℤ) ∣ Q.coeff r := by
    by_contra hall
    push Not at hall
    have hdvd : Polynomial.C (p : ℤ) ∣ Q := Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 hall
    have := hQ (p : ℤ) hdvd
    rw [Int.isUnit_iff] at this
    rcases this with h | h <;> have := hp.two_le <;> omega
  let r := Nat.find hex
  have hr : ¬ (p : ℤ) ∣ Q.coeff r := Nat.find_spec hex
  have hlt : ∀ i < r, (p : ℤ) ∣ Q.coeff i := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hrne : Q.coeff r ≠ 0 := fun h0 => hr (h0 ▸ dvd_zero _)
  have hrmem : r ∈ Finset.range (Q.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hrne))
  let J : Ideal O := Ideal.span {(p : O)} ⊔ Ideal.span {y ^ (r + 1)}
  have hsum := hQy
  rw [Polynomial.aeval_eq_sum_range, ← Finset.add_sum_erase _ _ hrmem] at hsum
  have hrest : ∑ i ∈ (Finset.range (Q.natDegree + 1)).erase r, Q.coeff i • y ^ i ∈ J := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hir : i ≠ r := Finset.ne_of_mem_erase hi
    rw [Algebra.smul_def]
    rcases lt_or_gt_of_ne hir with hlt' | hgt
    · obtain ⟨t, ht⟩ := hlt i hlt'
      rw [ht, map_mul, eq_intCast (algebraMap ℤ O) (p : ℤ), Int.cast_natCast, mul_assoc]
      exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · rw [show y ^ i = y ^ (i - (r + 1)) * y ^ (r + 1) by rw [← pow_add]; congr 1; omega]
      exact Ideal.mem_sup_right
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  have hcr : algebraMap ℤ O (Q.coeff r) * y ^ r ∈ J := by
    rw [← Algebra.smul_def, eq_neg_of_add_eq_zero_left hsum]
    exact (Ideal.neg_mem_iff _).2 hrest
  have hu : IsUnit ((Q.coeff r : ℤ) : O) := TowCl_unit O hp hpm _ hr
  have hyr : y ^ r ∈ J := by
    rw [eq_intCast] at hcr
    have := Ideal.mul_mem_left J (↑(hu.unit⁻¹) : O) hcr
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hyr
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hunit : IsUnit (1 - t * y) := by
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    exact (IsLocalRing.mem_maximalIdeal _).1 (Ideal.mul_mem_left _ _ hy)
  have heq : y ^ r * (1 - t * y) = a := by
    linear_combination (-1 : O) * hab
  refine ⟨r, ?_⟩
  have : y ^ r = a * ↑(hunit.unit⁻¹) := by
    rw [← heq, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ ha

theorem rankOne_and_residueField_isAlgClosed [IsAlgClosed Ω] [CharZero Ω] (halg : ∀ z : Ω, IsAlgebraic ℤ z) (hp : p.Prime)
    (hvp : O.valuation (p : Ω) < 1) : ClosedRk1 Ω O := by
  have hpm : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact_mod_cast hvp
  refine ⟨inferInstance, inferInstance, ?_, K.isAlgClosed_residueField_valuationSubring₇ O, ?_⟩
  · intro htop
    have hp0 : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hinv : O.valuation ((p : Ω)⁻¹) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (htop ▸ ValuationSubring.mem_top _)
    have h1 : O.valuation (p : Ω) * O.valuation ((p : Ω)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hp0, map_one]
    have h2 : O.valuation (p : Ω) * O.valuation ((p : Ω)⁻¹) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hinv) hvp
    rw [h1] at h2
    exact lt_irrefl _ h2
  · intro x hx y hy
    obtain ⟨a, ha⟩ := TowCl_powMem O hp hpm x hx (halg x)
    obtain ⟨r, hr⟩ := TowCl_maxPow O hp y hy hpm (halg y)
    refine ⟨r * a, ?_⟩
    have hle : Ideal.span {(p : O) ^ a} ≤ Ideal.span {x} :=
      (Ideal.span_singleton_le_iff_mem _).2 ha
    apply hle
    rw [← Ideal.span_singleton_pow, pow_mul]
    exact Ideal.pow_mem_pow hr a

end Rk

theorem isAlgebraic_int_algebraicClosure_numberField (L : Type) [Field L] [NumberField L] (z : AlgebraicClosure L) :
    IsAlgebraic ℤ z := by
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  have : IsScalarTower ℚ L (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun q => by
    simp
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure L) := Algebra.IsAlgebraic.trans ℚ L _
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure L)).2
    (Algebra.IsAlgebraic.isAlgebraic z)

theorem valuationRankOneResidueAlgClosed_holds : ValuationRankOneResidueAlgClosed := by
  intro L FL F E _ _ _ _ _ _ _ _ _ _ p hp _ _ O _ _ _ _ hvp _ _ _ _
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  exact rankOne_and_residueField_isAlgClosed O (isAlgebraic_int_algebraicClosure_numberField L) hp hvp

end V
end PadicSections
