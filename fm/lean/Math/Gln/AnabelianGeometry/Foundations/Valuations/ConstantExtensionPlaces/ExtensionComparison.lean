import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.IntegralPartialSums

namespace PadicSections
namespace G

open Polynomial

theorem valuation_lt_one_iff_mem_and_inv_not_mem₃ {L : Type} [Field L] (W : ValuationSubring L) (x : L) :
    W.valuation x < 1 ↔ x = 0 ∨ (x ∈ W ∧ x⁻¹ ∉ W) := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [hx, false_or]
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < W.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  constructor
  · intro h
    refine ⟨h.le, fun h' => ?_⟩
    have := (inv_le_one₀ h0).1 h'
    exact absurd h (not_lt.2 this)
  · rintro ⟨-, h⟩
    rw [inv_le_one₀ h0, not_le] at h
    exact h

theorem valuation_algebraMap_lt_one_iff_of_comap_eq₄ {K L : Type} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L) (h : W.comap (algebraMap K L) = V) (a : K) :
    W.valuation (algebraMap K L a) < 1 ↔ V.valuation a < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₃, valuation_lt_one_iff_mem_and_inv_not_mem₃, ← map_inv₀]
  have hm : ∀ b : K, algebraMap K L b ∈ W ↔ b ∈ V := by
    intro b; rw [← h]; rfl
  rw [hm, hm, map_eq_zero]

theorem exists_C_mul_coeff_mem_coeff_eq_one {K : Type} [Field K] (V : ValuationSubring K) (P : K[X]) (hP : P ≠ 0) :
    ∃ (Q : K[X]) (r : ℕ), (∀ i, Q.coeff i ∈ V) ∧ Q.coeff r = 1 ∧
      (∀ i, r < i → V.valuation (Q.coeff i) < 1) ∧ ∃ u : K, u ≠ 0 ∧ Q = C u * P := by
  classical
  set n := P.natDegree
  obtain ⟨i0, hi0, hmax⟩ := (Finset.range (n + 1)).exists_max_image
    (fun i => V.valuation (P.coeff i)) ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n)⟩
  set M := V.valuation (P.coeff i0)
  have hlc : P.coeff n ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hP
  have hM0 : 0 < M := by
    have h1 := hmax n (Finset.mem_range.2 (Nat.lt_succ_self n))
    refine lt_of_lt_of_le ?_ h1
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hlc
  set T := (Finset.range (n + 1)).filter (fun i => V.valuation (P.coeff i) = M)
  have hT : T.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, rfl⟩⟩
  set r := T.max' hT
  have hrT : r ∈ T := T.max'_mem hT
  have hr1 := (Finset.mem_filter.1 hrT)
  have hPr : V.valuation (P.coeff r) = M := hr1.2
  have hPr0 : P.coeff r ≠ 0 := by
    intro h; rw [h, map_zero] at hPr; exact hM0.ne' hPr.symm
  refine ⟨C (P.coeff r)⁻¹ * P, r, ?_, ?_, ?_, (P.coeff r)⁻¹, inv_ne_zero hPr0, rfl⟩
  · intro i
    rw [Polynomial.coeff_C_mul, ← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, hPr,
      inv_mul_le_one₀ hM0]
    by_cases hi : i ≤ n
    · exact hmax i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact hM0.le
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hPr0]
  · intro i hi
    rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hPr, inv_mul_lt_one₀ hM0]
    by_cases hin : i ≤ n
    · have hle := hmax i (Finset.mem_range.2 (Nat.lt_succ_of_le hin))
      refine lt_of_le_of_ne hle (fun heq => ?_)
      have : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hin), heq⟩
      have := T.le_max' i this
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact hM0

end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial

theorem valuationSubring_le_of_isIntegral_lt_one {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (V : ValuationSubring K) [Algebra V L] [IsScalarTower V K L] (W1 W2 : ValuationSubring L)
    (h1 : W1.comap (algebraMap K L) = V) (h2 : W2.comap (algebraMap K L) = V)
    (hI : ∀ z : L, IsIntegral V z → W2.valuation z < 1 → W1.valuation z < 1) : W1 ≤ W2 := by
  classical
  intro x hx1
  by_contra hx2
  have hxK : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨Q, r, hQV, hQr, hQlt, u, hu, hQ⟩ := exists_C_mul_coeff_mem_coeff_eq_one V (minpoly K x) (minpoly.ne_zero hxK)
  have hQx : aeval x Q = 0 := by rw [hQ, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨Q', hQ'⟩ := (Polynomial.mem_lifts Q).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap V K) Q).2
    (fun n => ⟨⟨_, hQV n⟩, rfl⟩))
  have hinj : Function.Injective (algebraMap V K) := Subtype.val_injective
  have hcoe : ∀ i, algebraMap V K (Q'.coeff i) = Q.coeff i := by
    intro i; rw [← hQ', Polynomial.coeff_map]
  have hQ'x : aeval x Q' = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, hQ']; exact hQx
  set n := Q'.natDegree
  have hnQ : Q.natDegree = n := by rw [← hQ', Polynomial.natDegree_map_eq_of_injective hinj]
  have hrn : r ≤ n := by
    rw [← hnQ]; refine Polynomial.le_natDegree_of_ne_zero ?_; rw [hQr]; exact one_ne_zero
  set y := PolynomialTail Q' x (n - r)
  have hyI : IsIntegral V y := isIntegral_polynomialTail Q' x hQ'x (n - r) (by omega)
  have hsplit := aeval_eq_pow_mul_polynomialTail_add_sum Q' x (n - r) (by omega)
  rw [hQ'x, show n - (n - r) = r by omega, Finset.sum_range_succ] at hsplit
  have hsm : ∀ (i : ℕ) (a : V), (a • x ^ i : L) = algebraMap K L (algebraMap V K a) * x ^ i := by
    intro i a; rw [Algebra.smul_def, IsScalarTower.algebraMap_apply V K L]
  have hrel : x ^ r * (1 + y) = -(∑ i ∈ Finset.range r, algebraMap K L (Q.coeff i) * x ^ i) := by
    have : (Q'.coeff r • x ^ r : L) = x ^ r := by rw [hsm, hcoe, hQr, map_one, one_mul]
    rw [this] at hsplit
    simp only [hsm, hcoe] at hsplit
    linear_combination -hsplit
  set s := 1 + y
  have hsI : IsIntegral V s := isIntegral_one.add hyI
  have hy1 : W1.valuation y < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero (fun i hi => ?_)
    rw [hsm, map_mul, hcoe]
    have hi' := Finset.mem_range.1 hi
    have hlt : W1.valuation (algebraMap K L (Q.coeff (n - (n - r) + 1 + i))) < 1 :=
      (valuation_algebraMap_lt_one_iff_of_comap_eq₄ V W1 h1 _).2 (hQlt _ (by omega))
    have hxle : W1.valuation (x ^ (i + 1)) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ zero_le ((ValuationSubring.valuation_le_one_iff _ _).2 hx1)
    calc _ ≤ W1.valuation (algebraMap K L (Q.coeff (n - (n - r) + 1 + i))) * 1 :=
          mul_le_mul_right hxle _
      _ < 1 := by rw [mul_one]; exact hlt
  have hs1 : ¬ W1.valuation s < 1 := by
    rw [Valuation.map_one_add_of_lt _ hy1]; exact lt_irrefl 1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 W2.zero_mem
  have ht : W2.valuation x⁻¹ < 1 := by
    rw [valuation_lt_one_iff_mem_and_inv_not_mem₃]; right
    refine ⟨(W2.mem_or_inv_mem x).resolve_left hx2, by rwa [inv_inv]⟩
  have hs2 : W2.valuation s < 1 := by
    have hs' : s = -(∑ i ∈ Finset.range r, algebraMap K L (Q.coeff i) * x⁻¹ ^ (r - i)) := by
      have hxr : x ^ r ≠ 0 := pow_ne_zero _ hx0
      apply mul_left_cancel₀ hxr
      rw [hrel, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      have e : x ^ r = x ^ i * x ^ (r - i) := by rw [← pow_add]; congr 1; omega
      rw [e, inv_pow]
      field_simp
    rw [hs', Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    have hc : W2.valuation (algebraMap K L (Q.coeff i)) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, h2]; exact hQV i
    calc _ ≤ 1 * W2.valuation x⁻¹ ^ (r - i) := mul_le_mul_left hc _
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le ht (by omega)
  exact hs1 (hI s hsI hs2)

end G
end PadicSections
