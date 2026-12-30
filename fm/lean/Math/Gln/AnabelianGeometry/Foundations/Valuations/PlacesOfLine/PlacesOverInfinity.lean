import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.QuotientValues

noncomputable section

namespace PadicSections
namespace G
namespace PlacesOverInfinityValues

open HE LineArithmeticStep PolynomialValuesNear QuotientConstantValues Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem monic_inf (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∉ W) (P : Polynomial (RatFuncZModClosure p))
    (hm : P.Monic) (hP : ∀ n, P.coeff n ∈ kA p) :
    W.valuation (P.eval (cX p) * (cX p)⁻¹ ^ P.natDegree - 1) < 1 := by
  set y := (cX p)⁻¹ with hy
  have hX0 : cX p ≠ 0 := by intro h; exact hX (h ▸ W.zero_mem)
  have hyv : W.valuation y < 1 := by
    rw [FrobeniusOnConstants.val_lt_one_iff]; right; rw [hy, inv_inv]; exact hX
  set n := P.natDegree
  have e : P.eval (cX p) * y ^ n - 1 =
      ∑ i ∈ Finset.range n, P.coeff i * y ^ (n - i) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_mul,
      Finset.sum_mul]
    have hxy : cX p ^ n * y ^ n = 1 := by rw [← mul_pow, hy, mul_inv_cancel₀ hX0, one_pow]
    rw [hxy, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := (Finset.mem_range.1 hi).le
    have : y ^ n = y ^ i * y ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [this, mul_assoc, ← mul_assoc (cX p ^ i), ← mul_pow, hy, mul_inv_cancel₀ hX0, one_pow,
      one_mul]
  rw [e]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Finset.sum_range_zero, map_zero]; exact zero_lt_one
  · refine Valuation.map_sum_lt _ (zero_ne_one.symm) fun i hi => ?_
    have hi' : i < n := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc W.valuation (P.coeff i) * W.valuation y ^ (n - i) ≤ 1 * W.valuation y ^ (n - i) := by
          gcongr; exact val_le_one W (mem_valuationSubring_of_mem_kA p W (hP i))
      _ = W.valuation y ^ (n - i) := one_mul _
      _ < 1 := pow_lt_one₀ zero_le' hyv (by omega)

theorem quot_inf (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∉ W) (P Q : Polynomial (RatFuncZModClosure p))
    (hmP : P.Monic) (hmQ : Q.Monic) (hdeg : P.natDegree = Q.natDegree)
    (hP : ∀ n, P.coeff n ∈ kA p) (hQ : ∀ n, Q.coeff n ∈ kA p) :
    Q.eval (cX p) ≠ 0 ∧ W.valuation (P.eval (cX p) / Q.eval (cX p) - 1) < 1 := by
  have hX0 : cX p ≠ 0 := by intro h; exact hX (h ▸ W.zero_mem)
  set y := (cX p)⁻¹
  have hy0 : y ≠ 0 := inv_ne_zero hX0
  have eP := monic_inf p W hX P hmP hP
  have eQ := monic_inf p W hX Q hmQ hQ
  rw [hdeg] at eP
  set a := P.eval (cX p) * y ^ Q.natDegree
  set b := Q.eval (cX p) * y ^ Q.natDegree
  have hb : W.valuation b = 1 := by
    have : b = (b - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact eQ), map_one]
  have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hb; exact zero_ne_one hb
  have hQ0 : Q.eval (cX p) ≠ 0 := by intro h; apply hb0; simp [b, h]
  refine ⟨hQ0, ?_⟩
  have e : P.eval (cX p) / Q.eval (cX p) - 1 = ((a - 1) - (b - 1)) / b := by
    simp only [a, b]
    field_simp
    ring
  rw [e, map_div₀, hb, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt eP eQ)

theorem val_uniq (W : ValuationSubring (RatFuncZModClosure p)) {z c c' : RatFuncZModClosure p} (hc : c ∈ kA p) (hc' : c' ∈ kA p)
    (h : W.valuation (z - c) < 1) (h' : W.valuation (z - c') < 1) : c = c' := by
  by_contra hne
  have hk : c' - c ∈ kA p := FrobeniusOnConstants.sub_mem_kSet₃ p hc' hc
  have h1 := valuation_eq_one_of_mem_kA p W hk (sub_ne_zero.2 (Ne.symm hne))
  have : c' - c = (z - c) - (z - c') := by ring
  have h2 : W.valuation (c' - c) < 1 := by
    rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem ne_top_of_inert (W : ValuationSubring (RatFuncZModClosure p)) (x : RatFuncZModGaloisGroup p) (hx : x ≠ 1)
    (hI : InertAt x W) : W ≠ ⊤ := by
  rintro rfl
  apply hx
  ext a
  have h := hI.2 a (ValuationSubring.mem_top a)
  rw [FrobeniusOnConstants.val_lt_one_iff] at h
  rcases h with h | h
  · exact sub_eq_zero.1 h
  · exact absurd (ValuationSubring.mem_top _) h

end PlacesOverInfinityValues
end G
end PadicSections
