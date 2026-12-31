import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLifting.Inertia

namespace PadicSections
namespace G

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (w : ValuationSubring Ω)

theorem valuation_mul_sub_mul_lt_one₅ {x x' y y' : Ω} (hx : w.valuation x ≤ 1) (hy' : w.valuation y' ≤ 1)
    (h1 : w.valuation (x - x') < 1) (h2 : w.valuation (y - y') < 1) :
    w.valuation (x * y - x' * y') < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) h2
  · rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') h1

theorem valuation_pow_sub_one_lt_one₅ {x : Ω} (hx : w.valuation (x - 1) < 1) (k : ℕ) :
    w.valuation (x ^ k - 1) < 1 := by
  have hx1 : w.valuation x ≤ 1 := by
    have : x = (x - 1) + 1 := by ring
    rw [this]
    exact le_trans (Valuation.map_add _ _ _) (max_le hx.le (by simp))
  induction k with
  | zero => simp
  | succ k ih =>
    have := valuation_mul_sub_mul_lt_one₅ w (x := x ^ k) (x' := 1) (y := x) (y' := 1)
      (by rw [Valuation.map_pow]; exact pow_le_one' hx1 k) (by simp) ih hx
    simpa [pow_succ] using this

theorem frobenius_valuation_sub_one_lt_one_of_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP Ω p] {x : Ω} (A : ℕ)
    (h : w.valuation (x ^ p ^ A - 1) < 1) : w.valuation (x - 1) < 1 := by
  have e : (x - 1) ^ p ^ A = x ^ p ^ A - 1 := by rw [sub_pow_char_pow, one_pow]
  rw [← e, Valuation.map_pow] at h
  by_contra hc
  exact (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) _)) h

theorem valuation_pow_apply_mul_inv_sub_one_lt_one (p : ℕ) [Fact p.Prime] [CharP Ω p] (g : Ω ≃ₐ[K] Ω)
    (hg : ∀ a, g a ∈ w ↔ a ∈ w) (hv : ∀ b, w.valuation (g b) = w.valuation b)
    (hres : ∀ a ∈ w, ∃ c : K, w.valuation (a - algebraMap K Ω c) < 1)
    {a : Ω} (ha : a ≠ 0) (A : ℕ) (hA : (g ^ (p ^ A)) a = a) (u : ℕ) :
    w.valuation ((g ^ u) a * a⁻¹ - 1) < 1 := by
  set q := g a * a⁻¹ with hq
  have hva : w.valuation a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hq1 : w.valuation q = 1 := by
    rw [hq, Valuation.map_mul, hv, map_inv₀, mul_inv_cancel₀ hva]
  have hqw : q ∈ w := (w.valuation_le_one_iff q).mp hq1.le
  have hvk : ∀ k : ℕ, ∀ b, w.valuation ((g ^ k) b) = w.valuation b := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih => intro b; rw [pow_succ', AlgEquiv.mul_apply, hv, ih]
  have T : ∀ k : ℕ, w.valuation ((g ^ k) a * a⁻¹ - q ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp [mul_inv_cancel₀ ha]
    | succ k ih =>
      have hak : (g ^ k) a ≠ 0 := by
        intro h0; exact ha ((g ^ k).injective (by rw [h0, map_zero]))
      have e1 : (g ^ (k + 1)) a * a⁻¹ = (g ^ k) q * ((g ^ k) a * a⁻¹) := by
        rw [hq, map_mul, map_inv₀, pow_succ, AlgEquiv.mul_apply]
        field_simp
      have hin := valuation_apply_sub_lt_one_of_stabilizes₂ w (g ^ k) (pres_pow w g hg k) hres q hqw
      have := valuation_mul_sub_mul_lt_one₅ w (x := (g ^ k) q) (x' := q) (y := (g ^ k) a * a⁻¹) (y' := q ^ k)
        (by rw [hvk]; exact hq1.le) (by rw [Valuation.map_pow, hq1, one_pow]) hin ih
      rw [e1, pow_succ']
      exact this
  have h1 : w.valuation (q ^ p ^ A - 1) < 1 := by
    have := T (p ^ A)
    rw [hA, mul_inv_cancel₀ ha, Valuation.map_sub_swap] at this
    exact this
  have hq' := frobenius_valuation_sub_one_lt_one_of_pow_char_pow w p A h1
  have h2 := valuation_pow_sub_one_lt_one₅ w hq' u
  have : (g ^ u) a * a⁻¹ - 1 = ((g ^ u) a * a⁻¹ - q ^ u) + (q ^ u - 1) := by ring
  rw [this]
  exact Valuation.map_add_lt _ (T u) h2

end

end G
end PadicSections
