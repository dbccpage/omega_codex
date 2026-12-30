import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u

namespace PadicSections
namespace O
open PadicSections.B Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem aeval_mem_place₈ (V : HPlace k F) {f : F} (hf : f ∈ V.1) (p : k[X]) :
    aeval f p ∈ V.1 := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact V.1.mul_mem _ _ (V.2.1 _) (V.1.pow_mem hf _)

theorem valuation_aeval_eq_one_of_coeff_zero_ne₄ (V : HPlace k F) {f : F} (hf : V.1.valuation f < 1) (p : k[X])
    (hp : p.coeff 0 ≠ 0) : V.1.valuation (aeval f p) = 1 := by
  have hfV : f ∈ V.1 := (V.1.valuation_le_one_iff f).1 hf.le
  have hc : V.1.valuation (algebraMap k F (p.coeff 0)) = 1 := by
    have h1 : V.1.valuation (algebraMap k F (p.coeff 0)) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    have h2 : V.1.valuation (algebraMap k F (p.coeff 0)⁻¹) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    rw [map_inv₀, map_inv₀] at h2
    have hne : V.1.valuation (algebraMap k F (p.coeff 0)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero (algebraMap k F)).2 hp)
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)
  have hg : V.1.valuation (f * aeval f (divX p)) < 1 := by
    rw [map_mul]
    have := (V.1.valuation_le_one_iff _).2 (aeval_mem_place₈ V hfV (divX p))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hf
  have he : aeval f p = algebraMap k F (p.coeff 0) + f * aeval f (divX p) := by
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add, map_mul, aeval_X, aeval_C]; ring
  rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hg), hc]

theorem exists_eq_X_pow_mul_coeff_zero_ne (p : k[X]) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : k[X]), q.coeff 0 ≠ 0 ∧ p = X ^ n * q := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at h1 h2
  exact ⟨_, q, fun h => h2 (X_dvd_iff.2 h), h1⟩

end
end O
end PadicSections

namespace PadicSections
namespace O
open PadicSections.B Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem mem_place_iff_le_of_mul_aeval_eq (V : HPlace k F) {f : F} (hf : V.1.valuation f < 1) (hf0 : f ≠ 0)
    {a b : ℕ} {r s : k[X]} (hr : r.coeff 0 ≠ 0) (hs : s.coeff 0 ≠ 0) {x : F}
    (hx : x * aeval f (X ^ b * s) = aeval f (X ^ a * r)) : x ∈ V.1 ↔ b ≤ a := by
  set t := V.1.valuation f with ht
  have ht0 : t ≠ 0 := (Valuation.ne_zero_iff _).2 hf0
  have hv := congrArg V.1.valuation hx
  simp only [map_mul, map_pow, aeval_X, valuation_aeval_eq_one_of_coeff_zero_ne₄ V hf _ hr, valuation_aeval_eq_one_of_coeff_zero_ne₄ V hf _ hs,
    mul_one] at hv
  rw [← ht] at hv
  rw [← V.1.valuation_le_one_iff]
  constructor
  · intro hle
    by_contra hab
    rw [not_le] at hab
    have e : t ^ b = t ^ a * t ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, ← mul_assoc, mul_comm _ (t ^ a), mul_assoc] at hv
    have h1 : V.1.valuation x * t ^ (b - a) = 1 :=
      mul_left_cancel₀ (pow_ne_zero _ ht0) (hv.trans (mul_one _).symm)
    have h2 : t ^ (b - a) < 1 := pow_lt_one₀ zero_le hf (by omega)
    have h3 : V.1.valuation x * t ^ (b - a) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  · intro hab
    have e : t ^ a = t ^ (a - b) * t ^ b := by rw [← pow_add]; congr 1; omega
    rw [e] at hv
    have h1 : V.1.valuation x = t ^ (a - b) := mul_right_cancel₀ (pow_ne_zero _ ht0) hv
    rw [h1]
    exact pow_le_one₀ zero_le hf.le

theorem mem_place_of_mem_adjoin_of_zeros {f : F} (hf0 : f ≠ 0) (V W : HPlace k F)
    (hV : V.1.valuation f < 1) (hW : W.1.valuation f < 1) {x : F}
    (hx : x ∈ IntermediateField.adjoin k ({f} : Set F)) (hxV : x ∈ V.1) : x ∈ W.1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) x).1 hx
  by_cases hs0 : aeval f s = 0
  · rw [hs0, div_zero]; exact W.1.zero_mem
  by_cases hr0 : r = 0
  · rw [hr0, map_zero, zero_div]; exact W.1.zero_mem
  have hs : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  obtain ⟨a, r', hr', rfl⟩ := exists_eq_X_pow_mul_coeff_zero_ne r hr0
  obtain ⟨b, s', hs', rfl⟩ := exists_eq_X_pow_mul_coeff_zero_ne s hs
  have e : aeval f (X ^ a * r') / aeval f (X ^ b * s') * aeval f (X ^ b * s') =
      aeval f (X ^ a * r') := div_mul_cancel₀ _ hs0
  exact (mem_place_iff_le_of_mul_aeval_eq W hW hf0 hr' hs' e).2 ((mem_place_iff_le_of_mul_aeval_eq V hV hf0 hr' hs' e).1 hxV)

end
end O
end PadicSections
