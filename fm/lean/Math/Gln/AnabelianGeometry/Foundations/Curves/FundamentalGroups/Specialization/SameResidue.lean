import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace ConstantPointResidues

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem const_small (V : B.HPlace Om F) (c : Om)
    (h : V.1.valuation (algebraMap Om F c) < 1) : c = 0 := by
  by_contra hc
  have h1 : V.1.valuation (algebraMap Om F c * algebraMap Om F c⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  rw [map_mul] at h1
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap Om F c) * V.1.valuation (algebraMap Om F c⁻¹) ≤
      V.1.valuation (algebraMap Om F c) := mul_le_of_le_one_right' h2
  rw [h1] at h3
  exact absurd h (not_lt.2 h3)

theorem mem_of_small {V : ValuationSubring F} {x y : F} (hy : y ∈ V)
    (h : V.valuation (x - y) < 1) : x ∈ V := by
  have : x - y ∈ V := (V.valuation_le_one_iff _).1 h.le
  simpa using V.add_mem _ _ this hy

theorem poly_small (V : ValuationSubring F) (hV : ∀ c : Om, algebraMap Om F c ∈ V) (P : Om[X])
    {x : F} {c : Om} (hx : x ∈ V) (h : V.valuation (x - algebraMap Om F c) < 1) :
    V.valuation (aeval x P - algebraMap Om F (eval c P)) < 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : aeval x (p + q) - algebraMap Om F (eval c (p + q)) =
        (aeval x p - algebraMap Om F (eval c p)) + (aeval x q - algebraMap Om F (eval c q)) := by
      simp only [map_add, eval_add]; ring
    rw [e]
    exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hp hq)
  | monomial n k =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow]
    have hy := hV c
    have e : algebraMap Om F k * x ^ n - algebraMap Om F k * algebraMap Om F c ^ n =
        algebraMap Om F k * ((∑ i ∈ Finset.range n, x ^ i * algebraMap Om F c ^ (n - 1 - i)) *
          (x - algebraMap Om F c)) := by
      rw [geom_sum₂_mul]; ring
    rw [e, map_mul, map_mul]
    have hG : (∑ i ∈ Finset.range n, x ^ i * algebraMap Om F c ^ (n - 1 - i)) ∈ V :=
      sum_mem fun i _ => mul_mem (pow_mem hx _) (pow_mem hy _)
    have h1 := (V.valuation_le_one_iff _).2 (hV k)
    have h2 := (V.valuation_le_one_iff _).2 hG
    calc _ ≤ V.valuation (x - algebraMap Om F c) := by
          calc _ ≤ 1 * (1 * V.valuation (x - algebraMap Om F c)) := by gcongr
            _ = _ := by simp
      _ < 1 := h

theorem eq_of_at {f : Om[X]} (C : KCurve Om F f) (V : B.HPlace Om F) (a b : Om)
    (h : C.IsFirstChartPoint V a b) : b ^ 2 = eval a f := by
  have hx : C.x ∈ V.1 := mem_of_small (V.2.1 a) h.1
  have hy : C.y ∈ V.1 := mem_of_small (V.2.1 b) h.2
  rw [← sub_eq_zero]
  apply const_small V
  have e : algebraMap Om F (b ^ 2 - eval a f) =
      (algebraMap Om F b - C.y) * (algebraMap Om F b + C.y) +
        (aeval C.x f - algebraMap Om F (eval a f)) := by
    rw [← C.eq, map_sub, map_pow]; ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ (poly_small V.1 V.2.1 f hx h.1))
  rw [map_mul]
  have h1 : V.1.valuation (algebraMap Om F b + C.y) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.1.add_mem _ _ (V.2.1 b) hy)
  rw [Valuation.map_sub_swap]
  calc _ ≤ V.1.valuation (C.y - algebraMap Om F b) * 1 := by gcongr
    _ < 1 := by simpa using h.2

theorem mem_of_sq_mem (O : ValuationSubring Om) {u : Om} (h : u ^ 2 ∈ O) : u ∈ O := by
  by_contra hu
  have h1 : 1 < O.valuation u := by
    rw [← not_le, O.valuation_le_one_iff]; exact hu
  have h2 : O.valuation (u ^ 2) ≤ 1 := (O.valuation_le_one_iff _).2 h
  rw [map_pow, sq] at h2
  exact absurd h2 (not_le.2 (one_lt_mul'' h1 h1))

theorem eval_mem (O : ValuationSubring Om) (fO : O[X]) {a : Om} (ha : a ∈ O) :
    eval a (fO.map (algebraMap O Om)) ∈ O := by
  have e : eval a (fO.map (algebraMap O Om)) = algebraMap O Om (eval ⟨a, ha⟩ fO) := by
    rw [eval_map, ← eval₂_at_apply]; rfl
  rw [e]; exact (eval ⟨a, ha⟩ fO).2

theorem div_mem (O : ValuationSubring Om) (fO : O[X]) {a : Om} (ha : a ≠ 0) (hi : a⁻¹ ∈ O)
    (N : ℕ) (hN : fO.natDegree ≤ N) :
    eval a (fO.map (algebraMap O Om)) / a ^ N ∈ O := by
  have hd : (fO.map (algebraMap O Om)).natDegree < N + 1 :=
    lt_of_le_of_lt ((natDegree_map_le).trans hN) (Nat.lt_succ_self N)
  rw [eval_eq_sum_range' hd, Finset.sum_div]
  refine sum_mem fun i hi' => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
  have e : (fO.map (algebraMap O Om)).coeff i * a ^ i / a ^ N =
      (fO.map (algebraMap O Om)).coeff i * a⁻¹ ^ (N - i) := by
    have : a ^ N = a ^ i * a ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hiN]
    rw [this, inv_pow]; field_simp
  rw [e, coeff_map]
  exact mul_mem (fO.coeff i).2 (pow_mem hi _)

theorem sameRes_refl (O : ValuationSubring Om) (g : ℕ) (fO : O[X]) (hN : fO.natDegree ≤ 2 * g + 2)
    {a b : Om} (h : b ^ 2 = eval a (fO.map (algebraMap O Om))) : S3SameRes O g a b a b := by
  rcases O.mem_or_inv_mem a with ha | ha
  · left
    have hb : b ∈ O := mem_of_sq_mem O (h ▸ eval_mem O fO ha)
    simp [ha, hb]
  · by_cases ha' : a ∈ O
    · left
      have hb : b ∈ O := mem_of_sq_mem O (h ▸ eval_mem O fO ha')
      simp [ha', hb]
    · right
      have h0 : a ≠ 0 := fun h0 => ha' (h0 ▸ O.zero_mem)
      have hu : b / a ^ (g + 1) ∈ O := by
        apply mem_of_sq_mem O
        have : (b / a ^ (g + 1)) ^ 2 = eval a (fO.map (algebraMap O Om)) / a ^ (2 * g + 2) := by
          rw [div_pow, h, ← pow_mul]; ring_nf
        rw [this]; exact div_mem O fO h0 ha _ hN
      simp [h0, ha, hu]

theorem sameRes_at {L : Type} [Field L] [Algebra L Om] (O : ValuationSubring Om) (g : ℕ) (fO : O[X])
    (fL : L[X]) (hf : fO.map (algebraMap O Om) = fL.map (algebraMap L Om))
    (hN : fO.natDegree ≤ 2 * g + 2) (C : KCurve Om F (fL.map (algebraMap L Om)))
    (V : B.HPlace Om F) (a b : L) (h : C.IsFirstChartPoint V (algebraMap L Om a) (algebraMap L Om b)) :
    S3SameRes O g (algebraMap L Om a) (algebraMap L Om b) (algebraMap L Om a)
      (algebraMap L Om b) :=
  sameRes_refl O g fO hN (by rw [hf]; exact eq_of_at C V _ _ h)

end ConstantPointResidues
end K
end PadicSections

end
