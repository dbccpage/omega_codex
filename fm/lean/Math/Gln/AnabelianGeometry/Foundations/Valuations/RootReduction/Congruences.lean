import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ConstantLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.ConstantsRing

noncomputable section

namespace PadicSections
namespace G
namespace RootReductionIntegrality

open Polynomial

variable {E : Type} [Field E] (W : ValuationSubring E)

theorem mem_of_integral {a : E} (h : IsIntegral W a) : a ∈ W := by
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).mp h
  rw [← hy]; exact y.2

theorem lift_of (F : E[X]) (hc : ∀ k, F.coeff k ∈ W) : F ∈ Polynomial.lifts (algebraMap W E) := by
  rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩

theorem root_mem (F : E[X]) (hF : F.Monic) (hc : ∀ k, F.coeff k ∈ W) {a : E}
    (ha : F.eval a = 0) : a ∈ W := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (lift_of W F hc) hF
  apply mem_of_integral W
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, ha]

theorem val_le (a : E) (ha : a ∈ W) : W.valuation a ≤ 1 := (W.valuation_le_one_iff a).2 ha

theorem mem_of_lt {a : E} (h : W.valuation a < 1) : a ∈ W := (W.valuation_le_one_iff a).1 h.le

theorem cl_add {a b c d : E} (h1 : W.valuation (a - b) < 1) (h2 : W.valuation (c - d) < 1) :
    W.valuation ((a + c) - (b + d)) < 1 := by
  have e : (a + c) - (b + d) = (a - b) + (c - d) := by ring
  rw [e]; exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt h1 h2)

theorem cl_trans {a b c : E} (h1 : W.valuation (a - b) < 1) (h2 : W.valuation (b - c) < 1) :
    W.valuation (a - c) < 1 := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]; exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt h1 h2)

theorem cl_symm {a b : E} (h : W.valuation (a - b) < 1) : W.valuation (b - a) < 1 := by
  rw [← neg_sub, Valuation.map_neg]; exact h

theorem cl_mul {a b c d : E} (ha : a ∈ W) (hd : d ∈ W) (h1 : W.valuation (a - b) < 1)
    (h2 : W.valuation (c - d) < 1) : W.valuation (a * c - b * d) < 1 := by
  have e : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [e]
  refine lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le W a ha)) h2
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_le W d hd)) h1

theorem cl_pow {a b : E} (ha : a ∈ W) (hb : b ∈ W) (h : W.valuation (a - b) < 1) :
    ∀ k : ℕ, W.valuation (a ^ k - b ^ k) < 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact cl_mul W (pow_mem ha k) hb (cl_pow ha hb h k) h

theorem cl_sum {ι : Type} (s : Finset ι) (f g : ι → E)
    (h : ∀ i ∈ s, W.valuation (f i - g i) < 1) :
    W.valuation ((∑ i ∈ s, f i) - ∑ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact cl_add W (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eval_mem (P : E[X]) (hP : ∀ k, P.coeff k ∈ W) {a : E} (ha : a ∈ W) : P.eval a ∈ W := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem ha i)

theorem cl_eval (P Q : E[X]) (hP : ∀ k, P.coeff k ∈ W)
    (hPQ : ∀ k, W.valuation (P.coeff k - Q.coeff k) < 1) {a b : E} (ha : a ∈ W) (hb : b ∈ W)
    (hab : W.valuation (a - b) < 1) : W.valuation (P.eval a - Q.eval b) < 1 := by
  have h1 : P.natDegree < P.natDegree + Q.natDegree + 1 := by omega
  have h2 : Q.natDegree < P.natDegree + Q.natDegree + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' h1, Polynomial.eval_eq_sum_range' h2]
  exact cl_sum W _ _ _ fun i _ => cl_mul W (hP i) (pow_mem hb i) (hPQ i) (cl_pow W ha hb hab i)

end RootReductionIntegrality
end G
end PadicSections

end
