import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem valuation_lt_one_iff_inv_notMem₉ {K : Type} [Field K] (V : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    V.valuation x < 1 ↔ x⁻¹ ∉ V := by
  have h0 : 0 < V.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]

theorem valuation_comap_lt_one_iff₁₅ {K L : Type} [Field K] [Field L] (φ : L →+* K) (V : ValuationSubring K)
    (W : ValuationSubring L) (hW : W = V.comap φ) (x : L) :
    W.valuation x < 1 ↔ V.valuation (φ x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  have hφ : φ x ≠ 0 := (map_ne_zero φ).2 hx
  rw [valuation_lt_one_iff_inv_notMem₉ W hx, valuation_lt_one_iff_inv_notMem₉ V hφ, ← map_inv₀, hW, ValuationSubring.mem_comap]

theorem valuation_mul_sub_mul_lt_one {K : Type} [Field K] (V : ValuationSubring K) {a b c d : K}
    (ha : a ∈ V) (hd : d ∈ V) (h1 : V.valuation (a - c) < 1) (h2 : V.valuation (b - d) < 1) :
    V.valuation (a * b - c * d) < 1 := by
  have he : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [he]
  refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ha)).trans_lt h2
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hd)).trans_lt h1

def CongruentModMaximalIdeal {K : Type} [Field K] (V : ValuationSubring K) (a c : K) : Prop :=
  a ∈ V ∧ c ∈ V ∧ V.valuation (a - c) < 1

theorem congruentModMaximalIdeal_mul {K : Type} [Field K] {V : ValuationSubring K} {a b c d : K}
    (h1 : CongruentModMaximalIdeal V a c) (h2 : CongruentModMaximalIdeal V b d) : CongruentModMaximalIdeal V (a * b) (c * d) :=
  ⟨V.mul_mem _ _ h1.1 h2.1, V.mul_mem _ _ h1.2.1 h2.2.1, valuation_mul_sub_mul_lt_one V h1.1 h2.2.1 h1.2.2 h2.2.2⟩

theorem congruentModMaximalIdeal_pow {K : Type} [Field K] {V : ValuationSubring K} {a c : K}
    (h : CongruentModMaximalIdeal V a c) (m : ℕ) : CongruentModMaximalIdeal V (a ^ m) (c ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact ⟨V.one_mem, V.one_mem, by simp⟩
  | succ m ih => rw [pow_succ, pow_succ]; exact congruentModMaximalIdeal_mul ih h

theorem congruentModMaximalIdeal_prod {K ι : Type} [Field K] {V : ValuationSubring K} (s : Finset ι) (f g : ι → K)
    (h : ∀ i ∈ s, CongruentModMaximalIdeal V (f i) (g i)) : CongruentModMaximalIdeal V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨V.one_mem, V.one_mem, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact congruentModMaximalIdeal_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_sum_lt_one {K ι : Type} [Field K] (V : ValuationSubring K) (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, V.valuation (f i) < 1) : V.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem valuation_eval_sub_eval_lt_one₂ {K σ : Type} [Field K] (V : ValuationSubring K) (h : MvPolynomial σ K)
    (hc : ∀ c ∈ h.coeffs, c ∈ V) (x y : σ → K) (hxy : ∀ i, CongruentModMaximalIdeal V (x i) (y i)) :
    V.valuation (MvPolynomial.eval x h - MvPolynomial.eval y h) < 1 := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
  refine valuation_sum_lt_one V _ _ fun d hd => ?_
  rw [← mul_sub, map_mul]
  have hcd : h.coeff d ∈ V := hc _ (MvPolynomial.coeff_mem_coeffs d (MvPolynomial.mem_support_iff.1 hd))
  have hP := congruentModMaximalIdeal_prod (V := V) d.support (fun i => x i ^ d i) (fun i => y i ^ d i)
    (fun i _ => congruentModMaximalIdeal_pow (hxy i) (d i))
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hcd)).trans_lt hP.2.2

end G
end PadicSections
end
