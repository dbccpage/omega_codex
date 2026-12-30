import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AddLValEmbA

open Polynomial
open scoped Classical

variable {k0 K : Type} [Field k0] [Field K] [Algebra k0 K]

private lemma vC_le (t : K) : RatFunc.inftyValuation K (RatFunc.C t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht]

private lemma vAlg_le (K : Type) [Field K] [Algebra k0 K] (c : k0) :
    RatFunc.inftyValuation K (algebraMap k0 (RatFunc K) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k0 K (RatFunc K), RatFunc.algebraMap_eq_C]
  exact vC_le _

private lemma pow_sub_lt {a b : RatFunc K} (ha : RatFunc.inftyValuation K a ≤ 1)
    (hb : RatFunc.inftyValuation K b ≤ 1) (hab : RatFunc.inftyValuation K (a - b) < 1) :
    ∀ n : ℕ, RatFunc.inftyValuation K (a ^ n - b ^ n) < 1
  | 0 => by simp
  | n + 1 => by
    have h1 : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [h1]
    apply Valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) (pow_sub_lt ha hb hab n)
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hb)) hab

private lemma aeval_sub_lt {a b : RatFunc K} (ha : RatFunc.inftyValuation K a ≤ 1)
    (hb : RatFunc.inftyValuation K b ≤ 1) (hab : RatFunc.inftyValuation K (a - b) < 1)
    (s : k0[X]) : RatFunc.inftyValuation K (aeval a s - aeval b s) < 1 := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ hp hq
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (vAlg_le K c)) (pow_sub_lt ha hb hab n)

private lemma one_lt_inftyValuation_X : 1 < RatFunc.inftyValuation K RatFunc.X := by
  rw [RatFunc.inftyValuation.X]
  exact compareOfLessAndEq_eq_lt.mp rfl

private lemma inftyValuation_inv_X_lt_one : RatFunc.inftyValuation K (RatFunc.X⁻¹) < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ one_lt_inftyValuation_X

variable (u w c d : K)

abbrev x0 : RatFunc K := RatFunc.C u * ((RatFunc.X - RatFunc.C c) / RatFunc.X)

abbrev x1 : RatFunc K := RatFunc.C w * (RatFunc.X - RatFunc.C d)

private lemma x0_sub : RatFunc.inftyValuation K (x0 u c - RatFunc.C u) < 1 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have : x0 u c - RatFunc.C u = -(RatFunc.C u * RatFunc.C c) * RatFunc.X⁻¹ := by
    simp only [x0]; field_simp; ring
  rw [this, map_mul, Valuation.map_neg]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) inftyValuation_inv_X_lt_one
  rw [← map_mul]; exact vC_le _

private lemma x0_le : RatFunc.inftyValuation K (x0 u c) ≤ 1 := by
  have : x0 u c = (x0 u c - RatFunc.C u) + RatFunc.C u := by ring
  rw [this]
  exact Valuation.map_add_le _ (x0_sub u c).le (vC_le u)

private lemma aeval_C (s : k0[X]) :
    aeval (RatFunc.C u) s = RatFunc.C (aeval u s) := by
  rw [← RatFunc.algebraMap_eq_C, aeval_algebraMap_apply]

private lemma aeval_x0_sub (s : k0[X]) :
    RatFunc.inftyValuation K (aeval (x0 u c) s - RatFunc.C (aeval u s)) < 1 := by
  rw [← aeval_C]
  exact aeval_sub_lt (x0_le u c) (vC_le u) (x0_sub u c) s

private lemma aeval_x0_le (s : k0[X]) : RatFunc.inftyValuation K (aeval (x0 u c) s) ≤ 1 := by
  have : aeval (x0 u c) s = (aeval (x0 u c) s - RatFunc.C (aeval u s)) + RatFunc.C (aeval u s) := by
    ring
  rw [this]
  exact Valuation.map_add_le _ (aeval_x0_sub u c s).le (vC_le _)

private lemma aeval_x0_eq (hu : Transcendental k0 u) (s : k0[X]) (hs : s ≠ 0) :
    RatFunc.inftyValuation K (aeval (x0 u c) s) = 1 := by
  have h0 : aeval u s ≠ 0 := fun h => hu ⟨s, hs, h⟩
  have h1 : RatFunc.inftyValuation K (RatFunc.C (aeval u s)) = 1 := by simp [h0]
  rw [← h1]
  apply Valuation.map_eq_of_sub_lt
  rw [h1]; exact aeval_x0_sub u c s

private lemma x0_tr (hu : Transcendental k0 u) : Transcendental k0 (x0 u c) := by
  rintro ⟨s, hs, h⟩
  have := aeval_x0_eq u c hu s hs
  rw [h, map_zero] at this
  exact zero_ne_one this

private lemma x1_v (hw : w ≠ 0) : RatFunc.inftyValuation K (x1 w d) = RatFunc.inftyValuation K RatFunc.X := by
  simp only [x1]
  rw [map_mul, RatFunc.inftyValuation.C K hw, one_mul]
  exact Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (vC_le d) one_lt_inftyValuation_X)

private lemma x1_tr (hu : Transcendental k0 u) (hw : w ≠ 0) :
    Transcendental (Algebra.adjoin k0 {x0 u c}) (x1 w d) := by
  rintro ⟨P, hP, hP0⟩
  set v := RatFunc.inftyValuation K
  have hcoef : ∀ y : Algebra.adjoin k0 {x0 u c}, ∃ s : k0[X], aeval (x0 u c) s = (y : RatFunc K) := by
    intro y
    have : (y : RatFunc K) ∈ (aeval (x0 u c) : k0[X] →ₐ[k0] RatFunc K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs⟩
  have hle : ∀ y : Algebra.adjoin k0 {x0 u c}, v (y : RatFunc K) ≤ 1 := by
    intro y; obtain ⟨s, hs⟩ := hcoef y; rw [← hs]; exact aeval_x0_le u c s
  have hlead : v (P.leadingCoeff : RatFunc K) = 1 := by
    obtain ⟨s, hs⟩ := hcoef P.leadingCoeff
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [map_zero] at hs
      exact (leadingCoeff_ne_zero.mpr hP) (Subtype.ext hs.symm)
    rw [← hs]; exact aeval_x0_eq u c hu s hs0
  have h1 : 1 < v (x1 w d) := by rw [x1_v w d hw]; exact one_lt_inftyValuation_X
  set N := P.natDegree
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hP0
  have hterm : ∀ i, v (P.coeff i • x1 w d ^ i) ≤ v (x1 w d) ^ i := by
    intro i
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_of_le_one_left' (hle _)
  have hlow : v (∑ i ∈ Finset.range N, P.coeff i • x1 w d ^ i) < v (x1 w d) ^ N := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h1)))
    intro i hi
    exact lt_of_le_of_lt (hterm i) (pow_lt_pow_right₀ h1 (Finset.mem_range.mp hi))
  have htop : v (P.coeff N • x1 w d ^ N) = v (x1 w d) ^ N := by
    rw [Algebra.smul_def, map_mul, map_pow]
    have : v (algebraMap (Algebra.adjoin k0 {x0 u c}) (RatFunc K) (P.coeff N)) = 1 := hlead
    rw [this, one_mul]
  have := Valuation.map_add_eq_of_lt_right v (htop ▸ hlow)
  rw [hP0, map_zero, htop] at this
  exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h1)) this.symm

theorem indep (hu : Transcendental k0 u) (hw : w ≠ 0) :
    AlgebraicIndependent k0 (fun o : Option Unit => o.elim (x1 w d) (fun _ => x0 u c)) := by
  rw [AlgebraicIndependent.option_iff]
  refine ⟨algebraicIndependent_unique_type_iff.mpr (x0_tr u c hu), ?_⟩
  rw [Set.range_const]
  exact x1_tr u w c d hu hw

end AddLValEmbA
end G
end PadicSections
