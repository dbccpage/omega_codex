import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
open AbsoluteGrothendieck.ConfigurationProductFibres Finset
noncomputable section

variable {e : ℕ} {Y ι : Type} [Fintype Y] [Fintype ι]

def clusterWeight (I : ι → Finset Y) (a : ι → ℝ) (k : ι) : ℝ :=
  a k * (I k).card * (1 - ((I k).card : ℝ) / Fintype.card Y)

def colourPointWeight [DecidableEq Y] (col : ι → Fin e) (I : ι → Finset Y) (a : ι → ℝ) (s : Fin e) (y : Y) : ℝ :=
  ∑ k, if col k = s ∧ y ∈ I k then clusterWeight I a k else 0

theorem sum_ite_eq_sum_colour_fibres (col : ι → Fin e) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    ∑ k, (if P k then f k else 0) = ∑ s, ∑ k, (if col k = s ∧ P k then f k else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : P k <;> simp [h]

theorem sum_indicator_sub_inv_card_eq_zero [DecidableEq Y] (hY : 0 < Fintype.card Y) (y0 : Y) :
    ∑ y, ((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y) = 0 := by
  have : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [Finset.card_univ, this]

theorem sum_finset_indicator_sub_inv_card [DecidableEq Y] (J : Finset Y) (y0 : Y) :
    ∑ y ∈ J, ((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y) =
      (if y0 ∈ J then 1 else 0) - J.card / Fintype.card Y := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [div_eq_mul_inv]

theorem one_le_hh {n : ℕ} (hn : 4 ≤ n) : 1 ≤ hh n := by
  unfold hh
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ ((n:ℝ) - 2) / 2 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have := Real.log_nonneg h1
  linarith

theorem cluster_term_indicator_estimate (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (hABC : C → A → B)
    (a P u c : ℝ) (ha : 0 ≤ a) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hu : u * c = P) :
    (if C ∧ A then a * (1 - P) ^ 2 else 0) ≤
      a * (((if A then 1 else 0) - P) * ((if B then 1 else 0) - P)) +
        u * (((if A then a * c * (1 - P) else 0) - (if C ∧ A then a * c * (1 - P) else 0)) +
          (if B then a * c * (1 - P) else 0)) := by
  have hw : u * (a * c * (1 - P)) = a * P * (1 - P) := by rw [← hu]; ring
  have h1 := mul_nonneg ha (mul_nonneg hP0 (sub_nonneg.2 hP1))
  have h2 := mul_nonneg ha (mul_self_nonneg P)
  have h3 := mul_nonneg ha (mul_self_nonneg (1 - P))
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C
  · simp only [hA, hB, hC, and_self, if_true]; nlinarith
  · simp only [hA, hB, hC, and_true, if_true, if_false]; nlinarith
  · exact absurd (hABC hC hA) hB
  · simp only [hA, hB, hC, and_true, if_true, if_false]; nlinarith
  all_goals simp only [hA, hB, hC, and_true, and_false, if_true, if_false]; nlinarith

theorem cluster_term_indicator_sq_le (A : Prop) [Decidable A] (a P u c : ℝ) (ha : 0 ≤ a)
    (hP1 : P ≤ 1 / 2) (hu : u * c = P) :
    a * (((if A then 1 else 0) - P) * ((if A then 1 else 0) - P)) ≤
      (if A then a * (1 - P) ^ 2 else 0) + 2 * (u * u) * (c * (a * c * (1 - P))) := by
  have hw : 2 * (u * u) * (c * (a * c * (1 - P))) = 2 * a * P ^ 2 * (1 - P) := by rw [← hu]; ring
  have h1 := mul_nonneg (mul_nonneg ha (sq_nonneg P)) (by linarith : (0:ℝ) ≤ 1 - 2 * P)
  have h2 := mul_nonneg (mul_nonneg ha (sq_nonneg P)) (by linarith : (0:ℝ) ≤ 1 - P)
  by_cases hA : A
  · simp only [hA, if_true]; nlinarith
  · simp only [hA, if_false]; nlinarith

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
