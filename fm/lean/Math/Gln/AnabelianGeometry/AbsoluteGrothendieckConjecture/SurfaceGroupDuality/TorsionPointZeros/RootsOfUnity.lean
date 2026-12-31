import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.PolynomialFactors

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Polynomial

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_eval_le_of_coeffNormBound {r : ℝ} (hr0 : 0 ≤ r) {E : K[X]} (hE : coeffNormsLe r E) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖E.eval x‖ ≤ r := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun j _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖E.coeff j‖ * ‖x‖ ^ j ≤ r * 1 :=
        mul_le_mul (hE j) (pow_le_one₀ (norm_nonneg _) hx) (by positivity) hr0
    _ = r := mul_one r

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₉ (p : ℕ) (hp : p.Prime) (hp1 : ‖(p : K)‖ < 1) (k : ℕ) :
    ∀ ζ : K, ζ ^ p ^ k = 1 → ‖ζ - 1‖ < 1 := by
  induction k with
  | zero =>
    intro ζ h
    rw [pow_zero, pow_one] at h
    rw [h, sub_self, norm_zero]; exact zero_lt_one
  | succ k ih =>
    intro ζ h
    have h1 : ‖ζ ^ p - 1‖ < 1 := ih (ζ ^ p) (by rw [← pow_mul, ← pow_succ']; exact h)
    have hz : ‖ζ‖ = 1 := by
      have h2 : ‖ζ‖ ^ p ^ (k + 1) = 1 := by rw [← norm_pow, h, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).mp h2
    have hx : ‖ζ - 1‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max ζ (-1)
      rw [← sub_eq_add_neg, norm_neg, norm_one, hz, max_self] at this
      exact this
    by_contra hge
    have hx1 : ‖ζ - 1‖ = 1 := le_antisymm hx (not_lt.mp hge)
    obtain ⟨E, hEq, hE⟩ := nr_factor (K := K) hp1.le p hp le_rfl 1 (c := 1) (by simp)
    have key : ζ ^ p - 1 = (ζ - 1) ^ p + E.eval (ζ - 1) := by
      have := congrArg (eval (ζ - 1)) hEq
      simpa using this
    have hEv : ‖E.eval (ζ - 1)‖ < 1 := (norm_eval_le_of_coeffNormBound (norm_nonneg _) hE hx).trans_lt hp1
    have hxp : ‖(ζ - 1) ^ p‖ = 1 := by rw [norm_pow, hx1, one_pow]
    rw [key, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hxp]; exact ne_of_gt hEv), hxp,
      max_eq_left hEv.le] at h1
    exact lt_irrefl _ h1

end

theorem fin_max {α : Type*} (s : Finset α) (g : α → ℝ) (c : ℝ) (hc : c < 1) (h : ∀ x ∈ s, g x < 1) :
    ∃ r : ℝ, r < 1 ∧ c ≤ r ∧ ∀ x ∈ s, g x ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c, hc, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hcr, hs⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨max (g a) r, max_lt (h a (Finset.mem_insert_self _ _)) hr, hcr.trans (le_max_right _ _), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hs x hx).trans (le_max_right _ _)

theorem norm_prime_complexPadic_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
