import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.UltrafilterLimits

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open Filter Topology Polynomial

noncomputable section
variable {Ω : Type} [NormedField Ω]

theorem prod_le_norm_prod_sub (s : Multiset Ω) (ε : Ω → ℝ) (hε : ∀ ρ, 0 < ε ρ) (x : Ω) (h : ∀ ρ ∈ s, ε ρ ≤ ‖x - ρ‖) :
    0 < (s.map ε).prod ∧ (s.map ε).prod ≤ ‖(s.map (fun ρ => x - ρ)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact ⟨mul_pos (hε a) ih'.1, mul_le_mul (h a (Multiset.mem_cons_self a s)) ih'.2 ih'.1.le (norm_nonneg _)⟩

theorem lm_root_bound {U : Ultrafilter ℕ} {Qt : ℕ → Polynomial Ω} {Q : Polynomial Ω} {d : ℕ}
    (hQt : ∀ᶠ t in (U : Filter ℕ), (Qt t).natDegree ≤ d + 1)
    (hco : ∀ k, Tendsto (fun t => (Qt t).coeff k) (U : Filter ℕ) (𝓝 (Q.coeff k))) (hlead : Q.coeff (d + 1) ≠ 0)
    {r : ℕ → Ω} (hr : ∀ᶠ t in (U : Filter ℕ), (Qt t).eval (r t) = 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ t in (U : Filter ℕ), ‖r t‖ ≤ R := by
  set L := ‖Q.coeff (d + 1)‖ with hL
  have hL0 : 0 < L := norm_pos_iff.mpr hlead
  set A := ∑ k ∈ Finset.range (d + 1), (‖Q.coeff k‖ + 1) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => by positivity
  refine ⟨max 1 (2 * A / L + 1), le_max_left _ _, ?_⟩
  have h1 : ∀ᶠ t in (U : Filter ℕ), L / 2 ≤ ‖(Qt t).coeff (d + 1)‖ := by
    have := ((hco (d + 1)).norm).eventually (lt_mem_nhds (show L / 2 < L by linarith))
    exact this.mono fun t ht => ht.le
  have h2 : ∀ᶠ t in (U : Filter ℕ), ∀ k ∈ Finset.range (d + 1), ‖(Qt t).coeff k‖ ≤ ‖Q.coeff k‖ + 1 := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact (((hco k).norm).eventually (gt_mem_nhds (show ‖Q.coeff k‖ < ‖Q.coeff k‖ + 1 by linarith))).mono
      fun t ht => ht.le
  filter_upwards [h1, h2, hQt, hr] with t ht1 ht2 ht3 ht4
  by_contra norms_le_uniformBound
  push Not at norms_le_uniformBound
  have hr1 : 1 ≤ ‖r t‖ := (le_max_left _ _).trans norms_le_uniformBound.le
  have hr2 : 2 * A / L + 1 < ‖r t‖ := (le_max_right _ _).trans_lt norms_le_uniformBound
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ht3), Finset.sum_range_succ] at ht4
  have hlow : ‖∑ k ∈ Finset.range (d + 1), (Qt t).coeff k * r t ^ k‖ ≤ A * ‖r t‖ ^ d := by
    refine (norm_sum_le _ _).trans ?_
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (ht2 k hk) (pow_le_pow_right₀ hr1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (by positivity) (by positivity)
  have htop : ‖(Qt t).coeff (d + 1) * r t ^ (d + 1)‖ = ‖∑ k ∈ Finset.range (d + 1), (Qt t).coeff k * r t ^ k‖ := by
    rw [eq_neg_of_add_eq_zero_left ht4, norm_neg]
  rw [norm_mul, norm_pow, pow_succ] at htop
  have hpow : 0 < ‖r t‖ ^ d := by positivity
  have : L / 2 * (‖r t‖ ^ d * ‖r t‖) ≤ A * ‖r t‖ ^ d := by
    calc L / 2 * (‖r t‖ ^ d * ‖r t‖) ≤ ‖(Qt t).coeff (d + 1)‖ * (‖r t‖ ^ d * ‖r t‖) :=
          mul_le_mul_of_nonneg_right ht1 (by positivity)
      _ = _ := htop
      _ ≤ _ := hlow
  have h5 : L / 2 * ‖r t‖ ≤ A := by
    have := this; rw [← mul_assoc, mul_comm (L / 2 * _) _] at this
    nlinarith
  have h6 : 2 * A / L * (L / 2) = A := by field_simp
  nlinarith

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
