import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.RootBounds

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open Filter Topology

noncomputable section
variable {Ω : Type} [NormedField Ω]

theorem lm_root_conv [IsAlgClosed Ω] {U : Ultrafilter ℕ} {Qt : ℕ → Polynomial Ω} {Q : Polynomial Ω} {d : ℕ}
    (hQt : ∀ᶠ t in (U : Filter ℕ), (Qt t).natDegree ≤ d + 1) (hQ : Q.natDegree ≤ d + 1)
    (hco : ∀ k, Tendsto (fun t => (Qt t).coeff k) (U : Filter ℕ) (𝓝 (Q.coeff k))) (hlead : Q.coeff (d + 1) ≠ 0)
    {r : ℕ → Ω} (hr : ∀ᶠ t in (U : Filter ℕ), (Qt t).eval (r t) = 0) :
    ∃ ρ, Q.eval ρ = 0 ∧ Tendsto r (U : Filter ℕ) (𝓝 ρ) := by
  classical
  obtain ⟨R, hR1, hR⟩ := lm_root_bound hQt hco hlead hr
  have hsmall : Tendsto (fun t => Q.eval (r t)) (U : Filter ℕ) (𝓝 0) := by
    have hb : Tendsto (fun t => ∑ k ∈ Finset.range (d + 2), ‖Q.coeff k - (Qt t).coeff k‖ * R ^ k)
        (U : Filter ℕ) (𝓝 0) := by
      have : (0 : ℝ) = ∑ k ∈ Finset.range (d + 2), ‖Q.coeff k - Q.coeff k‖ * R ^ k := by simp
      rw [this]
      exact tendsto_finsetSum _ fun k _ => ((tendsto_const_nhds.sub (hco k)).norm).mul tendsto_const_nhds
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hR, hr, hQt] with t h1 h2 h3
    have e : Q.eval (r t) = Q.eval (r t) - (Qt t).eval (r t) := by rw [h2, sub_zero]
    rw [e, Polynomial.eval_eq_sum_range' (n := d + 2) (by omega) (r t),
      Polynomial.eval_eq_sum_range' (n := d + 2) (by omega) (r t), ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← sub_mul, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 k) (norm_nonneg _)
  by_contra hno
  push Not at hno
  have hQ0 : Q ≠ 0 := fun h => hlead (by rw [h, Polynomial.coeff_zero])
  have hex : ∀ ρ : Ω, ∃ ε : ℝ, 0 < ε ∧ (ρ ∈ Q.roots → ∀ᶠ t in (U : Filter ℕ), ε ≤ ‖r t - ρ‖) := by
    intro ρ
    by_cases hρ : ρ ∈ Q.roots
    · have hnt := hno ρ ((Polynomial.mem_roots hQ0).mp hρ)
      have key : ∃ ε > 0, ¬ ∀ᶠ t in (U : Filter ℕ), dist (r t) ρ < ε := by
        by_contra hk; push Not at hk; exact hnt (Metric.tendsto_nhds.mpr hk)
      obtain ⟨ε, hε, hf⟩ := key
      refine ⟨ε, hε, fun _ => ?_⟩
      exact (Ultrafilter.eventually_not.mpr hf).mono fun t ht => by rw [← dist_eq_norm]; exact not_lt.mp ht
    · exact ⟨1, one_pos, fun h => absurd h hρ⟩
  choose ε hε hεe using hex
  have hall : ∀ᶠ t in (U : Filter ℕ), ∀ ρ ∈ Q.roots.toFinset, ε ρ ≤ ‖r t - ρ‖ := by
    rw [Filter.eventually_all_finset]; intro ρ hρ; exact hεe ρ (Multiset.mem_toFinset.mp hρ)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have hev : ∀ x, Q.eval x = Q.leadingCoeff * (Q.roots.map (fun ρ => x - ρ)).prod := by
    intro x
    conv_lhs => rw [← hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2; exact Multiset.map_congr rfl fun ρ _ => by simp
  have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  have hlow : ∀ᶠ t in (U : Filter ℕ), ‖Q.leadingCoeff‖ * (Q.roots.map ε).prod ≤ ‖Q.eval (r t)‖ ∧
      0 < (Q.roots.map ε).prod := by
    filter_upwards [hall] with t ht
    have := prod_le_norm_prod_sub Q.roots ε hε (r t) (fun ρ hρ => ht ρ (Multiset.mem_toFinset.mpr hρ))
    rw [hev, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left this.2 (norm_nonneg _), this.1⟩
  obtain ⟨t, ht⟩ := hlow.exists
  have hpos : 0 < ‖Q.leadingCoeff‖ * (Q.roots.map ε).prod := mul_pos hlc ht.2
  have h3 := (hsmall.norm).eventually (gt_mem_nhds (show ‖(0 : Ω)‖ < _ by rw [norm_zero]; exact hpos))
  obtain ⟨t', h4, h5⟩ := (hlow.and h3).exists
  linarith [h4.1]

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
