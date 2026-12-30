import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem ht_norm_p : ‖((p : ℕ) : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have e : ((p : ℕ) : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) := by simp
  rw [e, norm_algebraMap']
  exact Padic.norm_p

theorem ht_single_nat {h : ℕ} (k : Fin h) (m : ℕ) :
    (Pi.single k ((m : ℕ) : ℤ_[p]) : Fin h → ℤ_[p]) = m • Pi.single k (1 : ℤ_[p]) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

theorem ht_nat_vec {h : ℕ} (D : (Fin h → ℤ_[p]) →+ ℂ_[p]) (h1 : ∀ k, D (Pi.single k 1) = 0)
    (m : Fin h → ℕ) : D (fun k => ((m k : ℕ) : ℤ_[p])) = 0 := by
  rw [← Finset.univ_sum_single (fun k => ((m k : ℕ) : ℤ_[p])), map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ht_single_nat, map_nsmul, h1, smul_zero]

theorem ht_lin_zero {h : ℕ} (D : (Fin h → ℤ_[p]) →+ ℂ_[p]) (h1 : ∀ k, D (Pi.single k 1) = 0)
    (M : ℝ) (hM : ∀ b, ‖D b‖ ≤ M) : D = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key : ∀ n : ℕ, ‖D b‖ ≤ (p : ℝ)⁻¹ ^ n * M := by
    intro n
    have hc : ∀ k, ∃ c : ℤ_[p], b k - (PadicInt.appr (b k) n : ℤ_[p]) = (p : ℤ_[p]) ^ n * c :=
      fun k => Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (b k))
    choose c hc using hc
    have hb : b = (fun k => ((PadicInt.appr (b k) n : ℕ) : ℤ_[p])) + (p ^ n : ℕ) • c := by
      funext k
      have := hc k
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      linear_combination this
    rw [hb, map_add, ht_nat_vec D h1, zero_add, map_nsmul, nsmul_eq_mul, norm_mul, Nat.cast_pow,
      norm_pow, ht_norm_p]
    exact mul_le_mul_of_nonneg_left (hM c) (pow_nonneg (inv_nonneg.mpr (by positivity)) n)
  have hlim : Filter.Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n * M) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ p))
      (inv_lt_one_of_one_lt₀ hp1)
    simpa using this.mul_const M
  have h0 : ‖D b‖ ≤ 0 := ge_of_tendsto' hlim key
  simpa using le_antisymm h0 (norm_nonneg _)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
