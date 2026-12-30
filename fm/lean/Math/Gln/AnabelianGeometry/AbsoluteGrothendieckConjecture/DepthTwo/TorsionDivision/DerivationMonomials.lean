import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DerivationEvaluation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem evalCpPowerSeries_X {h : ℕ} (i : Fin h) (z : Fin h → ℂ_[p]) :
    evalCpPowerSeries p z (X i) = z i := by
  classical
  unfold evalCpPowerSeries
  rw [tsum_eq_single (Finsupp.single i 1) fun M hM => by rw [coeff_X, if_neg hM, zero_mul]]
  rw [coeff_X, if_pos rfl, one_mul,
    Finset.prod_eq_single i (fun m _ hm => by simp [Ne.symm hm])
      (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem evalCpPowerSeries_partialDeriv {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin h) ℂ_[p]) (z : Fin h → ℂ_[p]) :
    evalCpPowerSeries p z (powerSeriesPartialDeriv i f) = ∑' M : Fin h →₀ ℕ, coeff M f *
      ((M i : ℂ_[p]) * ∏ m, z m ^ (M - Finsupp.single i 1 : Fin h →₀ ℕ) m) := by
  unfold evalCpPowerSeries powerSeriesPartialDeriv
  simp only [coeff_pderiv]
  set F : (Fin h →₀ ℕ) → ℂ_[p] := fun M => coeff M f *
      ((M i : ℂ_[p]) * ∏ m, z m ^ (M - Finsupp.single i 1 : Fin h →₀ ℕ) m)
  have hs : Function.support F ⊆ Set.range (· + Finsupp.single i 1) := by
    intro M hM
    have h0 : M i ≠ 0 := by
      intro h0; apply hM; simp [F, h0]
    exact ⟨M - Finsupp.single i 1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))⟩
  rw [← (add_left_injective (Finsupp.single i 1)).tsum_eq hs]
  refine tsum_congr fun t => ?_
  simp only [F, add_tsub_cancel_right, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  push_cast
  ring

theorem eval_invariantDerivation_eq_tsum {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin h) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) {z : Fin h → ℂ_[p]} (hz : ∀ m, ‖z m‖ ≤ ρ) :
    evalCpPowerSeries p z (invariantDerivationPadicComplex p i f) = ∑' M : Fin h →₀ ℕ, coeff M f *
      ((1 + z i) * ((M i : ℂ_[p]) * ∏ m, z m ^ (M - Finsupp.single i 1 : Fin h →₀ ℕ) m)) := by
  have h1 : (1 + X i : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h ρ :=
    add_mem (one_mem _) (tate_X p ρ i)
  rw [invariantDerivationPadicComplex, evalCpPowerSeries_mul p hz h1 (tate_d p hρ i hf),
    evalCpPowerSeries_add p hz (one_mem _) (tate_X p ρ i), evalCpPowerSeries_one, evalCpPowerSeries_X, evalCpPowerSeries_partialDeriv,
    ← tsum_mul_left]
  exact tsum_congr fun M => by ring

open Polynomial in
theorem invariantDerivationPadicComplex_mono {N : ℕ} (hN : 0 < N) {t : ℂ_[p]} (ht : (1 + t) ^ N = 1) (j : ℕ) :
    (1 + t) * ((j : ℂ_[p]) * t ^ (j - 1)) =
      (N : ℂ_[p]) * (monomialDivQuotRem p N j).1.eval t + (1 + t) * (derivative (monomialDivQuotRem p N j).2).eval t := by
  have hd := congrArg (fun P => (derivative P).eval t) (monomialDivQuotRem_eq p N j)
  simp only [derivative_add, derivative_mul, onePlusXPowSubOne, derivative_sub,
    derivative_pow, derivative_X, derivative_one, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    eval_sub, eval_one, add_zero, mul_one, sub_zero] at hd
  have ht' : (t + 1) ^ N = 1 := by rw [add_comm]; exact ht
  have hN1 : (1 + t) * (t + 1) ^ (N - 1) = 1 := by
    rw [add_comm 1 t, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hN), ht']
  rw [hd, ht', sub_self, zero_mul, add_zero]
  linear_combination ((N : ℂ_[p]) * eval t (monomialDivQuotRem p N j).1) * hN1

open Polynomial in
theorem pow_eq_eval_monomialDivQuotRem_snd {N : ℕ} {t : ℂ_[p]} (ht : (1 + t) ^ N = 1) (j : ℕ) :
    t ^ j = (monomialDivQuotRem p N j).2.eval t := by
  have hd := congrArg (fun P => P.eval t) (monomialDivQuotRem_eq p N j)
  simp only [eval_pow, eval_X, eval_add, eval_mul, onePlusXPowSubOne, eval_sub, eval_one] at hd
  rw [hd, add_comm t 1, ht, sub_self, zero_mul, zero_add]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
