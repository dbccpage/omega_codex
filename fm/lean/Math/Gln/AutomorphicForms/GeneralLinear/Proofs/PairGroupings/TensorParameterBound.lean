import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingLogDerivSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem analyticAt_of_differentiableOn_re_pos (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ H z :=
  hH.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)

theorem analyticAt_logDeriv_of_re_pos (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (z : ℂ) (hz : 0 < z.re) (hn : H z ≠ 0) :
    AnalyticAt ℂ (logDeriv H) z := by
  have hA := analyticAt_of_differentiableOn_re_pos H hH z hz
  exact hA.deriv.div hA hn

theorem neg_logDeriv_div_sub_one_eq (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (s : ℂ) (hs : 1 < s.re) (hn : H s ≠ 0) :
    -logDeriv (fun s => H s / (s - 1 - ((0 : ℝ) : ℂ) * I) ^ 1) s = nl H 0 1 s := by
  have e : (fun s : ℂ => H s / (s - 1 - ((0 : ℝ) : ℂ) * I) ^ 1) = fun s => H s / (s - 1) := by
    ext z; simp
  have h1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [e, logDeriv_fun_div s hn h1 (analyticAt_of_differentiableOn_re_pos H hH s (by linarith)).differentiableAt (by fun_prop)]
  have : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const]; simp
  rw [this]
  unfold nl
  simp

theorem analyticAt_negLogDeriv (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (s : ℂ) (hs : 1 < s.re) (hn : H s ≠ 0) :
    AnalyticAt ℂ (nl H 0 1) s := by
  have h1 : s - 1 - ((0 : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : AnalyticAt ℂ (fun s : ℂ => s - 1 - ((0 : ℝ) : ℂ) * I) s := by fun_prop
  exact (analyticAt_const.div h2 h1).sub (analyticAt_logDeriv_of_re_pos H hH s (by linarith) hn)

section
variable {k : Type} [Field k] [NumberField k]

theorem powerSum_one_conj_eq_conj (a : Sys k) (p : PlaceExponentPair k) : ps 1 (cj a) p = conj (ps 1 a p) := by
  unfold ps cj
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp

theorem cf_cj_eq_ofReal_norm (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (a : Sys k) (p : PlaceExponentPair k) :
    cf S a (cj a) p = ((‖cf S a (cj a) p‖ : ℝ) : ℂ) := by
  unfold cf lw
  split_ifs with h
  · simp
  · beta_reduce
    rw [powerSum_one_conj_eq_conj, Complex.mul_conj, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (Complex.normSq_nonneg _) (Real.log_nonneg (by linarith [hq p.1]))

theorem weighted_powerSum_tensor_eq_pairCoeff (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) : lw S (ps 1 fun v => ten (a v) (b v)) = cf S a b := by
  unfold cf
  congr 1
  ext p
  unfold ps
  exact hp.powerSumTensor _ _ _

theorem one_lt_primePowerNorm₂ (hq : ∀ v : Pl k, 2 ≤ q v) (p : PlaceExponentPair k) : 1 < Qp p := by
  unfold Qp
  exact one_lt_pow₀ (by linarith [hq p.1]) p.2.ne_zero

theorem small (Θ : CuspFormTheory) (hA : Θ.CuspClosureRules k) (hp : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a b : Sys k) (ha : Θ.Cusp S a) (hb : Θ.Cusp S b) :
    ∃ n, Small S n fun v => ten (a v) (b v) := by
  obtain ⟨n, _, hn⟩ := hA.card S a ha
  obtain ⟨n', _, hn'⟩ := hA.card S b hb
  refine ⟨n * n', fun v hv => ⟨by rw [hp.tensor_card, hn v hv, hn' v hv], ?_⟩⟩
  intro z hz
  unfold ten at hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  have h1 := (hA.uni S a ha v hv).2 x hx
  have h2 := (hA.uni S b hb v hv).2 y hy
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
end

end GeneralLinearForms.Proofs₂.PairGroupingLogDerivSeries
