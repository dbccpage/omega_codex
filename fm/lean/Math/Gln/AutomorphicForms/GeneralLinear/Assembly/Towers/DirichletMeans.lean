import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeanWeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

theorem norm_sum_le_card_of_norm_eq_one₂ (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖s.sum‖ ≤ s.card := by
  refine (norm_multiset_sum_le s).trans ?_
  have := Multiset.sum_le_card_nsmul (s.map fun z => ‖z‖) 1 fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact (h z hz).le
  simpa using this

theorem dirichletMeanRulesImplication_holds : DirichletMeanRulesImplication := by
  intro hc k _ _
  refine ⟨?_, fun φ ψ c d => hasDirichletMean_add, ?_, ?_, ?_, fun φ ψ c => hasDirichletMean_congr_cofinite, ?_, ?_, ?_, bounded_of_eventually_norm_le, ?_⟩
  · have := (s_TraceMeans_St_mean k ∅).2 _ _ (hc k).one (hc k).one (by simp [ch])
    simpa [ch, EqOff, HasDirichletMean₂] using this
  · intro ι s φ c h
    suffices Bd (∑ i ∈ s, φ i) ∧ HasDirichletMean₂ (∑ i ∈ s, φ i) (∑ i ∈ s, c i) from this.2
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨0, by simp⟩, hasDirichletMean_zero_of_eventually_zero (by simp)⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have a := h i (by simp)
      have b := ih fun j hj => h j (by simp [hj])
      exact ⟨bounded_add_of_bounded a.1 b.1, hasDirichletMean_add a.1 b.1 a.2 b.2⟩
  · intro φ c a m
    refine (Tendsto.const_mul a m).congr fun σ => ?_
    rw [mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, mul_left_comm, ← tsum_mul_left (a := a)]
    simp only [mul_assoc]
  · intro φ c m
    refine ((Complex.continuous_conj.tendsto c).comp m).congr fun σ => ?_
    simp only [Function.comp, mean_eq_tsum_dirichletMeanWeight, map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  · intro S φ c h m
    have e : φ =ᶠ[cofinite] fun v => if v ∈ S then 0 else φ v := S.eventually_cofinite_notMem.mono fun v hv => by simp [hv]
    refine hasDirichletMean_congr_cofinite (bounded_congr_cofinite h e) e.symm (m.congr fun σ => ?_)
    simp only [mean, Finset.notMem_empty, if_false, ite_mul, zero_mul]
  · intro φ ψ c d h h' e m m'
    have e' : φ =ᶠ[cofinite] fun v => if (φ v).re ≤ (ψ v).re then φ v else ψ v := e.mono fun v hv => by simp [hv]
    have b := bounded_congr_cofinite h e'
    refine le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto c).comp (hasDirichletMean_congr_cofinite h e' m)) ((Complex.continuous_re.tendsto d).comp m') ?_
    filter_upwards [self_mem_nhdsWithin] with σ h1
    have hσ : (1 : ℝ) < σ := h1
    simp only [Function.comp]
    rw [(re_mean_eq_tsum b hσ).2, (re_mean_eq_tsum h' hσ).2]
    refine mul_le_mul_of_nonneg_left ((re_mean_eq_tsum b hσ).1.tsum_le_tsum (fun v => ?_) (re_mean_eq_tsum h' hσ).1) (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ (dirichletMeanWeight_nonneg σ v)
    split_ifs with hv
    exacts [hv, le_rfl]
  · intro φ h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨ψ, c, b, e, m, hc⟩ := h (ε / 2) (by linarith)
    have e' : ψ =ᶠ[cofinite] fun v => if ‖φ v‖ ≤ (ψ v).re then ψ v else (‖φ v‖ : ℝ) := e.mono fun v hv => by simp [hv]
    have b' := bounded_congr_cofinite b e'
    have t := (Complex.continuous_re.tendsto c).comp (hasDirichletMean_congr_cofinite b e' m)
    filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds (show c.re < ε by linarith))] with σ h1 h2
    have hσ : (1 : ℝ) < σ := h1
    simp only [Function.comp] at h2
    rw [(re_mean_eq_tsum b' hσ).2] at h2
    rw [dist_zero_right, mean_eq_tsum_dirichletMeanWeight, norm_mul, Complex.norm_of_nonneg (by linarith)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (re_mean_eq_tsum b' hσ).1.hasSum fun v => ?_) (by linarith)) h2
    rw [norm_mul_dirichletMeanWeight]
    refine mul_le_mul_of_nonneg_right ?_ (dirichletMeanWeight_nonneg σ v)
    split_ifs with hv
    exacts [hv, le_rfl]
  · rintro α ⟨n, h⟩
    exact bounded_of_eventually_norm_le _ n (h.mono fun v hv => hv.1 ▸ norm_sum_le_card_of_norm_eq_one₂ _ hv.2)

end GeneralLinearForms.LanglandsGroupStatements
