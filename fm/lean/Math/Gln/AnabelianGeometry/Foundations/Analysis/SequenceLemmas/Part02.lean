import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.B2

private theorem frequently_half_norm_pow_le_re_pow (B : Multiset ℂ) : ∃ᶠ n : ℕ in atTop, ∀ b ∈ B, ‖b‖ ^ n / 2 ≤ (b ^ n).re := by
  classical
  have h := mapClusterPt_one_atTop_pow (G := ℂ → Circle) fun b => Circle.exp (Complex.arg b)
  have hU : ∀ᶠ y : ℂ → Circle in 𝓝 1, ∀ b ∈ B.toFinset, 1 / 2 < ((y b : ℂ)).re := by
    rw [eventually_all_finset]
    intro b _
    have hc : Continuous fun y : ℂ → Circle => ((y b : ℂ)).re := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  refine (mapClusterPt_iff_frequently.1 h _ hU).mono fun n hn b hb => ?_
  have h1 : 1 / 2 < (((Circle.exp (Complex.arg b) ^ n : Circle) : ℂ)).re := hn b (Multiset.mem_toFinset.2 hb)
  have h2 : b ^ n = ((‖b‖ ^ n : ℝ) : ℂ) * ((Circle.exp (Complex.arg b) ^ n : Circle) : ℂ) := by
    rw [Circle.coe_pow, Circle.coe_exp, Complex.ofReal_pow, ← mul_pow, Complex.norm_mul_exp_arg_mul_I]
  rw [h2, Complex.re_ofReal_mul]
  have : 0 ≤ ‖b‖ ^ n := by positivity
  nlinarith

theorem sequence_lemma_two_holds : DoubleCosetMass.RootBoundOfPowerSumBound₂ := by
  intro B C θ hθ h b hb
  by_contra hlt
  rw [not_le] at hlt
  have hb0 : 0 < ‖b‖ := hθ.trans_lt hlt
  have ht : Tendsto (fun n : ℕ => C * (θ / ‖b‖) ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hb0).2 hlt)).const_mul C
  have he := ht.eventually (gt_mem_nhds (show C * 0 < 1 / 2 by norm_num))
  obtain ⟨n, hn, h1, h2⟩ := ((frequently_half_norm_pow_le_re_pow B).and_eventually ((eventually_ge_atTop 1).and he)).exists
  have h3 := h n h1
  have h4 : (DoubleCosetMass.ps B n).re = (B.map fun c => (c ^ n).re).sum := by
    have := map_multiset_sum Complex.reAddGroupHom (B.map (· ^ n))
    simpa [DoubleCosetMass.ps, Multiset.map_map] using this
  have h5 : (b ^ n).re ≤ (B.map fun c => (c ^ n).re).sum := by
    refine Multiset.single_le_sum ?_ _ (Multiset.mem_map_of_mem _ hb)
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    exact le_trans (by positivity) (hn c hc)
  have h6 := hn b hb
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at h2
  linarith

end PadicSections.G.FunctionFieldLanglands.B2
