import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric
open scoped NNReal ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletMeanValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem main : UltrafilterLimitRules → St_landau → St_mean := by
  intro hul hland ι Q f a hQ hpole
  obtain ⟨g, hg, hev⟩ := hpole
  set G : ℂ → ℂ := fun s => g s + a / (s - 1) with hGdef
  have hGan : ∀ x : ℝ, 1 < x → AnalyticAt ℂ G x := by
    intro x hx
    have hx1 : (x : ℂ) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (hg x (le_of_lt hx)).add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hx1)
  have hev' : ∀ᶠ x : ℝ in atTop, HasSum (fun p => ((((f p : ℝ) * Q p ^ (-x)) : ℝ) : ℂ)) (G x) := by
    filter_upwards [hev] with x hx
    simpa [Complex.ofReal_mul] using hx
  have hall := hland ι Q (fun p => (f p : ℝ)) G 1 hQ (fun p => (f p).2) hGan hev'
  set x : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1) with hxdef
  have hx1 : ∀ n, 1 < x n := by
    intro n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hxdef]
    linarith
  set S : ℕ → ℝ := fun n => ∑' p, (f p : ℝ) * Q p ^ (-(x n)) with hSdef
  have hsum : ∀ n, HasSum (fun p => ((((f p : ℝ) * Q p ^ (-(x n))) : ℝ) : ℂ)) (G (x n)) :=
    fun n => hall (x n) (hx1 n)
  have hsR : ∀ n, Summable (fun p => (f p : ℝ) * Q p ^ (-(x n))) :=
    fun n => Complex.summable_ofReal.1 (hsum n).summable
  have hGS : ∀ n, G (x n) = (S n : ℂ) := fun n => by
    simp only [hSdef]
    rw [Complex.ofReal_tsum]
    exact (hsum n).tsum_eq.symm
  have hS0 : ∀ n, 0 ≤ S n := fun n =>
    tsum_nonneg fun p => mul_nonneg (f p).2 (Real.rpow_nonneg (le_trans zero_le_one (hQ p).le) _)
  set v : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ * S n with hvdef
  have hv0 : ∀ n, 0 ≤ v n := fun n => mul_nonneg (by positivity) (hS0 n)
  have hw : ∀ n, (v n : ℂ) = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * g (x n) + a := by
    intro n
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simp only [hvdef]
    push_cast
    rw [← hGS n]
    simp only [hGdef, hxdef]
    push_cast
    field_simp
    ring
  have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htx : Tendsto (fun n => ((x n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have : Tendsto x atTop (𝓝 1) := by simpa [hxdef] using ht0.const_add 1
    have h := (Complex.continuous_ofReal.tendsto 1).comp this
    rw [Complex.ofReal_one] at h
    exact h
  have hc : ContinuousAt g 1 := by simpa using (hg 1 (Set.mem_Ici.2 le_rfl)).continuousAt
  have htg : Tendsto (fun n => g (x n)) atTop (𝓝 (g 1)) := hc.tendsto.comp htx
  have hvC : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun n : ℕ => ((((1 / ((n : ℝ) + 1)) : ℝ) : ℂ))) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp ht0
      rw [Complex.ofReal_zero] at h
      exact h
    have := (h1.mul htg).add_const a
    rw [zero_mul, zero_add] at this
    exact this.congr (fun n => (hw n).symm)
  have him : a.im = 0 := by
    have h1 := (Complex.continuous_im.tendsto a).comp hvC
    have h2 : Tendsto (fun n => (Complex.im ∘ fun n => (v n : ℂ)) n) atTop (𝓝 0) := by simp
    exact tendsto_nhds_unique h1 h2
  have hvR : Tendsto v atTop (𝓝 a.re) := by
    have h1 := (Complex.continuous_re.tendsto a).comp hvC
    exact h1.congr (fun n => by simp)
  have hre0 : 0 ≤ a.re := ge_of_tendsto' hvR hv0
  refine ⟨a.re.toNNReal, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hre0]
    exact Complex.ext (by simp) (by simp [him])
  · unfold mean
    apply hul.2.1
    have hu : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑' p, (f p : ℝ≥0∞) * ENNReal.ofReal (Q p ^ (-(1 + 1 / ((n : ℝ) + 1)))) =
        ENNReal.ofReal (v n) := by
      intro n
      have e1 : ∑' p, (f p : ℝ≥0∞) * ENNReal.ofReal (Q p ^ (-(1 + 1 / ((n : ℝ) + 1)))) = ENNReal.ofReal (S n) := by
        calc _ = ∑' p, ENNReal.ofReal ((f p : ℝ) * Q p ^ (-(x n))) :=
              tsum_congr (fun p => by rw [ENNReal.ofReal_mul (f p).coe_nonneg, ENNReal.ofReal_coe_nnreal])
          _ = ENNReal.ofReal (S n) := (ENNReal.ofReal_tsum_of_nonneg
              (fun p => mul_nonneg (f p).2 (Real.rpow_nonneg (le_trans zero_le_one (hQ p).le) _)) (hsR n)).symm
      have e2 : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
    have hT : Tendsto (fun n => ENNReal.ofReal (v n)) atTop (𝓝 (ENNReal.ofReal a.re)) := ENNReal.tendsto_ofReal hvR
    have hT' := hT.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
    exact hT'.congr (fun n => (hu n).symm)

end GeneralLinearForms.Proofs₂.DirichletMeanValue
