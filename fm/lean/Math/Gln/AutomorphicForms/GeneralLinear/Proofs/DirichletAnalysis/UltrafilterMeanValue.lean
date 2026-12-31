import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

noncomputable section
open Filter Complex Set Metric
open scoped NNReal ENNReal Topology Classical

namespace GeneralLinearForms.Proofs₂.UltrafilterMeanValue
open GeneralLinearForms.DirichletAnalysis GeneralLinearForms.SatakeSystemBackground

theorem main : UltrafilterLimitRules → DirichletMeanRules := by
  intro hul ι Q hQ
  refine ⟨fun a f f' => ?_, fun f η hη hfin => ?_⟩
  · unfold mean
    rw [← hul.2.2.1]
    congr 1
    funext n
    simp only [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc, ENNReal.tsum_add,
      ENNReal.tsum_mul_left, mul_add]
    ring
  · unfold mean at hfin ⊢
    set u : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 1)⁻¹ *
      ∑' p, (f p : ℝ≥0∞) * ENNReal.ofReal (Q p ^ (-(1 + 1 / ((n : ℝ) + 1))))
    have hev := hul.2.2.2 u hfin
    have hN : ∀ᶠ n in hyperfilter ℕ, ⌈1 / η⌉₊ ≤ n :=
      Eventually.filter_mono hyperfilter_le_cofinite
        (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop _)
    obtain ⟨n₀, hn₀, hn₀N⟩ := (hev.and hN).exists
    set S := ∑' p, (f p : ℝ≥0∞) * ENNReal.ofReal (Q p ^ (-(1 + 1 / ((n₀ : ℝ) + 1)))) with hS
    have hSfin : S ≠ ⊤ := by
      intro h
      have : u n₀ = ⊤ := by
        show ((n₀ : ℝ≥0∞) + 1)⁻¹ * S = ⊤
        rw [h]
        exact ENNReal.mul_top (ENNReal.inv_ne_zero.2 (by simp))
      rw [this] at hn₀
      exact lt_irrefl _ hn₀
    have hη₀ : 1 / ((n₀ : ℝ) + 1) ≤ η := by
      have h1 := Nat.le_ceil (1 / η)
      have h2 : (⌈1 / η⌉₊ : ℝ) ≤ n₀ := by exact_mod_cast hn₀N
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 / η * η = 1 := by field_simp
      nlinarith
    have hbound : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑' p, (((Q p ^ (-η)).toNNReal * f p : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (Q p ^ (-(1 + 1 / ((n : ℝ) + 1)))) ≤ ((n : ℝ≥0∞) + 1)⁻¹ * S := by
      intro n
      gcongr
      rw [hS]
      apply ENNReal.tsum_le_tsum
      intro p
      rw [ENNReal.coe_mul, mul_comm _ (f p : ℝ≥0∞), mul_assoc]
      gcongr
      have hQ1 : 1 ≤ Q p := (hQ p).le
      have hQ0 : 0 < Q p := by linarith [hQ p]
      rw [show (((Q p ^ (-η)).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Q p ^ (-η)) from rfl,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hQ0]
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le hQ1
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    apply hul.2.1
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ * S) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        refine this.congr (fun n => ?_)
        simp
      have := ENNReal.Tendsto.mul_const h1 (Or.inr hSfin)
      rwa [zero_mul] at this
    have hlim2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => by simp) hbound
    exact hlim2.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end GeneralLinearForms.Proofs₂.UltrafilterMeanValue
