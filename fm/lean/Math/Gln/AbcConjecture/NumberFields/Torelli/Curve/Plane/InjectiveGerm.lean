import Gln.AbcConjecture.NumberFields.Torelli.Curve.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem deriv_ne_zero_of_injOn (h : AnalyticAt ℂ f z) {U : Set ℂ} (hU : U ∈ 𝓝 z) (hi : InjOn f U) :
    deriv f z ≠ 0 := by
  intro hd
  set g0 : ℂ → ℂ := fun u => f u - f z with hg0d
  have hg0 : AnalyticAt ℂ g0 z := h.sub analyticAt_const
  have hfin : analyticOrderAt g0 z ≠ ⊤ := by
    intro htop
    have hev := analyticOrderAt_eq_top.1 htop
    obtain ⟨u, ⟨hu1, hu2⟩, hne⟩ :=
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hev.and hU)).and
        (self_mem_nhdsWithin : {z}ᶜ ∈ 𝓝[≠] z)).exists
    exact hne (hi hu2 (mem_of_mem_nhds hU) (sub_eq_zero.1 hu1))
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hfin
  obtain ⟨hh, hha, hh0, he⟩ := hg0.analyticOrderAt_eq_natCast.1 hk.symm
  have hk2 : 2 ≤ k := by
    by_contra hlt
    push_neg at hlt
    interval_cases k
    · have := he.self_of_nhds
      simp [g0] at this
      exact hh0 this.symm
    · have hD : HasDerivAt (fun u => (u - z) ^ 1 • hh u) (hh z) z := by
        have := ((hasDerivAt_id z).sub_const z).mul hha.differentiableAt.hasDerivAt
        simp only [pow_one, smul_eq_mul]
        convert this using 1
        · funext u; simp
        · simp
      have h1 : deriv g0 z = hh z := by
        rw [(show g0 =ᶠ[𝓝 z] (fun u => (u - z) ^ 1 • hh u) from he).deriv_eq, hD.deriv]
      have h2 : deriv g0 z = deriv f z := deriv_sub_const (f z)
      exact hh0 (h1.symm.trans (h2.trans hd))
  have hk0 : k ≠ 0 := by omega
  set b : ℂ := hh z ^ ((k : ℂ)⁻¹) with hbd
  set φ : ℂ → ℂ := fun u => b * (hh u / hh z) ^ ((k : ℂ)⁻¹) with hφd
  have hslit : hh z / hh z ∈ slitPlane := by rw [div_self hh0]; exact one_mem_slitPlane
  have hφa : AnalyticAt ℂ φ z := by
    have := (analyticAt_const (v := b)).mul ((hha.div (analyticAt_const (v := hh z)) hh0).cpow
      (analyticAt_const (v := ((k : ℂ)⁻¹))) hslit)
    exact this
  have hφk : ∀ u, φ u ^ k = hh u := fun u => by
    simp only [φ, b, mul_pow, cpow_nat_inv_pow _ hk0]
    field_simp
  have hφz : φ z ≠ 0 := by
    simp only [φ, b, div_self hh0, one_cpow, mul_one]
    rw [Ne, cpow_eq_zero_iff]
    exact fun h' => hh0 h'.1
  set ψ : ℂ → ℂ := fun u => (u - z) * φ u with hψd
  have hψa : AnalyticAt ℂ ψ z := by
    have := (analyticAt_id.sub (analyticAt_const (v := z))).mul hφa
    exact this
  have hψD : HasDerivAt ψ (φ z) z := by
    have := ((hasDerivAt_id z).sub_const z).mul hφa.differentiableAt.hasDerivAt
    convert this using 1
    · funext u; simp [ψ]
    · simp
  have hψ : HasStrictDerivAt ψ (φ z) z := by
    have := hψa.hasStrictDerivAt
    rwa [hψD.deriv] at this
  have hmap : map ψ (𝓝 z) = 𝓝 0 := by
    have := hψ.map_nhds_eq hφz
    simpa [ψ] using this
  have hW : {u | u ∈ U ∧ g0 u = ψ u ^ k} ∈ 𝓝 z := by
    filter_upwards [hU, he] with u hu hu'
    refine ⟨hu, ?_⟩
    rw [hu', smul_eq_mul, ← hφk u]
    simp only [ψ, mul_pow]
  have hImg : ψ '' {u | u ∈ U ∧ g0 u = ψ u ^ k} ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]; exact image_mem_map hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hImg
  have hζ := Complex.isPrimitiveRoot_exp k hk0
  set ζ : ℂ := exp (2 * π * I / k) with hζd
  set w1 : ℂ := ((ε / 2 : ℝ) : ℂ) with hw1d
  have hw1n : ‖w1‖ = ε / 2 := by
    rw [hw1d, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw1 : w1 ∈ ball (0 : ℂ) ε := by
    rw [mem_ball, dist_zero_right, hw1n]; linarith
  have hw2 : w1 * ζ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball, dist_zero_right, norm_mul, hζ.norm'_eq_one hk0, mul_one, hw1n]; linarith
  obtain ⟨u1, ⟨hu1U, hu1g⟩, hu1ψ⟩ := hball hw1
  obtain ⟨u2, ⟨hu2U, hu2g⟩, hu2ψ⟩ := hball hw2
  have hfe : f u1 = f u2 := by
    have : g0 u1 = g0 u2 := by rw [hu1g, hu2g, hu1ψ, hu2ψ, mul_pow, hζ.pow_eq_one, mul_one]
    simpa [g0] using this
  have he12 := hi hu1U hu2U hfe
  rw [he12] at hu1ψ
  have hw10 : w1 ≠ 0 := by
    rw [hw1d]; exact_mod_cast (by positivity : (ε / 2 : ℝ) ≠ 0)
  exact hζ.ne_one (by omega) (mul_left_cancel₀ hw10 ((hu2ψ.symm.trans hu1ψ).trans (mul_one w1).symm))

end AbcNumberFields.Torelli
