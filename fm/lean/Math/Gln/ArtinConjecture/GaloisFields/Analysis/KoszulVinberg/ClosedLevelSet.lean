import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.InfiniteTube

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergBoundaryBlowup
open Classical ArtinGalois.TFan ArtinGalois.TFanR Filter Topology Metric Set MeasureTheory ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def G (Ω : Set E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in (coord E).symm ⁻¹' openDualCone Ω, ENNReal.ofReal (Real.exp (-inner ℝ ((coord E).symm y) x))

lemma integrand_cont (x : E) : Continuous fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
    Real.exp (-inner ℝ ((coord E).symm y) x) :=
  Real.continuous_exp.comp (((coord E).symm.continuous.inner continuous_const).neg)

lemma koszulVinberg_eq_toReal (Ω : Set E) (x : E) : kv Ω x = (G Ω x).toReal := by
  unfold kv G
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
    (integrand_cont x).aestronglyMeasurable

lemma G_lt_top {Ω : Set E} (h : OpenCone Ω) {x : E} (hx : x ∈ Ω) : G Ω x < ⊤ := by
  obtain ⟨r, hr, hb⟩ := interior_bound h hx
  unfold G
  calc _ ≤ ∫⁻ y in (coord E).symm ⁻¹' openDualCone Ω, ENNReal.ofReal (Real.exp (-(r * ‖y‖))) := by
        refine setLIntegral_mono ?_ fun y hy => ?_
        · exact ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg).measurable
        · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have := hb _ hy
          rw [LinearIsometryEquiv.norm_map] at this
          linarith
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(r * ‖y‖))) := setLIntegral_le_lintegral _ _
    _ < ⊤ := lintegral_exp_norm_lt_top _ hr

lemma G_eq_top {Ω : Set E} (h : OpenCone Ω) {p : E} (hp : p ∉ Ω) : G Ω p = ⊤ := by
  obtain ⟨ξ₀, hξ₀, hξ₀K, hξ₀p⟩ := sep_open h hp
  obtain ⟨ξ₁, ρ, hρ, hball⟩ := dual_ball h
  have hv : coord E ξ₀ ≠ 0 := by
    intro h0; exact hξ₀ ((LinearIsometryEquiv.map_eq_zero_iff (coord E)).mp h0)
  have hc : 0 ≤ 2 * ρ / ‖coord E ξ₀‖ := by positivity
  have key : ∀ y ∈ ⋃ k : ℕ, ball (coord E ξ₁ + ((k : ℝ) * (2 * ρ / ‖coord E ξ₀‖)) • coord E ξ₀) ρ,
      ∃ w : E, w ∈ ball ξ₁ ρ ∧ ∃ s : ℝ, 0 ≤ s ∧ (coord E).symm y = w + s • ξ₀ := by
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    refine ⟨(coord E).symm y - ((k : ℝ) * (2 * ρ / ‖coord E ξ₀‖)) • ξ₀, ?_,
      (k : ℝ) * (2 * ρ / ‖coord E ξ₀‖), by positivity, by abel⟩
    rw [mem_ball] at hk ⊢
    have : (coord E).symm y - ((k : ℝ) * (2 * ρ / ‖coord E ξ₀‖)) • ξ₀ - ξ₁ =
        (coord E).symm (y - (coord E ξ₁ + ((k : ℝ) * (2 * ρ / ‖coord E ξ₀‖)) • coord E ξ₀)) := by
      simp only [map_sub, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]; abel
    rw [dist_eq_norm, this, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hk
  unfold G
  refine lintegral_top_of_tube volume (ENNReal.ofReal_pos.mpr
    (Real.exp_pos (-((‖ξ₁‖ + ρ) * ‖p‖)))).ne' (MeasurableSet.iUnion fun _ => measurableSet_ball)
    ?_ ?_ (tube_infinite volume (coord E ξ₁) _ hv hρ)
  · intro y hy
    obtain ⟨w, hw, s, hs, hy'⟩ := key y hy
    show (coord E).symm y ∈ openDualCone Ω
    rw [hy']
    intro x hx hx0
    rw [inner_add_left, real_inner_smul_left]
    have h1 := hball w hw x hx
    have h2 := hξ₀K x hx
    have h3 : 0 < ρ * ‖x‖ := mul_pos hρ (norm_pos_iff.mpr hx0)
    have h4 : 0 ≤ s * inner ℝ ξ₀ x := mul_nonneg hs h2
    linarith
  · intro y hy
    obtain ⟨w, hw, s, hs, hy'⟩ := key y hy
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [hy', inner_add_left, real_inner_smul_left]
    have h1 : inner ℝ w p ≤ ‖w‖ * ‖p‖ := real_inner_le_norm w p
    have h2 : ‖w‖ ≤ ‖ξ₁‖ + ρ := by
      rw [mem_ball, dist_eq_norm] at hw
      linarith [norm_sub_norm_le w ξ₁]
    have h3 : s * inner ℝ ξ₀ p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hξ₀p
    have h5 : ‖w‖ * ‖p‖ ≤ (‖ξ₁‖ + ρ) * ‖p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg p)
    linarith

lemma closed_main {Ω : Set E} (h : OpenCone Ω) : IsClosed {x | x ∈ Ω ∧ kv Ω x ≤ 1} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨x, hxS, hxp⟩ := mem_closure_iff_seq_limit.mp hp
  have hGx : ∀ n, G Ω (x n) ≤ 1 := by
    intro n
    have hlt := G_lt_top h (hxS n).1
    have hkv := (hxS n).2
    rw [koszulVinberg_eq_toReal] at hkv
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hkv
  have hlim : ∀ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      Tendsto (fun n => ENNReal.ofReal (Real.exp (-inner ℝ ((coord E).symm y) (x n)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-inner ℝ ((coord E).symm y) p)))) := by
    intro y
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.inner hxp).neg))
  have hGp : G Ω p ≤ 1 := by
    calc G Ω p = ∫⁻ y in (coord E).symm ⁻¹' openDualCone Ω,
          liminf (fun n => ENNReal.ofReal (Real.exp (-inner ℝ ((coord E).symm y) (x n)))) atTop := by
          unfold G
          exact lintegral_congr fun y => ((hlim y).liminf_eq).symm
      _ ≤ liminf (fun n => G Ω (x n)) atTop := by
          unfold G
          exact lintegral_liminf_le fun n =>
            ENNReal.measurable_ofReal.comp (integrand_cont (x n)).measurable
      _ ≤ liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop := liminf_le_liminf (Eventually.of_forall hGx)
      _ = 1 := liminf_const 1
  have hpΩ : p ∈ Ω := by
    by_contra hnot
    rw [G_eq_top h hnot] at hGp
    exact absurd hGp (by simp)
  refine ⟨hpΩ, ?_⟩
  rw [koszulVinberg_eq_toReal]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

end ArtinGaloisProofs.KoecherVinbergBoundaryBlowup

theorem ArtinGalois.TFanR.kVClosed_holds : ArtinGalois.TFanR.KoszulVinbergSublevelClosed := by
  unfold ArtinGalois.TFanR.KoszulVinbergSublevelClosed
  intro E _ _ _ Ω hΩ
  exact ArtinGaloisProofs.KoecherVinbergBoundaryBlowup.closed_main hΩ
