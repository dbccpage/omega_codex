import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.RealGroups.Capelli.IntegrationByParts
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open Filter Topology Asymptotics Metric Set
noncomputable section
namespace DedekindConjecture.HolomorphicQuotientLimits

theorem loc {Z W : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hZ : DifferentiableOn ℂ Z (ball s ρ))
    (hW : DifferentiableOn ℂ W (ball s ρ)) (hne : ∀ z ∈ ball s ρ, z ≠ s → W z ≠ 0)
    (hO : Z =O[𝓝 s] W) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball s ρ) ∧ ∀ z ∈ ball s ρ, z ≠ s → Q z = Z z / W z := by
  have hd : DifferentiableOn ℂ (fun z => Z z / W z) (ball s ρ \ {s}) := by
    intro z hz
    exact ((hZ z hz.1).div (hW z hz.1) (hne z hz.1 hz.2)).mono sdiff_subset
  obtain ⟨c, hc⟩ := hO.bound
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] s) (norm ∘ fun z => Z z / W z) := by
    refine ⟨c, ?_⟩
    rw [eventually_map]
    have h1 : ∀ᶠ z in 𝓝[≠] s, ‖Z z‖ ≤ c * ‖W z‖ := hc.filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ z in 𝓝[≠] s, z ∈ ball s ρ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hρ)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with z h1 h2 h3
    have hw := hne z h2 h3
    simp only [Function.comp, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.2 hw)]
    exact h1
  refine ⟨_, Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds s hρ) hd
    (hb.isLittleO_sub_self_inv.sub (IsBoundedUnder.isLittleO_sub_self_inv
      (f := fun _ => Z s / W s) (isBoundedUnder_const (a := ‖Z s / W s‖)))), ?_⟩
  intro z _ hz
  simp [Function.update_of_ne hz]

theorem disc {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball s ρ))
    (hne : ∀ z ∈ ball s ρ, z ≠ s → f z ≠ 0) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧ ∀ E : ℂ → ℂ, Differentiable ℂ E → E =O[𝓝 s] f →
      ∀ M, (∀ z ∈ sphere s r, ‖E z‖ ≤ M) → ∀ z ∈ closedBall s r, ‖E z‖ ≤ M * m⁻¹ * ‖f z‖ := by
  have hr : 0 < ρ / 2 := by linarith
  have hsub : closedBall s (ρ / 2) ⊆ ball s ρ := closedBall_subset_ball (by linarith)
  have hsn : (sphere s (ρ / 2)).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  have hcont : ContinuousOn (fun z => ‖f z‖) (sphere s (ρ / 2)) :=
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere s (ρ / 2)).exists_isMinOn hsn hcont
  have hws : w ≠ s := by
    rintro rfl
    simp [hr.ne] at hw
  have hm : 0 < ‖f w‖ := norm_pos_iff.2 (hne w (hsub (sphere_subset_closedBall hw)) hws)
  refine ⟨ρ / 2, ‖f w‖, hr, hm, fun E hE hO M hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w hw)
  obtain ⟨Q, hQ, hQe⟩ := loc hρ hE.differentiableOn hf hne hO
  have hbd : ∀ z ∈ closedBall s (ρ / 2), ‖Q z‖ ≤ M * ‖f w‖⁻¹ := by
    intro z hz
    have hd : DiffContOnCl ℂ Q (ball s (ρ / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball s hr.ne']
      exact hQ.mono hsub
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_
      (by rwa [closure_ball s hr.ne'])
    intro y hy
    rw [frontier_ball s hr.ne'] at hy
    have hys : y ≠ s := by
      rintro rfl
      simp [hr.ne] at hy
    have hyb := hsub (sphere_subset_closedBall hy)
    rw [hQe y hyb hys, norm_div, div_eq_mul_inv]
    have h1 : ‖f w‖ ≤ ‖f y‖ := hmin hy
    exact mul_le_mul (hM y hy) (inv_anti₀ hm h1) (by positivity) hM0
  have hoff : ∀ z ∈ closedBall s (ρ / 2), z ≠ s → ‖E z‖ ≤ M * ‖f w‖⁻¹ * ‖f z‖ := by
    intro z hz hzs
    have h1 := hbd z hz
    have hb := hsub hz
    rw [hQe z hb hzs, norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hb hzs))] at h1
    exact h1
  intro z hz
  by_cases hzs : z = s
  · subst hzs
    have hfc : ContinuousAt f z := (hf.differentiableAt (ball_mem_nhds z hρ)).continuousAt
    have hl : Tendsto (fun y => ‖E y‖) (𝓝[≠] z) (𝓝 ‖E z‖) :=
      (hE.continuous.continuousAt.norm).tendsto.mono_left nhdsWithin_le_nhds
    have hr' : Tendsto (fun y => M * ‖f w‖⁻¹ * ‖f y‖) (𝓝[≠] z) (𝓝 (M * ‖f w‖⁻¹ * ‖f z‖)) :=
      ((hfc.norm).tendsto.const_mul _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hl hr' ?_
    have h2 : ∀ᶠ y in 𝓝[≠] z, y ∈ closedBall z (ρ / 2) :=
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)
    filter_upwards [h2, self_mem_nhdsWithin] with y h2 h3
    exact hoff y h2 h3
  · exact hoff z hz hzs

theorem key {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball s ρ))
    (hne : ∀ z ∈ ball s ρ, z ≠ s → f z ≠ 0) {G : ℂ → ℂ} (hG : Continuous G)
    (hap : ∀ C : Set ℂ, IsCompact C → ∀ ε > (0 : ℝ), ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ E =O[𝓝 s] f ∧
      ∀ z ∈ C, ‖G z - E z‖ ≤ ε) : G =O[𝓝 s] f := by
  obtain ⟨r, m, hr, hm, H⟩ := disc hρ hf hne
  obtain ⟨B, hB⟩ := (isCompact_sphere s r).exists_bound_of_continuousOn hG.continuousOn
  refine IsBigO.of_bound ((B + 1) * m⁻¹) ?_
  filter_upwards [closedBall_mem_nhds s hr] with z hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨E, hE, hO, hC⟩ := hap (closedBall s r) (isCompact_closedBall s r) (min ε 1)
    (lt_min hε one_pos)
  have hs : ∀ y ∈ sphere s r, ‖E y‖ ≤ B + 1 := by
    intro y hy
    have h1 := hC y (sphere_subset_closedBall hy)
    have h2 : ‖E y‖ ≤ ‖G y‖ + ‖G y - E y‖ := by
      have := norm_sub_le (G y) (G y - E y)
      simpa using this
    have h3 := hB y hy
    have h4 : min ε 1 ≤ 1 := min_le_right _ _
    linarith
  have h5 := H E hE hO (B + 1) hs z hz
  have h6 : ‖G z‖ ≤ ‖E z‖ + ‖G z - E z‖ := by
    have := norm_add_le (E z) (G z - E z)
    simpa using this
  have h7 := hC z hz
  have h8 : min ε 1 ≤ ε := min_le_left _ _
  linarith

theorem glob {Z W : ℂ → ℂ} (hZ : Differentiable ℂ Z) (hW : Differentiable ℂ W)
    (hiso : ∀ s, ∀ᶠ z in 𝓝[≠] s, W z ≠ 0) (hO : ∀ s, Z =O[𝓝 s] W) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, W s ≠ 0 → Z s = g s * W s := by
  set g : ℂ → ℂ := fun s => limUnder (𝓝[≠] s) (fun z => Z z / W z) with hg
  have hgne : ∀ s, W s ≠ 0 → g s = Z s / W s := by
    intro s hs
    have : Tendsto (fun z => Z z / W z) (𝓝[≠] s) (𝓝 (Z s / W s)) :=
      ((hZ.continuous.continuousAt.div hW.continuous.continuousAt hs).tendsto).mono_left
        nhdsWithin_le_nhds
    exact this.limUnder_eq
  refine ⟨g, fun s => ?_, fun s hs => ?_⟩
  · have h1 := hiso s
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h1
    obtain ⟨ρ, hρ, h1⟩ := h1
    have hne : ∀ z ∈ ball s ρ, z ≠ s → W z ≠ 0 := fun z hz hzs => h1 z hz hzs
    obtain ⟨Q, hQ, hQe⟩ := loc hρ hZ.differentiableOn hW.differentiableOn hne (hO s)
    have hQa : DifferentiableAt ℂ Q s := hQ.differentiableAt (ball_mem_nhds s hρ)
    have hgs : g s = Q s := by
      have : Tendsto (fun z => Z z / W z) (𝓝[≠] s) (𝓝 (Q s)) := by
        refine (hQa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hρ), self_mem_nhdsWithin]
          with z h2 h3
        exact hQe z h2 h3
      exact this.limUnder_eq
    refine hQa.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds s hρ] with z hz
    by_cases hzs : z = s
    · rw [hzs, hgs]
    · rw [hgne z (hne z hz hzs), hQe z hz hzs]
  · rw [hgne s hs, div_mul_cancel₀ _ hs]

end DedekindConjecture.HolomorphicQuotientLimits
end
end
section
open Filter Topology Asymptotics Metric Set
noncomputable section
namespace DedekindConjecture.HolomorphicQuotientLimits

def entireZetaFactor (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem entireZetaFactor_of_ne_one {s : ℂ} (h : s ≠ 1) : entireZetaFactor s = (s - 1) * riemannZeta s := if_neg h

theorem differentiableAt_entireZetaFactor {s : ℂ} (h : s ≠ 1) : DifferentiableAt ℂ entireZetaFactor s := by
  have h1 : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h] with z hz
  exact entireZetaFactor_of_ne_one hz

theorem differentiable_entireZetaFactor : Differentiable ℂ entireZetaFactor := by
  intro s
  by_cases h : s = 1
  · subst h
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ entireZetaFactor z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact differentiableAt_entireZetaFactor hz
    have hc : ContinuousAt entireZetaFactor 1 := by
      rw [continuousAt_iff_punctured_nhds]
      have : entireZetaFactor 1 = 1 := if_pos rfl
      rw [this]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (entireZetaFactor_of_ne_one hz).symm
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  · exact differentiableAt_entireZetaFactor h

theorem entireZetaFactor_ne_zero_of_one_le_re {s : ℂ} (h : 1 ≤ s.re) : entireZetaFactor s ≠ 0 := by
  by_cases h1 : s = 1
  · have : entireZetaFactor s = 1 := if_pos h1
    simp [this]
  · rw [entireZetaFactor_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.2 h1) (riemannZeta_ne_zero_of_one_le_re h)

theorem entireZetaFactor_eventually_ne_zero (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, entireZetaFactor z ≠ 0 := by
  rcases (differentiable_entireZetaFactor.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h2 : AnalyticOnNhd ℂ entireZetaFactor univ := fun z _ => differentiable_entireZetaFactor.analyticAt z
    have h3 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) univ := analyticOnNhd_const
    have h4 := h2.eq_of_eventuallyEq h3 h
    exact entireZetaFactor_ne_zero_of_one_le_re (s := 1) (by simp) (congrFun h4 1)
  · exact h

theorem zeta_disc {s : ℂ} (h : s ≠ 1) : ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ riemannZeta (ball s ρ) ∧
    ∀ z ∈ ball s ρ, z ≠ s → riemannZeta z ≠ 0 := by
  have h1 := entireZetaFactor_eventually_ne_zero s
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h1
  obtain ⟨ρ, hρ, h1⟩ := h1
  have hd : 0 < dist s 1 := dist_pos.2 h
  have hz : ∀ z ∈ ball s (min ρ (dist s 1)), z ≠ 1 := by
    rintro z hz rfl
    have h2 := lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _)
    rw [dist_comm] at h2
    exact lt_irrefl _ h2
  refine ⟨min ρ (dist s 1), lt_min hρ hd, ?_, ?_⟩
  · intro z hzb
    exact (differentiableAt_riemannZeta (hz z hzb)).differentiableWithinAt
  · intro z hzb hzs h0
    have hzb' : z ∈ ball s ρ := ball_subset_ball (min_le_left _ _) hzb
    apply h1 z hzb' hzs
    rw [entireZetaFactor_of_ne_one (hz z hzb), h0, mul_zero]

def A (u : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-u) * Complex.Gamma u * riemannZeta u

theorem A_ne {u : ℂ} (h : 1 ≤ u.re) : A u ≠ 0 := by
  have h0 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h1 : (2 * (Real.pi : ℂ)) ^ (-u) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have h2 : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
    (riemannZeta_ne_zero_of_one_le_re h)

theorem fe {u : ℂ} (h : 1 ≤ u.re) (h1 : u ≠ 1) :
    riemannZeta (1 - u) = A u * Complex.cos (Real.pi * u / 2) := by
  have hn : ∀ n : ℕ, u ≠ -n := by
    intro n hn
    have h2 : u.re = -(n : ℝ) := by simp [hn]
    have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  rw [riemannZeta_one_sub hn h1, A]
  ring

theorem zero_cases {s : ℂ} (h : entireZetaFactor s = 0) : (0 < s.re ∧ s.re < 1) ∨ ∃ j : ℕ, s = -2 * (j + 1) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    have : entireZetaFactor 1 = 1 := if_pos rfl
    simp [this] at h
  by_cases h1 : 1 ≤ s.re
  · exact absurd h (entireZetaFactor_ne_zero_of_one_le_re h1)
  by_cases h2 : 0 < s.re
  · exact Or.inl ⟨h2, not_le.1 h1⟩
  right
  have hz : riemannZeta s = 0 := by
    rw [entireZetaFactor_of_ne_one hs1] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hs1)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hu : 1 ≤ (1 - s).re := by
    simp
    linarith
  have hu1 : 1 - s ≠ 1 := by
    intro h3
    apply hs0
    linear_combination -h3
  have h3 := fe hu hu1
  rw [sub_sub_cancel, hz] at h3
  have h4 := (mul_eq_zero.1 h3.symm).resolve_left (A_ne hu)
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h4
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h5 : 1 - s = 2 * k + 1 := by
    apply mul_left_cancel₀ hpi
    linear_combination 2 * hk
  have h6 : s = -2 * k := by linear_combination -h5
  have h7 : s.re = -2 * (k : ℝ) := by simp [h6]
  have h8 : (0 : ℝ) < k := by
    have h9 : (k : ℝ) ≠ 0 := by
      intro h9
      apply hs0
      have : (k : ℂ) = 0 := by exact_mod_cast h9
      rw [h6, this, mul_zero]
    have h10 : (0 : ℝ) ≤ k := by
      have := not_lt.1 h2
      linarith
    exact lt_of_le_of_ne h10 (Ne.symm h9)
  have h11 : 0 < k := by exact_mod_cast h8
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨(k - 1).toNat, by omega⟩
  refine ⟨j, ?_⟩
  rw [h6, hj]
  push_cast
  ring

theorem isBigO_of_eventually_eq_mul {B c W : ℂ → ℂ} {s : ℂ} (hB : ContinuousAt B s) (h0 : B s ≠ 0)
    (he : ∀ᶠ z in 𝓝 s, W z = B z * c z) : c =O[𝓝 s] W := by
  have hp : 0 < ‖B s‖ := norm_pos_iff.2 h0
  have h1 : ∀ᶠ z in 𝓝 s, ‖B s‖ / 2 < ‖B z‖ :=
    (hB.norm.tendsto).eventually_const_lt (by linarith)
  refine IsBigO.of_bound (2 * ‖B s‖⁻¹) ?_
  filter_upwards [h1, he] with z h1 h2
  rw [h2, norm_mul]
  have h3 : 1 ≤ 2 * ‖B s‖⁻¹ * ‖B z‖ := by
    have hi : ‖B s‖⁻¹ * ‖B s‖ = 1 := inv_mul_cancel₀ hp.ne'
    have hip : 0 < ‖B s‖⁻¹ := inv_pos.2 hp
    nlinarith [mul_pos hip (sub_pos.2 h1)]
  have h4 := norm_nonneg (c z)
  nlinarith

theorem zeta_O {s : ℂ} (h : s ≠ 1) : riemannZeta =O[𝓝 s] entireZetaFactor := by
  refine isBigO_of_eventually_eq_mul (B := fun z => z - 1) (by fun_prop) (sub_ne_zero.2 h) ?_
  filter_upwards [eventually_ne_nhds h] with z hz
  exact entireZetaFactor_of_ne_one hz

theorem A_cont {u : ℂ} (h : 1 ≤ u.re) (h1 : u ≠ 1) : ContinuousAt A u := by
  have h0 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hn : ∀ n : ℕ, u ≠ -n := by
    intro n hn
    have h2 : u.re = -(n : ℝ) := by simp [hn]
    have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  unfold A
  exact ((continuousAt_const.mul (continuousAt_neg.const_cpow (Or.inl h0))).mul
    (Complex.differentiableAt_Gamma u hn).continuousAt).mul
    (differentiableAt_riemannZeta h1).continuousAt

def cf (z : ℂ) : ℂ := Complex.cos (Real.pi * (1 - z) / 2)
def ReflectedTimesLinearFactor (z : ℂ) : ℂ := (z - 1) * A (1 - z)

theorem neg_side {z : ℂ} (h : z.re < 0) : 1 ≤ (1 - z).re ∧ 1 - z ≠ 1 ∧ z ≠ 1 := by
  refine ⟨by simp; linarith, ?_, ?_⟩
  · intro h1
    have : z = 0 := by linear_combination -h1
    simp [this] at h
  · rintro rfl
    simp at h
    linarith

theorem entireZetaFactor_eq_mul_of_re_neg {z : ℂ} (h : z.re < 0) : entireZetaFactor z = ReflectedTimesLinearFactor z * cf z := by
  obtain ⟨h1, h2, h3⟩ := neg_side h
  have h4 := fe h1 h2
  rw [sub_sub_cancel] at h4
  rw [entireZetaFactor_of_ne_one h3, h4, ReflectedTimesLinearFactor, cf]
  ring

theorem neg_O {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z) (j : ℕ) (h : Z (-2 * (j + 1)) = 0) :
    Z =O[𝓝 (-2 * ((j : ℂ) + 1))] entireZetaFactor := by
  have hre : (-2 * ((j : ℂ) + 1)).re < 0 := by
    have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
    simp
    linarith
  generalize hs : -2 * ((j : ℂ) + 1) = s₀ at h hre
  obtain ⟨h1, h2, h3⟩ := neg_side hre
  have he : ∀ᶠ z in 𝓝 s₀, entireZetaFactor z = ReflectedTimesLinearFactor z * cf z := by
    filter_upwards [(Complex.continuous_re.tendsto s₀).eventually_lt_const hre] with z hz
    exact entireZetaFactor_eq_mul_of_re_neg hz
  have hBc : ContinuousAt ReflectedTimesLinearFactor s₀ := by
    have h4 : ContinuousAt (fun z : ℂ => 1 - z) s₀ := by fun_prop
    have h5 : ContinuousAt (fun z : ℂ => A (1 - z)) s₀ :=
      ContinuousAt.comp (f := fun z : ℂ => 1 - z) (g := A) (A_cont h1 h2) h4
    exact (continuousAt_id.sub continuousAt_const).mul h5
  have hB0 : ReflectedTimesLinearFactor s₀ ≠ 0 := mul_ne_zero (sub_ne_zero.2 h3) (A_ne h1)
  have hc0 : cf s₀ = 0 := by
    have h4 : entireZetaFactor s₀ = 0 := by
      rw [entireZetaFactor_of_ne_one h3, ← hs, riemannZeta_neg_two_mul_nat_add_one, mul_zero]
    rw [entireZetaFactor_eq_mul_of_re_neg hre] at h4
    exact (mul_eq_zero.1 h4).resolve_left hB0
  have hdc : HasDerivAt cf (-Complex.sin (Real.pi * (1 - s₀) / 2) * (Real.pi * (-1) / 2)) s₀ := by
    have h4 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (1 - z) / 2) (Real.pi * (-1) / 2) s₀ :=
      (((hasDerivAt_id s₀).const_sub 1).const_mul (Real.pi : ℂ)).div_const 2
    exact h4.ccos
  have hne : -Complex.sin (Real.pi * (1 - s₀) / 2) * (Real.pi * (-1) / 2) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hsin : Complex.sin (Real.pi * (1 - s₀) / 2) ≠ 0 := by
      intro h4
      have h5 := Complex.sin_sq_add_cos_sq (Real.pi * (1 - s₀) / 2)
      have h6 : Complex.cos (Real.pi * (1 - s₀) / 2) = 0 := hc0
      rw [h4, h6] at h5
      norm_num at h5
    exact mul_ne_zero (neg_ne_zero.2 hsin) (div_ne_zero (mul_ne_zero hpi (by norm_num)) two_ne_zero)
  have h4 : (fun x => x - s₀) =O[𝓝 s₀] fun x => cf x - cf s₀ :=
    (hdc.isTheta_sub hne).symm.isBigO.comp_tendsto (tendsto_id.prodMk tendsto_const_pure)
  have h5 := (hZ s₀).hasDerivAt.isBigO_sub
  have h6 := h5.trans h4
  simp only [h, hc0, sub_zero] at h6
  exact h6.trans (isBigO_of_eventually_eq_mul hBc hB0 he)

theorem all_O {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z) (hneg : ∀ j : ℕ, Z (-2 * (j + 1)) = 0)
    (hst : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z =O[𝓝 s] riemannZeta) (s : ℂ) : Z =O[𝓝 s] entireZetaFactor := by
  by_cases h0 : entireZetaFactor s = 0
  · rcases zero_cases h0 with ⟨a, b⟩ | ⟨j, rfl⟩
    · have h1 : s ≠ 1 := by
        rintro rfl
        simp at b
      exact (hst s a b).trans (zeta_O h1)
    · exact neg_O hZ j (hneg j)
  · have h1 : (fun _ : ℂ => (1 : ℂ)) =O[𝓝 s] entireZetaFactor :=
      isBigO_of_eventually_eq_mul (B := entireZetaFactor) differentiable_entireZetaFactor.continuous.continuousAt h0
        (Eventually.of_forall fun z => (mul_one _).symm)
    exact (hZ.continuous.continuousAt.tendsto.isBigO_one ℂ).trans h1

end DedekindConjecture.HolomorphicQuotientLimits
end
end
section
open NumberField Filter Topology Asymptotics Metric Set
noncomputable section
namespace DedekindConjecture
namespace HolomorphicQuotientLimits

theorem zd_of_approx {G : ℂ → ℂ} (hG : Continuous G)
    (hap : ∀ C : Set ℂ, IsCompact C → ∀ ε > (0 : ℝ), ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ IsZetaDivisibleInStrip E ∧
      ∀ z ∈ C, ‖G z - E z‖ ≤ ε) : IsZetaDivisibleInStrip G := by
  intro s₀ h0 h1
  have hne1 : s₀ ≠ 1 := by
    rintro rfl
    simp at h1
  obtain ⟨ρ, hρ, hd, hn⟩ := zeta_disc hne1
  refine key hρ hd hn hG fun C hC ε hε => ?_
  obtain ⟨E, hE, hz, hb⟩ := hap C hC ε hε
  exact ⟨E, hE, hz s₀ h0 h1, hb⟩

end HolomorphicQuotientLimits
open HolomorphicQuotientLimits

theorem zLim : ZetaDivisibilityClosure := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι l E G hl hE hT
    have hG : Continuous G := hT.continuous (Frequently.of_forall fun i => (hE i).1.continuous)
    refine zd_of_approx hG fun C hC ε hε => ?_
    have hU := tendstoLocallyUniformly_iff_forall_isCompact.1 hT C hC
    obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
    refine ⟨E i, (hE i).1, (hE i).2, fun z hz => ?_⟩
    have := hi z hz
    rw [dist_eq_norm] at this
    exact this.le
  · intro E hE hap
    exact zd_of_approx hE.continuous hap
  · intro ι E hE hb
    have hd : Differentiable ℂ fun s => ∑' i, E i s := by
      intro s
      obtain ⟨b, hs, hbd⟩ := hb (closedBall s 1) (isCompact_closedBall s 1)
      have h1 := Complex.differentiableOn_tsum_of_summable_norm (F := E) (U := ball s 1) hs
        (fun i => (hE i).1.differentiableOn) isOpen_ball
        (fun i w hw => hbd i w (ball_subset_closedBall hw))
      exact h1.differentiableAt (ball_mem_nhds s one_pos)
    refine ⟨hd, zd_of_approx hd.continuous fun C hC ε hε => ?_⟩
    obtain ⟨b, hs, hbd⟩ := hb C hC
    have hU := tendstoUniformlyOn_tsum (f := E) hs (s := C) hbd
    obtain ⟨S, hS⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
    refine ⟨fun s => ∑ i ∈ S, E i s, ?_, ?_, fun z hz => ?_⟩
    · intro s
      exact DifferentiableAt.fun_sum fun i _ => (hE i).1 s
    · intro s₀ h0 h1
      have h2 : (∑ i ∈ S, E i) =O[𝓝 s₀] riemannZeta := IsBigO.sum fun i _ => (hE i).2 s₀ h0 h1
      have h3 : (fun s => ∑ i ∈ S, E i s) = ∑ i ∈ S, E i := by
        ext s
        simp [Finset.sum_apply]
      rw [h3]
      exact h2
    · have := hS z hz
      rw [dist_eq_norm] at this
      exact this.le

theorem entireQuotientOfZetaDivisible_holds : EntireQuotientOfZetaDivisible := by
  intro K _ _ Z hZ hD
  obtain ⟨hd, hE, hj⟩ := hZ
  obtain ⟨g, hg, hq⟩ := glob hd differentiable_entireZetaFactor entireZetaFactor_eventually_ne_zero (all_O hd hj hD)
  refine ⟨g, hg, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at hs
  have h1 := hq s (entireZetaFactor_ne_zero_of_one_le_re hs.le)
  rw [hE s hs, entireZetaFactor_of_ne_one hs1] at h1
  apply mul_left_cancel₀ (sub_ne_zero.2 hs1)
  rw [h1]
  ring

end DedekindConjecture
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open ArtinSatoTate.FormalEulerProduct (ph gw ph_ne_zero_and_count_normalizedFactors primeIdealProd_injective exists_primeIdealProd_eq hI hI_summable zeta_eq idealTerm_primeIdealProd hasSum_S)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def Good (T : Finset (Pl K)) (𝔞 : Ideal (𝓞 K)) : Prop := 𝔞 ≠ ⊥ ∧ ∀ w ∈ T, ¬ 𝔞 ≤ w.asIdeal

theorem ph_le_asIdeal_iff_ne_zero (e : Pl K →₀ ℕ) (w : Pl K) : ph K e ≤ w.asIdeal ↔ e w ≠ 0 := by
  have h := ph_ne_zero_and_count_normalizedFactors K e
  rw [← h.2 w, Multiset.count_ne_zero, Ideal.mem_normalizedFactors_iff h.1]
  exact ⟨fun h' => ⟨w.isPrime, h'⟩, fun h' => h'.2⟩

abbrev ExponentsVanishingOn (T : Finset (Pl K)) := {e : Pl K →₀ ℕ // ∀ w ∈ T, e w = 0}

def splitE (T : Finset (Pl K)) : {e : Pl K →₀ ℕ // e.support ⊆ T} × ExponentsVanishingOn T ≃ (Pl K →₀ ℕ) where
  toFun p := p.1.1 + p.2.1
  invFun e := (⟨e.filter (· ∈ T), fun v hv => by
      rw [Finsupp.support_filter] at hv; exact (Finset.mem_filter.1 hv).2⟩,
    ⟨e.filter (· ∉ T), fun w hw => by rw [Finsupp.filter_apply, if_neg (not_not.2 hw)]⟩)
  left_inv := by
    rintro ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext v
      by_cases hv : v ∈ T
      · simp [hv, h2 v hv]
      · have : e1 v = 0 := Finsupp.notMem_support_iff.1 fun h => hv (h1 h)
        simp [hv, this]
    · ext v
      by_cases hv : v ∈ T
      · simp [hv, h2 v hv]
      · have : e1 v = 0 := Finsupp.notMem_support_iff.1 fun h => hv (h1 h)
        simp [hv, this]
  right_inv e := Finsupp.filter_add_filter_not e (· ∈ T)

theorem gw_add_eq_mul (w : Pl K → ℂ) (e f : Pl K →₀ ℕ) : gw w (e + f) = gw w e * gw w f := by
  unfold gw
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem zeta_good (T : Finset (Pl K)) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun 𝔞 : {𝔞 : Ideal (𝓞 K) // Good T 𝔞} => (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s))
      (dedekindZeta K s * ∏ w ∈ T, (1 - (SymplecticTransfer.qv w : ℂ) ^ (-s))) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  set wv : Pl K → ℂ := fun v => (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) with hwv
  have hw : ∀ v : Pl K, ‖wv v‖ < 1 := fun v => by
    have h2 := DirichletSeriesPositivity.two_le_norm K v
    rw [hwv]
    simp only
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2) (by simp; linarith)
  have hg : Summable fun e => ‖gw wv e‖ := by
    simpa only [Function.comp_def, idealTerm_primeIdealProd K h0] using (hI_summable K hs).comp_injective (primeIdealProd_injective K)
  have hz : (∑' e, gw wv e) = dedekindZeta K s := by
    rw [zeta_eq K hs, tsum_congr fun e => (idealTerm_primeIdealProd K h0 e).symm]
    refine (primeIdealProd_injective K).tsum_eq fun I hI' => ?_
    refine exists_primeIdealProd_eq K I fun h => hI' ?_
    simp [h, hI, h0, Complex.zero_cpow]
  have hzs : HasSum (gw wv) (dedekindZeta K s) := hz ▸ hg.of_norm.hasSum
  have hP := hasSum_S wv hw hg T
  have hD : Summable fun e : ExponentsVanishingOn T => ‖gw wv e.1‖ := hg.comp_injective Subtype.val_injective
  have hSg := hD.of_norm.hasSum
  set Sg := ∑' e : ExponentsVanishingOn T, gw wv e.1 with hSgd
  have hm : Summable fun x : {e : Pl K →₀ ℕ // e.support ⊆ T} × ExponentsVanishingOn T => gw wv x.1.1 * gw wv x.2.1 :=
    summable_mul_of_summable_norm (f := fun e : {e : Pl K →₀ ℕ // e.support ⊆ T} => gw wv e.1)
      (g := fun e : ExponentsVanishingOn T => gw wv e.1) (hg.comp_injective Subtype.val_injective) hD
  have hprod := hP.mul hSg hm
  have h3 : HasSum (gw wv) ((∏ p ∈ T, (1 - wv p)⁻¹) * Sg) :=
    (splitE T).hasSum_iff.1 (hprod.congr_fun fun x => gw_add_eq_mul wv x.1.1 x.2.1)
  have h4 := hzs.unique h3
  have hne : ∀ p : Pl K, 1 - wv p ≠ 0 := fun p h => by
    have := hw p
    rw [show wv p = 1 by linear_combination -h, norm_one] at this
    exact lt_irrefl _ this
  have hSgv : Sg = dedekindZeta K s * ∏ p ∈ T, (1 - wv p) := by
    rw [h4, mul_comm (∏ p ∈ T, (1 - wv p)⁻¹), mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one fun p _ => inv_mul_cancel₀ (hne p), mul_one]
  have hq : ∀ w : Pl K, (SymplecticTransfer.qv w : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) := fun w => by simp [SymplecticTransfer.qv]
  simp only [hq]
  rw [← hSgv]
  have hgood : ∀ e : ExponentsVanishingOn T, Good T (ph K e.1) := fun e =>
    ⟨(ph_ne_zero_and_count_normalizedFactors K e.1).1, fun w hw' h => (ph_le_asIdeal_iff_ne_zero e.1 w).1 h (e.2 w hw')⟩
  let E : ExponentsVanishingOn T ≃ {𝔞 : Ideal (𝓞 K) // Good T 𝔞} := Equiv.ofBijective (fun e => ⟨ph K e.1, hgood e⟩)
    ⟨fun a c h => Subtype.ext (primeIdealProd_injective K (congrArg Subtype.val h)), fun ⟨I, hI'⟩ => by
      obtain ⟨e, rfl⟩ := exists_primeIdealProd_eq K I hI'.1
      exact ⟨⟨e, fun w hw' => by
        by_contra h; exact hI'.2 w hw' ((ph_le_asIdeal_iff_ne_zero e w).2 h)⟩, rfl⟩⟩
  refine E.hasSum_iff.1 (hSg.congr_fun fun e => ?_)
  exact idealTerm_primeIdealProd K h0 e.1

theorem finite_places_above₄ (S : Finset (Pl F)) :
    {w : Pl K | ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = v.asIdeal}.Finite := by
  have hP : (∏ v ∈ S, v.asIdeal) ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have hI : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) (∏ v ∈ S, v.asIdeal) ≠ 0 := fun h =>
    hP ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))).1 h)
  refine (Ideal.finite_factors hI).subset ?_
  rintro w ⟨v, hv, e⟩
  refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 ?_)
  rw [e]
  exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv)

def TS (K : Type) [Field K] [NumberField K] [Algebra F K] (S : Finset (Pl F)) : Finset (Pl K) := (finite_places_above₄ S).toFinset

theorem good_iff {S : Finset (Pl F)} {𝔞 : Ideal (𝓞 K)} (h0 : 𝔞 ≠ ⊥) :
    Good (TS K S) 𝔞 ↔ ∀ v ∈ S, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap (𝓞 F) (𝓞 K) s ∈ 𝔞 := by
  constructor
  · intro hG v hv
    by_contra hc
    have hle : 𝔞.comap (algebraMap (𝓞 F) (𝓞 K)) ≤ v.asIdeal := fun s hs => by
      by_contra h; exact hc ⟨s, h, hs⟩
    have := v.isPrime
    obtain ⟨Q, hQ, hp, hcm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal 𝔞 hle
    have hb : Q ≠ ⊥ := fun h => h0 (le_bot_iff.1 (h ▸ hQ))
    exact hG.2 ⟨Q, hp, hb⟩ ((Set.Finite.mem_toFinset _).2 ⟨v, hv, hcm⟩) hQ
  · intro h
    refine ⟨h0, fun w hw hle => ?_⟩
    obtain ⟨v, hv, e⟩ := (Set.Finite.mem_toFinset _).1 hw
    obtain ⟨s, hs, hm⟩ := h v hv
    exact hs (e ▸ Ideal.mem_comap.2 (hle hm))

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain MeasureTheory
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)

theorem haar_sum {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (U : Subgroup G) (hUo : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G))
    {ι : Type} [Countable ι] (c : ι → ℂ) (hc : Summable fun i => ‖c i‖) (f : G → ℂ) (rep : ι → G) (Xs : ι → Set G)
    (hX : ∀ i y, y ∈ Xs i ↔ (rep i)⁻¹ * y ∈ U) (hd : Pairwise (Function.onFun Disjoint Xs))
    (hf : ∀ i, ∀ y ∈ Xs i, f y = c i) (h0 : ∀ y, (∀ i, y ∉ Xs i) → f y = 0) :
    Integrable f μ ∧ ∫ y, f y ∂μ = (μ.real U : ℂ) * ∑' i, c i := by
  have hpre : ∀ i, Xs i = (fun h => (rep i)⁻¹ * h) ⁻¹' (U : Set G) := fun i => by
    ext y; exact hX i y
  have hop : ∀ i, IsOpen (Xs i) := fun i => by
    rw [hpre]; exact hUo.preimage (continuous_const.mul continuous_id)
  have hm : ∀ i, MeasurableSet (Xs i) := fun i => (hop i).measurableSet
  have hμ : ∀ i, μ (Xs i) = μ U := fun i => by rw [hpre]; exact measure_preimage_mul μ _ _
  have hfin : μ (U : Set G) < ⊤ := hUc.measure_lt_top
  have hreal : ∀ i, μ.real (Xs i) = μ.real U := fun i => by simp [Measure.real, hμ]
  have hon : ∀ i, IntegrableOn f (Xs i) μ := fun i => by
    have h1 : IntegrableOn (fun _ => c i) (Xs i) μ :=
      integrableOn_const (by rw [hμ]; exact hfin.ne)
    exact h1.congr_fun (fun y hy => (hf i y hy).symm) (hm i)
  have hI : ∀ i, ∫ a in Xs i, f a ∂μ = (μ.real U : ℂ) * c i := fun i => by
    rw [setIntegral_congr_fun (hm i) (hf i), setIntegral_const, hreal, Complex.real_smul]
  have hIn : ∀ i, ∫ a in Xs i, ‖f a‖ ∂μ = μ.real U * ‖c i‖ := fun i => by
    rw [setIntegral_congr_fun (g := fun _ => ‖c i‖) (hm i) (fun y hy => by simp only [hf i y hy]),
      setIntegral_const, hreal, smul_eq_mul]
  have hsn : Summable fun i => ∫ a in Xs i, ‖f a‖ ∂μ := by
    simp only [hIn]; exact hc.mul_left _
  have hU := integrableOn_iUnion_of_summable_integral_norm hon hsn
  have hsup : Function.support f ⊆ ⋃ i, Xs i := fun y hy => by
    by_contra h
    exact hy (h0 y fun i hi => h (Set.mem_iUnion.2 ⟨i, hi⟩))
  have hint : Integrable f μ := (integrableOn_iff_integrable_of_support_subset hsup).1 hU
  refine ⟨hint, ?_⟩
  have hs := hasSum_integral_iUnion hm hd hU
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    by_contra h; exact hy (hsup h))] at hs
  simp only [hI] at hs
  rw [← hs.tsum_eq, tsum_mul_left]

theorem countable_ideal (K : Type) [Field K] [NumberField K] : Countable (Ideal (𝓞 K)) := by
  have h1 : Countable (𝓞 K) :=
    (RingOfIntegers.basis K).equivFun.toEquiv.injective.countable
  let f : Ideal (𝓞 K) → Finset (𝓞 K) := fun I => Classical.choose (IsNoetherian.noetherian I)
  have hf : ∀ I, Submodule.span (𝓞 K) (f I : Set (𝓞 K)) = I := fun I =>
    Classical.choose_spec (IsNoetherian.noetherian I)
  refine Function.Injective.countable (f := f) fun I J h => ?_
  rw [← hf I, ← hf J, h]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def StandardCompactOpenSubgroup (n : ℕ) (S : Finset (Pl F)) : Subgroup (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S) where
  carrier := {k | ∀ w, SimpleTraceFormula.cp w k.1 ∈ IntegralGLSubgroup w (Fin n)}
  mul_mem' := fun {a c} ha hc w => by
    rw [Subgroup.coe_mul, map_mul]; exact mul_mem (ha w) (hc w)
  one_mem' := fun w => by rw [Subgroup.coe_one, map_one]; exact one_mem _
  inv_mem' := fun {a} ha w => by
    rw [Subgroup.coe_inv, map_inv]; exact inv_mem (ha w)

theorem standardCompactOpenSubgroup_fiber (S : Finset (Pl F)) : (StandardCompactOpenSubgroup n S : Set (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S)) = SimpleTraceFormula.one S ⁻¹' {1} := by
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff, SimpleTraceFormula.one, SetLike.mem_coe]
  constructor
  · intro h
    have h' : ∀ w, SimpleTraceFormula.cp w k.1 ∈ IntegralGLSubgroup w (Fin n) := h
    rw [if_pos h']
  · intro h; by_contra hc
    have hc' : ¬ ∀ w, SimpleTraceFormula.cp w k.1 ∈ IntegralGLSubgroup w (Fin n) := hc
    rw [if_neg hc'] at h; exact zero_ne_one h

theorem standardCompactOpenSubgroup_open (Sf : SimpleTraceFormula.Soft F n) (S : Finset (Pl F)) : IsOpen (StandardCompactOpenSubgroup n S : Set (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S)) := by
  rw [standardCompactOpenSubgroup_fiber]; exact (Sf.one_locConstCompact S).1.isOpen_fiber 1

theorem standardCompactOpenSubgroup_compact (Sf : SimpleTraceFormula.Soft F n) (S : Finset (Pl F)) : IsCompact (StandardCompactOpenSubgroup n S : Set (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S)) := by
  refine IsCompact.of_isClosed_subset (Sf.one_locConstCompact S).2 ?_ ?_
  · rw [standardCompactOpenSubgroup_fiber]; exact (Sf.one_locConstCompact S).1.isClosed_fiber 1
  · intro k hk
    refine subset_tsupport _ ?_
    rw [standardCompactOpenSubgroup_fiber] at hk
    rw [Function.mem_support, show SimpleTraceFormula.one S k = 1 from hk]; exact one_ne_zero

variable {b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)} {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)}

theorem Lam_mul {x k : SimpleTraceFormula.GF F n} (hk : ∀ w, SimpleTraceFormula.cp w k ∈ IntegralGLSubgroup w (Fin n)) : Lam b (x * k) = Lam b x := by
  ext α
  refine forall_congr' fun v => ?_
  rw [map_mul, Units.val_mul, ← vecMul_vecMul, norm_vecMul_le_one_iff_of_mem_integralGL (hk v)]

theorem Id_mul {x k : SimpleTraceFormula.GF F n} (hk : ∀ w, SimpleTraceFormula.cp w k ∈ IntegralGLSubgroup w (Fin n)) : LatticeColonIdeal b (x * k) = LatticeColonIdeal b x := by
  ext β
  show (∀ α ∈ Lam b (x * k), _) ↔ (∀ α ∈ Lam b x, _)
  rw [Lam_mul hk]

theorem Cond_mul {x k : SimpleTraceFormula.GF F n} (hk : ∀ w, SimpleTraceFormula.cp w k ∈ IntegralGLSubgroup w (Fin n)) (hS : ∀ v ∈ S, SimpleTraceFormula.cp v k = 1)
    (hx : Cond b γ S x) : Cond b γ S (x * k) := by
  refine ⟨fun v hv => by rw [map_mul, hx.1 v hv, hS v hv, one_mul], fun w hw => ⟨?_, ?_⟩⟩
  · have e : (SimpleTraceFormula.cp w (x * k))⁻¹ * gv w γ * SimpleTraceFormula.cp w (x * k) =
        (SimpleTraceFormula.cp w k)⁻¹ * ((SimpleTraceFormula.cp w x)⁻¹ * gv w γ * SimpleTraceFormula.cp w x) * SimpleTraceFormula.cp w k := by
      rw [map_mul]; group
    rw [e]
    exact mul_mem (mul_mem (inv_mem (hk w)) (hx.2 w hw).1) (hk w)
  · rw [map_mul, Units.val_mul, ← vecMul_vecMul, norm_vecMul_le_one_iff_of_mem_integralGL (hk w)]
    exact (hx.2 w hw).2

theorem mem_GS_iff_component_eq_one {x : SimpleTraceFormula.GF F n} : x ∈ SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S ↔ ∀ v ∈ S, SimpleTraceFormula.cp v x = 1 := by
  simp [SimpleTraceFormula.FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem cpow_norm {N : ℕ} (h : N ≠ 0) (s : ℂ) : ((((N : ℝ)⁻¹ : ℝ)) : ℂ) ^ s = (N : ℂ) ^ (-s) := by
  have harg : (N : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_pos.ne
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.inv_cpow _ _ harg, Complex.cpow_neg]

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain MeasureTheory
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
open SimpleTraceFormula
open SymplecticTransfer (IntegralGLSubgroup)
open goods

theorem goodPlacesPartialZeta_of_classNumberOne (h : ClassNumberOneGL) : GoodPlacesPartialZeta := by
  intro F K _ _ _ _ _ _ n b θ γ S μ hγ hg hμ
  have Sf := SimpleTraceFormula.soft F n
  have H : goods.Hyp b θ γ S := ⟨hγ, hg⟩
  have hB : BorelSpace (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S) := ⟨rfl⟩
  have hUo := standardCompactOpenSubgroup_open Sf S
  have hUc := standardCompactOpenSubgroup_compact Sf S
  have hCI : Countable (Ideal (𝓞 K)) := countable_ideal K
  have hrep : ∀ i : {𝔞 : Ideal (𝓞 K) // Good (TS K S) 𝔞},
      ∃ x : SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S, Cond b γ S x.1 ∧ goods.LatticeColonIdeal b x.1 = i.1 := fun i => by
    obtain ⟨x, hx, e⟩ := exists_of_ideal Sf H i.1 i.2.1 ((good_iff i.2.1).1 i.2)
    exact ⟨⟨x, mem_GS_iff_component_eq_one.2 hx.1⟩, hx, e⟩
  choose rep hr1 hr2 using hrep
  let Xs : {𝔞 : Ideal (𝓞 K) // Good (TS K S) 𝔞} → Set (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S) :=
    fun i => {y | Cond b γ S y.1 ∧ goods.LatticeColonIdeal b y.1 = i.1}
  have hX : ∀ i y, y ∈ Xs i ↔ (rep i)⁻¹ * y ∈ StandardCompactOpenSubgroup n S := fun i y => by
    constructor
    · rintro ⟨hy, e⟩ w
      show SimpleTraceFormula.cp w ((rep i)⁻¹ * y).1 ∈ IntegralGLSubgroup w (Fin n)
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      exact inj_id h H (hr1 i) hy ((hr2 i).trans e.symm) w
    · intro hk
      have e : y.1 = (rep i).1 * ((rep i)⁻¹ * y).1 := by simp
      have hS : ∀ v ∈ S, SimpleTraceFormula.cp v ((rep i)⁻¹ * y).1 = 1 := mem_GS_iff_component_eq_one.1 ((rep i)⁻¹ * y).2
      show Cond b γ S y.1 ∧ goods.LatticeColonIdeal b y.1 = i.1
      rw [e]
      exact ⟨Cond_mul hk hS (hr1 i), (Id_mul hk).trans (hr2 i)⟩
  have hd : Pairwise (Function.onFun Disjoint Xs) := fun i j hij =>
    Set.disjoint_left.2 fun y h1 h2 => hij (Subtype.ext (h1.2.symm.trans h2.2))
  have hpos : 0 < μ.real (StandardCompactOpenSubgroup n S : Set (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S)) := by
    refine ENNReal.toReal_pos (hUo.measure_pos μ ⟨1, one_mem _⟩).ne' hUc.measure_lt_top.ne
  refine ⟨μ.real (StandardCompactOpenSubgroup n S : Set (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S)), TS K S, hpos, fun s hs => ?_⟩
  have hsum := zeta_good (TS K S) hs
  have main := haar_sum μ (StandardCompactOpenSubgroup n S) hUo hUc
    (fun i : {𝔞 : Ideal (𝓞 K) // Good (TS K S) 𝔞} => (Ideal.absNorm i.1 : ℂ) ^ (-s))
    ((ArtinSatoTate.FormalEulerProduct.hI_summable K hs).comp_injective Subtype.val_injective) (oS S γ (vec b) s) rep Xs hX hd
    (by
      rintro i y ⟨hy, e⟩
      obtain ⟨δ, hδ⟩ := h F n y.1
      obtain ⟨δo, hδo⟩ := exists_int_mat (delta_int H hy hδ)
      have ha := adF_id H hy hδ hδo (lam_frac H hy hδ)
      have N0 : Ideal.absNorm i.1 ≠ 0 := fun h0 => i.2.1 (Ideal.absNorm_eq_zero_iff.1 h0)
      unfold oS
      rw [if_pos hy.2, one_mul, ha, e]
      exact cpow_norm N0 s)
    (by
      intro y hy
      unfold oS
      rw [if_neg, zero_mul]
      intro hc
      have hy' : Cond b γ S y.1 := ⟨mem_GS_iff_component_eq_one.1 y.2, hc⟩
      obtain ⟨δ, hδ⟩ := h F n y.1
      have hne := id_ne H hy' (lam_frac H hy' hδ)
      exact hy ⟨_, (good_iff hne).2 (id_S H hy' hδ)⟩ ⟨hy', rfl⟩)
  refine ⟨main.1, ?_⟩
  rw [main.2, hsum.tsum_eq]

end DedekindConjecture
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (rationalToAdelicGL₄)
open SimpleTraceFormula (cp GF)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace locs
variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] {n : ℕ}
theorem exists_pi (v : Pl F) : ∃ π : 𝓞 F, v.asIdeal = Ideal.span {π} ∧ (π : F) ≠ 0 ∧ ‖toV v (π : F)‖ = (SymplecticTransfer.qv v)⁻¹ ∧
    ∀ u : Pl F, u ≠ v → ‖toV u (π : F)‖ = 1 := by
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hπ' : v.asIdeal = Ideal.span {π} := hπ
  have h0 : π ≠ 0 := fun h => v.ne_bot (by rw [hπ', h]; simp)
  have hne : (π : F) ≠ 0 := fun h => h0 (RingOfIntegers.ext h)
  refine ⟨π, hπ', hne, ?_, fun u hu => ?_⟩
  · have h1 := HeightOneSpectrum.intValuation_singleton v h0 hπ'
    have h2 : Valued.v (toV v (algebraMap (𝓞 F) F π)) = WithZero.exp (-1 : ℤ) := by
      rw [← h1, ← HeightOneSpectrum.valuation_of_algebraMap (K := F),
        ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      rfl
    have := SymplecticTransfer.norm_of_val v h2
    rw [_root_.zpow_neg_one] at this
    exact this
  · refine (SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) π).antisymm (not_lt.1 fun hl => hu ?_)
    rw [SymplecticTransfer.norm_toCompletion_lt_one_iff₂] at hl
    have : v.asIdeal ≤ u.asIdeal := by rw [hπ']; exact (Ideal.span_singleton_le_iff_mem _).2 hl
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top this).symm
theorem exists_approx (v : Pl F) (y : Fv F v) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : F, ‖y - toV v r‖ < ε ∧ ∀ w : Pl F, w ≠ v → ‖toV w r‖ ≤ 1 := by
  obtain ⟨π, hs, h0, hv, hw⟩ := exists_pi v
  obtain ⟨f, hf⟩ := (SymplecticTransfer.denseRange_toCompletion₃ v).exists_dist_lt y hε
  rw [dist_eq_norm] at hf
  obtain ⟨a, b, hb, hfe⟩ := IsFractionRing.div_surjective (A := 𝓞 F) f
  have hfe' : (a : F) / (b : F) = f := hfe
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hπu : ¬ IsUnit π := fun h => v.isPrime.ne_top (by rw [hs]; exact Ideal.span_singleton_eq_top.2 h)
  obtain ⟨b', hbe, hnd⟩ := (FiniteMultiplicity.of_not_isUnit hπu hb0).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity π b = k at hbe
  have hb1 : b' ∉ v.asIdeal := fun h => hnd (by rw [hs] at h; exact Ideal.mem_span_singleton.1 h)
  obtain ⟨c, i, hi, e⟩ := v.isMaximal.exists_inv hb1
  rw [hs] at hi
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hi
  have hcop : IsCoprime π b' := ⟨t, c, by rw [← e]; ring⟩
  have hA : 0 < ‖toV v f‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hA) (SymplecticTransfer.inv_residueCard_lt_one₂ v)
  obtain ⟨u, c', e'⟩ := hcop.pow_left (m := N)
  have eF : (u : F) * (π : F) ^ N + (c' : F) * (b' : F) = 1 := by
    have := congrArg (fun z : 𝓞 F => (z : F)) e'
    simpa using this
  have hb2 : (b' : F) ≠ 0 := fun h => hb0 (by
    rw [hbe, show b' = 0 from RingOfIntegers.ext h, mul_zero])
  refine ⟨f * ((c' : F) * (b' : F)), ?_, fun w hwv => ?_⟩
  · have e1 : toV v f - toV v (f * ((c' : F) * (b' : F))) = toV v f * (toV v (u : F) * toV v (π : F) ^ N) := by
      have e0 : f - f * ((c' : F) * (b' : F)) = f * ((u : F) * (π : F) ^ N) := by linear_combination (-f) * eF
      rw [← map_sub, e0, map_mul, map_mul, map_pow]
    have h3 : ‖toV v f - toV v (f * ((c' : F) * (b' : F)))‖ < ε := by
      rw [e1, norm_mul, norm_mul, norm_pow, hv]
      have h4 : ‖toV v (u : F)‖ * (SymplecticTransfer.qv v)⁻¹ ^ N ≤ (SymplecticTransfer.qv v)⁻¹ ^ N := by
        simpa using mul_le_mul_of_nonneg_right (SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) u) (q0 v N)
      have h5 : (‖toV v f‖ + 1) * (SymplecticTransfer.qv v)⁻¹ ^ N < ε := by
        rw [lt_div_iff₀ hA] at hN; linarith
      nlinarith [norm_nonneg (toV v f), q0 v N]
    rw [show y - toV v (f * ((c' : F) * (b' : F))) = (y - toV v f) + (toV v f - toV v (f * ((c' : F) * (b' : F)))) by ring]
    exact SymplecticTransfer.norm_add_lt_of_lt_local hf h3
  · have e2 : f * ((c' : F) * (b' : F)) = ((c' * a : 𝓞 F) : F) / (π : F) ^ k := by
      rw [← hfe', hbe]; push_cast; field_simp
    rw [e2, map_div₀, norm_div, map_pow, norm_pow, hw w hwv, one_pow, div_one]
    exact SymplecticTransfer.norm_toCompletion_integer_le_one _
theorem gv_val_apply_eq_toV (w : Pl F) (δ : GL (Fin n) F) (i j : Fin n) : (gv w δ).val i j = toV w (δ.val i j) := rfl
theorem localGL_map_mul (w : Pl F) (a b : GL (Fin n) F) : gv w (a * b) = gv w a * gv w b := by
  simp [gv, map_mul]
theorem localGL_one (w : Pl F) : gv w (1 : GL (Fin n) F) = 1 := by simp [gv]
theorem one_place (v : Pl F) (g : GLv (Fin n) v) : ∃ δ : GL (Fin n) F, (gv v δ)⁻¹ * g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧
    ∀ w : Pl F, w ≠ v → gv w δ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  obtain ⟨π, hs, h0, hv, hw⟩ := exists_pi v
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper g n
  have hU : ∀ i j : Fin n, j < i → (g * k).val i j = 0 := fun i j h => H i j h (by omega)
  have hdet : ((g * k).val).det = ∏ i, (g * k).val i i := Matrix.det_of_upperTriangular fun i j h => hU i j h
  have hd : ∀ i, (g * k).val i i ≠ 0 := fun i hi => (g * k).det_ne_zero (by
    rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  choose e he using fun i => SymplecticTransfer.exists_norm_zpow (hd i)
  let c : Fin n → F := fun i => (π : F) ^ (-(e i))
  have hc0 : ∀ i, c i ≠ 0 := fun i => zpow_ne_zero _ h0
  have hcv : ∀ i, ‖toV v (c i)‖ = ‖(g * k).val i i‖ := fun i => by
    simp only [c]; rw [map_zpow₀, norm_zpow, hv, he, _root_.inv_zpow', neg_neg]
  have hcw : ∀ w : Pl F, w ≠ v → ∀ i, ‖toV w (c i)‖ = 1 := fun w hwv i => by
    simp only [c]; rw [map_zpow₀, norm_zpow, hw w hwv, _root_.one_zpow]
  let t : Fin n → (Fv F v)ˣ := fun i => Units.mk0 (toV v (c i) / (g * k).val i i)
    (div_ne_zero ((map_ne_zero _).2 (hc0 i)) (hd i))
  have ht : SymplecticTransfer.dg t ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun i => by
    simp only [t, Units.val_mk0]; rw [norm_div, hcv i, div_self (norm_ne_zero_iff.2 (hd i))]
  let G : GLv (Fin n) v := g * k * SymplecticTransfer.dg t
  have hG : ∀ i j, G.val i j = (g * k).val i j * (t j).val := fun i j => by
    show ((g * k).val * diagonal fun i => (t i).val) i j = _
    rw [Matrix.mul_diagonal]
  obtain ⟨b, hb⟩ := exists_bd (G⁻¹).val
  have hq : 0 < (SymplecticTransfer.qv v)⁻¹ ^ (b + 1) := pow_pos (SymplecticTransfer.inv_residueCard_pos₂ v) _
  choose r hr1 hr2 using fun p : Fin n × Fin n => exists_approx v (G.val p.1 p.2) hq
  let ν : Matrix (Fin n) (Fin n) F := of fun i j => if i = j then c i else if i < j then r (i, j) else 0
  have hνd : ν.det = ∏ i, c i := by
    rw [Matrix.det_of_upperTriangular]
    · simp [ν]
    · intro i j h
      have h' : j < i := h
      simp [ν, h'.ne', h'.not_gt]
  have hν0 : ν.det ≠ 0 := by rw [hνd]; exact Finset.prod_ne_zero_iff.2 fun i _ => hc0 i
  let δ : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero ν hν0
  refine ⟨δ, ?_, fun w hwv => ?_⟩
  · have hce : IsCongruentModPower (b + 1) (gv v δ).val G.val := fun i j => by
      rw [Matrix.sub_apply, gv_val_apply_eq_toV]
      show ‖toV v (ν i j) - G.val i j‖ ≤ _
      rcases lt_trichotomy i j with h | rfl | h
      · simp only [ν, of_apply, if_neg h.ne, if_pos h]
        rw [norm_sub_rev]; exact (hr1 (i, j)).le
      · simp only [ν, of_apply, if_true]
        rw [hG, show (t i).val = toV v (c i) / (g * k).val i i from rfl, mul_div_cancel₀ _ (hd i)]
        simpa using hq.le
      · simp only [ν, of_apply, if_neg h.ne', if_neg h.not_gt]
        rw [hG, hU i j h]
        simpa using hq.le
    have h1 := small hb le_rfl hce
    rw [show (G⁻¹).val * G.val = 1 from G.inv_mul] at h1
    have h2 : G⁻¹ * gv v δ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos).2 h1)
    have e3 : (gv v δ)⁻¹ * g = (G⁻¹ * gv v δ)⁻¹ * (SymplecticTransfer.dg t)⁻¹ * k⁻¹ := by simp only [G]; group
    rw [e3]
    exact mul_mem (mul_mem (inv_mem h2) (inv_mem ht)) (inv_mem hk)
  · rw [SymplecticTransfer.mem_integralGL_iff_norm_det]
    refine ⟨fun i j => ?_, ?_⟩
    · rw [gv_val_apply_eq_toV]
      show ‖toV w (ν i j)‖ ≤ 1
      simp only [ν, of_apply]
      split_ifs
      · exact (hcw w hwv i).le
      · exact hr2 _ w hwv
      · simp
    · have e4 : (gv w δ).val = (toV w).mapMatrix ν := by ext i j; rfl
      rw [e4, ← RingHom.map_det, hνd, map_prod, norm_prod]
      exact Finset.prod_eq_one fun i _ => hcw w hwv i
theorem clear (S : Finset (Pl F)) : ∀ x : GF F n, (∀ w ∉ S, cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) →
    ∃ δ : GL (Fin n) F, ∀ v, (gv v δ)⁻¹ * cp v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  induction S using Finset.induction_on with
  | empty => exact fun x h => ⟨1, fun v => by simpa [localGL_one] using h v (by simp)⟩
  | insert v S _ ih =>
    intro x h
    obtain ⟨δ₀, h1, h2⟩ := one_place v (cp v x)
    have hx : ∀ w, cp w ((rationalToAdelicGL₄ F _ δ₀).2⁻¹ * x) = (gv w δ₀)⁻¹ * cp w x := fun w => by
      rw [map_mul, map_inv]; rfl
    obtain ⟨δ', h3⟩ := ih _ fun w hw => by
      rw [hx]
      by_cases hwv : w = v
      · subst hwv; exact h1
      · exact mul_mem (inv_mem (h2 w hwv)) (h w (by simp [hwv, hw]))
    refine ⟨δ₀ * δ', fun w => ?_⟩
    have := h3 w
    rw [hx] at this
    rw [localGL_map_mul, _root_.mul_inv_rev, mul_assoc]; exact this
theorem classNumberOneGL_holds : ClassNumberOneGL := by
  intro F _ _ _ n x
  have hf := Filter.eventually_cofinite.1 ((SimpleTraceFormula.soft F n).ae x)
  exact clear hf.toFinset x fun w hw => by
    by_contra h; exact hw (hf.mem_toFinset.2 h)
end locs
end DedekindConjecture
end
end
section
noncomputable section
namespace DedekindConjecture
theorem localOtherBadPlaces_holds : LocalOtherBadPlaces := locs.localOtherBadPlaces_proof
theorem cN1 : ClassNumberOneGL := locs.classNumberOneGL_holds
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.caps
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr
open SymplecticTransfer (rt)
variable {n : ℕ} {H : Type} [Group H]
def Z0 (u : G ℝ n → ℂ) : Prop := (Continuous fun k : MaximalCompactGL ℝ n => u k.1) ∧ ∫ k : MaximalCompactGL ℝ n, u k.1 ∂hm _ = 0
theorem cI {u : MaximalCompactGL ℝ n → ℂ} (h : Continuous u) : Integrable u (hm _) :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
def ZeroIntegralSubmodule (n : ℕ) : Submodule ℂ (G ℝ n → ℂ) where
  carrier := {u | Z0 u}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, by
    simp only [Pi.add_apply]; rw [integral_add (cI ha.1) (cI hb.1), ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' := fun c a ha => ⟨ha.1.const_smul c, by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul, ha.2, mul_zero]⟩
def TranslatesZeroIntegralSubmodule (j : G ℝ n →* H) : Submodule ℂ (H → ℂ) := ⨅ g, (ZeroIntegralSubmodule n).comap (LinearMap.funLeft ℂ ℂ fun x => g * j x)
theorem mem_translatesZeroIntegralSubmodule {j : G ℝ n →* H} {φ : H → ℂ} : φ ∈ TranslatesZeroIntegralSubmodule j ↔ ∀ g, Z0 fun x => φ (g * j x) := by
  simp only [TranslatesZeroIntegralSubmodule, Submodule.mem_iInf]; rfl
theorem rot_K {a b : Fin n} (ne : a ≠ b) {θ : ℝ} {r : G ℝ n} (hr : IsRot a b θ r) : r ∈ MaximalCompactGL ℝ n := mem_unitaryMaximalCompact.2 (by
  have e : r.valᴴ = rot a b (-θ) := by
    rw [rot_val ne hr]
    simp only [rot, Real.cos_neg, Real.sin_neg, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_sub, transpose_one, transpose_single]
    module
  rw [e, rot_val ne hr, rot_mul ne, neg_add_cancel, rot_zero])
theorem r_cont {a b : Fin n} (hab : a ≠ b) {r : ℝ → G ℝ n} (hr : ∀ θ, IsRot a b θ (r θ)) : Continuous r := by
  refine LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuous_iff.2 ?_
  have : (Units.val ∘ r) = fun θ => rot a b θ := funext fun θ => rot_val hab (hr θ)
  rw [this]
  unfold rot
  fun_prop
theorem avg_left (f : G ℝ n → ℂ) {k} (hk : k ∈ MaximalCompactGL ℝ n) :
    ∫ x : MaximalCompactGL ℝ n, f (k * x.1) ∂hm _ = ∫ x : MaximalCompactGL ℝ n, f x.1 ∂hm _ :=
  integral_mul_left_eq_self (μ := hm (MaximalCompactGL ℝ n)) (fun x => f x.1) ⟨k, hk⟩
theorem avg_one {f : G ℝ n → ℂ} (cf : Continuous f) {a b : Fin n} (ne : a ≠ b) {m} (h : Four a b m f) :
    ∫ x : MaximalCompactGL ℝ n, f x.1 ∂hm _ = 0 := by
  choose r hr using AutomorphicRepresentationsGL.BadulescuRenardClassification.ex_rot ne
  have c : Continuous fun p : ℝ × MaximalCompactGL ℝ n => f (r p.1 * p.2.1) :=
    cf.comp (((r_cont ne hr).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have p : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨B, hB⟩ := (isCompact_univ (X := MaximalCompactGL ℝ n)).exists_bound_of_continuousOn (cf.comp continuous_subtype_val).continuousOn
  have i : Integrable (Function.uncurry fun (θ : ℝ) (x : MaximalCompactGL ℝ n) => f (r θ * x.1))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (hm _)) :=
    Integrable.of_bound c.aestronglyMeasurable B (.of_forall fun q => hB ⟨_, mul_mem (rot_K ne (hr q.1)) q.2.2⟩ trivial)
  have e := integral_integral_swap i
  have z : ∀ x : MaximalCompactGL ℝ n, ∫ θ in Set.Ioc 0 (2 * Real.pi), f (r θ * x.1) = 0 := fun x => by
    have := h r hr 0 x.1 (by simp)
    rw [intervalIntegral.integral_of_le p] at this
    simpa using this
  simp only [z, fun θ => avg_left f (rot_K ne (hr θ)), integral_zero, integral_const, smul_eq_zero] at e
  refine e.resolve_left ?_
  simp [Real.pi_pos.le]
theorem mem_ZA_of_mem_prin_of_four {χ} {f : G ℝ n → ℂ} (hf : f ∈ principalSeriesKFinite χ) {a b : Fin n} (ne : a ≠ b) {m} (h : Four a b m f) :
    f ∈ TranslatesZeroIntegralSubmodule (MonoidHom.id _) := mem_translatesZeroIntegralSubmodule.2 fun g => by
  have cf := RamanujanSelberg.GLIntegrationByParts.sc hf.1
  refine ⟨cf.comp (continuous_const.mul continuous_subtype_val), ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
  simp only [MonoidHom.id_apply, mul_assoc, hf.2.2 b _ hb]
  rw [integral_const_mul, avg_left f hk, avg_one cf ne h, mul_zero]
theorem avg_std {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε} (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim)
    {i c x} (hi : a i = (.inr c, x)) : realStandardModule β a ε ≤ TranslatesZeroIntegralSubmodule (MonoidHom.id _) := by
  have h2 : 1 < Fintype.card (β.B i) := by rw [hc, hi]; simp [SymmetricPowerDeduction.RI.dim]
  obtain ⟨p, q, pq⟩ : ∃ p q : β.B i, p.1 < q.1 := by
    obtain ⟨p, q, pq⟩ := Fintype.one_lt_card_iff.1 h2
    rcases lt_or_gt_of_ne (Subtype.val_injective.ne pq) with h | h
    exacts [⟨p, q, h⟩, ⟨q, p, h⟩]
  refine Submodule.span_le.2 fun f hf => mem_ZA_of_mem_prin_of_four hf.1 pq.ne (m := (c.1 : ℕ)) ?_
  exact hf.2 p.1 q.1 c x pq (p.2.trans q.2.symm) (by rw [p.2, hi])
theorem avg_T {j : G ℝ n →* H} {P V T} (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P)
    (h0 : f ∈ TranslatesZeroIntegralSubmodule (MonoidHom.id _)) : T f ∈ TranslatesZeroIntegralSubmodule j := mem_translatesZeroIntegralSubmodule.2 fun g => by
  let W := Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact ℝ (Fin n)))
  have : FiniteDimensional ℂ W := (hP f hf).2.1
  let v : MaximalCompactGL ℝ n → W := fun k => ⟨rt k.1 f, Submodule.subset_span ⟨k.1, k.2, rfl⟩⟩
  let L : G ℝ n → W →ₗ[ℂ] ℂ := fun x => LinearMap.proj x ∘ₗ W.subtype
  have key : ∀ l ∈ Submodule.span ℂ (Set.range L), (Continuous fun k => l (v k)) ∧ ∫ k, l (v k) ∂hm _ = 0 := fun l hl => by
    induction hl using Submodule.span_induction with
    | mem l h => obtain ⟨x, rfl⟩ := h; exact mem_translatesZeroIntegralSubmodule.1 h0 x
    | zero => exact ⟨continuous_const, by simp⟩
    | add a b _ _ ha hb => exact ⟨ha.1.add hb.1, by
        simp only [LinearMap.add_apply]; rw [integral_add (cI ha.1) (cI hb.1), ha.2, hb.2, add_zero]⟩
    | smul c a _ ha => exact ⟨ha.1.const_smul c, by
        simp only [LinearMap.smul_apply, smul_eq_mul]; rw [integral_const_mul, ha.2, mul_zero]⟩
  have := key (LinearMap.proj g ∘ₗ T ∘ₗ W.subtype) (FiniteDimensional.mem_span_of_iInf_ker_le_ker fun y hy => by
    have : y = 0 := Subtype.ext (funext fun x => (Submodule.mem_iInf _).1 hy x)
    rw [this]; exact zero_mem _)
  have e : ∀ k, (LinearMap.proj g ∘ₗ T ∘ₗ W.subtype : W →ₗ[ℂ] ℂ) (v k) = T f (g * j k.1) := fun k =>
    congrFun ((hT f hf).2.1 k.1 k.2) g
  simpa only [e, Z0] using this
end DedekindConjecture.caps
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr DedekindConjecture.caps in
theorem DedekindConjecture.caps.sph : DedekindConjecture.SphericalImaginaryInfinitesimalChar := by
  intro K _ _ n π w h0 ⟨ψ, hψ, ne, fx⟩ z hz
  simp only [DedekindConjecture.lamR, pz, restrictRealParameterToComplex, Multiset.mem_map, Multiset.mem_bind] at hz
  obtain ⟨_, ⟨⟨c | c, x⟩, ha, hb⟩, rfl⟩ := hz
  · obtain rfl : x = 0 := h0 _ ha
    obtain rfl := Multiset.mem_singleton.1 hb
    simp
  · refine absurd (funext fun g => ?_) ne
    have m : ψ ∈ TranslatesZeroIntegralSubmodule (jR w) := Submodule.span_le.2 (by
      rintro _ ⟨β, a, ε, T, hc, hp, gk, hT, f, hf, rfl⟩
      rw [hp] at ha
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 ha
      exact avg_T gk hT hf (avg_std hc hi hf)) ((RamanujanSelberg.stdS K n π).1 w hψ)
    have z := (mem_translatesZeroIntegralSubmodule.1 m g).2
    have e : ∀ k : MaximalCompactGL ℝ n, ψ (g * jR w k.1) = ψ g := fun k => congrFun (fx k.1 k.2) g
    have := LocalHarmonicAnalysis.Lr.isProbabilityMeasure_hm (MaximalCompactGL ℝ n)
    simpa [e] using z
end
end
section
open NumberField Matrix MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.caps
open RamanujanSelberg RamanujanSelberg.SquareIntegrableTranslateSpan
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
  {W : Submodule ℂ (GK K n → ℂ)} {s : ℂ} {τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)} [μ.IsHaarMeasure]
  {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
theorem integral_inner_translate_eq_fubini (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) {f} (hf : f ∈ W)
    {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) (ν : Measure Z) [SFinite ν] {α : Z → ℂ} {j : Z → GK K n}
    (hα : Integrable α ν) (hj : Continuous j) {b} (hb : b ∈ W) :
    ∫ z, α z * inner ℂ (τ b) (τ (rt (j z) f)) ∂ν = ∫ y, (∫ z, α z * f (y * j z) ∂ν) * conj (b y) ∂(nu μ D) := by
  have := sFinite_nu_of_fundamentalDomain hD
  have cf := h.cont f hf
  simp only [hτ.inner (h.rin _ _ hf) hb]
  have ib : Integrable (fun y => conj (b y)) (nu μ D) := (h.int hD hb).mono
    (continuous_conj.comp (h.cont b hb)).aestronglyMeasurable (.of_forall fun y => by simp)
  have i1 : Integrable (fun p : Z × GK K n => α p.1 * conj (b p.2)) (ν.prod (nu μ D)) := hα.mul_prod ib
  have i2 : Integrable (fun p : Z × GK K n => f (p.2 * j p.1) * (α p.1 * conj (b p.2))) (ν.prod (nu μ D)) :=
    i1.bdd_mul (c := C) (cf.comp (continuous_snd.mul (hj.comp continuous_fst))).aestronglyMeasurable
      (.of_forall fun p => hC _)
  have e := integral_integral_swap (f := fun z y => f (y * j z) * (α z * conj (b y))) i2
  have e1 : ∀ z, α z * ∫ y, rt (j z) f y * conj (b y) ∂(nu μ D) = ∫ y, f (y * j z) * (α z * conj (b y)) ∂(nu μ D) :=
    fun z => by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by simp only [rt]; ring)
  simp only [e1]
  rw [e]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show _ = _ * _
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun z => by ring)
variable (μ D s) in
def WW : Submodule ℂ (GK K n → ℂ) := ⨅ x, (Gd μ D s).comap (SymplecticTransfer.rtL x)
theorem mem_largestInvariantSubspace {a} : a ∈ WW μ D s ↔ ∀ x, rt x a ∈ Gd μ D s := by simp only [WW, Submodule.mem_iInf]; rfl
theorem wd_largestInvariantSubspace (hs : s.re = 0) : IsSquareIntegrableAutomorphicSpace μ D (WW μ D s) s :=
  wd_of hs (fun a ha => CapelliAdjointVector.r1 a ▸ mem_largestInvariantSubspace.1 ha 1) fun x a ha => mem_largestInvariantSubspace.2 fun y => by
    have : rt y (rt x a) = rt (y * x) a := by funext g; simp [rt, mul_assoc]
    rw [this]; exact mem_largestInvariantSubspace.1 ha _
theorem int_mem (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) {f} (hf : f ∈ Gd μ D s) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) (ν : Measure Z)
    {α : Z → ℂ} {j : Z → GK K n} (hα : Integrable α ν) (hj : Continuous j) :
    (fun g => ∫ z, α z * f (g * j z) ∂ν) ∈ WW μ D s := mem_largestInvariantSubspace.2 fun x => by
  obtain ⟨h1, h2, h3, -⟩ := hf
  have := fin_nu hD
  have : FirstCountableTopology (GK K n) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
  have bd : ∀ g z, ‖α z * f (g * j z)‖ ≤ ‖α z‖ * C := fun g z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have c : Continuous fun g => ∫ z, α z * f (g * x * j z) ∂ν :=
    continuous_of_dominated (bound := fun z => ‖α z‖ * C)
      (fun g => hα.1.mul (h2.comp (continuous_const.mul hj)).aestronglyMeasurable)
      (fun g => .of_forall (bd _)) (hα.norm.mul_const C)
      (.of_forall fun z => continuous_const.mul (h2.comp ((continuous_id.mul continuous_const).mul continuous_const)))
  refine ⟨fun t g => ?_, c, fun γ g => ?_, MemLp.of_bound c.aestronglyMeasurable (∫ z, ‖α z‖ * C ∂ν)
    (.of_forall fun g => norm_integral_le_of_norm_le (hα.norm.mul_const C) (.of_forall (bd _)))⟩
  · simp only [rt, mul_assoc, h1]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  · simp only [rt, mul_assoc, h3]
theorem adjoint (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) (ν : Measure Z) {α : Z → ℂ}
    {j : Z → GK K n} (hα : Integrable α ν) (hj : Continuous j) {b} (hb : b ∈ W) : ∃ A : Lp ℂ 2 (nu μ D), ∀ f ∈ W,
    inner ℂ A (τ f) = ∫ z, α z * inner ℂ (τ b) (τ (rt (j z) f)) ∂ν := by
  have c : Continuous fun z => τ (rt (j z)⁻¹ b) := (h.cont_tau hD hτ hb).comp hj.inv
  have m : AEStronglyMeasurable (fun z => conj (α z)) ν := continuous_conj.comp_aestronglyMeasurable hα.1
  have i : Integrable (fun z => conj (α z) • τ (rt (j z)⁻¹ b)) ν :=
    (hα.norm.mul_const ‖τ b‖).mono' (m.smul c.aestronglyMeasurable) (.of_forall fun z => by
      rw [norm_smul, h.nT hD hτ _ hb, Complex.norm_conj])
  refine ⟨∫ z, conj (α z) • τ (rt (j z)⁻¹ b) ∂ν, fun f hf => ?_⟩
  rw [← inner_conj_symm, ← integral_inner i, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : rt (j z) (rt (j z)⁻¹ b) = b := by funext g; simp [rt]
  show conj (inner ℂ _ _) = _
  rw [inner_conj_symm, inner_smul_left, Complex.conj_conj, ← h.iv hD hτ (j z) (h.rin _ _ hb) hf, e]
theorem orth (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (ν : Measure Z) [SFinite ν] {α : Z → ℂ} {j : Z → GK K n}
    (hα : Integrable α ν) (hj : Continuous j) (h0 : ∀ ψ ∈ π.fin, ∀ g, ∫ z, α z * ψ (g * j z) ∂ν = 0) {φ} (hφ : φ ∈ π.1)
    {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (g) : ∫ z, α z * φ (g * j z) ∂ν = 0 := by
  obtain ⟨s, s0, cs⟩ := id hu
  obtain ⟨-, μ, D, hμ, hD, hc⟩ := π.2
  have h := wd_largestInvariantSubspace (μ := μ) (D := D) s0
  obtain ⟨τ, hτ⟩ := h.ex_tau
  have l : π.1 ≤ WW μ D s := fun a ha => mem_largestInvariantSubspace.2 fun x => pi_le cs hc (π.rinv x a ha)
  have m := int_mem hD (pi_le cs hc hφ) hC ν hα hj
  obtain ⟨A, hA⟩ := adjoint h hD hτ ν hα hj m
  have ip : ∀ f ∈ π.1, UnitaryTraceComparison.CuspidalHeckePairing.ip μ D (fun y => A y.1) (res1 f) = conj (inner ℂ A (τ f)) := fun f hf => by
    rw [inner_conj_symm]
    refine .trans (int_nu fun y => A y * conj (f y)).symm ((L2.inner_def _ _).trans (integral_congr_ae ?_)).symm
    filter_upwards [hτ f (l hf)] with y h1
    rw [h1]; simp [RCLike.inner_apply]
  by_contra ne
  have p := h.pos hD hτ m fun e => ne (congrFun e g)
  rw [hτ.inner m m, ← integral_inner_translate_eq_fubini h hD hτ (l hφ) hC ν hα hj m, ← hA φ (l hφ)] at p
  obtain ⟨ψ, hψ, n0⟩ := GT.Spa.fin_ne π cs hμ hD hc (memLp_nu.1 (Lp.memLp A)) hφ (by
    rw [ip φ hφ]; intro e; rw [(map_eq_zero _).1 e] at p; simp at p)
  refine n0 ?_
  by_cases z : ψ = 0
  · rw [ip ψ hψ.1, z]; simp
  obtain ⟨C', hC'⟩ := GT.Bd.fin_bdd hn hu hψ z
  rw [ip ψ hψ.1, hA ψ (l hψ.1), integral_inner_translate_eq_fubini h hD hτ (l hψ.1) hC' ν hα hj m]
  simp [h0 ψ hψ]
open scoped Matrix.Norms.Operator Classical in
theorem sc_smooth {φ : GK K n → ℂ} (h : RankinSelbergTheory.Sm φ) (w : RP K) : SmoothAt (jR w) φ := fun g => by
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n := LinearMap.inl ℝ _ _ ∘ₗ
    LinearMap.single ℝ (fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
  have e : ∀ x : GLFin n ℝ, 1 - L (1 : Matrix _ _ ℝ) + L x.val = RankinSelbergTheory.rI (jR w x).1 := fun x => by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · show 1 - Pi.single (M := fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w 1 v +
        Pi.single (M := fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w x.val v =
        (Pi.mulSingle (M := fun _ : RP K => GLFin n ℝ) w x v).val
      by_cases q : v = w
      · subst q; simp
      · simp [q]
    · show (1 : Matrix (Fin n) (Fin n) ℂ) - 0 + 0 = 1
      simp
  refine ⟨fun x => RankinSelbergTheory.lc φ g (1 - L (1 : Matrix _ _ ℝ) + L x), (h g).comp
    (contDiff_const.add (LinearMap.toContinuousLinearMap L).contDiff).contDiffOn fun x hx => ?_, fun x => ?_⟩
  · exact ⟨_, (e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)).symm⟩
  · exact ((congrArg (RankinSelbergTheory.lc φ g) (e x)).trans (RankinSelbergTheory.A1.localChart_matrixRealisation _ _ _)).symm
theorem cap : DedekindConjecture.SmoothVectorsInfinitesimalChar := by
  intro K _ _ n π w hn hu φ hφ sc
  have fin : ∀ ψ ∈ π.fin, InfAt (jR w) ψ (lamR π w) := fun ψ hψ => by
    obtain ⟨w, hw⟩ := w
    obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨_, w.mk_embedding⟩
    have := fin_inf K n π ψ hψ τ
    simp only [HasInfCharProductModel, Cusp.inf, dif_pos hw] at this
    exact this
  obtain ⟨ψ₀, h₀, -⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  have sm := sc_smooth sc.sm w
  obtain ⟨C, hC⟩ := sc.bd 0
  have bd : ∀ g, ‖φ g‖ ≤ C := fun g => by simpa [RankinSelbergTheory.A1.lc_one] using hC 0 le_rfl g
  refine ⟨(fin ψ₀ h₀).1, sm, fun u g => ?_⟩
  have : SecondCountableTopology (GLFin n ℝ) := LocalHarmonicAnalysis.Lr.F.iSC
  have := weak capCalc ℝ n {f | ∃ ψ ∈ π.fin, ∃ g, f = fun h => ψ (g * jR w h)} (fun h => φ (g * jR w h)) u
    ((lamR π w).map (u + ·)).prod (by
      rintro _ ⟨ψ, hψ, g, rfl⟩
      exact ⟨CapelliAlongHomomorphism.smooth_translate_of_smoothAt (fin ψ hψ).2.1 g, fun x => by rw [CapelliAlongHomomorphism.cap_R, (fin ψ hψ).2.2]⟩) (CapelliAlongHomomorphism.smooth_translate_of_smoothAt sm g)
    (fun ν _ α hα ho => orth π hn hu ν hα (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) (fun ψ hψ g => ho _ ⟨ψ, hψ, g, rfl⟩) hφ bd g) 1
  rwa [← CapelliAlongHomomorphism.cap_one, map_one, mul_one] at this
end DedekindConjecture.caps
end
end
section
namespace DedekindConjecture
theorem smoothVectorsInfinitesimalChar_holds : SmoothVectorsInfinitesimalChar := caps.cap
theorem sphericalImaginaryInfinitesimalChar_holds : SphericalImaginaryInfinitesimalChar := caps.sph
end DedekindConjecture
end
