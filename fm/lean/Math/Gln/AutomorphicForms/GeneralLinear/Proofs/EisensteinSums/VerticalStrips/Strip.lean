import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open Filter Complex Set
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinVerticalStrip
open GeneralLinearForms.EisensteinSums

variable {X : Type} [TopologicalSpace X] {D : Set X} {R : ℝ} {G : ℂ → X → ℂ} {F : X → ℂ → ℂ}

structure Hy (D : Set X) (R : ℝ) (G : ℂ → X → ℂ) (F : X → ℂ → ℂ) : Prop where
  T : St_3l
  R0 : 0 < R
  dn : Dense D
  hF : ∀ g ∈ D, Differentiable ℂ (F g) ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖F g z‖ ≤ B) ∧ ∀ z : ℂ, |z.re| = R → F g z = G z g
  hG : ∀ g₀, ∀ ε > 0, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, ∀ z : ℂ, |z.re| = R → ‖G z g - G z g₀‖ ≤ ε

def LimitWithinExtension (D : Set X) (F : X → ℂ → ℂ) (g₀ : X) (z : ℂ) : ℂ := limUnder (𝓝[D] g₀) fun g => F g z

theorem K (H : Hy D R G F) {g g' : X} (hg : g ∈ D) (hg' : g' ∈ D) {C : ℝ} (h : ∀ z : ℂ, |z.re| = R → ‖G z g - G z g'‖ ≤ C)
    (z : ℂ) (hz : |z.re| ≤ R) : ‖F g z - F g' z‖ ≤ C := by
  obtain ⟨d1, ⟨B1, b1⟩, e1⟩ := H.hF g hg
  obtain ⟨d2, ⟨B2, b2⟩, e2⟩ := H.hF g' hg'
  exact H.T (fun z => F g z - F g' z) R C H.R0 (d1.sub d2).diffContOnCl
    ⟨B1 + B2, fun z hz => (norm_sub_le _ _).trans (add_le_add (b1 z hz.le) (b2 z hz.le))⟩
    (fun z hz => by rw [e1 z hz, e2 z hz]; exact h z hz) z hz

theorem pair (H : Hy D R G F) (g₀ : X) {ε : ℝ} (e0 : 0 < ε) : ∃ U, IsOpen U ∧ g₀ ∈ U ∧
    ∀ g ∈ U, g ∈ D → ∀ g' ∈ U, g' ∈ D → ∀ z : ℂ, |z.re| ≤ R → ‖F g z - F g' z‖ ≤ ε := by
  obtain ⟨U, hU, h⟩ := H.hG g₀ (ε / 2) (half_pos e0)
  obtain ⟨V, VU, Vo, gV⟩ := mem_nhds_iff.1 hU
  refine ⟨V, Vo, gV, fun g hg gD g' hg' gD' => K H gD gD' fun z hz => ?_⟩
  calc ‖G z g - G z g'‖ = ‖(G z g - G z g₀) - (G z g' - G z g₀)‖ := by congr 1; ring
    _ ≤ ‖G z g - G z g₀‖ + ‖G z g' - G z g₀‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h g (VU hg) z hz) (h g' (VU hg') z hz)
    _ = ε := add_halves ε

theorem nb (H : Hy D R G F) (g₀ : X) : (𝓝[D] g₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (H.dn g₀)

theorem tend (H : Hy D R G F) (g₀ : X) {z : ℂ} (hz : |z.re| ≤ R) : Tendsto (fun g => F g z) (𝓝[D] g₀) (𝓝 (LimitWithinExtension D F g₀ z)) := by
  have := nb H g₀
  refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e0 => ?_⟩))
  obtain ⟨U, Uo, gU, h⟩ := pair H g₀ (half_pos e0)
  refine ⟨_, image_mem_map (inter_mem_nhdsWithin D (Uo.mem_nhds gU)), ?_⟩
  rintro _ ⟨g, ⟨gD, gU⟩, rfl⟩ _ ⟨g', ⟨gD', gU'⟩, rfl⟩
  rw [dist_eq_norm]; exact (h g gU gD g' gU' gD' z hz).trans_lt (half_lt_self e0)

theorem unif (H : Hy D R G F) (g₀ : X) {ε : ℝ} (e0 : 0 < ε) : ∃ U, IsOpen U ∧ g₀ ∈ U ∧
    ∀ g ∈ U, g ∈ D → ∀ z : ℂ, |z.re| ≤ R → ‖F g z - LimitWithinExtension D F g₀ z‖ ≤ ε := by
  obtain ⟨U, Uo, gU, h⟩ := pair H g₀ e0
  refine ⟨U, Uo, gU, fun g hg gD z hz => ?_⟩
  have := nb H g₀
  refine le_of_tendsto ((tendsto_const_nhds.sub (tend H g₀ hz)).norm) ?_
  filter_upwards [inter_mem_nhdsWithin D (Uo.mem_nhds gU)] with g' hg'
  exact h g hg gD g' hg'.2 hg'.1 z hz

theorem limitWithinExtension_uniform_on_strip (H : Hy D R G F) (g₀ : X) {ε : ℝ} (e0 : 0 < ε) : ∃ U, IsOpen U ∧ g₀ ∈ U ∧
    ∀ g ∈ U, ∀ z : ℂ, |z.re| ≤ R → ‖LimitWithinExtension D F g z - LimitWithinExtension D F g₀ z‖ ≤ ε := by
  obtain ⟨U, Uo, gU, h⟩ := unif H g₀ e0
  refine ⟨U, Uo, gU, fun g hg z hz => ?_⟩
  have := nb H g
  refine le_of_tendsto (((tend H g hz).sub tendsto_const_nhds).norm) ?_
  filter_upwards [inter_mem_nhdsWithin D (Uo.mem_nhds hg)] with g' hg'
  exact h g' hg'.2 hg'.1 z hz

theorem tu (H : Hy D R G F) (g₀ : X) : TendstoUniformlyOn F (LimitWithinExtension D F g₀) (𝓝[D] g₀) {z | |z.re| ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε e0 => ?_
  obtain ⟨U, Uo, gU, h⟩ := unif H g₀ (half_pos e0)
  filter_upwards [inter_mem_nhdsWithin D (Uo.mem_nhds gU)] with g hg z hz
  rw [dist_comm, dist_eq_norm]; exact (h g hg.2 hg.1 z hz).trans_lt (half_lt_self e0)

theorem evD (g₀ : X) : ∀ᶠ g in 𝓝[D] g₀, g ∈ D := self_mem_nhdsWithin

theorem cont (H : Hy D R G F) (g₀ : X) : ContinuousOn (LimitWithinExtension D F g₀) {z | |z.re| ≤ R} := by
  have := nb H g₀
  exact (tu H g₀).continuousOn (((evD g₀).mono fun g hg => (H.hF g hg).1.continuous.continuousOn).frequently)

theorem opn : IsOpen {z : ℂ | |z.re| < R} := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
theorem cls : IsClosed {z : ℂ | |z.re| ≤ R} := isClosed_le (continuous_abs.comp continuous_re) continuous_const

theorem diffContOnCl_limitWithinExtension_strip (H : Hy D R G F) (g₀ : X) : DiffContOnCl ℂ (LimitWithinExtension D F g₀) {z | |z.re| < R} := by
  have := nb H g₀
  have sub : {z : ℂ | |z.re| < R} ⊆ {z | |z.re| ≤ R} := fun z (hz : |z.re| < R) => show |z.re| ≤ R from hz.le
  refine ⟨((tu H g₀).mono sub).tendstoLocallyUniformlyOn.differentiableOn
    ((evD g₀).mono fun g hg => (H.hF g hg).1.differentiableOn) opn, (cont H g₀).mono (closure_minimal sub cls)⟩

theorem bdd (H : Hy D R G F) (g₀ : X) : ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖LimitWithinExtension D F g₀ z‖ ≤ B := by
  obtain ⟨U, Uo, gU, h⟩ := unif H g₀ one_pos
  obtain ⟨g, hg, gD⟩ := H.dn.inter_open_nonempty U Uo ⟨g₀, gU⟩
  obtain ⟨B, b⟩ := (H.hF g gD).2.1
  refine ⟨B + 1, fun z hz => ?_⟩
  have := norm_sub_norm_le (LimitWithinExtension D F g₀ z) (F g z)
  rw [norm_sub_rev] at this
  linarith [h g hg gD z hz, b z hz]

theorem edge (H : Hy D R G F) (g₀ : X) {z : ℂ} (hz : |z.re| = R) : LimitWithinExtension D F g₀ z = G z g₀ := by
  have := nb H g₀
  refine tendsto_nhds_unique (tend H g₀ hz.le) (Metric.tendsto_nhds.2 fun ε e0 => ?_)
  obtain ⟨U, hU, h⟩ := H.hG g₀ (ε / 2) (half_pos e0)
  filter_upwards [inter_mem_nhdsWithin D hU] with g hg
  rw [(H.hF g hg.1).2.2 z hz, dist_eq_norm]; exact (h g hg.2 z hz).trans_lt (half_lt_self e0)

theorem onD (H : Hy D R G F) {g₀ : X} (gD : g₀ ∈ D) {z : ℂ} (hz : |z.re| ≤ R) : LimitWithinExtension D F g₀ z = F g₀ z := by
  refine (eq_of_forall_dist_le fun ε e0 => ?_).symm
  obtain ⟨U, Uo, gU, h⟩ := unif H g₀ e0
  rw [dist_eq_norm]; exact h g₀ gU gD z hz

theorem joint (H : Hy D R G F) : ContinuousOn (fun p : X × ℂ => LimitWithinExtension D F p.1 p.2) {p | |p.2.re| ≤ R} := by
  rintro ⟨g₀, z₀⟩ hp
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨U, Uo, gU, h⟩ := limitWithinExtension_uniform_on_strip H g₀ (half_pos e0)
  have a1 : ∀ᶠ p : X × ℂ in 𝓝[{p | |p.2.re| ≤ R}] (g₀, z₀), p.1 ∈ U :=
    (continuous_fst.continuousAt.eventually (Uo.mem_nhds gU)).filter_mono nhdsWithin_le_nhds
  have a2 : Tendsto (fun p : X × ℂ => p.2) (𝓝[{p | |p.2.re| ≤ R}] (g₀, z₀)) (𝓝[{z | |z.re| ≤ R}] z₀) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp
  have a3 := Metric.tendsto_nhds.1 ((cont H g₀ z₀ hp).tendsto.comp a2) (ε / 2) (half_pos e0)
  filter_upwards [a1, a3, self_mem_nhdsWithin] with p p1 p2 p3
  have := dist_triangle (LimitWithinExtension D F p.1 p.2) (LimitWithinExtension D F g₀ p.2) (LimitWithinExtension D F g₀ z₀)
  have q := h p.1 p1 p.2 p3
  rw [← dist_eq_norm] at q
  simp only [Function.comp] at p2
  linarith

theorem main : St_3l → St_strip := fun T X _ D R G F R0 dn hF hG => by
  have H : Hy D R G F := ⟨T, R0, dn, hF, hG⟩
  exact ⟨LimitWithinExtension D F, fun g => ⟨diffContOnCl_limitWithinExtension_strip H g, bdd H g, fun z hz => edge H g hz⟩, fun g gD z hz => onD H gD hz, joint H⟩
end GeneralLinearForms.Proofs₂.EisensteinVerticalStrip
