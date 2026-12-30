import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.DualConeOpen
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma cl_smul {Ω : Set E} (hΩ : OpenCone Ω) {x : E} (hx : x ∈ closure Ω) {t : ℝ} (ht : 0 < t) :
    t • x ∈ closure Ω :=
  map_mem_closure (continuous_const_smul t) hx (fun y hy => hΩ.2.2.2.2.1 y hy t ht)

lemma cl_zero {Ω : Set E} (hΩ : OpenCone Ω) : (0 : E) ∈ closure Ω := by
  obtain ⟨x, hx⟩ := hΩ.2.2.1
  have h : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    simpa using this
  exact mem_closure_of_tendsto h
    (Eventually.of_forall fun n => hΩ.2.2.2.2.1 x hx _ (by positivity))

def DualConeOfClosure (Ω : Set E) : Set E := {ξ | ∀ z ∈ closure Ω, 0 ≤ inner ℝ ξ z}

lemma isClosed_dset_of_set (Ω : Set E) : IsClosed (DualConeOfClosure Ω) := by
  have : DualConeOfClosure Ω = ⋂ z ∈ closure Ω, {ξ : E | 0 ≤ inner ℝ ξ z} := by
    ext ξ; simp [DualConeOfClosure]
  rw [this]
  exact isClosed_biInter fun z _ => isClosed_le continuous_const (continuous_id.inner continuous_const)

lemma closure_openDualCone_subset (Ω : Set E) : closure (openDualCone Ω) ⊆ DualConeOfClosure Ω := by
  refine closure_minimal (fun ξ hξ z hz => ?_) (isClosed_dset_of_set Ω)
  by_cases h : z = 0
  · simp [h]
  · exact (hξ z hz h).le

lemma bipolar {Ω : Set E} (hΩ : OpenCone Ω) (v : E)
    (hv : ∀ ξ ∈ DualConeOfClosure Ω, 0 ≤ inner ℝ ξ v) : v ∈ closure Ω := by
  by_contra h
  obtain ⟨f, u, hfu, hb⟩ := geometric_hahn_banach_point_closed (hΩ.2.1.closure) isClosed_closure h
  have hu : u < 0 := by simpa using hb 0 (cl_zero hΩ)
  have hpos : ∀ c ∈ closure Ω, 0 ≤ f c := by
    intro c hc
    by_contra hneg'
    have hneg : f c < 0 := not_le.mp hneg'
    have ht : 0 < u / f c := div_pos_of_neg_of_neg hu hneg
    have := hb _ (cl_smul hΩ hc ht)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  have := hv ((InnerProductSpace.toDual ℝ E).symm f)
    (fun z hz => by rw [InnerProductSpace.toDual_symm_apply]; exact hpos z hz)
  rw [InnerProductSpace.toDual_symm_apply] at this
  linarith

lemma span_top {Ω : Set E} (hΩ : OpenCone Ω) : Submodule.span ℝ (DualConeOfClosure Ω) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h1 : ∀ ξ ∈ DualConeOfClosure Ω, inner ℝ ξ v = 0 := fun ξ hξ =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hξ) hv
  have hp : v ∈ closure Ω := bipolar hΩ v (fun ξ hξ => (h1 ξ hξ).ge)
  have hn : -v ∈ closure Ω := bipolar hΩ (-v) (fun ξ hξ => by rw [inner_neg_right, h1 ξ hξ, neg_zero])
  exact hΩ.2.2.2.2.2 v hp hn

lemma openDualCone_nonempty {Ω : Set E} (hΩ : OpenCone Ω) : (openDualCone Ω).Nonempty := by
  obtain ⟨b, hbD, hspan, hli⟩ := exists_linearIndependent ℝ (DualConeOfClosure Ω)
  have hfin : b.Finite := hli.setFinite
  refine ⟨∑ y ∈ hfin.toFinset, y, ?_⟩
  intro x hx hx0
  rw [sum_inner]
  have hnn : ∀ y ∈ hfin.toFinset, 0 ≤ inner ℝ y x := fun y hy => hbD (hfin.mem_toFinset.mp hy) x hx
  rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm
    have hle : Submodule.span ℝ b ≤ LinearMap.ker (innerₛₗ ℝ x) := by
      rw [Submodule.span_le]
      intro y hy
      have := hz y (hfin.mem_toFinset.mpr hy)
      simpa [real_inner_comm] using this
    have hxs : x ∈ Submodule.span ℝ b := by rw [hspan, span_top hΩ]; trivial
    have := hle hxs
    simp at this
    exact hx0 this

lemma isOpen_openDualCone {Ω : Set E} (hΩ : OpenCone Ω) : IsOpen (openDualCone Ω) := by
  rw [Metric.isOpen_iff]
  intro ξ hξ
  have hK : IsCompact (closure Ω ∩ Metric.sphere (0 : E) 1) :=
    (isCompact_sphere 0 1).inter_left isClosed_closure
  obtain ⟨x0, hx0⟩ := hΩ.2.2.1
  have hx0ne : x0 ≠ 0 := fun h => hΩ.2.2.2.1 (h ▸ hx0)
  have hKne : (closure Ω ∩ Metric.sphere (0 : E) 1).Nonempty :=
    ⟨‖x0‖⁻¹ • x0, subset_closure (hΩ.2.2.2.2.1 _ hx0 _ (inv_pos.mpr (norm_pos_iff.mpr hx0ne))),
      by simp [norm_smul, hx0ne]⟩
  obtain ⟨u0, hu0K, hmin⟩ := hK.exists_isMinOn hKne
    (f := fun u => inner ℝ ξ u) (continuous_const.inner continuous_id).continuousOn
  have hu0ne : u0 ≠ 0 := by
    intro h; have := hu0K.2; simp [h] at this
  have hm : 0 < inner ℝ ξ u0 := hξ u0 hu0K.1 hu0ne
  refine ⟨inner ℝ ξ u0, hm, ?_⟩
  intro η hη x hx hx0'
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0'
  have huK : ‖x‖⁻¹ • x ∈ closure Ω ∩ Metric.sphere (0 : E) 1 :=
    ⟨cl_smul hΩ hx (inv_pos.mpr hxn), by simp [norm_smul, hxn.ne']⟩
  have h1 : inner ℝ ξ u0 ≤ inner ℝ ξ (‖x‖⁻¹ • x) := isMinOn_iff.mp hmin _ huK
  have hu1 : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hxn.ne']
  have h2 : |inner ℝ (η - ξ) (‖x‖⁻¹ • x)| ≤ ‖η - ξ‖ * ‖‖x‖⁻¹ • x‖ := abs_real_inner_le_norm _ _
  rw [hu1, mul_one] at h2
  have h3 : ‖η - ξ‖ < inner ℝ ξ u0 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hη
  have h4 : 0 < inner ℝ η (‖x‖⁻¹ • x) := by
    have e : inner ℝ η (‖x‖⁻¹ • x) = inner ℝ ξ (‖x‖⁻¹ • x) + inner ℝ (η - ξ) (‖x‖⁻¹ • x) := by
      rw [inner_sub_left]; ring
    rw [e]
    have := neg_abs_le (inner ℝ (η - ξ) (‖x‖⁻¹ • x))
    linarith
  have ex : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  rw [ex, real_inner_smul_right]
  exact mul_pos hxn h4

lemma convex_openDualCone (Ω : Set E) : Convex ℝ (openDualCone Ω) := by
  intro ξ hξ η hη a b ha hb hab x hx hx0
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have p := hξ x hx hx0
  have q := hη x hx hx0
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]; linarith
  · have := mul_pos h p
    have := mul_nonneg hb q.le
    linarith

lemma smul_mem (Ω : Set E) : ∀ ξ ∈ openDualCone Ω, ∀ t : ℝ, 0 < t → t • ξ ∈ openDualCone Ω := by
  intro ξ hξ t ht x hx hx0
  rw [real_inner_smul_left]
  exact mul_pos ht (hξ x hx hx0)

lemma bound {Ω : Set E} (hΩ : OpenCone Ω) (x : E) (hx : x ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ y ∈ U, ∀ ξ ∈ closure (openDualCone Ω), δ * ‖ξ‖ ≤ inner ℝ ξ y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ.1 x hx
  refine ⟨ε / 2, by linarith, Metric.ball x (ε / 2), Metric.ball_mem_nhds x (by linarith),
    (Metric.ball_subset_ball (by linarith)).trans hball, ?_⟩
  intro y hy ξ hξ
  have hD := closure_openDualCone_subset Ω hξ
  by_cases h0 : ξ = 0
  · simp [h0]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
  have hc : ‖(ε / 2 / ‖ξ‖) • ξ‖ = ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hz : y - (ε / 2 / ‖ξ‖) • ξ ∈ Ω := by
    apply hball
    rw [Metric.mem_ball] at hy ⊢
    have hd : dist (y - (ε / 2 / ‖ξ‖) • ξ) y = ε / 2 := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hc]
    have := dist_triangle (y - (ε / 2 / ‖ξ‖) • ξ) y x
    linarith
  have := hD _ (subset_closure hz)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  have e : ε / 2 / ‖ξ‖ * ‖ξ‖ ^ 2 = ε / 2 * ‖ξ‖ := by field_simp
  linarith

end ArtinGaloisProofs.DualConeOpen
