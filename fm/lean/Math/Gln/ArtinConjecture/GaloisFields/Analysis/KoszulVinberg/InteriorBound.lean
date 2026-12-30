import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergBoundaryBlowup
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology Metric Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma smul_mem_closure {Ω : Set E} (h : OpenCone Ω) {x : E} (hx : x ∈ closure Ω) {t : ℝ}
    (ht : 0 < t) : t • x ∈ closure Ω := by
  obtain ⟨-, -, -, -, hS, -⟩ := h
  have hc : Continuous fun y : E => t • y := continuous_const_smul t
  refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨x, hx, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact hS y hy t ht

lemma zero_mem_closure {Ω : Set E} (h : OpenCone Ω) : (0 : E) ∈ closure Ω := by
  obtain ⟨-, -, ⟨x, hx⟩, -, hS, -⟩ := h
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (htp : (0 : ℝ) < t)
  exact hS x hx t htp

lemma sep_open {Ω : Set E} (h : OpenCone Ω) {p : E} (hp : p ∉ Ω) :
    ∃ ξ : E, ξ ≠ 0 ∧ (∀ x ∈ closure Ω, 0 ≤ inner ℝ ξ x) ∧ inner ℝ ξ p ≤ 0 := by
  obtain ⟨hO, hC, ⟨a₀, ha₀⟩, -, hS, -⟩ := h
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC hO hp
  have hfp : 0 ≤ f p := by
    by_contra hneg
    push Not at hneg
    have h1 := hf a₀ ha₀
    have hfa : f a₀ < 0 := lt_trans h1 hneg
    have h2 := hf _ (hS a₀ ha₀ (f p / f a₀) (div_pos_of_neg_of_neg hneg hfa))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfa.ne] at h2
    exact lt_irrefl _ h2
  have hfa : ∀ a ∈ Ω, f a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    have h2 := hf _ (hS a ha ((f p + 1) / f a) (div_pos (by linarith) hpos))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h2
    linarith
  have hcl : ∀ x ∈ closure Ω, f x ≤ 0 := by
    intro x hx
    have : closure Ω ⊆ {y | f y ≤ 0} :=
      closure_minimal hfa (isClosed_le f.continuous continuous_const)
    exact this hx
  refine ⟨-(InnerProductSpace.toDual ℝ E).symm f, ?_, ?_, ?_⟩
  · intro h0
    have : (InnerProductSpace.toDual ℝ E).symm f = 0 := neg_eq_zero.mp h0
    have hf0 : f = 0 := by
      have := congrArg (InnerProductSpace.toDual ℝ E) this
      simpa using this
    have := hf a₀ ha₀
    simp [hf0] at this
  · intro x hx
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    linarith [hcl x hx]
  · rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    linarith

lemma sep_closed {Ω : Set E} (h : OpenCone Ω) {b : E} (hb : b ∈ closure Ω) (hb0 : b ≠ 0) :
    ∃ ξ : E, (∀ x ∈ closure Ω, 0 ≤ inner ℝ ξ x) ∧ 0 < inner ℝ ξ b := by
  have hneg : -b ∉ closure Ω := by
    intro hm
    exact hb0 (h.2.2.2.2.2 b hb (by simpa using hm))
  obtain ⟨f, u, hfu, hfb⟩ :=
    geometric_hahn_banach_point_closed h.2.1.closure isClosed_closure hneg
  have hu : u < 0 := by simpa using hfb 0 (zero_mem_closure h)
  have hnn : ∀ y ∈ closure Ω, 0 ≤ f y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have h2 := hfb _ (smul_mem_closure h hy (div_pos_of_neg_of_neg hu hlt))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at h2
    exact lt_irrefl _ h2
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_, ?_⟩
  · intro x hx
    rw [InnerProductSpace.toDual_symm_apply]
    exact hnn x hx
  · rw [InnerProductSpace.toDual_symm_apply]
    have : f (-b) = - f b := map_neg f b
    linarith

lemma dual_ball {Ω : Set E} (h : OpenCone Ω) :
    ∃ ξ₁ : E, ∃ ρ : ℝ, 0 < ρ ∧ ∀ η ∈ ball ξ₁ ρ, ∀ x ∈ closure Ω, ρ * ‖x‖ ≤ inner ℝ η x := by
  set S : Set E := closure Ω ∩ sphere 0 1 with hSdef
  have hSc : IsCompact S := (isCompact_sphere 0 1).inter_left isClosed_closure
  have hch : ∀ s : S, ∃ ξ : E, (∀ x ∈ closure Ω, 0 ≤ inner ℝ ξ x) ∧ 0 < inner ℝ ξ (s : E) := by
    intro s
    have hs0 : (s : E) ≠ 0 := by
      intro h0
      have := s.2.2
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    exact sep_closed h s.2.1 hs0
  choose ξ hξn hξp using hch
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun s : S => {y : E | 0 < inner ℝ (ξ s) y})
    (fun s => isOpen_lt continuous_const (continuous_const.inner continuous_id)) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hξp ⟨y, hy⟩⟩)
  set ξs : E := ∑ i ∈ t, ξ i with hξs
  have hsum : ∀ y : E, inner ℝ ξs y = ∑ i ∈ t, inner ℝ (ξ i) y := by
    intro y
    rw [hξs, sum_inner]
  have hpos : ∀ y ∈ S, 0 < inner ℝ ξs y := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (ht hy)
    rw [hsum]
    exact Finset.sum_pos' (fun j _ => hξn j y hy.1) ⟨i, hi, hiy⟩
  obtain ⟨c, hc0, hc⟩ := hSc.exists_forall_le'
    (continuous_const.inner continuous_id).continuousOn hpos
  have hK : ∀ x ∈ closure Ω, c * ‖x‖ ≤ inner ℝ ξs x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hmem : ‖x‖⁻¹ • x ∈ S := by
      refine ⟨smul_mem_closure h hx (inv_pos.mpr hn), ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have := hc _ hmem
    simp only [id] at this
    rw [real_inner_smul_right] at this
    have h2 : c * ‖x‖ ≤ ‖x‖⁻¹ * inner ℝ ξs x * ‖x‖ := mul_le_mul_of_nonneg_right this hn.le
    rwa [mul_comm ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one] at h2
  refine ⟨ξs, c / 2, half_pos hc0, ?_⟩
  intro η hη x hx
  have h1 := hK x hx
  have h2 : inner ℝ (η - ξs) x ≥ -(‖η - ξs‖ * ‖x‖) := by
    have := abs_real_inner_le_norm (η - ξs) x
    linarith [neg_abs_le (inner ℝ (η - ξs) x)]
  have h3 : ‖η - ξs‖ < c / 2 := by rwa [mem_ball, dist_eq_norm] at hη
  have h4 : inner ℝ η x = inner ℝ ξs x + inner ℝ (η - ξs) x := by
    rw [inner_sub_left]; ring
  have h5 : ‖η - ξs‖ * ‖x‖ ≤ c / 2 * ‖x‖ := mul_le_mul_of_nonneg_right h3.le (norm_nonneg x)
  linarith

lemma interior_bound {Ω : Set E} (h : OpenCone Ω) {x : E} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ ∈ openDualCone Ω, r * ‖ξ‖ ≤ inner ℝ ξ x := by
  obtain ⟨hO, -, -, h0, -, -⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro ξ hξ
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  set z : E := x - (ε / 2 / ‖ξ‖) • ξ with hz
  have hzb : z ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, hz, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hε) hn), div_mul_cancel₀ _ hn.ne']
    linarith
  have hzΩ : z ∈ Ω := hball hzb
  have hz0 : z ≠ 0 := fun e => h0 (e ▸ hzΩ)
  have hp := hξ z (subset_closure hzΩ) hz0
  rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
  have : ε / 2 / ‖ξ‖ * ‖ξ‖ ^ 2 = ε / 2 * ‖ξ‖ := by
    field_simp
  linarith

end ArtinGaloisProofs.KoecherVinbergBoundaryBlowup
