import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.KoecherBodySupportingFunctional
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cl_smul {Ω : Set E} (hΩ : OpenCone Ω) {z : E} (hz : z ∈ closure Ω) {t : ℝ} (ht : 0 < t) :
    t • z ∈ closure Ω :=
  map_mem_closure (continuous_const_smul t) hz (fun y hy => hΩ.2.2.2.2.1 y hy t ht)

lemma zero_mem_cl {Ω : Set E} (hΩ : OpenCone Ω) : (0 : E) ∈ closure Ω := by
  obtain ⟨y, hy⟩ := hΩ.2.2.1
  have h1 : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 ((0:ℝ) • y)) :=
    ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_smul] at h1
  exact mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun t ht => hΩ.2.2.2.2.1 y hy t ht)

lemma cl_add {Ω : Set E} (hΩ : OpenCone Ω) {a b : E} (ha : a ∈ closure Ω) (hb : b ∈ closure Ω) :
    a + b ∈ closure Ω := by
  have hc : Convex ℝ (closure Ω) := hΩ.2.1.closure
  have h := hc ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h2 := cl_smul hΩ h (by norm_num : (0:ℝ) < 2)
  convert h2 using 1
  rw [smul_add, smul_smul, smul_smul]; norm_num

lemma pos_nonneg {Ω : Set E} (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) :
    ∀ z ∈ closure Ω, 0 ≤ ℓ z := by
  intro z hz
  by_cases h : z = 0
  · simp [h]
  · exact (hℓ z hz h).le

def body (Ω S : Set E) : Set E := closure (convexHull ℝ S + closure Ω)

lemma body_closed (Ω S : Set E) : IsClosed (body Ω S) := isClosed_closure

lemma body_convex {Ω S : Set E} (hΩ : OpenCone Ω) : Convex ℝ (body Ω S) :=
  ((convex_convexHull ℝ S).add hΩ.2.1.closure).closure

lemma sub_body {Ω S : Set E} (hΩ : OpenCone Ω) : S ⊆ body Ω S := fun s hs =>
  subset_closure (Set.mem_add.2 ⟨s, subset_convexHull ℝ S hs, 0, zero_mem_cl hΩ, add_zero s⟩)

lemma body_add {Ω S : Set E} (hΩ : OpenCone Ω) {c z : E} (hc : c ∈ body Ω S) (hz : z ∈ closure Ω) :
    c + z ∈ body Ω S := by
  have hmap : Set.MapsTo (fun y : E => y + z) (convexHull ℝ S + closure Ω) (convexHull ℝ S + closure Ω) := by
    rintro y hy
    obtain ⟨h, hh, w, hw, rfl⟩ := Set.mem_add.1 hy
    exact Set.mem_add.2 ⟨h, hh, w + z, cl_add hΩ hw hz, (add_assoc h w z).symm⟩
  exact map_mem_closure (f := fun y : E => y + z) (continuous_add_const z) hc hmap

lemma add_interior {Ω S : Set E} (hΩ : OpenCone Ω) {c z : E} (hc : c ∈ body Ω S) (hz : z ∈ Ω) :
    c + z ∈ interior (body Ω S) := by
  have hU : IsOpen {y : E | y - c ∈ Ω} := hΩ.1.preimage (continuous_id.sub continuous_const)
  refine interior_maximal ?_ hU (by simpa using hz)
  intro y hy
  have := body_add hΩ hc (subset_closure hy)
  simpa using this

lemma body_ge {Ω S : Set E} (ℓ : E →L[ℝ] ℝ) (c : ℝ) (h0 : ∀ z ∈ closure Ω, 0 ≤ ℓ z)
    (hS : ∀ s ∈ S, c ≤ ℓ s) : ∀ y ∈ body Ω S, c ≤ ℓ y := by
  have hcl : IsClosed {y : E | c ≤ ℓ y} := isClosed_le continuous_const ℓ.continuous
  have hconv : Convex ℝ {y : E | c ≤ ℓ y} := by
    intro a ha b hb α β hα hβ hαβ
    simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
    have e : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
    linarith [mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hb hβ]
  have hhull : convexHull ℝ S ⊆ {y : E | c ≤ ℓ y} := convexHull_min hS hconv
  intro y hy
  refine closure_minimal ?_ hcl hy
  rintro w hw
  obtain ⟨h, hh, z, hz, rfl⟩ := Set.mem_add.1 hw
  have := hhull hh
  simp only [Set.mem_setOf_eq, map_add] at this ⊢
  linarith [h0 z hz]

lemma kappa [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : OpenCone Ω) (ℓ : E →L[ℝ] ℝ)
    (hℓ : ∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) : ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ closure Ω, κ * ‖z‖ ≤ ℓ z := by
  set K := closure Ω ∩ Metric.sphere (0 : E) 1 with hKdef
  have hK : IsCompact K := (isCompact_sphere (0:E) 1).inter_left isClosed_closure
  have hunit : ∀ z ∈ closure Ω, z ≠ 0 → ‖z‖⁻¹ • z ∈ K := by
    intro z hz hz0
    refine ⟨cl_smul hΩ hz (inv_pos.2 (norm_pos_iff.2 hz0)), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    · have := hunit z hz hz0
      rw [hKe] at this
      exact absurd this (Set.notMem_empty _)
  · obtain ⟨k, hk, hkmin⟩ := hK.exists_isMinOn hKne ℓ.continuous.continuousOn
    have hk0 : k ≠ 0 := by
      intro h
      have h2 := hk.2
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at h2
      norm_num at h2
    refine ⟨ℓ k, hℓ k hk.1 hk0, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    · have h1 := (isMinOn_iff.1 hkmin) _ (hunit z hz hz0)
      rw [map_smul, smul_eq_mul] at h1
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h2 := mul_le_mul_of_nonneg_left h1 hn.le
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2
      linarith [mul_comm (ℓ k) ‖z‖]

lemma ray_in {Ω S : Set E} (hΩ : OpenCone Ω) (hne : S.Nonempty) {x : E} (hx : x ∈ Ω) :
    ∃ T : ℝ, 0 < T ∧ T • x ∈ body Ω S := by
  obtain ⟨s, hs⟩ := hne
  have ht : Tendsto (fun T : ℝ => x - T⁻¹ • s) atTop (𝓝 (x - (0:ℝ) • s)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.smul_const s)
  rw [zero_smul, sub_zero] at ht
  obtain ⟨T, hT1, hT2⟩ := ((ht.eventually (hΩ.1.mem_nhds hx)).and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨T, hT2, subset_closure (Set.mem_add.2 ⟨s, subset_convexHull ℝ S hs, T • x - s, subset_closure ?_, ?_⟩)⟩
  · have := hΩ.2.2.2.2.1 _ hT1 T hT2
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ hT2.ne', one_smul] at this
  · abel

end ArtinGaloisProofs.KoecherBodySupportingFunctional
