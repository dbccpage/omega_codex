import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.HilbertMetricBalls
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem open_add_cl {Ω : Set E} (hΩ : OpenCone Ω) {u v : E} (hu : u ∈ Ω) (hv : v ∈ closure Ω) :
    u + v ∈ Ω := by
  obtain ⟨ho, hc, -, -, hs, -⟩ := hΩ
  have h2u : (2 : ℝ) • u ∈ interior Ω := by rw [ho.interior_eq]; exact hs u hu 2 (by norm_num)
  have h2v : (2 : ℝ) • v ∈ closure Ω :=
    map_mem_closure (continuous_const_smul (2 : ℝ)) hv (fun a ha => hs a ha 2 (by norm_num))
  have := hc.combo_interior_closure_mem_interior h2u h2v (a := 1/2) (b := 1/2) (by norm_num) (by norm_num)
    (by norm_num)
  rw [ho.interior_eq] at this
  convert this using 1
  simp only [smul_smul]; norm_num

theorem cl_add {Ω : Set E} (hΩ : OpenCone Ω) {u v : E} (hu : u ∈ closure Ω) (hv : v ∈ closure Ω) :
    u + v ∈ closure Ω :=
  map_mem_closure₂ continuous_add hu hv (fun a ha b hb => open_add_cl hΩ ha (subset_closure hb))

theorem cl_smul {Ω : Set E} (hΩ : OpenCone Ω) {t : ℝ} (ht : 0 < t) {u : E} (hu : u ∈ closure Ω) :
    t • u ∈ closure Ω :=
  map_mem_closure (continuous_const_smul t) hu (fun a ha => hΩ.2.2.2.2.1 a ha t ht)

theorem cl_up {Ω : Set E} (hΩ : OpenCone Ω) {M M' : ℝ} (h : M ≤ M') {y x : E} (hy : y ∈ Ω)
    (hm : M • y - x ∈ closure Ω) : M' • y - x ∈ closure Ω := by
  rcases h.lt_or_eq with h | h
  · have := cl_add hΩ hm (cl_smul hΩ (sub_pos.2 h) (subset_closure hy))
    convert this using 1
    rw [sub_smul]; abel
  · rw [← h]; exact hm

theorem pointed_bound [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : OpenCone Ω) :
    ∃ δ > 0, ∀ z ∈ closure Ω, ∀ v ∈ closure Ω, δ * ‖z‖ ≤ ‖z + v‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨x, hx⟩ := hΩ.2.2.1
  have hx0 : x ≠ 0 := fun h => hΩ.2.2.2.1 (h ▸ hx)
  set C := closure Ω ∩ Metric.sphere (0 : E) 1 with hC
  have hCc : IsCompact C := (isCompact_sphere 0 1).inter_left isClosed_closure
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hCne : C.Nonempty := ⟨‖x‖⁻¹ • x, cl_smul hΩ (inv_pos.2 hnx) (subset_closure hx), by
    simp [norm_smul, hnx.ne']⟩
  have hg : Continuous (fun u : E => Metric.infDist (-u) (closure Ω)) :=
    (Metric.continuous_infDist_pt _).comp continuous_neg
  obtain ⟨u0, hu0, hmin⟩ := hCc.exists_isMinOn hCne hg.continuousOn
  have hne : (closure Ω).Nonempty := ⟨x, subset_closure hx⟩
  have hpos : 0 < Metric.infDist (-u0) (closure Ω) := by
    rw [← isClosed_closure.notMem_iff_infDist_pos hne]
    intro h
    have := hΩ.2.2.2.2.2 u0 hu0.1 h
    have h1 := hu0.2
    rw [this, mem_sphere_iff_norm] at h1
    simp at h1
  refine ⟨_, hpos, fun z hz v hv => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have huC : ‖z‖⁻¹ • z ∈ C := ⟨cl_smul hΩ (inv_pos.2 hr) hz, by simp [norm_smul, hr.ne']⟩
  have h1 := hmin huC
  have h2 : Metric.infDist (-(‖z‖⁻¹ • z)) (closure Ω) ≤ dist (-(‖z‖⁻¹ • z)) (‖z‖⁻¹ • v) :=
    Metric.infDist_le_dist_of_mem (cl_smul hΩ (inv_pos.2 hr) hv)
  have h3 : dist (-(‖z‖⁻¹ • z)) (‖z‖⁻¹ • v) = ‖z‖⁻¹ * ‖z + v‖ := by
    rw [dist_eq_norm, ← norm_neg, ← norm_smul_of_nonneg (inv_nonneg.2 hr.le)]
    congr 1; rw [smul_add]; abel
  have h4 : Metric.infDist (-u0) (closure Ω) ≤ ‖z‖⁻¹ * ‖z + v‖ := le_trans h1 (h2.trans h3.le)
  rw [le_inv_mul_iff₀ hr] at h4
  linarith [mul_comm ‖z‖ (Metric.infDist (-u0) (closure Ω))]

end ArtinGaloisProofs.HilbertMetricBalls
