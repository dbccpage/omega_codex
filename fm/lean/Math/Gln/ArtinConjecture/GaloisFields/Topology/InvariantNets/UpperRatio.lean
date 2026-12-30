import Gln.ArtinConjecture.GaloisFields.Topology.InvariantNets.PointedConeBound

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.HilbertMetricBalls
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem upperRatio_set_nonempty {Ω : Set E} (hΩ : OpenCone Ω) {x y : E} (hy : y ∈ Ω) :
    {M : ℝ | 0 < M ∧ M • y - x ∈ closure Ω}.Nonempty := by
  have hc : Continuous (fun t : ℝ => y - t • x) := continuous_const.sub (continuous_id.smul continuous_const)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), y - t • x ∈ Ω :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hΩ.1.mem_nhds hy)
  obtain ⟨t, ht, ht0⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  refine ⟨t⁻¹, inv_pos.2 ht0, subset_closure ?_⟩
  have := hΩ.2.2.2.2.1 _ ht t⁻¹ (inv_pos.2 ht0)
  convert this using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul]

theorem upperRatio_pos_and_smul_sub_mem_closure {Ω : Set E} (hΩ : OpenCone Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    0 < birkhoffGauge Ω x y ∧ birkhoffGauge Ω x y • y - x ∈ closure Ω := by
  have hne := upperRatio_set_nonempty hΩ (x := x) hy
  have hb : BddBelow {M : ℝ | 0 < M ∧ M • y - x ∈ closure Ω} := ⟨0, fun M hM => hM.1.le⟩
  have hm : birkhoffGauge Ω x y • y - x ∈ closure Ω := by
    have := map_mem_closure (f := fun M : ℝ => M • y - x) (by fun_prop) (csInf_mem_closure hne hb)
      (fun M hM => hM.2)
    rwa [closure_closure] at this
  refine ⟨?_, hm⟩
  have h0 : 0 ≤ birkhoffGauge Ω x y := le_csInf hne (fun M hM => hM.1.le)
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, zero_smul, zero_sub] at hm
    exact hΩ.2.2.2.1 (hΩ.2.2.2.2.2 x (subset_closure hx) hm ▸ hx)

theorem upperRatio_le {Ω : Set E} {x y : E} {M : ℝ} (hM : 0 < M) (h : M • y - x ∈ closure Ω) : birkhoffGauge Ω x y ≤ M :=
  csInf_le ⟨0, fun _ hM => hM.1.le⟩ ⟨hM, h⟩

theorem one_le_upperRatio [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : OpenCone Ω) (f : E → ℝ)
    (hhom : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x)
    (hanti : ∀ x ∈ Ω, ∀ y ∈ closure Ω, f (x + y) ≤ f x)
    {x y : E} (hx : x ∈ Ω) (hfx : f x = 1) (hy : y ∈ Ω) (hfy : f y = 1) : 1 ≤ birkhoffGauge Ω x y := by
  have hx0 : x ≠ 0 := fun h => hΩ.2.2.2.1 (h ▸ hx)
  haveI : Nontrivial E := nontrivial_of_ne x 0 hx0
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  refine le_csInf (upperRatio_set_nonempty hΩ hy) (fun M hM => ?_)
  by_contra hlt
  replace hlt : M < 1 := lt_of_not_ge hlt
  have h1 : 1 < M ^ (-(Module.finrank ℝ E : ℝ)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hM.1 hlt (by linarith)
  have h2 := hanti x hx _ hM.2
  rw [add_sub_cancel, hhom y hy M hM.1, hfy, hfx, mul_one] at h2
  linarith

end ArtinGaloisProofs.HilbertMetricBalls
