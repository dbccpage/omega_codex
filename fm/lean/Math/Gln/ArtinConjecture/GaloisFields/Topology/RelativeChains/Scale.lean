import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.SmallSimplices
set_option autoImplicit false
open NumberField Matrix
noncomputable section

theorem ArtinGalois.SmallRelativeCycleSubdivision.scale_holds : ArtinGalois.SmallRelativeCycleSubdivision.Scale := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.Scale
  intro K _ _ N X c c'' hS hc hcc
  have hq : 0 < (c'' - c) / (27 * c) := div_pos (by linarith) (by positivity)
  have hε0 : 0 < min (1 / 27 : ℝ) ((c'' - c) / (27 * c)) := lt_min (by norm_num) hq
  have hε1 : min (1 / 27 : ℝ) ((c'' - c) / (27 * c)) ≤ 1 / 27 := min_le_left _ _
  have hε2 : (1 + 27 * min (1 / 27 : ℝ) ((c'' - c) / (27 * c))) * c ≤ c'' := by
    have h := min_le_right (1 / 27 : ℝ) ((c'' - c) / (27 * c))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨min (1 / 27 : ℝ) ((c'' - c) / (27 * c)), hε0, fun x hx => ArtinGaloisProofs.v6_sc.near_nhds X (by positivity) hx,
    fun d σ z hσ hz hC i => ArtinGaloisProofs.v6_sc.part2 X hε0.le (by linarith) σ z hσ hz hC i,
    fun d ρ z y v hz hy hzy hv hl hlen hρ => ArtinGaloisProofs.v6_sc.part3 X hε0 hε1 hε2 ρ z y v hz hy hzy hv hl hlen hρ,
    fun d σ hσ => ArtinGaloisProofs.v6_sc.part4 X hε0.le (by linarith) σ hσ,
    fun d d' τ ρ hd hτ hsm hb hH => ArtinGaloisProofs.v6_sc.part5 X hS τ ρ hd hτ hsm hb hH⟩
