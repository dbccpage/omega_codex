import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.LebesgueDepths

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set E} {𝒜 : Set (Finset E)} {G : Type} [Group G]

theorem lim_subord [FiniteDimensional ℝ E] (act : G →* (E ≃L[ℝ] E)) {𝒱 : Set (Set E)}
    (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (hI : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) ∈ 𝒜)
    (hV : AdmCover act Ω 𝒱) {ρ : Finset E} (hρ : ρ ∈ Lim 𝒜 (nv act 𝒱 𝒜)) :
    ∃ V ∈ 𝒱, ∀ y, MemClosedCone ρ y → y ≠ 0 → y ∈ V := by
  have hn : ∀ γ v, nv act 𝒱 𝒜 (act γ v) = nv act 𝒱 𝒜 v := nv_act_eq act 𝒱 hI
  obtain ⟨m, -, -⟩ := (stage hΩ hA (nv act 𝒱 𝒜) _).2 ρ hρ
  obtain ⟨γ, hP⟩ := need_spec act hΩ hV (hA.ne _ m) (hA.sub _ m)
  have hρ' := lim_image act (nv act 𝒱 𝒜) hΩ hA hI hn γ hρ
  have e := cr_image_act act (nv act 𝒱 𝒜) hΩ hA hI hρ γ
  have hk : ∀ v ∈ cr 𝒜 (ρ.image (act γ)), need act 𝒱 (cr 𝒜 ρ) ≤ nv act 𝒱 𝒜 v := by
    rw [e]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [hn]
    exact simplexDepth_le_vertexDepth act 𝒱 hA m hu
  obtain ⟨m', hh', -⟩ := (stage hΩ hA (nv act 𝒱 𝒜) _).2 _ hρ'
  obtain ⟨v0, hv0⟩ := hA.ne _ m'
  have hks := (hk v0 hv0).trans (Finset.le_sup (f := nv act 𝒱 𝒜) hv0)
  have hM := mesh hΩ hA (nv act 𝒱 𝒜) _ _ hρ' _ hks hk
  obtain ⟨p, hp⟩ := (stage hΩ hA (nv act 𝒱 𝒜) _).1.ne _ hρ'
  have hpH : p ∈ convexHull ℝ (↑((cr 𝒜 ρ).image (act γ)) : Set E) := by
    rw [← e]
    exact hh' p hp
  obtain ⟨V, hV0, hVb⟩ := hP p hpH
  refine ⟨act γ⁻¹ '' V, hV.2.1 γ⁻¹ V hV0, fun y hy hy0 => ⟨act γ y, ?_, act_inv_apply' act γ y⟩⟩
  obtain ⟨w, hw, hwy⟩ := map_cl (act γ) hy
  have hs0 : 0 < ∑ u ∈ ρ.image (act γ), w u := by
    rcases (Finset.sum_nonneg hw).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hw).1 h.symm
      have h0 : act γ y = 0 := by
        rw [← hwy]
        exact Finset.sum_eq_zero fun u hu => by rw [hz u hu, zero_smul]
      exact hy0 ((map_eq_zero_iff (act γ) (act γ).injective).1 h0)
  set s := ∑ u ∈ ρ.image (act γ), w u with hs
  have hz : s⁻¹ • act γ y ∈ Metric.closedBall p (cc E ^ need act 𝒱 (cr 𝒜 ρ) *
      dF ((cr 𝒜 ρ).image (act γ))) := by
    rw [← hwy, Finset.smul_sum]
    simp_rw [smul_smul]
    refine (convex_closedBall p _).sum_mem (fun u hu => mul_nonneg (inv_nonneg.2 hs0.le) (hw u hu))
      ?_ fun u hu => ?_
    · rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hs0.ne']
    · rw [Metric.mem_closedBall, dist_eq_norm, ← e]
      exact hM u hu p hp
  have hzV := hVb _ (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hz)
  have := (hV.1 V hV0).2.2 _ hzV s hs0
  rwa [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul] at this

end ArtinGaloisProofs.FanDerivedSubdivision
