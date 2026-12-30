import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Equivariance
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.MeshBound

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set E} {𝒜 : Set (Finset E)} {G : Type} [Group G]

theorem act_mul_apply' (act : G →* (E ≃L[ℝ] E)) (γ δ : G) (v : E) :
    act (γ * δ) v = act γ (act δ v) := by
  rw [map_mul]
  rfl

theorem act_inv_apply' (act : G →* (E ≃L[ℝ] E)) (γ : G) (v : E) : act γ⁻¹ (act γ v) = v := by
  rw [← act_mul_apply', inv_mul_cancel, map_one]
  rfl

theorem image_image_act (act : G →* (E ≃L[ℝ] E)) (γ δ : G) (H : Finset E) :
    (H.image (act δ)).image (act γ) = H.image (act (γ * δ)) := by
  rw [Finset.image_image]
  congr 1
  funext v
  exact (act_mul_apply' act γ δ v).symm

theorem map_cl {A : Finset E} {x : E} (e : E ≃L[ℝ] E) (hx : MemClosedCone A x) : MemClosedCone (A.image e) (e x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun v => a (e.symm v), ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    simpa using ha u hu
  · rw [Finset.sum_image (fun u _ v _ h => e.injective h), map_sum]
    simp

def HasLebesgueDepth (𝒱 : Set (Set E)) (H : Finset E) (k : ℕ) : Prop :=
  ∀ x ∈ convexHull ℝ (↑H : Set E), ∃ V ∈ 𝒱, ∀ y, ‖y - x‖ ≤ cc E ^ k * dF H → y ∈ V

def HasLebesgueDepthUpToAction (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (H : Finset E) (k : ℕ) : Prop :=
  ∃ γ, HasLebesgueDepth 𝒱 (H.image (act γ)) k

theorem Qm_image_act (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (H : Finset E) (γ' : G) :
    HasLebesgueDepthUpToAction act 𝒱 (H.image (act γ')) = HasLebesgueDepthUpToAction act 𝒱 H := by
  funext k
  apply propext
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ * γ', by rwa [image_image_act] at h⟩
  · rintro ⟨γ, h⟩
    refine ⟨γ * γ'⁻¹, ?_⟩
    rw [image_image_act, mul_assoc, inv_mul_cancel, mul_one]
    exact h

def need (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (H : Finset E) : ℕ :=
  if h : ∃ k, HasLebesgueDepthUpToAction act 𝒱 H k then Nat.find h else 0

theorem need_image (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (H : Finset E) (γ : G) :
    need act 𝒱 (H.image (act γ)) = need act 𝒱 H := by
  unfold need
  rw [Qm_image_act]

theorem exists_hasLebesgueDepth [FiniteDimensional ℝ E] (act : G →* (E ≃L[ℝ] E)) {𝒱 : Set (Set E)}
    (hΩ : OpenCone Ω) (hV : AdmCover act Ω 𝒱) {H : Finset E} (hne : H.Nonempty)
    (hH : ∀ v ∈ H, v ∈ Ω) : ∃ k, HasLebesgueDepth 𝒱 H k := by
  have hsub : convexHull ℝ (↑H : Set E) ⊆ Ω := convexHull_min (fun v hv => hH v hv) hΩ.2.1
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric_sUnion
    ((Finset.finite_toSet H).isCompact_convexHull (𝕜 := ℝ)) (fun V hV' => (hV.1 V hV').1)
    (hsub.trans hV.2.2)
  obtain ⟨v, hv⟩ := hne
  have hv0 : v ≠ 0 := fun e => hΩ.2.2.2.1 (e ▸ hH v hv)
  have : Nontrivial E := ⟨⟨v, 0, hv0⟩⟩
  have hr : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hc1 : cc E < 1 := by
    unfold cc
    have : 0 < 1 / (Module.finrank ℝ E : ℝ) := by positivity
    linarith
  have hD := diameter_nonneg H
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by linarith : (0 : ℝ) < dF H + 1)) hc1
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨V, hV', hb⟩ := hL x hx
  refine ⟨V, hV', fun y hy => hb (Metric.mem_ball.2 ?_)⟩
  rw [dist_eq_norm]
  have hpow := pow_nonneg (cc_nonneg (E := E)) k
  have : cc E ^ k * (dF H + 1) < δ := by
    rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < dF H + 1)] at hk
  nlinarith

theorem need_spec [FiniteDimensional ℝ E] (act : G →* (E ≃L[ℝ] E)) {𝒱 : Set (Set E)}
    (hΩ : OpenCone Ω) (hV : AdmCover act Ω 𝒱) {H : Finset E} (hne : H.Nonempty)
    (hH : ∀ v ∈ H, v ∈ Ω) : HasLebesgueDepthUpToAction act 𝒱 H (need act 𝒱 H) := by
  have h : ∃ k, HasLebesgueDepthUpToAction act 𝒱 H k := by
    obtain ⟨k, hk⟩ := exists_hasLebesgueDepth act hΩ hV hne hH
    refine ⟨k, 1, ?_⟩
    have e : H.image (act 1) = H := by
      rw [map_one]
      exact Finset.image_id
    rwa [e]
  unfold need
  rw [dif_pos h]
  exact Nat.find_spec h

def nv (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (𝒜 : Set (Finset E)) (v : E) : ℕ :=
  sSup {k | ∃ H ∈ 𝒜, v ∈ H ∧ need act 𝒱 H = k}

theorem simplexDepth_le_vertexDepth (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (hA : SetFan Ω 𝒜) {H : Finset E}
    (hH : H ∈ 𝒜) {v : E} (hv : v ∈ H) : need act 𝒱 H ≤ nv act 𝒱 𝒜 v := by
  obtain ⟨N, hN, hfin⟩ := hA.locfin v (hA.sub H hH v hv)
  refine le_csSup ((hfin.image (need act 𝒱)).bddAbove.mono ?_) ⟨H, hH, hv, rfl⟩
  rintro _ ⟨H', hH', hv', rfl⟩
  exact ⟨H', ⟨hH', v, mem_of_mem_nhds hN, cl_of_mem hv'⟩, rfl⟩

theorem nv_act_eq (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E))
    (hI : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) ∈ 𝒜) (γ : G) (v : E) :
    nv act 𝒱 𝒜 (act γ v) = nv act 𝒱 𝒜 v := by
  unfold nv
  congr 1
  ext k
  constructor
  · rintro ⟨H, hH, hv, rfl⟩
    refine ⟨H.image (act γ⁻¹), hI _ _ hH, ?_, need_image act 𝒱 H _⟩
    rw [← act_inv_apply' act γ v]
    exact Finset.mem_image_of_mem _ hv
  · rintro ⟨H, hH, hv, rfl⟩
    exact ⟨H.image (act γ), hI _ _ hH, Finset.mem_image_of_mem _ hv, need_image act 𝒱 H _⟩

end ArtinGaloisProofs.FanDerivedSubdivision
