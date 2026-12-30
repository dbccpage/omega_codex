import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.LevelSetArgmin
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem level_compact {Ω : Set E} (hΩ : OpenCone Ω) {ℓ : E →L[ℝ] ℝ}
    (hl : ∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) (c : ℝ) :
    IsCompact {z | z ∈ closure Ω ∧ ℓ z ≤ c} := by
  obtain ⟨_, _, _, _, hs, _⟩ := hΩ
  have hcl : IsClosed {z | z ∈ closure Ω ∧ ℓ z ≤ c} :=
    isClosed_closure.inter (isClosed_le ℓ.continuous continuous_const)
  have hA : IsCompact (closure Ω ∩ Metric.sphere (0 : E) 1) :=
    (isCompact_sphere (0 : E) 1).inter_left isClosed_closure
  have hpos : ∀ x ∈ closure Ω ∩ Metric.sphere (0 : E) 1, 0 < ℓ x := by
    rintro x ⟨hx, hn⟩
    refine hl x hx ?_
    rintro rfl
    simp at hn
  obtain ⟨κ, hκ, hκl⟩ := hA.exists_forall_le' ℓ.continuous.continuousOn hpos
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max 0 (c / κ), ?_⟩
  rintro z ⟨hz, hzc⟩
  by_cases h0 : z = 0
  · simp [h0]
  · have hnz : 0 < ‖z‖ := norm_pos_iff.2 h0
    have hm : ‖z‖⁻¹ • z ∈ closure Ω :=
      map_mem_closure (continuous_const_smul (‖z‖⁻¹)) hz (fun x hx => hs x hx _ (inv_pos.2 hnz))
    have h1 : κ ≤ ℓ (‖z‖⁻¹ • z) := by
      refine hκl _ ⟨hm, ?_⟩
      simp [norm_smul, h0]
    rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hnz] at h1
    refine le_max_of_le_right ((le_div_iff₀ hκ).2 ?_)
    linarith

theorem finite_below {Ω S : Set E} (h : KoecherHypotheses Ω S) {ℓ : E →L[ℝ] ℝ}
    (hl : ∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) (c : ℝ) : {s | s ∈ S ∧ ℓ s ≤ c}.Finite :=
  (h.lf _ (level_compact h.cone hl c)).subset
    fun _ hs => ⟨hs.1, subset_closure (h.sub hs.1), hs.2⟩

end ArtinGaloisProofs.LevelSetArgmin

theorem ArtinGalois.TFanR.koecherMinimumAttained_holds : ArtinGalois.TFanR.KoecherMinimumAttained := by
  unfold ArtinGalois.TFanR.KoecherMinimumAttained
  intro E _ _ _ Ω S h ℓ hl
  refine ⟨fun c => ArtinGaloisProofs.LevelSetArgmin.finite_below h hl c, ?_⟩
  obtain ⟨s₀, hs₀⟩ := h.ne
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image {s | s ∈ S ∧ ℓ s ≤ ℓ s₀} (fun z => ℓ z)
    (ArtinGaloisProofs.LevelSetArgmin.finite_below h hl (ℓ s₀)) ⟨s₀, hs₀, le_refl _⟩
  refine ⟨s, hs.1, fun t ht => ?_⟩
  rcases le_total (ℓ t) (ℓ s₀) with h' | h'
  · exact hmin t ⟨ht, h'⟩
  · exact hs.2.trans h'
