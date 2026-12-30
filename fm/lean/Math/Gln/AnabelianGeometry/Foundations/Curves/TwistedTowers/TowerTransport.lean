import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FixedFields

noncomputable section

namespace PadicSections.G.TowerTransport₃

open PadicSections.B PadicSections.G.Mv PadicSections.G.DivisorTransportEquiv PadicSections.G.FunctionFieldTransport PadicSections.G.DivisorClassMap PadicSections.G.FixedFieldEquivMap

variable {K k X₁ X₂ G : Type} [Field K] [Field k] [Algebra K k] [Field X₁] [Field X₂]
  [Algebra k X₁] [Algebra k X₂] [Group G]
variable (φ : X₂ ≃+* X₁) (σ : k ≃+* k) (hφ : ∀ c, φ (algebraMap k X₂ c) = algebraMap k X₁ (σ c))
  (ρ₁ : G →* RingAut X₁) (ρ₂ : G →* RingAut X₂) (hρ : ∀ g x, ρ₁ g (φ x) = φ (ρ₂ g x))

include hφ hρ in
theorem tower_transport₂ (l : ℕ) (d : G →* (k ≃ₐ[K] k)) (hσd : ∀ g c, σ (d g c) = d g (σ c))
    (h : IsUnramifiedCurveTower l d ρ₁) : IsUnramifiedCurveTower l d ρ₂ := by
  obtain ⟨h0, hJ⟩ := h
  refine ⟨fun g c => ?_, fun J => ?_⟩
  · apply φ.injective
    rw [← hρ, hφ, hφ, h0, hσd]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hJ (J.map φ.toEquiv.toEmbedding)
  have hS : Sab d ρ₁ ((J.map φ.toEquiv.toEmbedding : Finset X₁) : Set X₁) = Sab d ρ₂ (J : Set X₂) := by
    rw [sab_eq_sab_image φ ρ₁ ρ₂ hρ d]; simp
  have hS0 : Sab d ρ₁ (∅ : Set X₁) = Sab d ρ₂ (∅ : Set X₂) := by
    rw [sab_eq_sab_image φ ρ₁ ρ₂ hρ d]; simp
  rw [hS] at h1 h2 h3 h4
  rw [hS0] at h3
  have he0 := eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ (Sab d ρ₂ (∅ : Set X₂))
  have heJ := eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ (Sab d ρ₂ (J : Set X₂))
  refine ⟨(isFun_iff (eF φ σ hφ ρ₁ ρ₂ hρ _) σ heJ).2 h1, h2, ?_, ?_, ?_⟩
  · intro hle W V t hWV hV
    have hle' : fx k ρ₁ (Sab d ρ₂ (∅ : Set X₂)) ≤ fx k ρ₁ (Sab d ρ₂ (J : Set X₂)) := by
      intro x hx
      have h' := (mem_fixedField_iff_map_mem₂ φ σ hφ ρ₁ ρ₂ hρ _ (φ.symm x)).2 (by simpa using hx)
      simpa using (mem_fixedField_iff_map_mem₂ φ σ hφ ρ₁ ρ₂ hρ _ (φ.symm x)).1 (hle h')
    have hinc : ∀ s, eF φ σ hφ ρ₁ ρ₂ hρ _ (IntermediateField.inclusion hle s) =
        IntermediateField.inclusion hle' (eF φ σ hφ ρ₁ ρ₂ hρ _ s) := by
      intro s; obtain ⟨x, hx⟩ := s; rfl
    have hc := h3 hle' (hq (eF φ σ hφ ρ₁ ρ₂ hρ _) σ heJ W)
      (hq (eF φ σ hφ ρ₁ ρ₂ hρ _) σ he0 V) (eF φ σ hφ ρ₁ ρ₂ hρ _ t) (by
        change (W.1.comap (eF φ σ hφ ρ₁ ρ₂ hρ (Sab d ρ₂ (J : Set X₂))).symm.toRingHom).comap
            (IntermediateField.inclusion hle').toRingHom =
          V.1.comap (eF φ σ hφ ρ₁ ρ₂ hρ (Sab d ρ₂ (∅ : Set X₂))).symm.toRingHom
        rw [← hWV]
        ext x
        simp only [ValuationSubring.mem_comap]
        change (eF φ σ hφ ρ₁ ρ₂ hρ _).symm (IntermediateField.inclusion hle' x) ∈ W.1 ↔
          IntermediateField.inclusion hle ((eF φ σ hφ ρ₁ ρ₂ hρ _).symm x) ∈ W.1
        have : (eF φ σ hφ ρ₁ ρ₂ hρ (Sab d ρ₂ (J : Set X₂))).symm (IntermediateField.inclusion hle' x) =
            IntermediateField.inclusion hle ((eF φ σ hφ ρ₁ ρ₂ hρ (Sab d ρ₂ (∅ : Set X₂))).symm x) := by
          rw [RingEquiv.symm_apply_eq, hinc, RingEquiv.apply_symm_apply]
        rw [this]) ((unif_iff _ _ he0 V t).1 hV)
    rw [← hinc] at hc
    exact (unif_iff _ _ heJ W _).2 hc
  · intro f D hf hD
    obtain ⟨y, hy⟩ := h4 (eF φ σ hφ ρ₁ ρ₂ hρ _ f) (dm (eF φ σ hφ ρ₁ ρ₂ hρ _) σ heJ D)
      (fun h0 => hf ((eF φ σ hφ ρ₁ ρ₂ hρ _).injective (h0.trans (map_zero _).symm))) (by
        convert (divOf_iff _ _ heJ f _).1 hD using 2
        exact (divisorMap_nsmul _ _ _ _ _).symm)
    refine ⟨φ.symm y, ?_⟩
    rw [← map_pow, hy, fixedFieldEquiv_val, RingEquiv.symm_apply_apply]
  · obtain ⟨K₁, hK₁, hσ⟩ := h5
    refine ⟨K₁, hK₁, fun τ hτ => ?_⟩
    obtain ⟨g, hg, hgJ⟩ := hσ τ hτ
    refine ⟨g, hg, fun x hx => ?_⟩
    apply φ.injective
    rw [← hρ]
    exact hgJ (φ x) (Finset.mem_map_of_mem _ hx)

end PadicSections.G.TowerTransport₃
