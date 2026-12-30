import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.UnramifiedRepresentations
set_option autoImplicit false
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.UnramifiedRepresentation

theorem zero_mem_ind {x : LocalCorrespondence.LF} {N : ℕ} (χ : Fin N → LocalCorrespondence.Irr x 1) (E : (Σ _ : Fin N, Fin 1) ≃ Fin N) :
    (0 : x.G N → ⨂[ℂ] i, (χ i).V) ∈ LocalCorrespondence.Ind E χ 0 := by
  refine ⟨?_, fun p l g _ _ => by simp⟩
  convert isOpen_univ using 1
  ext; simp
end ArtinGaloisProofs.UnramifiedRepresentation

theorem ArtinGalois.AutomorphicHeckeAnalysis.URep2.uRepOf_holds : ArtinGalois.AutomorphicHeckeAnalysis.URep2.URepOf := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.URepOf
  intro h0 h1 h2 h3 h4 hL k _ _ w N hN e he
  obtain ⟨χ, hχ⟩ := h0 k w N e he
  obtain ⟨⟨σ, hQ⟩, hinj⟩ := h3 k w N hN e he χ hχ
  obtain ⟨hU, hTS⟩ := h1 hL k w N hN e he χ hχ σ hQ
  refine ⟨σ, hU, fun a ε r h => (hTS a ε r h).1, h2 hL _ N σ hN (fun a ε r h => (hTS a ε r h).2), ?_⟩
  obtain ⟨E, T, hmon, hsurj, heq⟩ := hQ
  obtain ⟨f₀, hf₀, hne, hK, hH⟩ := h4 k w N hN e he χ hχ E hmon
  have hI := hinj σ E T hmon hsurj heq
  refine ⟨T f₀, ?_, ?_, ?_⟩
  · intro h0'
    apply hne
    exact hI hf₀ (ArtinGaloisProofs.UnramifiedRepresentation.zero_mem_ind χ E) (by rw [map_zero]; exact h0')
  · intro h hh
    rw [← heq f₀ hf₀ h, hK h hh]
  · intro Λ g y
    have hx : ∀ x, Λ (σ.π x (T f₀)) = (Λ ∘ₗ T) (fun g' => f₀ (g' * x)) := by
      intro x; rw [LinearMap.comp_apply, heq f₀ hf₀ x]
    simp only [hx]
    exact hH (Λ ∘ₗ T) g y
