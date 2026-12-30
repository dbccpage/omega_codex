import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.CMTypeCardinality
open ArtinGalois.Z ArtinSoluble

theorem two_mul_card_cmType {K : Type} [Field K] [NumberField K] (Φ : Finset (K →+* ℂ))
    (typ : ∀ σ, σ ∈ Φ ↔ (starRingEnd ℂ).comp σ ∉ Φ) : 2 * Φ.card = Module.finrank ℚ K := by
  classical
  let τ : (K →+* ℂ) → (K →+* ℂ) := fun σ => (starRingEnd ℂ).comp σ
  have hττ : ∀ σ, τ (τ σ) = σ := fun σ => by ext x; simp [τ]
  have hinj : Function.Injective τ := fun a b h => by rw [← hττ a, h, hττ]
  have himg : Φ.image τ = Φᶜ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact (typ σ).1 hσ
    · intro hx
      refine ⟨τ x, ?_, hττ x⟩
      exact (typ (τ x)).2 (by rw [show (starRingEnd ℂ).comp (τ x) = τ (τ x) from rfl, hττ]; exact hx)
  have h1 := Finset.card_add_card_compl Φ
  rw [← himg, Finset.card_image_of_injective _ hinj] at h1
  have h2 : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := by
    convert NumberField.Embeddings.card K ℂ
  omega

end ArtinGaloisProofs.CMTypeCardinality

open ArtinGalois.Z ArtinSoluble in
theorem ArtinGalois.FundamentalChainRealization.topCard_holds : ArtinGalois.FundamentalChainRealization.TopCard := by
  intro K _ _ N X
  have h := ArtinGaloisProofs.CMTypeCardinality.two_mul_card_cmType X.Φ X.typ
  simp only [Setup.ι, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ArtinSoluble.L.Op.top]
  have : Module.finrank ℚ K / 2 = X.Φ.card := by omega
  rw [this]; ring

end
