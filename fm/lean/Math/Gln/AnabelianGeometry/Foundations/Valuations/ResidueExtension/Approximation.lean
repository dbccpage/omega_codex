import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ConjugateValuationRings
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ChineseRemainder

noncomputable section

namespace PadicSections
namespace G

theorem GrdResB1_approx {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (W : ValuationSubring L) (y : L) (hy : y ∈ W) :
    ∃ b : L, (∀ σ : L ≃ₐ[K] L, σ b ∈ W) ∧ W.valuation (b - y) < 1 ∧
      ∀ σ : L ≃ₐ[K] L, W.comap (σ : L →+* L) ≠ W → W.valuation (σ b) < 1 := by
  classical
  let R : (L ≃ₐ[K] L) → ValuationSubring L := fun σ => W.comap (σ : L →+* L)
  let S : Finset (ValuationSubring L) := Finset.univ.image R
  have hRK : ∀ σ : L ≃ₐ[K] L, (R σ).comap (algebraMap K L) = W.comap (algebraMap K L) := by
    intro σ; ext x
    simp only [R, ValuationSubring.mem_comap]
    rw [show (σ : L →+* L) (algebraMap K L x) = algebraMap K L x from σ.commutes x]
  have hinc : ∀ i j : {V // V ∈ S}, i.1 ≤ j.1 → i = j := by
    rintro ⟨_, hi⟩ ⟨_, hj⟩ hle
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hj
    apply Subtype.ext
    exact GrdResA_inc (K := K) (R σ) (R τ) hle (by rw [hRK, hRK])
  have hW1 : R 1 = W := by ext x; rfl
  have hWS : W ∈ S := hW1 ▸ Finset.mem_image_of_mem R (Finset.mem_univ 1)
  obtain ⟨b, hbmem, hby, hbo⟩ := valuationRingsChineseRemainder_holds L {V // V ∈ S} (fun i => i.1) hinc ⟨W, hWS⟩ y hy
  refine ⟨b, fun σ => hbmem ⟨R σ, Finset.mem_image_of_mem R (Finset.mem_univ σ)⟩, hby, fun σ hσ => ?_⟩
  have h := hbo ⟨R σ, Finset.mem_image_of_mem R (Finset.mem_univ σ)⟩ (fun h => hσ (congrArg Subtype.val h))
  exact (valuation_comap_lt_one_iff_map₂ (σ : L →+* L) W b).1 h
