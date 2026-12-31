import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumUnramified

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem galoisDescent_core {F M E' Fb Mb Eb : Type} [Field F] [Field M] [Field E'] [Field Fb] [Field Mb]
    [Field Eb] [Algebra F M] [Algebra F E'] [Algebra E' M] [IsScalarTower F E' M]
    [Algebra Fb Mb] [Algebra Fb Eb] [FiniteDimensional F M] [IsGalois F M] [Normal F E']
    (K : IntermediateField F M)
    (hgen : K ⊔ (IsScalarTower.toAlgHom F E' M).fieldRange = ⊤)
    (BM : ValuationSubring M) (resM : BM →+* Mb)
    (hresM0 : ∀ b : BM, resM b = 0 ↔ BM.valuation (b : M) < 1)
    (φM : (M ≃ₐ[F] M) ≃* (Mb ≃ₐ[Fb] Mb))
    (hφM : ∀ (σ : M ≃ₐ[F] M) (b : BM), ∃ h : σ b ∈ BM, resM ⟨σ b, h⟩ = φM σ (resM b))
    (BE : ValuationSubring E') (resE : BE →+* Eb) (hresEs : Function.Surjective resE)
    (hresE0 : ∀ b : BE, resE b = 0 ↔ BE.valuation (b : E') < 1)
    (φE : (E' ≃ₐ[F] E') ≃* (Eb ≃ₐ[Fb] Eb))
    (hφE : ∀ (σ : E' ≃ₐ[F] E') (b : BE), ∃ h : σ b ∈ BE, resE ⟨σ b, h⟩ = φE σ (resE b))
    (hBE : ∀ a : E', a ∈ BE ↔ algebraMap E' M a ∈ BM)
    (hcover : ∀ (a : E') (ha : algebraMap E' M a ∈ BM),
      ∃ x ∈ K, ∃ hx : x ∈ BM, resM ⟨x, hx⟩ = resM ⟨_, ha⟩) :
    K = ⊤ := by
  have hval : ∀ x : E', BE.valuation x < 1 ↔ BM.valuation (algebraMap E' M x) < 1 := by
    intro x
    rw [valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem, valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem, hBE, hBE, map_inv₀, map_eq_zero]
  have hfix : ∀ σ : M ≃ₐ[F] M, (∀ x ∈ K, σ x = x) → σ = 1 := by
    intro σ hσ
    have hAB : ∀ (a : E') (ha : algebraMap E' M a ∈ BM),
        BM.valuation (σ (algebraMap E' M a) - algebraMap E' M a) < 1 := by
      intro a ha
      obtain ⟨x, hxK, hx, hxr⟩ := hcover a ha
      obtain ⟨h1, h1e⟩ := hφM σ ⟨x, hx⟩
      obtain ⟨h2, h2e⟩ := hφM σ ⟨_, ha⟩
      have hsx : σ x = x := hσ x hxK
      have e1 : φM σ (resM ⟨x, hx⟩) = resM ⟨x, hx⟩ := by
        rw [← h1e]; congr 1; exact Subtype.ext hsx
      have e2 : resM ⟨σ (algebraMap E' M a), h2⟩ = resM ⟨_, ha⟩ := by
        rw [h2e, ← hxr, e1]
      have e3 : resM (⟨σ (algebraMap E' M a), h2⟩ - ⟨_, ha⟩) = 0 := by
        rw [map_sub, e2, sub_self]
      exact (hresM0 _).1 e3
    let τ : E' ≃ₐ[F] E' := σ.restrictNormal E'
    have hτc : ∀ a : E', algebraMap E' M (τ a) = σ (algebraMap E' M a) :=
      fun a => AlgEquiv.restrictNormal_commutes σ E' a
    have hτ1 : τ = 1 := by
      apply φE.injective
      rw [map_one]
      apply AlgEquiv.ext
      intro y
      obtain ⟨b, rfl⟩ := hresEs y
      obtain ⟨h, he⟩ := hφE τ b
      rw [← he, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub]
      rw [hresE0]
      have hb : algebraMap E' M (b : E') ∈ BM := (hBE b).1 b.2
      have := hAB b hb
      rw [← hτc] at this
      show BE.valuation (τ b - b) < 1
      rw [hval, map_sub]
      exact this
    have hE : ∀ a : E', σ (algebraMap E' M a) = algebraMap E' M a := by
      intro a; rw [← hτc, hτ1]; rfl
    have hmem : σ ∈ (K ⊔ (IsScalarTower.toAlgHom F E' M).fieldRange).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 (fun x hx => hσ x hx),
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_⟩
      rintro _ ⟨a, rfl⟩
      exact hE a
    rw [hgen, IntermediateField.fixingSubgroup_top] at hmem
    exact hmem
  have hbot : K.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    exact hfix σ (fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x hx)
  rw [← IsGalois.fixedField_fixingSubgroup K, hbot, IntermediateField.fixedField_bot]

end G
end PadicSections
