import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Lemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace TameExtensionInertiaTransport

theorem kSet_mem_MV {F : Type} [Field F] (p : ℕ) (c : F) (x : HE.Cl (RatFunc F))
    (hx : x ∈ HE.kSet (K := RatFunc F) p) : x ∈ HE.MaximalSolvablePrimeToPExtension₂ p c := by
  unfold HE.MaximalSolvablePrimeToPExtension₂
  refine SetLike.le_def.mp (le_iSup _ ⟨⊥, ?_⟩) ?_
  · rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]
    exact ⟨⟨x, IntermediateField.subset_adjoin _ _ hx⟩, rfl⟩
  · refine ⟨inferInstance, inferInstance, ?_, by simp, ?_⟩
    · have hid : ∀ σ : (⊥ : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F))) ≃ₐ[HE.kz (F := F) p]
          (⊥ : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F))), σ = 1 := by
        intro σ
        ext ⟨y, hy⟩
        rw [IntermediateField.mem_bot] at hy
        obtain ⟨z, rfl⟩ := hy
        have := σ.commutes z
        simp only [AlgEquiv.one_apply]
        exact congrArg Subtype.val this
      exact Group.isSolvable_of_comm (fun a b => by rw [hid a, hid b])
    · intro w _ _ g hg _ x hx
      change x ∈ (⊥ : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F))) at hx
      rw [IntermediateField.mem_bot] at hx
      obtain ⟨y, rfl⟩ := hx
      exact hg _ y.2

theorem inert_transport {A B : Type} [Field A] [Field B] (f : A ≃+* B) (w : ValuationSubring A)
    (σ : A → A) (τ : B → B) (hc : ∀ a, f (σ a) = τ (f a)) (h1 : ∀ a, σ a ∈ w ↔ a ∈ w)
    (h2 : ∀ a ∈ w, w.valuation (σ a - a) < 1) :
    (∀ b, τ b ∈ w.comap (f.symm : B →+* A) ↔ b ∈ w.comap (f.symm : B →+* A)) ∧
      ∀ b ∈ w.comap (f.symm : B →+* A), (w.comap (f.symm : B →+* A)).valuation (τ b - b) < 1 := by
  have hτ : ∀ b, f.symm (τ b) = σ (f.symm b) := fun b => by
    rw [f.symm_apply_eq, hc, f.apply_symm_apply]
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom]
    rw [hτ, h1]
  · rw [ValuationSubring.mem_comap] at hb
    have h := h2 _ hb
    rw [ConstantsUnderRingMaps.val_lt_one_iff] at h ⊢
    rcases h with h | h
    · left
      apply f.symm.injective
      simp only [RingEquiv.coe_toRingHom] at h
      rw [map_sub, hτ, h, map_zero]
    · right
      rw [ValuationSubring.mem_comap]
      simpa [map_inv₀, map_sub, hτ] using h

end TameExtensionInertiaTransport
end G
end PadicSections
