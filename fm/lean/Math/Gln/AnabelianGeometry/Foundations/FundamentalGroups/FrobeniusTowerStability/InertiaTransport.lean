import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.SemilinearTransport

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_mem_and_inv_notMem₄ {K : Type} [Field K] (V : ValuationSubring K) (b : K) :
    V.valuation b < 1 ↔ b ∈ V ∧ (b = 0 ∨ b⁻¹ ∉ V) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hpos : 0 < V.valuation b := by
      rw [zero_lt_iff]; exact (map_ne_zero _).2 hb
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ hpos]
    constructor
    · intro h; exact ⟨h.le, Or.inr (not_le.2 h)⟩
    · rintro ⟨-, h | h⟩
      · exact absurd h hb
      · exact not_le.1 h

variable {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E] [Algebra L E']

theorem galoisInertiaSet_eq_singleton_of_comap (φ : E ≃+* E') (ψ : L ≃+* L)
    (hφ : ∀ a, φ (algebraMap L E a) = algebraMap L E' (ψ a)) (W' : ValuationSubring E')
    (h : galoisInertiaSet L E (W'.comap φ.toRingHom) = {1}) : galoisInertiaSet L E' W' = {1} := by
  have hφ' := ringEquiv_symm_algebraMap_of_semilinear φ ψ hφ
  have hm : ∀ a : E, a ∈ W'.comap φ.toRingHom ↔ φ a ∈ W' := fun a => Iff.rfl
  ext τ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hτ
    let σ := SemilinearConjAlgEquiv φ.symm ψ.symm hφ' τ
    have hσa : ∀ a, φ (σ a) = τ (φ a) := fun a => by
      show φ (φ.symm (τ (φ.symm.symm a))) = _
      rw [RingEquiv.apply_symm_apply]; rfl
    have hσ : σ ∈ galoisInertiaSet L E (W'.comap φ.toRingHom) := by
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · rw [hm, hm, hσa]; exact hτ.1 _
      · rw [hm] at ha
        have h1 := hτ.2 _ ha
        rw [valuation_lt_one_iff_mem_and_inv_notMem₄] at h1 ⊢
        obtain ⟨h1a, h1b⟩ := h1
        refine ⟨?_, ?_⟩
        · rw [hm, map_sub, hσa]; exact h1a
        · rcases h1b with h0 | h0
          · left; apply φ.injective; rw [map_sub, hσa, map_zero]; exact h0
          · right; rw [hm, map_inv₀, map_sub, hσa]; exact h0
    rw [h] at hσ
    have h1 : σ = 1 := hσ
    ext y
    have := congrArg (fun g : E ≃ₐ[L] E => φ (g (φ.symm y))) h1
    simp only [hσa, RingEquiv.apply_symm_apply, AlgEquiv.one_apply] at this
    simpa using this
  · rintro rfl
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp

end G
end PadicSections
