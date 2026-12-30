import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.GaloisConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₀ {T : Type} [Field T] (W : ValuationSubring T) (x : T) :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

variable {L LN T T' : Type} [Field L] [Field LN] [Field T] [Field T'] [Algebra L T] [Algebra LN T']

theorem valuation_comap_symm_lt_one_iff₂ (Th : T ≃+* T') (W : ValuationSubring T) (x : T) :
    (W.comap Th.symm.toRingHom).valuation (Th x) < 1 ↔ W.valuation x < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₀, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₀, ValuationSubring.mem_comap]
  simp [map_inv₀]

theorem galConjMulEquiv_mem_galoisInertiaSet (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (W : ValuationSubring T)
    (σ : T ≃ₐ[L] T) (hσ : σ ∈ galoisInertiaSet L T W) :
    galConjMulEquiv thL Th hTh σ ∈ galoisInertiaSet LN T' (W.comap Th.symm.toRingHom) := by
  obtain ⟨h1, h2⟩ := hσ
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · rw [galConjMulEquiv_apply, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change Th.symm (Th (σ (Th.symm b))) ∈ W ↔ Th.symm b ∈ W
    rw [RingEquiv.symm_apply_apply]
    exact h1 _
  · rw [ValuationSubring.mem_comap] at hb
    have h := h2 _ hb
    rw [← valuation_comap_symm_lt_one_iff₂ Th] at h
    rw [galConjMulEquiv_apply]
    simpa [map_sub] using h

theorem finrank_eq_of_semilinear_ringEquiv (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) :
    Module.finrank L T = Module.finrank LN T' :=
  Algebra.finrank_eq_of_equiv_equiv thL Th (by ext y; exact (hTh y).symm)

theorem isGalois_of_semilinear_ringEquiv (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) [FiniteDimensional L T] [IsGalois L T] :
    FiniteDimensional LN T' ∧ IsGalois LN T' := by
  have hr := finrank_eq_of_semilinear_ringEquiv thL Th hTh
  have hfd : FiniteDimensional LN T' :=
    Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos)
  refine ⟨hfd, IsGalois.of_card_aut_eq_finrank _ _ ?_⟩
  rw [← hr, ← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (galConjMulEquiv thL Th hTh).toEquiv).symm

end ProSigmaTower
end G
end PadicSections
