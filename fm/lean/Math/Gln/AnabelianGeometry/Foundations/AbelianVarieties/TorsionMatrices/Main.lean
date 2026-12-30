import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionMatrices.Existence

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace ZarhinThetaJacobians

open Matrix

theorem padic_eq_zero_of_forall_norm_inv_pow_mul_le_one {l : ℕ} [hl : Fact l.Prime] (D : ℚ_[l])
    (h : ∀ j : ℕ, ‖((l : ℚ_[l]) ^ j)⁻¹ * D‖ ≤ 1) : D = 0 := by
  by_contra hD
  have hpos : 0 < ‖D‖ := norm_pos_iff.2 hD
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (‖D‖)⁻¹ h1
  have := h j
  rw [PadicSections.G.PadicLimitIntegrality.padic_norm_inv_prime_pow_mul] at this
  have h2 : (‖D‖)⁻¹ * ‖D‖ < (l : ℝ) ^ j * ‖D‖ := mul_lt_mul_of_pos_right hj hpos
  rw [inv_mul_cancel₀ hpos.ne'] at h2
  linarith

theorem torsionMapsHaveIntegralMatrices_holds : TorsionMapsHaveIntegralMatrices := by
  intro G G' _ _ l _ n n' _ _ ι ι' φ hk hk' hr'
  let ψ : (n → ℚ_[l]) →+ G' := φ.comp ι.rangeRestrict
  have hψx : ∀ x, ψ x = φ ⟨ι x, x, rfl⟩ := fun x => rfl
  have hψ0 : ∀ x, (∀ i, ‖x i‖ ≤ 1) → ψ x = 0 := fun x hx => by
    have : ι.rangeRestrict x = 0 := Subtype.ext ((hk x).2 hx)
    show φ (ι.rangeRestrict x) = 0
    rw [this, map_zero]
  obtain ⟨a, ha⟩ := PadicSections.G.IntegralMatrixExistence.exists_mat ψ ι' hψ0 hk' hr'
  have hint : ∀ b : Matrix n' n ℚ_[l], (∀ x, φ ⟨ι x, x, rfl⟩ = ι' (b *ᵥ x)) → ∀ i j, ‖b i j‖ ≤ 1 := by
    intro b hb i j
    have h1 := hb (Pi.single j 1)
    rw [← hψx, hψ0 _ (fun i' => by by_cases h : i' = j <;> simp [h])] at h1
    have h2 := (hk' _).1 h1.symm i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
  refine ⟨⟨a, fun x => (hψx x).symm.trans (ha x), ?_⟩, hint⟩
  intro b hb
  ext i' i
  rw [← sub_eq_zero]
  apply padic_eq_zero_of_forall_norm_inv_pow_mul_le_one
  intro j
  have h1 : ι' ((b - a) *ᵥ PadicSections.G.WeilPairingData.vv j i) = 0 := by
    rw [Matrix.sub_mulVec, map_sub, ← hb, ← hψx, ha, sub_self]
  have h2 := (hk' _).1 h1 i'
  have e : ((b - a) *ᵥ PadicSections.G.WeilPairingData.vv j i) i' = ((l : ℚ_[l]) ^ j)⁻¹ * (b i' i - a i' i) := by
    simp [Matrix.mulVec, dotProduct, PadicSections.G.WeilPairingData.vv, Pi.single_apply, mul_comm]
  rw [e] at h2
  exact h2

end ZarhinThetaJacobians
end G
end PadicSections
