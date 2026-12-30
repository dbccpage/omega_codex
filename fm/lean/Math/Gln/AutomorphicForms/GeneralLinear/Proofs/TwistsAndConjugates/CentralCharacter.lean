import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralRestriction

open RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistCentralCharacter

theorem main : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.TwistsAndConjugates.St_det := by
  intro hp k _ _ f
  obtain ⟨g₀, h0⟩ := Function.ne_iff.mp f.cusp.ne
  refine ⟨⟨1, one_pos, om f g₀, isCuspForm_om f g₀ h0⟩, fun v a ha => ?_⟩
  dsimp only
  obtain ⟨⟨ϖ0, hϖ0⟩, -, h3, -, h5, h6⟩ := hp k f.n v
  obtain ⟨-, -, -, -, -, h6'⟩ := hp k 1 v
  obtain ⟨hcard, hK, hT⟩ := ha
  have he : a.esymm f.n = a.prod := hcard ▸ esymm_card a
  have hx : ∀ ϖ, Unif v ϖ → ∀ g, f.φ (g * finitePlaceEmbedding v (blockScalarDiagonal f.n ϖ)) = a.prod * f.φ g := by
    intro ϖ hϖ g
    rw [← (h6 f.φ ϖ hK g).1, hT ϖ hϖ f.n le_rfl g, Nat.sub_self, mul_zero, pow_zero, one_mul, he]
  have hKω : ∀ h ∈ KO v 1, ∀ g, om f g₀ (g * finitePlaceEmbedding v h) = om f g₀ g := by
    intro h hh g
    rw [om_mul_right]
    have e : (blockScalarDiagonal f.n (GeneralLinearGroup.det (finitePlaceEmbedding v h)) : G k f.n) =
        finitePlaceEmbedding v (blockScalarDiagonal (n := f.n) f.n (GeneralLinearGroup.det h)) := by
      rw [h3, dia_one_det_eq_self]
    rw [e, hK _ (h5 h hh)]; rfl
  refine ⟨⟨Multiset.card_singleton _, hKω, fun ϖ hϖ i hi g => ?_⟩, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · rw [(h6' (om f g₀) ϖ hKω g).2]; simp [esymm_zero']
    · rw [(h6' (om f g₀) ϖ hKω g).1, om_mul_right, ← h3 ϖ, hx ϖ hϖ]
      simp [esymm_single, om]
  · obtain ⟨C, hC⟩ := f.cusp.bdd
    set c := a.prod
    set x := finitePlaceEmbedding v (blockScalarDiagonal f.n ϖ0)
    have hx0 := hx ϖ0 hϖ0
    have hle : ‖c‖ ≤ 1 := norm_le_one_of_shift f.φ C hC g₀ h0 x c hx0
    have hc : c ≠ 0 := by
      intro hc; apply h0
      have := hx0 (g₀ * x⁻¹)
      rwa [inv_mul_cancel_right, hc, zero_mul] at this
    have hinv : ∀ g, f.φ (g * x⁻¹) = c⁻¹ * f.φ g := by
      intro g
      have := hx0 (g * x⁻¹)
      rw [inv_mul_cancel_right] at this
      rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hge := norm_le_one_of_shift f.φ C hC g₀ h0 x⁻¹ c⁻¹ hinv
    rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hc)] at hge
    exact le_antisymm hle hge

end GeneralLinearForms.Proofs₂.TwistCentralCharacter
