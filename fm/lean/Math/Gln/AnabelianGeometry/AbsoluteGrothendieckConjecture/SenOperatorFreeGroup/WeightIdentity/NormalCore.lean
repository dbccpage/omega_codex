import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.IsotypicHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport

theorem id_keep {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) (χ : V →* ℂ_[p]ˣ)
    (ψ' : LocallyConstant F ℂ_[p]) (hψ' : IsChr p V ψ')
    (hψχ : ∀ v : V, ψ' v = (((χ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) (H : Subgroup (padicInertiaSubgroup p))
    (hK : PreservesSubgroupChar p ρ H V χ) : actionPreservesSubgroup p ρ H (characterKernel₂ p V ψ' hψ').normalCore := by
  have hker : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ x : F,
      ρ σ x ∈ characterKernel₂ p V ψ' hψ' ↔ x ∈ characterKernel₂ p V ψ' hψ' := by
    intro σ hσ x
    have hone : ∀ u : ℂ_[p]ˣ, ((u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = 1 ↔ (u : ℂ_[p]) = 1 := by
      intro u
      rw [Units.val_inv_eq_inv_val, inv_eq_one]
    show (ρ σ x ∈ V ∧ ψ' (ρ σ x) = 1) ↔ (x ∈ V ∧ ψ' x = 1)
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x ∈ V := (hK.1 σ hσ x).1 h1
      refine ⟨hx, ?_⟩
      have e1 := hψχ ⟨ρ σ x, h1⟩
      have e2 := hψχ ⟨x, hx⟩
      have e3 := hK.2 σ hσ ⟨x, hx⟩ h1
      simp only at e1 e2 e3
      rw [e2, hone]
      rw [e1, hone, e3] at h2
      exact padicInertia_smul_injective (σ : padicInertiaSubgroup p) (h2.trans (inertia_smul_one _).symm)
    · rintro ⟨hx, h2⟩
      have h1 : ρ σ x ∈ V := (hK.1 σ hσ x).2 hx
      refine ⟨h1, ?_⟩
      have e1 := hψχ ⟨ρ σ x, h1⟩
      have e2 := hψχ ⟨x, hx⟩
      have e3 := hK.2 σ hσ ⟨x, hx⟩ h1
      simp only at e1 e2 e3
      rw [e1, hone, e3]
      rw [e2, hone] at h2
      rw [h2, inertia_smul_one]
  intro σ hσ u
  show (∀ b, b * ρ σ u * b⁻¹ ∈ characterKernel₂ p V ψ' hψ') ↔ (∀ b, b * u * b⁻¹ ∈ characterKernel₂ p V ψ' hψ')
  constructor
  · intro h b
    rw [← hker σ hσ, map_mul, map_mul, map_inv]
    exact h (ρ σ b)
  · intro h b
    have hb : ρ σ ((ρ σ).symm b) = b := MulEquiv.apply_symm_apply _ b
    have := (hker σ hσ _).2 (h ((ρ σ).symm b))
    rw [map_mul, map_mul, map_inv, hb] at this
    exact this

end
end AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
