import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.TowerRestriction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem twIsConj_unique {τ : twT k L A l S ≃+* twT k L A l S} {γ γ₁ γ₂ : towerGaloisGroup₂ k L A l S}
    (h₁ : twIsConj τ γ γ₁) (h₂ : twIsConj τ γ γ₂) : γ₁ = γ₂ :=
  AlgEquiv.ext fun m => (h₁ m).trans (h₂ m).symm

theorem twIsConj_trans {τ₁ τ₂ : twT k L A l S ≃+* twT k L A l S} {γ γ₁ γ₂ : towerGaloisGroup₂ k L A l S}
    (h₁ : twIsConj τ₁ γ γ₁) (h₂ : twIsConj τ₂ γ₁ γ₂) : twIsConj (τ₁.trans τ₂) γ γ₂ := by
  intro m
  rw [h₂, h₁]
  rfl

theorem twIsConj_symm {τ : twT k L A l S ≃+* twT k L A l S} {γ γ' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj τ γ γ') : twIsConj τ.symm γ' γ := by
  intro m
  rw [h]
  simp

theorem twIsConj_refl (γ : towerGaloisGroup₂ k L A l S) : twIsConj (RingEquiv.refl _) γ γ := fun _ => rfl

theorem twIsConj_mul {τ : twT k L A l S ≃+* twT k L A l S} {γ γ' δ δ' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj τ γ γ') (h' : twIsConj τ δ δ') : twIsConj τ (γ * δ) (γ' * δ') := by
  intro m
  show γ' (δ' m) = τ (γ (δ (τ.symm m)))
  rw [h, h']
  simp

theorem twIsConj_inv {τ : twT k L A l S ≃+* twT k L A l S} {γ γ' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj τ γ γ') : twIsConj τ γ⁻¹ γ'⁻¹ := by
  intro m
  show γ'.symm m = τ (γ.symm (τ.symm m))
  rw [AlgEquiv.symm_apply_eq, h]
  simp

theorem twIsConj_conj {τ : twT k L A l S ≃+* twT k L A l S} {γ γ' j j' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj τ γ γ') (hj : twIsConj τ j j') : twIsConj τ (j * γ * j⁻¹) (j' * γ' * j'⁻¹) :=
  twIsConj_mul (twIsConj_mul hj h) (twIsConj_inv hj)

theorem twIsConj_symm_equiv_symm {τ : twT k L A l S ≃+* twT k L A l S}
    (c : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S) (hc : ∀ γ, twIsConj τ γ (c γ)) (γ : towerGaloisGroup₂ k L A l S) :
    twIsConj τ.symm γ (c.symm γ) := by
  have := twIsConj_symm (hc (c.symm γ))
  rwa [ContinuousMulEquiv.apply_symm_apply] at this

end G
end PadicSections
