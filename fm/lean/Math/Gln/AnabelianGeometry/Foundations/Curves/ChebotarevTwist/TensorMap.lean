import Mathlib

namespace PadicSections
namespace G
namespace TensorFrobeniusTwist

open scoped TensorProduct

variable {c k E₁ : Type} [Field c] [Field k] [Field E₁] [Algebra c k] [Algebra c E₁]

def twist {S : Type} [CommRing S] (g : c →+* S) (f₁ : k →+* S) (f₂ : E₁ →+* S)
    (h₁ : ∀ r, f₁ (algebraMap c k r) = g r) (h₂ : ∀ r, f₂ (algebraMap c E₁ r) = g r) :
    k ⊗[c] E₁ →+* S :=
  letI := g.toAlgebra
  (Algebra.TensorProduct.lift (⟨f₁, h₁⟩ : k →ₐ[c] S) (⟨f₂, h₂⟩ : E₁ →ₐ[c] S)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem twist_tmul {S : Type} [CommRing S] (g : c →+* S) (f₁ : k →+* S) (f₂ : E₁ →+* S)
    (h₁ : ∀ r, f₁ (algebraMap c k r) = g r) (h₂ : ∀ r, f₂ (algebraMap c E₁ r) = g r)
    (x : k) (y : E₁) : twist g f₁ f₂ h₁ h₂ (x ⊗ₜ y) = f₁ x * f₂ y := by
  letI := g.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ x y

def twistedTensorMap (σc : c →+* c) (φ : k →+* k) (σ : E₁ →+* E₁)
    (hφ : ∀ r, φ (algebraMap c k r) = algebraMap c k (σc r))
    (hσ : ∀ r, σ (algebraMap c E₁ r) = algebraMap c E₁ (σc r)) : k ⊗[c] E₁ →+* k ⊗[c] E₁ :=
  twist ((algebraMap c (k ⊗[c] E₁)).comp σc)
    ((Algebra.TensorProduct.includeLeftRingHom).comp φ)
    ((Algebra.TensorProduct.includeRight (R := c) (A := k) (B := E₁)).toRingHom.comp σ)
    (fun r => by
      simp only [RingHom.comp_apply, hφ]
      rfl)
    (fun r => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hσ]
      exact Algebra.TensorProduct.includeRight.commutes _)

theorem twistedTensorMap_tmul (σc : c →+* c) (φ : k →+* k) (σ : E₁ →+* E₁)
    (hφ : ∀ r, φ (algebraMap c k r) = algebraMap c k (σc r))
    (hσ : ∀ r, σ (algebraMap c E₁ r) = algebraMap c E₁ (σc r)) (x : k) (y : E₁) :
    twistedTensorMap σc φ σ hφ hσ (x ⊗ₜ y) = φ x ⊗ₜ σ y := by
  rw [twistedTensorMap, twist_tmul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem twistedTensorMap_leftInverse (σc τc : c →+* c) (φ ψ : k →+* k) (σ τ : E₁ →+* E₁)
    (hφ : ∀ r, φ (algebraMap c k r) = algebraMap c k (σc r))
    (hσ : ∀ r, σ (algebraMap c E₁ r) = algebraMap c E₁ (σc r))
    (hψ : ∀ r, ψ (algebraMap c k r) = algebraMap c k (τc r))
    (hτ : ∀ r, τ (algebraMap c E₁ r) = algebraMap c E₁ (τc r))
    (hid1 : ∀ x, ψ (φ x) = x) (hid2 : ∀ y, τ (σ y) = y) (z : k ⊗[c] E₁) :
    twistedTensorMap τc ψ τ hψ hτ (twistedTensorMap σc φ σ hφ hσ z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [twistedTensorMap_tmul, twistedTensorMap_tmul, hid1, hid2]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

end TensorFrobeniusTwist
end G
end PadicSections
