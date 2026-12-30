import Mathlib

noncomputable section

namespace PadicSections
namespace G

section

variable {L A K : Type} [Field L] [Field A] [Algebra L A] [Field K] [Algebra K A]

def algEquivOverOfFixed (ψ : A ≃ₐ[L] A) (hψ : ∀ x : K, ψ (algebraMap K A x) = algebraMap K A x) :
    A ≃ₐ[K] A :=
  AlgEquiv.ofRingEquiv (f := ψ.toRingEquiv) hψ

theorem algEquivOverOfFixed_apply (ψ : A ≃ₐ[L] A) (hψ : ∀ x : K, ψ (algebraMap K A x) = algebraMap K A x)
    (x : A) : algEquivOverOfFixed ψ hψ x = ψ x := rfl

theorem algEquivOverOfFixed_pow (ψ : A ≃ₐ[L] A) (hψ : ∀ x : K, ψ (algebraMap K A x) = algebraMap K A x) :
    ∀ (n : ℕ) (x : A), (algEquivOverOfFixed ψ hψ ^ n) x = (ψ ^ n) x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl

theorem pow_finrank_apply_eq_self (E : IntermediateField K A) [FiniteDimensional K E] [IsGalois K E]
    (ψ : A ≃ₐ[L] A) (hψ : ∀ x : K, ψ (algebraMap K A x) = algebraMap K A x) :
    ∀ x ∈ E, (ψ ^ Module.finrank K E) x = x := by
  intro x hx
  let χ := algEquivOverOfFixed ψ hψ
  have h1 : (AlgEquiv.restrictNormalHom E χ) ^ Nat.card (E ≃ₐ[K] E) = 1 := pow_card_eq_one'
  rw [IsGalois.card_aut_eq_finrank, ← map_pow] at h1
  have h2 := AlgEquiv.restrictNormal_commutes (χ ^ Module.finrank K E) E ⟨x, hx⟩
  have h3 : (χ ^ Module.finrank K E).restrictNormal E = 1 := h1
  rw [h3] at h2
  rw [← algEquivOverOfFixed_pow ψ hψ]
  exact h2.symm

end

theorem coe_pow_apply_eq_liftNormal_pow {L A : Type} [Field L] [Field A] [Algebra L A] [Normal L A]
    (M : IntermediateField L A) (τ : M ≃ₐ[L] M) :
    ∀ (n : ℕ) (x : M), ((τ ^ n) x : A) = (τ.liftNormal A ^ n) (x : A) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    congr 1
    exact (AlgEquiv.liftNormal_commutes τ A x).symm

end G
end PadicSections

end
