import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.FamilyOfLifts

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace LiftConjugationCocycle

open LiftFamilyAction

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] {p : ℕ}

def conj (s : S3M Om F E p ≃+* S3M Om F E p) (h : Keep s.symm) (φ : MaximalProPGaloisGroup Om F E p) :
    MaximalProPGaloisGroup Om F E p :=
  AlgEquiv.ofRingEquiv (f := (s.symm.trans φ.toRingEquiv).trans s) (fun a => by
    obtain ⟨b, hb⟩ := h a
    change s (φ (s.symm (algebraMap F (S3M Om F E p) a))) = _
    rw [hb, AlgEquiv.commutes, ← hb, RingEquiv.apply_symm_apply])

theorem conj_apply (s : S3M Om F E p ≃+* S3M Om F E p) (h : Keep s.symm) (φ : MaximalProPGaloisGroup Om F E p)
    (a : S3M Om F E p) : conj s h φ a = s (φ (s.symm a)) := rfl

def conjAut (s : S3M Om F E p ≃+* S3M Om F E p) (h1 : Keep s) (h2 : Keep s.symm) :
    MulAut (MaximalProPGaloisGroup Om F E p) where
  toFun := conj s h2
  invFun := conj s.symm (by rw [RingEquiv.symm_symm]; exact h1)
  left_inv φ := by
    refine AlgEquiv.ext fun a => ?_
    change s.symm (s (φ (s.symm (s.symm.symm a)))) = φ a
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_symm, RingEquiv.symm_apply_apply]
  right_inv φ := by
    refine AlgEquiv.ext fun a => ?_
    change s (s.symm (φ (s.symm.symm (s.symm a)))) = φ a
    rw [RingEquiv.apply_symm_apply, RingEquiv.symm_symm, RingEquiv.apply_symm_apply]
  map_mul' φ ψ := by
    refine AlgEquiv.ext fun a => ?_
    change s (φ (ψ (s.symm a))) = s (φ (s.symm (s (ψ (s.symm a)))))
    rw [RingEquiv.symm_apply_apply]

theorem conjAut_apply (s : S3M Om F E p ≃+* S3M Om F E p) (h1 : Keep s) (h2 : Keep s.symm)
    (φ : MaximalProPGaloisGroup Om F E p) (a : S3M Om F E p) : conjAut s h1 h2 φ a = s (φ (s.symm a)) := rfl

variable {f : Om[X]} {C : KCurve Om F f} {Γ : Type} [Group Γ]

def act (τ : Γ → (Om ≃+* Om)) (s₀ : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (h : ∀ γ, S3Lifts C p (τ γ) (s₀ γ)) : Γ →* MulAut (MaximalProPGaloisGroup Om F E p) where
  toFun γ := conjAut (s₀ γ) (keep (h γ)) (keep (lifts_symm (h γ)))
  map_one' := by
    refine MulEquiv.ext fun φ => AlgEquiv.ext fun a => ?_
    rw [conjAut_apply, map_one]
    rfl
  map_mul' γ δ := by
    refine MulEquiv.ext fun φ => AlgEquiv.ext fun a => ?_
    rw [conjAut_apply, map_mul]
    rfl

theorem act_by (τ : Γ → (Om ≃+* Om)) (s₀ : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (h : ∀ γ, S3Lifts C p (τ γ) (s₀ γ)) : S3ActBy s₀ (act τ s₀ h) := fun _ _ _ => rfl

def liftCocycle₂ (τ : Γ → (Om ≃+* Om)) (s₀ s : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (h₀ : ∀ γ, S3Lifts C p (τ γ) (s₀ γ)) (h : ∀ γ, S3Lifts C p (τ γ) (s γ)) (γ : Γ) :
    MaximalProPGaloisGroup Om F E p :=
  AlgEquiv.ofRingEquiv (f := (s₀ γ).symm.trans (s γ)) (fun a => by
    obtain ⟨b, hb⟩ := keep (lifts_symm (h₀ γ)) a
    change s γ ((s₀ γ).symm (algebraMap F (S3M Om F E p) a)) = _
    rw [hb, agree (h γ) (h₀ γ), ← hb, RingEquiv.apply_symm_apply])

theorem isSectionCocycle_of_lifts (τ : Γ → (Om ≃+* Om)) (s₀ s : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (h₀ : ∀ γ, S3Lifts C p (τ γ) (s₀ γ)) (h : ∀ γ, S3Lifts C p (τ γ) (s γ)) :
    IsSectionCocycle s₀ s (liftCocycle₂ τ s₀ s h₀ h) := fun _ _ => rfl

theorem isCocycle_of_two_lifts (τ : Γ → (Om ≃+* Om)) (s₀ s : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (h₀ : ∀ γ, S3Lifts C p (τ γ) (s₀ γ)) (h : ∀ γ, S3Lifts C p (τ γ) (s γ))
    (α : Γ →* MulAut (MaximalProPGaloisGroup Om F E p)) (hα : S3ActBy s₀ α) :
    IsCocycle α (liftCocycle₂ τ s₀ s h₀ h) := by
  intro γ δ
  refine AlgEquiv.ext fun a => ?_
  rw [AlgEquiv.mul_apply, hα]
  change s (γ * δ) ((s₀ (γ * δ)).symm a) =
    s γ ((s₀ γ).symm (s₀ γ (s δ ((s₀ δ).symm ((s₀ γ).symm a)))))
  rw [RingEquiv.symm_apply_apply, map_mul, map_mul]
  rfl

end LiftConjugationCocycle
end K
end PadicSections

end
