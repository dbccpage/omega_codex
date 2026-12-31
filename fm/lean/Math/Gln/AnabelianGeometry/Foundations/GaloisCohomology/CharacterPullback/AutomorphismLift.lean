import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

section

variable {K' : Type} [Field K'] (K'' : IntermediateField K' (Cl K'))

def RestrictScalarsGaloisHom₂ : (Cl K' ≃ₐ[K''] Cl K') →* GK K' where
  toFun g := g.restrictScalars K'
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrictScalarsGaloisHom₂_apply (g : Cl K' ≃ₐ[K''] Cl K') (x : Cl K') : RestrictScalarsGaloisHom₂ K'' g x = g x := rfl

theorem restrictScalarsGaloisHom₂_mem (g : Cl K' ≃ₐ[K''] Cl K') : RestrictScalarsGaloisHom₂ K'' g ∈ K''.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => g.commutes ⟨x, hx⟩

theorem restrictScalarsGaloisHom₂_surj (u : GK K') (hu : u ∈ K''.fixingSubgroup) :
    ∃ g : Cl K' ≃ₐ[K''] Cl K', RestrictScalarsGaloisHom₂ K'' g = u :=
  ⟨AlgEquiv.ofRingEquiv (f := u.toRingEquiv)
    (fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu x.1 x.2),
    AlgEquiv.ext fun _ => rfl⟩

end

section

variable {p : ℕ} {F : Type} [Field F] {c : F}

def LiftNormalToClosure (s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) : GK (RatFunc F) := s.liftNormal (Cl (RatFunc F))

theorem liftNormalToClosure_apply (s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) (x : MaximalSolvablePrimeToPExtension₂ p c) :
    LiftNormalToClosure s (x : Cl (RatFunc F)) = (s x : Cl (RatFunc F)) :=
  AlgEquiv.liftNormal_commutes s (Cl (RatFunc F)) x

theorem liftNormalToClosure_inv (s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) (x : MaximalSolvablePrimeToPExtension₂ p c) :
    (LiftNormalToClosure s)⁻¹ (x : Cl (RatFunc F)) = (s⁻¹ x : Cl (RatFunc F)) := by
  have h := liftNormalToClosure_apply s (s⁻¹ x)
  rw [show s (s⁻¹ x) = x from s.apply_symm_apply x] at h
  rw [← h]
  exact (LiftNormalToClosure s).symm_apply_apply _

theorem liftNormalToClosure_mul (s t : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) (x : MaximalSolvablePrimeToPExtension₂ p c) :
    LiftNormalToClosure (s * t) (x : Cl (RatFunc F)) = (LiftNormalToClosure s * LiftNormalToClosure t) (x : Cl (RatFunc F)) := by
  rw [AlgEquiv.mul_apply, liftNormalToClosure_apply t, liftNormalToClosure_apply s, liftNormalToClosure_apply]
  rfl

end

end LFunctionModPrime
end G
end PadicSections
