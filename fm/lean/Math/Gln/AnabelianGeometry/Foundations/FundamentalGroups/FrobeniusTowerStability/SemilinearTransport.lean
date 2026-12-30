import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

variable {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E] [Algebra L E']

theorem ringEquiv_symm_algebraMap_of_semilinear (φ : E ≃+* E') (ψ : L ≃+* L)
    (hφ : ∀ a, φ (algebraMap L E a) = algebraMap L E' (ψ a)) (a : L) :
    φ.symm (algebraMap L E' a) = algebraMap L E (ψ.symm a) := by
  apply φ.injective
  rw [RingEquiv.apply_symm_apply, hφ, RingEquiv.apply_symm_apply]

def SemilinearConjAlgEquiv (φ : E ≃+* E') (ψ : L ≃+* L)
    (hφ : ∀ a, φ (algebraMap L E a) = algebraMap L E' (ψ a)) (σ : E ≃ₐ[L] E) : E' ≃ₐ[L] E' :=
  AlgEquiv.ofRingEquiv (f := φ.symm.trans (σ.toRingEquiv.trans φ)) (fun a => by
    show φ (σ (φ.symm (algebraMap L E' a))) = _
    rw [ringEquiv_symm_algebraMap_of_semilinear φ ψ hφ, AlgEquiv.commutes, hφ, RingEquiv.apply_symm_apply])

theorem semilinearConjAlgEquiv_apply (φ : E ≃+* E') (ψ : L ≃+* L)
    (hφ : ∀ a, φ (algebraMap L E a) = algebraMap L E' (ψ a)) (σ : E ≃ₐ[L] E) (y : E') :
    SemilinearConjAlgEquiv φ ψ hφ σ y = φ (σ (φ.symm y)) := rfl

theorem card_algEquiv_eq_of_semilinear (φ : E ≃+* E') (ψ : L ≃+* L)
    (hφ : ∀ a, φ (algebraMap L E a) = algebraMap L E' (ψ a)) :
    Nat.card (E ≃ₐ[L] E) = Nat.card (E' ≃ₐ[L] E') := by
  have hφ' := ringEquiv_symm_algebraMap_of_semilinear φ ψ hφ
  refine Nat.card_congr
    { toFun := SemilinearConjAlgEquiv φ ψ hφ
      invFun := SemilinearConjAlgEquiv φ.symm ψ.symm hφ'
      left_inv := fun σ => ?_
      right_inv := fun τ => ?_ }
  · ext y; simp only [semilinearConjAlgEquiv_apply, RingEquiv.symm_symm, RingEquiv.symm_apply_apply,
      RingEquiv.apply_symm_apply]
  · ext y; simp only [semilinearConjAlgEquiv_apply, RingEquiv.symm_symm, RingEquiv.symm_apply_apply,
      RingEquiv.apply_symm_apply]

theorem isGalois_and_finrank_eq_of_semilinear (φ : E ≃+* E') (ψ : L ≃+* L)
    (hφ : ∀ a, φ (algebraMap L E a) = algebraMap L E' (ψ a))
    [FiniteDimensional L E] [IsGalois L E] :
    FiniteDimensional L E' ∧ IsGalois L E' ∧ Module.finrank L E' = Module.finrank L E := by
  have hr : Module.finrank L E = Module.finrank L E' :=
    Algebra.finrank_eq_of_equiv_equiv ψ φ (RingHom.ext fun a => (hφ a).symm)
  have hfd : FiniteDimensional L E' :=
    Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos)
  refine ⟨hfd, ?_, hr.symm⟩
  apply IsGalois.of_card_aut_eq_finrank
  rw [← card_algEquiv_eq_of_semilinear φ ψ hφ, IsGalois.card_aut_eq_finrank, hr]

end G
end PadicSections
