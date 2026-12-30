import Mathlib

namespace PadicSections
namespace G
namespace AlgebraicClosureAutExtension

variable {L : Type} [Field L]

def TwistedAlgebraicClosure (_σ : L →+* L) : Type := AlgebraicClosure L

noncomputable instance instFieldTwA (σ : L →+* L) : Field (TwistedAlgebraicClosure σ) :=
  inferInstanceAs (Field (AlgebraicClosure L))

instance instAlgClosedTwA (σ : L →+* L) : IsAlgClosed (TwistedAlgebraicClosure σ) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure L))

noncomputable instance instAlgebraTwA (σ : L →+* L) : Algebra L (TwistedAlgebraicClosure σ) :=
  ((algebraMap L (AlgebraicClosure L)).comp σ).toAlgebra

noncomputable def extHom (σ : L →+* L) : AlgebraicClosure L →+* AlgebraicClosure L :=
  (IsAlgClosed.lift (R := L) (S := AlgebraicClosure L) (M := TwistedAlgebraicClosure σ)).toRingHom

theorem extHom_alg (σ : L →+* L) (y : L) :
    extHom σ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y) :=
  (IsAlgClosed.lift (R := L) (S := AlgebraicClosure L) (M := TwistedAlgebraicClosure σ)).commutes y

end AlgebraicClosureAutExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace AlgebraicClosureAutExtension

variable {L : Type} [Field L]

theorem extHom_surj (σ : L ≃+* L) : Function.Surjective (extHom (σ : L →+* L)) := by
  let f : AlgebraicClosure L →ₐ[L] AlgebraicClosure L :=
    { toRingHom := (extHom (σ : L →+* L)).comp (extHom (σ.symm : L →+* L))
      commutes' := fun y => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
        rw [extHom_alg, RingEquiv.coe_toRingHom, extHom_alg]
        simp }
  intro z
  obtain ⟨w, hw⟩ := (Algebra.IsAlgebraic.algHom_bijective f).2 z
  exact ⟨_, hw⟩

noncomputable def extEquiv (σ : L ≃+* L) : AlgebraicClosure L ≃+* AlgebraicClosure L :=
  RingEquiv.ofBijective (extHom (σ : L →+* L)) ⟨(extHom (σ : L →+* L)).injective, extHom_surj σ⟩

theorem extEquiv_alg (σ : L ≃+* L) (y : L) :
    extEquiv σ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y) :=
  extHom_alg (σ : L →+* L) y

theorem extEquiv_symm_alg (σ : L ≃+* L) (y : L) :
    (extEquiv σ).symm (algebraMap L (AlgebraicClosure L) y) =
      algebraMap L (AlgebraicClosure L) (σ.symm y) := by
  rw [RingEquiv.symm_apply_eq, extEquiv_alg, RingEquiv.apply_symm_apply]

end AlgebraicClosureAutExtension
end G
end PadicSections
