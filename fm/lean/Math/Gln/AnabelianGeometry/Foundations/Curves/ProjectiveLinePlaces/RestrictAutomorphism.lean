import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace BaseRestrictionAutomorphism

variable {L T : Type} [Field L] [Field T] [Algebra L T]

def resE (ψ : T ≃+* T) (h1 : ∀ x : L, ∃ y : L, ψ (algebraMap L T x) = algebraMap L T y)
    (h2 : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L T x) = algebraMap L T y) : L ≃+* L where
  toFun x := (h1 x).choose
  invFun x := (h2 x).choose
  left_inv x := (algebraMap L T).injective (by
    rw [← (h2 _).choose_spec, ← (h1 x).choose_spec, RingEquiv.symm_apply_apply])
  right_inv x := (algebraMap L T).injective (by
    rw [← (h1 _).choose_spec, ← (h2 x).choose_spec, RingEquiv.apply_symm_apply])
  map_mul' x y := (algebraMap L T).injective (by
    calc algebraMap L T (h1 (x * y)).choose = ψ (algebraMap L T (x * y)) := (h1 _).choose_spec.symm
      _ = ψ (algebraMap L T x) * ψ (algebraMap L T y) := by rw [map_mul, map_mul]
      _ = algebraMap L T (h1 x).choose * algebraMap L T (h1 y).choose :=
          congrArg₂ (· * ·) (h1 x).choose_spec (h1 y).choose_spec
      _ = _ := (map_mul _ _ _).symm)
  map_add' x y := (algebraMap L T).injective (by
    calc algebraMap L T (h1 (x + y)).choose = ψ (algebraMap L T (x + y)) := (h1 _).choose_spec.symm
      _ = ψ (algebraMap L T x) + ψ (algebraMap L T y) := by rw [map_add, map_add]
      _ = algebraMap L T (h1 x).choose + algebraMap L T (h1 y).choose :=
          congrArg₂ (· + ·) (h1 x).choose_spec (h1 y).choose_spec
      _ = _ := (map_add _ _ _).symm)

theorem resE_spec (ψ : T ≃+* T) (h1 : ∀ x : L, ∃ y : L, ψ (algebraMap L T x) = algebraMap L T y)
    (h2 : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L T x) = algebraMap L T y) (x : L) :
    algebraMap L T (resE ψ h1 h2 x) = ψ (algebraMap L T x) :=
  (h1 x).choose_spec.symm

end BaseRestrictionAutomorphism
end HR
end G
end PadicSections
