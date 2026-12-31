import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.ValuationMembership

namespace PadicSections
namespace G
namespace HR

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def intermediateFieldImage (τ : A ≃+* A) (s : L ≃+* L) (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x))
    (E : IntermediateField L A) : IntermediateField L A :=
  { E.toSubfield.map τ.toRingHom with
    algebraMap_mem' := fun x => ⟨algebraMap L A (s.symm x), E.algebraMap_mem _, by simp [hτ]⟩ }

theorem mem_intermediateFieldImage (τ : A ≃+* A) (s : L ≃+* L)
    (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x)) (E : IntermediateField L A) (y : A) :
    y ∈ intermediateFieldImage τ s hτ E ↔ ∃ x ∈ E, τ x = y := Iff.rfl

def intermediateFieldImageEquiv (τ : A ≃+* A) (s : L ≃+* L)
    (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x)) (E : IntermediateField L A) :
    E ≃+* intermediateFieldImage τ s hτ E where
  toFun x := ⟨τ x, x, x.2, rfl⟩
  invFun y := ⟨τ.symm y, by
    obtain ⟨x, hx, h⟩ := y.2
    rw [← h]; simpa using hx⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem imgEq_coe (τ : A ≃+* A) (s : L ≃+* L)
    (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x)) (E : IntermediateField L A) (x : E) :
    ((intermediateFieldImageEquiv τ s hτ E x : intermediateFieldImage τ s hτ E) : A) = τ x := rfl

theorem algebraMap_comp_eq_intermediateFieldImageEquiv_comp (τ : A ≃+* A) (s : L ≃+* L)
    (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x)) (E : IntermediateField L A) :
    (algebraMap L (intermediateFieldImage τ s hτ E)).comp s.toRingHom =
      (intermediateFieldImageEquiv τ s hτ E).toRingHom.comp (algebraMap L E) := by
  ext x
  simp [imgEq_coe, hτ]

theorem imgEq_alg (τ : A ≃+* A) (s : L ≃+* L)
    (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x)) (E : IntermediateField L A) (x : L) :
    intermediateFieldImageEquiv τ s hτ E (algebraMap L E x) = algebraMap L _ (s x) :=
  (RingHom.congr_fun (algebraMap_comp_eq_intermediateFieldImageEquiv_comp τ s hτ E) x).symm

end HR
end G
end PadicSections
