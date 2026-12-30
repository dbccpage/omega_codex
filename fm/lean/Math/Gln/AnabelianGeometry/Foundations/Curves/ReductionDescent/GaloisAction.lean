import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Pointwise
theorem galois_algEquiv_mem_of_unique_over {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (A : ValuationSubring F) (B : ValuationSubring F')
    (huniq : ∀ B' : ValuationSubring F', B'.comap (algebraMap F F') = A → B' = B)
    (hcom : B.comap (algebraMap F F') = A) (σ : F' ≃ₐ[F] F') (x : F') (hx : x ∈ B) :
    σ x ∈ B := by
  have hB' : B.comap (σ.symm : F' →+* F') = B := by
    apply huniq
    rw [← hcom]
    ext y
    simp only [ValuationSubring.mem_comap]
    show σ.symm (algebraMap F F' y) ∈ B ↔ algebraMap F F' y ∈ B
    rw [σ.symm.commutes]
  have : σ x ∈ B.comap (σ.symm : F' →+* F') := by
    rw [ValuationSubring.mem_comap]
    show σ.symm (σ x) ∈ B
    rw [σ.symm_apply_apply]; exact hx
  rwa [hB'] at this


def ValuationSubringMapOfComap {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (A : ValuationSubring F) (B : ValuationSubring F')
    (hcom : B.comap (algebraMap F F') = A) : A →+* B :=
  RingHom.codRestrict ((algebraMap F F').comp A.toSubring.subtype) B.toSubring (fun a => by
    have h : (a : F) ∈ B.comap (algebraMap F F') := by rw [hcom]; exact a.2
    exact (ValuationSubring.mem_comap).1 h)

@[implicit_reducible]
def GaloisActionStableValuation {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (B : ValuationSubring F') (hσ : ∀ (σ : F' ≃ₐ[F] F') (x : F'), x ∈ B → σ x ∈ B) :
    MulSemiringAction (F' ≃ₐ[F] F') B where
  smul σ b := ⟨σ b, hσ σ b b.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ : σ (0 : F') = 0)
  smul_add σ x y := Subtype.ext (map_add σ (x : F') (y : F'))
  smul_one σ := Subtype.ext (map_one σ : σ (1 : F') = 1)
  smul_mul σ x y := Subtype.ext (map_mul σ (x : F') (y : F'))

end G
end PadicSections
