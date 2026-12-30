import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ModelTensorInjectivity

open scoped TensorProduct

variable {k1 k1' A A' B B' : Type} [Field k1] [Field k1'] [Field A] [Field A'] [Field B] [Field B']
  [Algebra k1 A] [Algebra k1 B] [Algebra k1' A'] [Algebra k1' B']

def tensorMapOfCompatibleEquivs (e0 : k1 ≃+* k1') (a : A ≃+* A') (b : B ≃+* B')
    (ha : ∀ c, a (algebraMap k1 A c) = algebraMap k1' A' (e0 c))
    (hb : ∀ c, b (algebraMap k1 B c) = algebraMap k1' B' (e0 c)) :
    A ⊗[k1] B →+* A' ⊗[k1'] B' :=
  letI : Algebra k1 (A' ⊗[k1'] B') := ((algebraMap k1' (A' ⊗[k1'] B')).comp e0.toRingHom).toAlgebra
  let f : A →ₐ[k1] A' ⊗[k1'] B' :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom).comp a.toRingHom
      commutes' := fun c => by
        rw [RingHom.algebraMap_toAlgebra]
        simp [ha, Algebra.TensorProduct.algebraMap_apply] }
  let g : B →ₐ[k1] A' ⊗[k1'] B' :=
    { toRingHom := (Algebra.TensorProduct.includeRight.toRingHom).comp b.toRingHom
      commutes' := fun c => by
        rw [RingHom.algebraMap_toAlgebra]
        simp [hb] }
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorMapOfCompatibleEquivs_tmul (e0 : k1 ≃+* k1') (a : A ≃+* A') (b : B ≃+* B')
    (ha : ∀ c, a (algebraMap k1 A c) = algebraMap k1' A' (e0 c))
    (hb : ∀ c, b (algebraMap k1 B c) = algebraMap k1' B' (e0 c)) (x : A) (y : B) :
    tensorMapOfCompatibleEquivs e0 a b ha hb (x ⊗ₜ y) = a x ⊗ₜ b y := by
  letI : Algebra k1 (A' ⊗[k1'] B') := ((algebraMap k1' (A' ⊗[k1'] B')).comp e0.toRingHom).toAlgebra
  unfold tensorMapOfCompatibleEquivs
  erw [Algebra.TensorProduct.lift_tmul]
  show (a x ⊗ₜ[k1'] (1 : B')) * ((1 : A') ⊗ₜ[k1'] b y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end ModelTensorInjectivity
end G
end PadicSections
