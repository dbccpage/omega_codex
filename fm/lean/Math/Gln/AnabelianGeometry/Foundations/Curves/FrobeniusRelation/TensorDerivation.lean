import Mathlib

namespace PadicSections
namespace G
open TensorProduct

theorem eq_zero_of_sum_tmul_eq_zero_of_linearIndependent {k S F : Type} [Field k] [CommRing S] [Algebra k S] [AddCommGroup F]
    [Module k F] {n : ℕ} (s : Fin n → S) (f : Fin n → F) (hf : LinearIndependent k f)
    (h : ∑ j, s j ⊗ₜ[k] f j = 0) (j : Fin n) : s j = 0 := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (Finsupp.linearCombination k f) hf
  have h0 : ∑ i, s i ⊗ₜ[k] (Finsupp.single i (1 : k)) = 0 := by
    apply hinj
    simpa [map_sum, LinearMap.lTensor_tmul] using h
  have := congrArg (fun x => TensorProduct.rid k S (LinearMap.lTensor S (Finsupp.lapply j) x)) h0
  simpa [map_sum, Finsupp.single_apply] using this

variable {k S F : Type} [Field k] [CommRing S] [Algebra k S] [Field F] [Algebra k F]

noncomputable def rightTensorDerivationLin (D : Derivation k F F) : S ⊗[k] F →ₗ[k] S ⊗[k] F :=
  LinearMap.lTensor S (D : F →ₗ[k] F)

theorem rightTensorDerivationLin_tmul (D : Derivation k F F) (s : S) (f : F) :
    rightTensorDerivationLin D (s ⊗ₜ[k] f) = s ⊗ₜ[k] D f := rfl

theorem rightTensorDerivationLin_leibniz (D : Derivation k F F) (a b : S ⊗[k] F) :
    rightTensorDerivationLin D (a * b) = a * rightTensorDerivationLin D b + b * rightTensorDerivationLin D a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s f =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul s' f' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, rightTensorDerivationLin_tmul, rightTensorDerivationLin_tmul,
        rightTensorDerivationLin_tmul, Derivation.leibniz, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul, smul_eq_mul, tmul_add, mul_comm s' s]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add]; ring
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add]; ring

noncomputable def rightTensorDerivation (D : Derivation k F F) : Derivation ℤ (S ⊗[k] F) (S ⊗[k] F) :=
  Derivation.mk' (rightTensorDerivationLin D).toAddMonoidHom.toIntLinearMap
    (fun a b => by rw [smul_eq_mul, smul_eq_mul]; exact rightTensorDerivationLin_leibniz D a b)

theorem rightTensorDerivation_apply (D : Derivation k F F) (a : S ⊗[k] F) :
    rightTensorDerivation D a = rightTensorDerivationLin D a := rfl

theorem rightTensorDerivation_iterate_tmul (D : Derivation k F F) (n : ℕ) (s : S) (f : F) :
    (⇑(rightTensorDerivation (S := S) D))^[n] (s ⊗ₜ[k] f) = s ⊗ₜ[k] (⇑D)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

theorem rightTensorDerivation_iterate_sum (D : Derivation k F F) (n : ℕ) {ι : Type} (s : Finset ι)
    (x : ι → S ⊗[k] F) :
    (⇑(rightTensorDerivation (S := S) D))^[n] (∑ i ∈ s, x i) =
      ∑ i ∈ s, (⇑(rightTensorDerivation (S := S) D))^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

end G
end PadicSections
