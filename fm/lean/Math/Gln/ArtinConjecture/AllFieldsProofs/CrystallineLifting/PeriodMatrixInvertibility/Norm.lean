import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped TensorProduct
open Matrix
noncomputable section
namespace ArtinAllFieldsProofs.BmaxCoefficientTensor
set_option linter.unusedSectionVars false
variable {Z : Type} [CommRing Z] {O : Type} [CommRing O] [Algebra Z O] [Module.Free Z O] [Module.Finite Z O]
  {R : Type} [CommRing R] [Algebra Z R]

abbrev tb (Z O R : Type) [CommRing Z] [CommRing O] [Algebra Z O] [Module.Free Z O] [CommRing R] [Algebra Z R] :
    Module.Basis (Module.Free.ChooseBasisIndex Z O) R (R ⊗[Z] O) :=
  Algebra.TensorProduct.basis R (Module.Free.chooseBasis Z O)

theorem tensorBasis_repr_tmul (r : R) (a : O) (i) :
    (tb Z O R).repr (r ⊗ₜ a) i = r * algebraMap Z R ((Module.Free.chooseBasis Z O).repr a i) := by
  rw [Algebra.TensorProduct.basis_repr_tmul]
  simp [Finsupp.smul_apply]

theorem tensorBasis_apply (i) : tb Z O R i = 1 ⊗ₜ (Module.Free.chooseBasis Z O i) := by
  simp [Algebra.TensorProduct.basis_apply]

theorem dvd_norm (s : R ⊗[Z] O) : s ∣ algebraMap R (R ⊗[Z] O) (Algebra.norm R s) := by
  classical
  set b := tb Z O R
  set L := Algebra.leftMulMatrix b s
  let w : R ⊗[Z] O := b.equivFun.symm (L.adjugate *ᵥ b.equivFun 1)
  have h1 : b.equivFun (s * w) = L *ᵥ b.equivFun w := by
    rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr]
  have h2 : b.equivFun (s * w) = b.equivFun (algebraMap R (R ⊗[Z] O) (Algebra.norm R s)) := by
    rw [h1, LinearEquiv.apply_symm_apply, mulVec_mulVec, mul_adjugate, Algebra.norm_eq_matrix_det b,
      Matrix.smul_mulVec, one_mulVec, Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smul]
  exact ⟨w, (b.equivFun.injective h2).symm⟩

theorem norm_ne_zero [IsDomain R] (s : R ⊗[Z] O) (hs : s ∈ nonZeroDivisors (R ⊗[Z] O)) :
    Algebra.norm R s ≠ 0 := by
  classical
  set b := tb Z O R
  intro h0
  rw [Algebra.norm_eq_matrix_det b] at h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : b.equivFun (s * b.equivFun.symm v) = 0 := by
    rw [Module.Basis.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr]
    have : (b.repr (b.equivFun.symm v) : _ → R) = v := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [this, hv0]
  have h2 : s * b.equivFun.symm v = 0 := b.equivFun.injective (by rw [h1, map_zero])
  have h3 : b.equivFun.symm v = 0 :=
    (mem_nonZeroDivisors_iff_left.1 hs) (b.equivFun.symm v) h2
  exact hv (by rw [← b.equivFun.apply_symm_apply v, h3, map_zero])

theorem tensorBasis_repr_map (σ : R →ₐ[Z] R) (y : R ⊗[Z] O) (i) :
    (tb Z O R).repr (Algebra.TensorProduct.map σ (AlgHom.id Z O) y) i = σ ((tb Z O R).repr y i) := by
  induction y with
  | zero => simp
  | tmul r a => simp [map_mul, AlgHom.commutes]
  | add x y hx hy => simp [hx, hy]

theorem norm_map (σ : R →ₐ[Z] R) (s : R ⊗[Z] O) :
    Algebra.norm R (Algebra.TensorProduct.map σ (AlgHom.id Z O) s) = σ (Algebra.norm R s) := by
  classical
  set b := tb Z O R
  have e := RingHom.map_det σ.toRingHom (Algebra.leftMulMatrix b s)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b]
  refine Eq.trans ?_ e.symm
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have : b j = Algebra.TensorProduct.map σ (AlgHom.id Z O) (b j) := by
    rw [tensorBasis_apply]; simp
  rw [this, ← map_mul, tensorBasis_repr_map, ← this]
  rfl

theorem norm_one_tmul (a : O) :
    Algebra.norm R ((1 : R) ⊗ₜ[Z] a) = algebraMap Z R (Algebra.norm Z a) := by
  classical
  set b := tb Z O R
  set c := Module.Free.chooseBasis Z O
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det c, RingHom.map_det]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    tensorBasis_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorBasis_repr_tmul, one_mul]

end ArtinAllFieldsProofs.BmaxCoefficientTensor
