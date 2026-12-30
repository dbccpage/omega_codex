import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Jacobi

variable {k : Type*} [Field k] [CharZero k]

def normδ : RatFunc k →+ RatFunc k where
  toFun := ratDeriv
  map_zero' := by
    have h := ratDeriv_add_thm (0 : RatFunc k) 0
    rw [add_zero] at h
    linear_combination (-1 : RatFunc k) * h
  map_add' := ratDeriv_add_thm

theorem norm_ratDeriv_one : ratDeriv (1 : RatFunc k) = 0 := by
  have h := ratDeriv_algebraMap_thm (1 : k[X])
  rwa [map_one, Polynomial.derivative_one, map_zero] at h

theorem norm_ratDeriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → RatFunc k) :
    ratDeriv (∏ i ∈ s, f i) = ∑ j ∈ s, ratDeriv (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction_on with
  | empty => simp [norm_ratDeriv_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ratDeriv_mul_thm, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : a ≠ j := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

theorem norm_ratDeriv_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (RatFunc k)) :
    ratDeriv M.det = (M.adjugate * M.map ratDeriv).trace := by
  have lhs : ratDeriv M.det = ∑ σ : Equiv.Perm ι, ∑ j, Equiv.Perm.sign σ •
      (ratDeriv (M (σ j) j) * ∏ i ∈ Finset.univ.erase j, M (σ i) i) := by
    rw [Matrix.det_apply]
    change normδ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul]
    change _ • ratDeriv _ = _
    rw [norm_ratDeriv_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Units.smul_def]
  have rhs : (M.adjugate * M.map ratDeriv).trace = ∑ j, ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      (ratDeriv (M (σ j) j) * ∏ i ∈ Finset.univ.erase j, M (σ i) i) := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (M.adjugate * M.map ratDeriv).diag j =
        Matrix.cramer M (fun i => ratDeriv (M i j)) j := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec,
        dotProduct]
      rfl
    rw [h1, Matrix.cramer_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [Matrix.updateCol_self]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [lhs, rhs, Finset.sum_comm]

end Jacobi


section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem norm_der_smul {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) (c : RatFunc k) (z : F) :
    D (c • z) = c • D z + ratDeriv c • z := by
  rw [Algebra.smul_def, Derivation.leibniz, hD]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem norm_repr_der {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc k) F) (z : F) (i : ι) :
    b.repr (D z) i = ratDeriv (b.repr z i) + ∑ l, b.repr (D (b l)) i * b.repr z l := by
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [norm_der_smul hD, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => mul_comm _ _)

theorem norm_extendsRatFuncDeriv : ExtendsRatFuncDeriv (dx k F) := by
  have h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D := existsUniqueExtendsRatFuncDeriv_thm.exists
  unfold dx
  rw [dif_pos h]
  exact h.choose_spec

theorem norm_leftMul_der {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (RatFunc k) F) (y : F) :
    Algebra.leftMulMatrix b (dx k F y) = (Algebra.leftMulMatrix b y).map ratDeriv +
      Matrix.of (fun i l => b.repr (dx k F (b l)) i) * Algebra.leftMulMatrix b y -
      Algebra.leftMulMatrix b y * Matrix.of (fun i l => b.repr (dx k F (b l)) i) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Matrix.of_apply]
  have h1 : dx k F y * b j = dx k F (y * b j) - y * dx k F (b j) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h2 : b.repr (y * dx k F (b j)) i = ∑ l, b.repr (dx k F (b j)) l * b.repr (y * b l) i := by
    conv_lhs => rw [← b.sum_repr (dx k F (b j))]
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [h1, map_sub, Finsupp.sub_apply, norm_repr_der norm_extendsRatFuncDeriv b, h2]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem norm_trace_logDeriv (y : F) (hy : y ≠ 0) :
    Algebra.trace (RatFunc k) F (dx k F y / y) =
      ratDeriv (Algebra.norm (RatFunc k) y) / Algebra.norm (RatFunc k) y := by
  let b := Module.finBasis (RatFunc k) F
  set M := Algebra.leftMulMatrix b y with hM
  set C := Matrix.of (fun i l => b.repr (dx k F (b l)) i) with hC
  have hdet : Algebra.norm (RatFunc k) y = M.det := Algebra.norm_eq_matrix_det b y
  have hdet0 : M.det ≠ 0 := by rw [← hdet]; exact Algebra.norm_ne_zero_iff.mpr hy
  have hinv : Algebra.leftMulMatrix b y⁻¹ = M⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [hM, ← map_mul, mul_inv_cancel₀ hy, map_one]
  rw [div_eq_mul_inv (dx k F y) y, Algebra.trace_eq_matrix_trace b, map_mul, norm_leftMul_der b y,
    hinv, Matrix.inv_def, Ring.inverse_eq_inv, hdet]
  rw [← hM, ← hC, Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.trace_sub, Matrix.trace_add]
  have e1 : (C * M * M.adjugate).trace = M.det * C.trace := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
  have e2 : (M * C * M.adjugate).trace = M.det * C.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  have e3 : (M.map ratDeriv * M.adjugate).trace = ratDeriv M.det := by
    rw [Matrix.trace_mul_comm, ← norm_ratDeriv_det]
  rw [e1, e2, e3, smul_eq_mul, add_sub_cancel_right, div_eq_inv_mul]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
