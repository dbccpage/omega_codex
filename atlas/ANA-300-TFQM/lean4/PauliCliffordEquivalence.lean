import CliffordReconstruction
import BornGaussRat
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! The positive ternary rational Clifford algebra in the Pauli representation. -/

namespace TFQM.PauliCliffordEquivalence

open BornFinite
open scoped BigOperators

/-- The positive diagonal form on the three named generators. -/
def form : QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.proj 0 0 + QuadraticMap.proj 1 1 + QuadraticMap.proj 2 2

private theorem form_apply (v : Fin 3 → ℚ) :
    form v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := rfl

abbrev Cl := CliffordAlgebra form
abbrev Mat := Matrix (Fin 2) (Fin 2) GaussRat

private def unitVec (j : Fin 3) : Fin 3 → ℚ := Pi.single j 1
private def gen (j : Fin 3) : Cl := CliffordAlgebra.ι form (unitVec j)

private theorem gen_sq (j : Fin 3) : gen j * gen j = 1 := by
  rw [gen, CliffordAlgebra.ι_sq_scalar, form_apply]
  fin_cases j <;> norm_num [unitVec, Pi.single_apply]

private theorem gen_swap (j k : Fin 3) (h : j ≠ k) : gen j * gen k = -(gen k * gen j) := by
  apply CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
  rw [QuadraticMap.isOrtho_def]
  fin_cases j <;> fin_cases k <;>
    first | exact (h rfl).elim | norm_num [form_apply, unitVec, Pi.single_apply]

private def pauli (j : Fin 3) : Mat :=
  ![!![1, 0; 0, -1], !![0, 1; 1, 0], !![0, -GaussRat.I; GaussRat.I, 0]] j

private def pauliLinear : (Fin 3 → ℚ) →ₗ[ℚ] Mat := Fintype.linearCombination ℚ pauli

private theorem pauliLinear_apply (v : Fin 3 → ℚ) :
    pauliLinear v = v 0 • pauli 0 + v 1 • pauli 1 + v 2 • pauli 2 := by
  simp [pauliLinear, Fintype.linearCombination_apply, Fin.sum_univ_three, add_assoc]

def pauliHom : Cl →ₐ[ℚ] Mat := CliffordAlgebra.lift form
  ⟨pauliLinear, fun v => by
    rw [pauliLinear_apply, form_apply, Algebra.algebraMap_eq_smul_one]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply GaussRat.ext <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring⟩

private theorem pauliHom_gen (j : Fin 3) : pauliHom (gen j) = pauli j := by
  simp [gen, unitVec, pauliHom, pauliLinear, Fintype.linearCombination_apply, Pi.single_apply]

private def monomial : Fin 8 → Cl :=
  let a := gen 0
  let b := gen 1
  let c := gen 2
  ![1, a, b, c, a*b, a*c, b*c, a*b*c]

private def S : Submodule ℚ Cl := Submodule.span ℚ (Set.range monomial)

private theorem monomial_mem (i : Fin 8) : monomial i ∈ S :=
  Submodule.subset_span ⟨i, rfl⟩

private theorem gen_mul_mem (j : Fin 3) (x : Cl) (hx : x ∈ S) : gen j * x ∈ S := by
  classical
  refine Submodule.span_induction (p := fun x _ => gen j * x ∈ S) ?_
    (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact S.add_mem hx hy)
    (fun q x _ hx => by rw [Algebra.mul_smul_comm]; exact S.smul_mem q hx) hx
  intro y hy
  obtain ⟨i, rfl⟩ := hy
  have baa := gen_swap 1 0 (by decide)
  have caa := gen_swap 2 0 (by decide)
  have cbb := gen_swap 2 1 (by decide)
  have move (u v : Cl) (h : u*v = -(v*u)) (z : Cl) :
      u * (v * z) = -(v * (u * z)) := by
    rw [← mul_assoc, h, neg_mul, mul_assoc]
  have cancel (j : Fin 3) (z : Cl) : gen j * (gen j * z) = z := by
    rw [← mul_assoc, gen_sq, one_mul]
  have h0 := monomial_mem 0
  have h1 := monomial_mem 1
  have h2 := monomial_mem 2
  have h3 := monomial_mem 3
  have h4 := monomial_mem 4
  have h5 := monomial_mem 5
  have h6 := monomial_mem 6
  have h7 := monomial_mem 7
  simp [monomial, mul_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases j <;> fin_cases i <;>
    simp [monomial, mul_assoc, gen_sq, cancel, move _ _ baa, move _ _ caa,
      move _ _ cbb, baa, caa, cbb] <;> assumption

private theorem span_all : S = ⊤ := by
  suffices hall : ∀ x : Cl, x ∈ S from top_unique fun x _ => hall x
  intro x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem r (monomial_mem 0)
  | add x y hx hy => exact S.add_mem hx hy
  | ι_mul x v hx =>
      have hv : v = ∑ i : Fin 3, v i • unitVec i := by
        ext i
        simp [unitVec, Pi.single_apply]
      have hm : CliffordAlgebra.ι form v * x = ∑ i : Fin 3, v i • (gen i * x) := by
        nth_rw 1 [hv]
        simp [gen, Finset.sum_mul, Algebra.smul_mul_assoc]
      rw [hm]
      exact S.sum_mem fun i _ => S.smul_mem _ (gen_mul_mem i x hx)

private def coordinates (M : Mat) : Fin 8 → ℚ :=
  ![(M 0 0 + M 1 1).re / 2, (M 0 0 - M 1 1).re / 2,
    (M 0 1 + M 1 0).re / 2, (M 1 0 - M 0 1).im / 2,
    (M 0 1 - M 1 0).re / 2, -(M 0 1 + M 1 0).im / 2,
    (M 0 0 - M 1 1).im / 2, (M 0 0 + M 1 1).im / 2]

theorem pauliHom_surjective : Function.Surjective pauliHom := by
  intro M
  refine ⟨∑ i, coordinates M i • monomial i, ?_⟩
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> apply GaussRat.ext <;>
    simp [Fin.sum_univ_succ, coordinates, monomial, pauliHom_gen, pauli, Matrix.smul_apply,
      div_eq_mul_inv, GaussRat.re_inv, GaussRat.im_inv, GaussRat.normSq] <;> ring

private def gaussCoordinates : GaussRat ≃ₗ[ℚ] ℚ × ℚ where
  toFun z := (z.re, z.im)
  invFun z := ⟨z.1, z.2⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rankCl : Module.finrank ℚ Cl ≤ 8 := by
  have hs : (Set.range monomial).Finite := Set.finite_range _
  have h := finrank_span_le_ncard (R := ℚ) _ hs
  change Module.finrank ℚ S ≤ _ at h
  rw [span_all, finrank_top] at h
  refine h.trans ?_
  simpa using (Set.ncard_image_le (f := monomial) (s := Set.univ))

/-- The universal Clifford algebra is the full Gaussian-rational two-by-two matrix algebra. -/
noncomputable def pauliEquivalence : Cl ≃ₐ[ℚ] Mat := by
  haveI : Module.Finite ℚ GaussRat := Module.Finite.of_surjective gaussCoordinates.symm.toLinearMap
    gaussCoordinates.symm.surjective
  haveI : Module.Finite ℚ Cl := by
    apply Module.Finite.of_fg_top
    rw [← span_all]
    exact Submodule.fg_span (Set.finite_range _)
  have hgauss : Module.finrank ℚ GaussRat = 2 := by
    rw [gaussCoordinates.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hmat : Module.finrank ℚ Mat = 8 := by
    rw [Module.finrank_matrix, hgauss]
    decide
  exact AlgEquiv.ofBijective pauliHom (OrzechProperty.bijective_of_surjective_of_finrank_le
    pauliHom.toLinearMap pauliHom_surjective (hmat ▸ rankCl))

section Representation

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The universal action associated to three supplied positive Clifford
generators, in particular to rational endomorphisms. -/
def representation (a b c : R) (ha : a*a = 1) (hb : b*b = 1) (hc : c*c = 1)
    (hab : b*a = -(a*b)) (hac : c*a = -(a*c)) (hbc : c*b = -(b*c)) : Cl →ₐ[ℚ] R :=
  CliffordAlgebra.lift form
    ⟨Fintype.linearCombination ℚ ![a,b,c], fun v => by
      simp only [Fintype.linearCombination_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, form_apply,
        Algebra.algebraMap_eq_smul_one, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, ha, hb, hc, hab, hac, hbc]
      module⟩

theorem pauliHom_volume :
    pauliHom (TFQM.CliffordReconstruction.volume (gen 0) (gen 1) (gen 2)) =
      GaussRat.I • (1 : Mat) := by
  simp only [TFQM.CliffordReconstruction.volume, map_mul, pauliHom_gen]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> apply GaussRat.ext <;>
    simp [pauli, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]

end Representation

end TFQM.PauliCliffordEquivalence
