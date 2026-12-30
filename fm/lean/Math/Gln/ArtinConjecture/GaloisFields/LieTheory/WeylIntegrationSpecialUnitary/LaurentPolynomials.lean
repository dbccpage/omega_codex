import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.TracePowers
import Mathlib.Algebra.MonoidAlgebra.Basic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

abbrev LL (N : ℕ) := AddMonoidAlgebra ℂ (Fin N → ℤ)
def mo (v : Fin N → ℤ) : LL N := AddMonoidAlgebra.single v 1
def pk (k : ℤ) : LL N := ∑ i, mo (Pi.single i k)
def evT (N : ℕ) : TracePolynomial →ₐ[ℂ] LL N := aeval pk

def DifferenceQuadraticForm (v : Fin N → ℤ) : ℤ := ∑ i, ∑ j, (v i - v j) ^ 2
def DifferenceBilinearForm (v w : Fin N → ℤ) : ℤ := ∑ i, ∑ j, (v i - v j) * (w i - w j)

theorem Qv_add_eq_add_two_mul_Bv (v w : Fin N → ℤ) : DifferenceQuadraticForm (v + w) = DifferenceQuadraticForm v + DifferenceQuadraticForm w + 2 * DifferenceBilinearForm v w := by
  simp only [DifferenceQuadraticForm, DifferenceBilinearForm, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem Bv_add_left (v v' w : Fin N → ℤ) : DifferenceBilinearForm (v + v') w = DifferenceBilinearForm v w + DifferenceBilinearForm v' w := by
  simp only [DifferenceBilinearForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem Bv_symm (v w : Fin N → ℤ) : DifferenceBilinearForm v w = DifferenceBilinearForm w v := by
  simp only [DifferenceBilinearForm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

open AddMonoidAlgebra in
def QuadraticDiagonalOperator (f : LL N) : LL N := f.coeff.sum fun v c => single v ((DifferenceQuadraticForm v : ℂ) * c)
open AddMonoidAlgebra in
def PolarizedDiagonalOperator (f g : LL N) : LL N := f.coeff.sum fun v a => g.coeff.sum fun w b => single (v + w) ((DifferenceBilinearForm v w : ℂ) * a * b)

open AddMonoidAlgebra

theorem Dop_single (v : Fin N → ℤ) (c : ℂ) : QuadraticDiagonalOperator (single v c) = single v ((DifferenceQuadraticForm v : ℂ) * c) := by
  simp [QuadraticDiagonalOperator, coeff_single, Finsupp.sum_single_index]
theorem Dop_add (f g : LL N) : QuadraticDiagonalOperator (f + g) = QuadraticDiagonalOperator f + QuadraticDiagonalOperator g := by
  simp only [QuadraticDiagonalOperator, AddMonoidAlgebra.coeff_add]; rw [Finsupp.sum_add_index'] <;> intros <;> simp [mul_add, single_add]
theorem Dop_zero : QuadraticDiagonalOperator (0 : LL N) = 0 := by simp [QuadraticDiagonalOperator]
theorem Dop_apply (f : LL N) (w : Fin N → ℤ) : (QuadraticDiagonalOperator f).coeff w = (DifferenceQuadraticForm w : ℂ) * f.coeff w := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [QuadraticDiagonalOperator]
  | add f g hf hg => rw [Dop_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single v c => rw [Dop_single]; simp only [coeff_single, Finsupp.single_apply]; split_ifs with h <;> simp [h]
theorem Bop_single (v w : Fin N → ℤ) (a b : ℂ) :
    PolarizedDiagonalOperator (single v a) (single w b) = single (v + w) ((DifferenceBilinearForm v w : ℂ) * a * b) := by
  simp [PolarizedDiagonalOperator, coeff_single, Finsupp.sum_single_index]
theorem Bop_add_left (f f' g : LL N) : PolarizedDiagonalOperator (f + f') g = PolarizedDiagonalOperator f g + PolarizedDiagonalOperator f' g := by
  simp only [PolarizedDiagonalOperator, AddMonoidAlgebra.coeff_add]; rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_mul, mul_add, Finsupp.sum_add, single_add]
theorem Bop_add_right (f g g' : LL N) : PolarizedDiagonalOperator f (g + g') = PolarizedDiagonalOperator f g + PolarizedDiagonalOperator f g' := by
  simp only [PolarizedDiagonalOperator, AddMonoidAlgebra.coeff_add]; rw [← Finsupp.sum_add]; congr 1; funext v a
  rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_mul, mul_add, single_add]
theorem Bop_zero_left (g : LL N) : PolarizedDiagonalOperator 0 g = 0 := by simp [PolarizedDiagonalOperator]
theorem Bop_zero_right (f : LL N) : PolarizedDiagonalOperator f 0 = 0 := by simp [PolarizedDiagonalOperator]

theorem Dop_mul (f g : LL N) : QuadraticDiagonalOperator (f * g) = QuadraticDiagonalOperator f * g + f * QuadraticDiagonalOperator g + (2 : ℂ) • PolarizedDiagonalOperator f g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [Dop_zero, Bop_zero_left]
  | add f f' hf hf' => rw [add_mul, Dop_add, hf, hf', Dop_add, Bop_add_left, add_mul, add_mul, smul_add]; abel
  | single v a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [Dop_zero, Bop_zero_right]
    | add g g' hg hg' => rw [mul_add, Dop_add, hg, hg', Dop_add, Bop_add_right, mul_add, mul_add, smul_add]; abel
    | single w b =>
      rw [single_mul_single, Dop_single, Dop_single, Dop_single, Bop_single, single_mul_single, single_mul_single,
        smul_single', ← single_add, ← single_add, Qv_add_eq_add_two_mul_Bv]
      congr 1; push_cast; ring

theorem Bop_comm (f g : LL N) : PolarizedDiagonalOperator f g = PolarizedDiagonalOperator g f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [Bop_zero_left, Bop_zero_right]
  | add f f' hf hf' => rw [Bop_add_left, Bop_add_right, hf, hf']
  | single v a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [Bop_zero_left, Bop_zero_right]
    | add g g' hg hg' => rw [Bop_add_left, Bop_add_right, hg, hg']
    | single w b => rw [Bop_single, Bop_single, add_comm v w, Bv_symm]; congr 1; ring

theorem Bop_mul_left (f g h : LL N) : PolarizedDiagonalOperator (f * g) h = PolarizedDiagonalOperator f h * g + f * PolarizedDiagonalOperator g h := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [Bop_zero_left]
  | add f f' hf hf' => rw [add_mul, Bop_add_left, hf, hf', Bop_add_left, add_mul, add_mul]; abel
  | single v a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [Bop_zero_left]
    | add g g' hg hg' => rw [mul_add, Bop_add_left, hg, hg', Bop_add_left, mul_add, mul_add]; abel
    | single w b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp [Bop_zero_right]
      | add h h' hh hh' => rw [Bop_add_right, hh, hh', Bop_add_right, Bop_add_right, add_mul, mul_add]; abel
      | single u c =>
        rw [single_mul_single, Bop_single, Bop_single, Bop_single, single_mul_single, single_mul_single,
          Bv_add_left, show v + u + w = v + w + u by abel, show v + (w + u) = v + w + u by abel, ← single_add]
        congr 1; push_cast; ring

theorem Bop_mul_right (f g h : LL N) : PolarizedDiagonalOperator f (g * h) = PolarizedDiagonalOperator f g * h + g * PolarizedDiagonalOperator f h := by
  rw [Bop_comm, Bop_mul_left, Bop_comm, Bop_comm h]
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
