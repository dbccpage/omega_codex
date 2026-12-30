import Gln.ForMathlib.Compatibility02.Lemmas

open Finset
open scoped NNReal

namespace PowerSeries

variable {R : Type*} [SeminormedCommRing R] (r : ℝ≥0)

noncomputable def majorant (n : ℕ) : RingSeminorm R⟦X⟧ where
  toFun f := ∑ j ∈ range n, ‖coeff j f‖ * r ^ j
  map_zero' := by simp
  neg' := by simp
  add_le' f g := by
    simp only [← sum_add_distrib, map_add, ← add_mul]
    gcongr
    exact norm_add_le ..
  mul_le' f g := by
    let term (f : R⟦X⟧) (j : ℕ) := ‖coeff j f‖ * (r : ℝ) ^ j
    have cauchy (m : ℕ) : term (f * g) m ≤ ∑ j ∈ range (m + 1), term f j * term g (m - j) := by
      rw [← Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ term f i * term g j]
      unfold term
      grw [coeff_mul, norm_sum_le, norm_mul_le, sum_mul]
      refine (sum_congr rfl fun p hp ↦ ?_).le
      rw [← mem_antidiagonal.1 hp]
      ring
    calc ∑ m ∈ range n, term (f * g) m
        ≤ ∑ i ∈ range n, ∑ j ∈ range (n - i), term f i * term g j := by
          grw [cauchy, sum_range_diag_flip n fun i j ↦ term f i * term g j]
      _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, term f i * term g j := by
          gcongr with i
          exact Nat.sub_le n i
      _ = _ := (sum_mul_sum ..).symm

theorem majorant_apply (n) (f : R⟦X⟧) :
    majorant r n f = ∑ j ∈ range n, ‖coeff j f‖ * r ^ j := rfl

theorem majorant_succ_X_mul (n) (f : R⟦X⟧) :
    majorant r (n + 1) (X * f) = r * majorant r n f := by
  simp [majorant_apply, sum_range_succ', coeff_succ_X_mul, mul_sum, pow_succ', mul_left_comm]

def SizeLE (f : R⟦X⟧) (a : ℝ) : Prop := ∀ n, majorant r n f ≤ a

variable {r} {f g : R⟦X⟧} {a b : ℝ}

theorem SizeLE.mono (hf : SizeLE r f a) (le : a ≤ b) : SizeLE r f b := fun n => (hf n).trans le

theorem SizeLE.coeff_le (hf : SizeLE r f a) (j : ℕ) : ‖coeff j f‖ * r ^ j ≤ a :=
  (single_le_sum (f := fun j : ℕ => ‖coeff j f‖ * r ^ j) (fun _ _ => by positivity)
    (self_mem_range_succ j)).trans (hf _)

theorem SizeLE.add (hf : SizeLE r f a) (hg : SizeLE r g b) : SizeLE r (f + g) (a + b) :=
  fun n => by grw [map_add_le_add, hf n, hg n]

theorem SizeLE.mul (hf : SizeLE r f a) (hg : SizeLE r g b) : SizeLE r (f * g) (a * b) :=
  fun n => by
    grw [map_mul_le_mul, hf n, hg n]
    exact hf 0

theorem sizeLE_monomial (k : ℕ) (c : R) : SizeLE r (C c * X ^ k) (‖c‖ * r ^ k) := fun n => by
  simp only [majorant_apply, coeff_C_mul_X_pow, apply_ite norm, norm_zero, ite_mul, zero_mul,
    sum_ite_eq']
  exact ite_le_sup .. |>.trans (sup_le le_rfl (by positivity))

theorem sizeLE_C (c : R) : SizeLE r (C c) ‖c‖ := by simpa using sizeLE_monomial 0 c

theorem SizeLE.exists_aeval (hf : SizeLE r f a) (p : Polynomial R) :
    ∃ b, SizeLE r (p.aeval f) b := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨_, by simpa using sizeLE_C c⟩
  | add p q hp hq => exact ⟨_, by simpa using hp.choose_spec.add hq.choose_spec⟩
  | monomial n c ih => exact ⟨_, by simpa [pow_succ, mul_assoc] using ih.choose_spec.mul hf⟩

variable [NormOneClass R]

theorem sizeLE_X (r : ℝ≥0) : SizeLE r (X : R⟦X⟧) r := by simpa using sizeLE_monomial 1 (1 : R)

theorem SizeLE.pow (hf : SizeLE r f a) : ∀ n : ℕ, SizeLE r (f ^ n) (a ^ n)
  | 0 => by simpa using sizeLE_C (1 : R)
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

theorem SizeLE.exists_inverse (hf : SizeLE r f a) (zero : constantCoeff f = 0) (lt : a < 1) :
    ∃ g, SizeLE r g (1 - a)⁻¹ ∧ (1 - f) * g = 1 := by
  obtain ⟨g, eq⟩ := IsUnit.exists_right_inv (a := 1 - f) (by simp [isUnit_iff_constantCoeff, zero])
  refine ⟨g, fun n => ?_, eq⟩
  have recursion := calc majorant r n g
    _ = majorant r n (C 1 + f * g) := congrArg _ (by simpa [sub_mul, sub_eq_iff_eq_add] using eq)
    _ ≤ 1 + a * majorant r n g := by
      grw [map_add_le_add, map_mul_le_mul, sizeLE_C 1 n, hf n, norm_one]
  rw [← one_div, le_div_iff₀ (sub_pos.2 lt)]
  linarith

end PowerSeries
