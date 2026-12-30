import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

def PlaneEmbeddingMatrix (j k : Fin N) : Matrix (Fin N) (Fin 2) ℂ := Matrix.of fun a i => if a = ![j, k] i then 1 else 0
def SpecialUnitaryLieBasis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; -1, 0], !![0, I; I, 0], !![I, 0; 0, -I]]
def EmbeddedLieMatrix (c : Fin 3) (j k : Fin N) : Matrix (Fin N) (Fin N) ℂ := PlaneEmbeddingMatrix j k * SpecialUnitaryLieBasis c * (PlaneEmbeddingMatrix j k)ᴴ
def wt (N : ℕ) : Fin 3 → ℂ := ![1, 1, 2 / N]

theorem star01 (p : Prop) [Decidable p] : (starRingEnd ℂ) (if p then (1:ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem PtP {j k : Fin N} (h : j ≠ k) : (PlaneEmbeddingMatrix j k)ᴴ * PlaneEmbeddingMatrix j k = 1 := by
  have e : ∀ (a : Fin N) (i : Fin 2), star (PlaneEmbeddingMatrix j k a i) = PlaneEmbeddingMatrix j k a i := fun a i => by
    simp only [PlaneEmbeddingMatrix, Matrix.of_apply]; split_ifs <;> simp
  have hone : ∀ j : Fin N, ∑ x, (if x = j then (1:ℂ) else 0) * (if x = j then 1 else 0) = 1 := fun j => by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp
  ext i i'
  simp only [Matrix.mul_apply, conjTranspose_apply, e]
  fin_cases i <;> fin_cases i' <;> simp (config := {contextual := true}) [PlaneEmbeddingMatrix, h, h.symm, hone, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> (try exact hone j) <;> (try exact hone k)

theorem Z_sq (c : Fin 3) : SpecialUnitaryLieBasis c * SpecialUnitaryLieBasis c = -1 := by
  fin_cases c <;> ext i i' <;> fin_cases i <;> fin_cases i' <;> simp [SpecialUnitaryLieBasis, Matrix.mul_apply, Fin.sum_univ_two]

theorem Z_star (c : Fin 3) : (SpecialUnitaryLieBasis c)ᴴ = -SpecialUnitaryLieBasis c := by
  fin_cases c <;> ext i i' <;> fin_cases i <;> fin_cases i' <;> simp [SpecialUnitaryLieBasis, conjTranspose_apply]

theorem Z_det (c : Fin 3) (x y : ℂ) : (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + y • SpecialUnitaryLieBasis c).det = x ^ 2 + y ^ 2 := by
  fin_cases c <;> simp [SpecialUnitaryLieBasis, det_fin_two] <;> ring_nf <;> simp [I_sq] <;> ring

theorem X_ent (c : Fin 3) (j k a b : Fin N) : EmbeddedLieMatrix c j k a b =
    (if a = j ∧ b = j then SpecialUnitaryLieBasis c 0 0 else 0) + (if a = j ∧ b = k then SpecialUnitaryLieBasis c 0 1 else 0) +
    (if a = k ∧ b = j then SpecialUnitaryLieBasis c 1 0 else 0) + (if a = k ∧ b = k then SpecialUnitaryLieBasis c 1 1 else 0) := by
  simp only [EmbeddedLieMatrix, PlaneEmbeddingMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
  rcases eq_or_ne j k with rfl | h5
  · by_cases h1 : a = j <;> by_cases h2 : b = j <;> simp [h1, h2] <;> ring
  by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = k <;> by_cases h4 : b = k <;>
    simp [h1, h2, h3, h4, h5, h5.symm]

theorem tensor (a b c d : Fin N) :
    ∑ e : Fin 3, ∑ j, ∑ k, (if j = k then 0 else wt N e * (EmbeddedLieMatrix e j k a b * EmbeddedLieMatrix e j k c d)) =
      -4 * (if a = d ∧ b = c then 1 else 0) + 4 / N * (if a = b ∧ c = d then 1 else 0) := by
  simp only [Fin.sum_univ_three, X_ent]
  have hN : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos a).ne'
  have hs : ∀ (f : Fin N → Fin N → ℂ), (∑ x, ∑ y, if x = y then 0 else f x y) = ∑ x, ∑ y, f x y - ∑ x, f x x := by
    intro f; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    have : (∑ y, if x = y then (0:ℂ) else f x y) = ∑ y, f x y - ∑ y, (if x = y then f x y else 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [this, Finset.sum_ite_eq]; simp
  simp only [wt, SpecialUnitaryLieBasis]
  simp only [hs]
  simp only [add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero, ite_and, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> by_cases h3 : a = d <;> by_cases h4 : b = c <;>
    by_cases h5 : a = c <;> simp_all <;> (try field_simp) <;> (try ring_nf) <;> (try simp [I_sq]) <;> (try ring_nf)
  all_goals (try (split_ifs <;> simp_all <;> ring_nf))
  all_goals (try (intro h; subst h; simp_all))
  all_goals (try (exact fun h => by subst h; simp_all))

abbrev UnitaryCasimirIndex (N : ℕ) := Fin 3 × Fin N × Fin N
def om (x : UnitaryCasimirIndex N) : ℂ := if x.2.1 = x.2.2 then 0 else wt N x.1
def XX (x : UnitaryCasimirIndex N) : Matrix (Fin N) (Fin N) ℂ := EmbeddedLieMatrix x.1 x.2.1 x.2.2

theorem tensorI (a b c d : Fin N) : ∑ x : UnitaryCasimirIndex N, om x * (XX x a b * XX x c d) =
      -4 * (if a = d ∧ b = c then 1 else 0) + 4 / N * (if a = b ∧ c = d then 1 else 0) := by
  rw [← tensor]; simp only [Fintype.sum_prod_type, om, XX, ite_mul, zero_mul]

theorem cas (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ x : UnitaryCasimirIndex N, om x • (XX x * M * XX x) = (-4 * M.trace) • (1 : Matrix (Fin N) (Fin N) ℂ) + (4 / N : ℂ) • M := by
  ext a d
  have h1 : (∑ x : UnitaryCasimirIndex N, om x • (XX x * M * XX x)) a d =
      ∑ x : UnitaryCasimirIndex N, ∑ b, ∑ c, M b c * (om x * (XX x a b * XX x c d)) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ x : UnitaryCasimirIndex N, ∑ b, ∑ c, M b c * (om x * (XX x a b * XX x c d)) =
      ∑ b, ∑ c, M b c * ∑ x : UnitaryCasimirIndex N, om x * (XX x a b * XX x c d) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  rw [h1, h2]; simp only [tensorI]
  simp only [mul_add, Finset.sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero]
  by_cases had : a = d
  · subst had; simp [Matrix.trace, Finset.sum_ite_eq', Finset.sum_ite_eq, Matrix.one_apply]; rw [← Finset.sum_mul]; ring
  · simp [had, Matrix.one_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]; ring

theorem sum_comm_five_indices {α : Type} [Fintype α] (f : α → Fin N → Fin N → Fin N → Fin N → ℂ) :
    ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, f x a b c d = ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, f x a b c d := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

theorem casimir_sum_trace_mul_trace (M M' : Matrix (Fin N) (Fin N) ℂ) :
    ∑ x : UnitaryCasimirIndex N, om x * ((XX x * M).trace * (XX x * M').trace) = -4 * (M * M').trace + 4 / N * (M.trace * M'.trace) := by
  have h1 : ∀ x : UnitaryCasimirIndex N, om x * ((XX x * M).trace * (XX x * M').trace) =
      ∑ a, ∑ b, ∑ c, ∑ d, M' b a * M d c * (om x * (XX x a b * XX x c d)) := fun x => by
    have htr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (XX x * M).trace = ∑ a, ∑ b, XX x a b * M b a := fun M => by
      simp [Matrix.trace, Matrix.mul_apply]
    simp only [htr, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  simp only [h1]; rw [sum_comm_five_indices]; simp only [← Finset.mul_sum, tensorI]
  simp only [mul_add, Finset.sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero]
  simp [Matrix.trace, Matrix.mul_apply, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_mul_sum]
  have e1 : ∑ x, ∑ y, M' y x * M x y * 4 = 4 * ∑ i, ∑ j, M i j * M' j i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ x, ∑ y, M' x x * M y y * (4 / (N:ℂ)) = 4 / N * ∑ i, ∑ j, M i i * M' j j := by
    rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]; congr 1

theorem X_star (c : Fin 3) (j k : Fin N) : (EmbeddedLieMatrix c j k)ᴴ = -EmbeddedLieMatrix c j k := by
  simp [EmbeddedLieMatrix, Matrix.conjTranspose_mul, Z_star, Matrix.mul_assoc]

theorem conjTranspose_XX_eq_neg (x : UnitaryCasimirIndex N) : (XX x)ᴴ = -XX x := X_star _ _ _

theorem planeEmbedding_mul {j k : Fin N} (h : j ≠ k) (Y Y' : Matrix (Fin 2) (Fin 2) ℂ) :
    PlaneEmbeddingMatrix j k * Y * (PlaneEmbeddingMatrix j k)ᴴ * (PlaneEmbeddingMatrix j k * Y' * (PlaneEmbeddingMatrix j k)ᴴ) = PlaneEmbeddingMatrix j k * (Y * Y') * (PlaneEmbeddingMatrix j k)ᴴ := by
  calc _ = PlaneEmbeddingMatrix j k * Y * ((PlaneEmbeddingMatrix j k)ᴴ * PlaneEmbeddingMatrix j k) * Y' * (PlaneEmbeddingMatrix j k)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [PtP h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

def QuadraticRotationMatrix (x : UnitaryCasimirIndex N) (a b : ℂ) : Matrix (Fin N) (Fin N) ℂ := 1 + a • XX x + b • (XX x * XX x)

theorem rotation_eq_one_add_planeEmbeddingMatrix_conj (x : UnitaryCasimirIndex N) (hx : x.2.1 ≠ x.2.2) (a b : ℂ) :
    QuadraticRotationMatrix x a b = 1 + PlaneEmbeddingMatrix x.2.1 x.2.2 * (a • SpecialUnitaryLieBasis x.1 - b • 1) * (PlaneEmbeddingMatrix x.2.1 x.2.2)ᴴ := by
  have h2 : XX x * XX x = PlaneEmbeddingMatrix x.2.1 x.2.2 * (SpecialUnitaryLieBasis x.1 * SpecialUnitaryLieBasis x.1) * (PlaneEmbeddingMatrix x.2.1 x.2.2)ᴴ := planeEmbedding_mul hx _ _
  rw [QuadraticRotationMatrix, h2, Z_sq]; simp only [XX, EmbeddedLieMatrix]
  simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, neg_smul, smul_neg, add_assoc]

theorem det_rotation_eq_one (x : UnitaryCasimirIndex N) (hx : x.2.1 ≠ x.2.2) (a b : ℂ) (hab : a ^ 2 + b ^ 2 = 2 * b) : (QuadraticRotationMatrix x a b).det = 1 := by
  rw [rotation_eq_one_add_planeEmbeddingMatrix_conj x hx, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, PtP hx, Matrix.mul_one]
  have : (1 : Matrix (Fin 2) (Fin 2) ℂ) + (a • SpecialUnitaryLieBasis x.1 - b • 1) = (1 - b) • 1 + a • SpecialUnitaryLieBasis x.1 := by
    rw [sub_smul, one_smul]; abel
  rw [this, Z_det]; linear_combination hab

theorem star_Rm_eq_Rm_neg (x : UnitaryCasimirIndex N) (a b : ℝ) : star (QuadraticRotationMatrix x a b) = QuadraticRotationMatrix x (-a : ℝ) b := by
  simp only [QuadraticRotationMatrix, star_add, star_one, star_smul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_XX_eq_neg]
  simp [Complex.conj_ofReal]

theorem Rm_mul_star_eq_one (x : UnitaryCasimirIndex N) (hx : x.2.1 ≠ x.2.2) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 2 * b) :
    QuadraticRotationMatrix x a b * star (QuadraticRotationMatrix x a b) = 1 := by
  rw [star_Rm_eq_Rm_neg, rotation_eq_one_add_planeEmbeddingMatrix_conj x hx, rotation_eq_one_add_planeEmbeddingMatrix_conj x hx]
  set P := PlaneEmbeddingMatrix x.2.1 x.2.2
  set Y : Matrix (Fin 2) (Fin 2) ℂ := (a:ℂ) • SpecialUnitaryLieBasis x.1 - (b:ℂ) • 1
  set Y' : Matrix (Fin 2) (Fin 2) ℂ := (((-a:ℝ)):ℂ) • SpecialUnitaryLieBasis x.1 - (b:ℂ) • 1
  have hZ := Z_sq x.1
  have hab' : ((a:ℂ) ^ 2 + (b:ℂ) ^ 2) = 2 * b := by exact_mod_cast hab
  have key : Y + Y' + Y * Y' = 0 := by
    have e : Y * Y' = ((a:ℂ) ^ 2 + (b:ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Y, Y', Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hZ, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast; module
    rw [e, hab']; simp only [Y, Y']; push_cast; module
  calc (1 + P * Y * Pᴴ) * (1 + P * Y' * Pᴴ) = 1 + P * (Y + Y' + Y * Y') * Pᴴ := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, planeEmbedding_mul hx]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]; abel
    _ = 1 := by rw [key]; simp
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
