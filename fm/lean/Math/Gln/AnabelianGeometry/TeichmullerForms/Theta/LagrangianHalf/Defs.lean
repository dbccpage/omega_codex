import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.TilingsPadicDigits
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel
open scoped Kronecker

variable (p : ℕ) [hp : Fact p.Prime]

theorem norm_two_le : ‖(2 : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) 2

theorem norm_le_norm_two : ‖(p : ℚ_[p])‖ ≤ ‖(2 : ℚ_[p])‖ := by
  obtain rfl | h := eq_or_ne p 2
  · rfl
  · exact Padic.norm_p_lt_one.le.trans
      (Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h)).ge

theorem norm_pow_four_lt : ‖(p : ℚ_[p])‖ ^ 4 < ‖(2 : ℚ_[p])‖ ^ 3 :=
  (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (NeZero.ne _)) Padic.norm_p_lt_one
    (by norm_num)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_two p) 3)

open Polynomial in
theorem exists_root : ∃ s : ℚ_[p], s ^ 2 = 1 - p ^ 4 ∧ ‖s - 1‖ < ‖(2 : ℚ_[p])‖ := by
  let F : ℤ[X] := X ^ 2 - C (1 - (p : ℤ) ^ 4)
  have h₁ (z : ℤ_[p]) : F.aeval z = z ^ 2 - (1 - p ^ 4) := by simp [F]
  have h₂ : F.derivative.aeval (1 : ℤ_[p]) = 2 := by
    simp only [F, derivative_sub, derivative_C, derivative_X_pow]
    simp [map_ofNat]
  obtain ⟨z, hz, hlt, -⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[p])) (by
    rw [h₁, h₂, one_pow, sub_sub_cancel, norm_pow]
    exact (norm_pow_four_lt p).trans_le
      (pow_le_pow_of_le_one (norm_nonneg _) (norm_two_le p) (by norm_num)))
  rw [h₁, sub_eq_zero] at hz
  rw [h₂] at hlt
  exact ⟨z, by simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hz, hlt⟩

def root : ℚ_[p] := (exists_root p).choose

def weilUnit : ℚ_[p] := (1 - root p) / (1 + root p)

theorem root_sq : root p ^ 2 = 1 - p ^ 4 := (exists_root p).choose_spec.1

theorem norm_root_sub_one_lt : ‖root p - 1‖ < ‖(2 : ℚ_[p])‖ := (exists_root p).choose_spec.2

theorem norm_root : ‖root p‖ = 1 := by
  simpa using Padic.norm_eq_of_norm_sub_lt_right (z1 := root p) (z2 := 1)
    (by simpa using (norm_root_sub_one_lt p).trans_le (norm_two_le p))

theorem root_ne_zero : root p ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_root])

theorem norm_one_add_root : ‖1 + root p‖ = ‖(2 : ℚ_[p])‖ :=
  Padic.norm_eq_of_norm_sub_lt_right (by convert norm_root_sub_one_lt p using 2; ring)

theorem one_sub_root_mul : (1 - root p) * (1 + root p) = p ^ 4 := by linear_combination -root_sq p

theorem one_sub_root_ne_zero : 1 - root p ≠ 0 :=
  left_ne_zero_of_mul ((one_sub_root_mul p).trans_ne (NeZero.ne _))

theorem one_add_root_ne_zero : 1 + root p ≠ 0 :=
  right_ne_zero_of_mul ((one_sub_root_mul p).trans_ne (NeZero.ne _))

theorem norm_one_sub_root_le : ‖1 - root p‖ ≤ ‖(2 : ℚ_[p])‖ ^ 2 := by
  have := norm_pow_four_lt p
  rw [← norm_pow, ← one_sub_root_mul, norm_mul, norm_one_add_root, pow_succ] at this
  exact (lt_of_mul_lt_mul_right this (norm_nonneg _)).le

theorem weilUnit_ne_zero : weilUnit p ≠ 0 :=
  div_ne_zero (one_sub_root_ne_zero p) (one_add_root_ne_zero p)

theorem norm_weilUnit_lt_one : ‖weilUnit p‖ < 1 := by
  rw [weilUnit, norm_div, norm_one_add_root, div_lt_one (by simp), norm_sub_rev]
  exact norm_root_sub_one_lt p

theorem isWeilUnit_weilUnit : IsWeilUnit (weilUnit p) := by
  have h1 : (1 : ℚ) < p ^ 4 := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by norm_num)
  have h0 : (p : ℚ) ≠ 0 := NeZero.ne _
  refine ⟨norm_weilUnit_lt_one p, 4 / p ^ 4 - 2, ⟨4, 4 - 2 * p ^ 4, by push_cast; field_simp⟩,
    abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [div_pos four_pos (one_pos.trans h1)]
  · linarith [div_lt_self four_pos h1]
  · have := one_sub_root_ne_zero p
    have := one_add_root_ne_zero p
    push_cast
    rw [← one_sub_root_mul, weilUnit]
    field_simp
    ring

structure IsTwist {m : Type} [Fintype m] [DecidableEq m] (Q : Matrix m m ℤ) : Prop where
  transpose_mul : Qᵀ * Q = ((p : ℤ) ^ 4 - 1) • 1
  mul_transpose : Q * Qᵀ = ((p : ℤ) ^ 4 - 1) • 1

theorem exists_isTwist : ∃ Q : Matrix (Fin 4) (Fin 4) ℤ, IsTwist p Q := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (p ^ 4 - 1)
  zify [Nat.one_le_pow 4 p hp.out.pos] at h
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], ?_, ?_⟩ <;> ext i j <;>
    rw [← h, Matrix.smul_apply, mul_apply, Fin.sum_univ_four] <;> fin_cases i <;> fin_cases j <;>
    simp <;> ring

def quaternion : Matrix (Fin 4) (Fin 4) ℤ := (exists_isTwist p).choose

variable (n : Type) [Fintype n] [DecidableEq n]

theorem isTwist_quaternion : IsTwist p ((1 : Matrix n n ℤ) ⊗ₖ quaternion p) := by
  obtain ⟨h₁, h₂⟩ : IsTwist p (quaternion p) := (exists_isTwist p).choose_spec
  constructor <;> simp only [← kroneckerMap_transpose, ← mul_kronecker_mul, transpose_one, mul_one,
    h₁, h₂, kronecker_smul, one_kronecker_one]

abbrev Index := n × Fin 4 ⊕ n × Fin 4

def factor : ℕ := modulus (weilUnit p) ^ Fintype.card (n × Fin 4)

variable {p n} {R S : Type*} [CommRing R] [CommRing S]

def power (r : Type) [Fintype r] (θ : (n ⊕ n → ℚ_[p]) → R) (y : n × r ⊕ n × r → ℚ_[p]) : R :=
  ∏ l : r, θ (y ∘ Sum.map (·, l) (·, l))

def twist (Q : Matrix n n ℤ) : (n ⊕ n → ℚ_[p]) →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p] :=
  (root p)⁻¹ • (fromBlocks (Q.map (↑)) 0 0 (Q.map (↑))).mulVecLin

def onGraph (Q : Matrix n n ℤ) (θ : (n ⊕ n → ℚ_[p]) → R) (y : n ⊕ n → ℚ_[p]) : R :=
  ∑ a, θ ((2 : ℚ_[p])⁻¹ • (y + digits 2 a)) * θ (twist Q ((2 : ℚ_[p])⁻¹ • (y + digits 2 a)))

def half (θ : (n ⊕ n → ℚ_[p]) → R) : (Index n → ℚ_[p]) → R :=
  onGraph ((1 : Matrix n n ℤ) ⊗ₖ quaternion p) (power (Fin 4) θ)

def slice (u : n → ℚ_[p]) (ε : ℚ_[p]) (Θ : (n → ℚ_[p]) → R) (y : n → ℚ_[p]) : R :=
  ∑ a : {a // ‖u ⬝ᵥ digits ε a‖ ≤ ‖ε‖}, Θ (ε⁻¹ • (y + digits ε a.1))

theorem map_half {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (θ : (n ⊕ n → ℚ_[p]) → R) (y) : f (half θ y) = half (fun z => f (θ z)) y := by
  simp only [half, onGraph, power, map_sum, map_mul, map_prod]

theorem map_slice {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F) (u ε)
    (Θ : (n → ℚ_[p]) → R) (y) : f (slice u ε Θ y) = slice u ε (fun z => f (Θ z)) y := map_sum ..

theorem half_const_mul (κ : R) (θ : (n ⊕ n → ℚ_[p]) → R) (y) :
    half (fun z => κ * θ z) y = κ ^ 8 * half θ y := by
  simp only [half, onGraph, power, Finset.mul_sum, Fin.prod_univ_four]
  exact Fintype.sum_congr _ _ fun _ => by ring

theorem isHomogeneous_half_X (y : Index n → ℚ_[p]) :
    (half (MvPolynomial.X (R := R)) y).IsHomogeneous 8 := by
  have (z : Index n → ℚ_[p]) : (power (Fin 4) (MvPolynomial.X (R := R)) z).IsHomogeneous 4 :=
    .prod Finset.univ _ (fun _ : Fin 4 => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _
  exact .sum _ _ _ fun _ _ => (this _).mul (this _)

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
