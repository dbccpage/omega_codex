import Game.Core
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The intended model: complex matrices

The game (`Game/Core.lean`) treats numbers, matrices and vectors as symbols and assumes the
rules collected in `QI.Model`. This file is not loaded by the game. It builds the model the
game is about, with Mathlib:

* numbers are the complex numbers, with `I` the imaginary unit and `c = 1/√2`;
* `Mat n` is `Matrix (Fin n) (Fin n) ℂ` and `Vec n` is `Fin n → ℂ`;
* `X`, `Z` are the Pauli matrices by their entries, `Y = i X Z`, `H = c (X + Z)`;
* `A ⊗ B` is the Kronecker product, with the pair of indices `(i, j)` of
  `Fin m × Fin n` numbered as `i * n + j` in `Fin (m * n)` (`finProdFinEquiv`);
* trace, adjoint (conjugate transpose) and the action on vectors are Mathlib's.

`matrixModel : QI.Model` is the proof that every rule handed to the player holds there.
-/

open Matrix

namespace QIModel

noncomputable section

/-- `n × n` complex matrices. -/
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Complex vectors with `n` components. -/
abbrev V (n : ℕ) := Fin n → ℂ

/-! ## The three classes of the game, from Mathlib's -/

/-- An abelian group in Mathlib's sense is one in the game's sense. -/
@[instance_reducible] def addGroup (G : Type) [AddCommGroup G] : QI.AddGroup G where
  add a b := a + b
  neg a := -a
  zero := 0
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_zero := _root_.add_zero
  neg_add_cancel := _root_.neg_add_cancel
  add_neg_cancel := _root_.add_neg_cancel
  neg_add_cancel_left := _root_.neg_add_cancel_left
  add_neg_cancel_left := _root_.add_neg_cancel_left
  neg_neg := _root_.neg_neg

/-- A ring in Mathlib's sense is one in the game's sense. -/
@[instance_reducible] def ring (R : Type) [_root_.Ring R] : QI.Ring R where
  toAddGroup := addGroup R
  mul a b := a * b
  one := 1
  mul_assoc := _root_.mul_assoc
  one_mul := _root_.one_mul
  mul_one := _root_.mul_one
  mul_add := _root_.mul_add
  add_mul := _root_.add_mul
  mul_neg := _root_.mul_neg
  neg_mul := _root_.neg_mul
  zero_mul := MulZeroClass.zero_mul
  mul_zero := MulZeroClass.mul_zero

/-- A module over `ℂ` in Mathlib's sense is one in the game's sense. -/
@[instance_reducible] def module (G : Type) [AddCommGroup G] [_root_.Module ℂ G] :
    @QI.Module ℂ G (ring ℂ) (addGroup G) :=
  letI := ring ℂ
  letI := addGroup G
  { smul := fun a x => a • x
    smul_smul := fun a b x => _root_.smul_smul a b x
    one_smul := fun x => _root_.one_smul ℂ x
    smul_add := fun a x y => _root_.smul_add a x y
    add_smul := fun a b x => _root_.add_smul a b x
    neg_smul := fun a x => _root_.neg_smul a x
    smul_neg := fun a x => _root_.smul_neg a x }

/-! ## Numbers -/

/-- The number `1/√2`. -/
def c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem c_norm : c * c * 2 = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h'; rw [h', mul_zero] at h; norm_num at h
  rw [c, ← h]
  field_simp

/-! ## Single-qubit operators and states, by their entries -/

def X : M 2 := !![0, 1; 1, 0]
def Z : M 2 := !![1, 0; 0, -1]
def Y : M 2 := Complex.I • (X * Z)
def H : M 2 := c • (X + Z)
def ket0 : V 2 := ![1, 0]
def ket1 : V 2 := ![0, 1]

def P0 : M 2 := !![1, 0; 0, 0]
def P1 : M 2 := !![0, 0; 0, 1]

theorem P0_sq : P0 * P0 = P0 := by rw [P0]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem P1_sq : P1 * P1 = P1 := by rw [P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem P0_mul_P1 : P0 * P1 = 0 := by rw [P0, P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem P1_mul_P0 : P1 * P0 = 0 := by rw [P0, P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem P0_add_P1 : P0 + P1 = 1 := by
  rw [P0, P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem trace_P0 : Matrix.trace P0 = 1 := by simp [P0, Matrix.trace_fin_two]
theorem trace_P1 : Matrix.trace P1 = 1 := by simp [P1, Matrix.trace_fin_two]

/-- Entrywise complex conjugation of a matrix, without transposing. -/
def conjMat {n : ℕ} (A : M n) : M n := A.map (starRingEnd ℂ)

theorem conjMat_one {n : ℕ} : conjMat (1 : M n) = 1 := by
  ext i j; simp [conjMat, Matrix.one_apply, apply_ite]
theorem conjMat_mul {n : ℕ} (A B : M n) : conjMat (A * B) = conjMat A * conjMat B := by
  ext i j; simp [conjMat, Matrix.mul_apply]
theorem trace_conjMat {n : ℕ} (A : M n) :
    Matrix.trace (conjMat A) = starRingEnd ℂ (Matrix.trace A) := by
  simp [conjMat, Matrix.trace]

theorem X_sq : X * X = 1 := by rw [X]; simp [Matrix.one_fin_two]
theorem Z_sq : Z * Z = 1 := by rw [Z]; simp [Matrix.one_fin_two]
theorem X_mul_Z : X * Z = -(Z * X) := by rw [X, Z]; simp

/-- The entries of `Y`, as a check on the definition `Y = i X Z`. -/
theorem Y_entries : Y = !![0, -Complex.I; Complex.I, 0] := by
  rw [Y, X, Z]; simp [Matrix.smul_of]

theorem X_ket0 : X *ᵥ ket0 = ket1 := by
  rw [X, ket0, ket1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem X_ket1 : X *ᵥ ket1 = ket0 := by
  rw [X, ket0, ket1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem Z_ket0 : Z *ᵥ ket0 = ket0 := by
  rw [Z, ket0]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem Z_ket1 : Z *ᵥ ket1 = -ket1 := by
  rw [Z, ket1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-! ## Tensor products -/

variable {m n : ℕ}

/-- The Kronecker product of an `m × m` and an `n × n` matrix as an `(m * n) × (m * n)`
matrix: the entry at rows `i * n + j`, columns `k * n + l` is `A i k * B j l`. -/
def kron (A : M m) (B : M n) : M (m * n) :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- The tensor product of two vectors: the component `i * n + j` is `u i * v j`. -/
def kprod (u : V m) (v : V n) : V (m * n) :=
  fun k => u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2

theorem kron_apply (A : M m) (B : M n) (p q : Fin (m * n)) :
    kron A B p q = A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl

theorem kron_mul (A : M m) (B : M n) (C : M m) (D : M n) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  unfold kron
  rw [Matrix.mul_kronecker_mul]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

theorem one_kron_one : kron (1 : M m) (1 : M n) = 1 := by
  unfold kron
  rw [show Matrix.kroneckerMap (· * ·) (1 : M m) (1 : M n) = 1 from Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem neg_kron (A : M m) (B : M n) : kron (-A) B = -kron A B := by
  ext p q; simp [kron_apply]
theorem kron_neg (A : M m) (B : M n) : kron A (-B) = -kron A B := by
  ext p q; simp [kron_apply]
theorem add_kron (A A' : M m) (B : M n) : kron (A + A') B = kron A B + kron A' B := by
  ext p q; simp [kron_apply, _root_.add_mul]
theorem kron_add (A : M m) (B B' : M n) : kron A (B + B') = kron A B + kron A B' := by
  ext p q; simp [kron_apply, _root_.mul_add]
theorem smul_kron (a : ℂ) (A : M m) (B : M n) : kron (a • A) B = a • kron A B := by
  ext p q; simp [kron_apply, _root_.mul_assoc]
theorem kron_smul (a : ℂ) (A : M m) (B : M n) : kron A (a • B) = a • kron A B := by
  ext p q; simp [kron_apply]; ring

theorem trace_kron (A : M m) (B : M n) :
    Matrix.trace (kron A B) = Matrix.trace A * Matrix.trace B := by
  unfold kron
  rw [← Matrix.trace_kronecker A B]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm
    (fun p => Matrix.kroneckerMap (· * ·) A B p p)

theorem adjoint_kron (A : M m) (B : M n) : (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext p q; simp [kron_apply, Matrix.conjTranspose_apply]

theorem kron_mulVec (A : M m) (B : M n) (u : V m) (v : V n) :
    kron A B *ᵥ kprod u v = kprod (A *ᵥ u) (B *ᵥ v) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, kron_apply, kprod]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

theorem neg_kprod (u : V m) (v : V n) : kprod (-u) v = -kprod u v := by
  ext p; simp [kprod]
theorem kprod_neg (u : V m) (v : V n) : kprod u (-v) = -kprod u v := by
  ext p; simp [kprod]

theorem X_mul_P0 : X * P0 = P1 * X := by
  rw [X, P0, P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem X_mul_P1 : X * P1 = P0 * X := by
  rw [X, P0, P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem Z_mul_P0 : Z * P0 = P0 := by
  rw [Z, P0]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem Z_mul_P1 : Z * P1 = -P1 := by
  rw [Z, P1]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem P0_ket0 : P0 *ᵥ ket0 = ket0 := by
  rw [P0, ket0]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem P0_ket1 : P0 *ᵥ ket1 = 0 := by
  rw [P0, ket1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem P1_ket0 : P1 *ᵥ ket0 = 0 := by
  rw [P1, ket0]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem P1_ket1 : P1 *ᵥ ket1 = ket1 := by
  rw [P1, ket1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

theorem zero_kron (B : M n) : kron (0 : M m) B = 0 := by ext p q; simp [kron_apply]
theorem kron_zero (A : M m) : kron A (0 : M n) = 0 := by ext p q; simp [kron_apply]
theorem zero_kprod (v : V n) : kprod (0 : V m) v = 0 := by ext p; simp [kprod]
theorem kprod_zero (u : V m) : kprod u (0 : V n) = 0 := by ext p; simp [kprod]
theorem add_kprod (u u' : V m) (v : V n) : kprod (u + u') v = kprod u v + kprod u' v := by
  ext p; simp [kprod, _root_.add_mul]
theorem kprod_add (u : V m) (v v' : V n) : kprod u (v + v') = kprod u v + kprod u v' := by
  ext p; simp [kprod, _root_.mul_add]
theorem smul_kprod (a : ℂ) (u : V m) (v : V n) : kprod (a • u) v = a • kprod u v := by
  ext p; simp [kprod, _root_.mul_assoc]
theorem kprod_smul (a : ℂ) (u : V m) (v : V n) : kprod u (a • v) = a • kprod u v := by
  ext p; simp [kprod]; ring

/-- The Bell state `(|00⟩ + |11⟩)/√2`. -/
def Phi : V (2 * 2) := c • (kprod ket0 ket0 + kprod ket1 ket1)

/-! ## Checks of the numbering convention

The rules above would also hold with the two tensor factors numbered the other way round.
These entries fix the convention: the first factor is the more significant index. -/

theorem finProdFinEquiv_val (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = j.val + n * i.val := rfl

/-- `|0⟩ ⊗ |1⟩` is the second basis vector of four. -/
theorem kprod_ket0_ket1 : kprod ket0 ket1 = ![0, 1, 0, 0] := by
  ext k; fin_cases k <;> simp [kprod, ket0, ket1, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- `|1⟩ ⊗ |0⟩` is the third basis vector of four. -/
theorem kprod_ket1_ket0 : kprod ket1 ket0 = ![0, 0, 1, 0] := by
  ext k; fin_cases k <;> simp [kprod, ket0, ket1, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- The Bell state has components `(c, 0, 0, c)`. -/
theorem Phi_entries : Phi = ![c, 0, 0, c] := by
  ext k; fin_cases k <;> simp [Phi, kprod, ket0, ket1, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- `X ⊗ Z` sends `|0⟩ ⊗ |1⟩` to `-(|1⟩ ⊗ |1⟩)`: its entry in row 3, column 1 is `-1`. -/
theorem kron_X_Z_entry : kron X Z 3 1 = -1 := by
  simp [kron_apply, X, Z, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-! ## The partial trace, and adjoints -/

/-- The partial trace over the second factor, with the numbering of `Fin (m * n)` used by
`kron`: `(tr₂ A) i j = Σ_k A (i,k) (j,k)`. -/
def ptrace {m n : ℕ} (A : M (m * n)) : M m :=
  Matrix.of fun i j => ∑ k : Fin n, A (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k))

theorem ptrace_kron {m n : ℕ} (A : M m) (B : M n) : ptrace (kron A B) = Matrix.trace B • A := by
  ext i j
  simp only [ptrace, Matrix.of_apply, kron_apply, Equiv.symm_apply_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  rw [← Finset.mul_sum, _root_.mul_comm]

theorem ptrace_add {m n : ℕ} (A B : M (m * n)) : ptrace (A + B) = ptrace A + ptrace B := by
  ext i j
  simp [ptrace, Finset.sum_add_distrib]

theorem ptrace_smul {m n : ℕ} (a : ℂ) (A : M (m * n)) : ptrace (a • A) = a • ptrace A := by
  ext i j
  simp [ptrace, Finset.mul_sum]

theorem X_adjoint : Xᴴ = X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose_apply]
theorem P0_adjoint : P0ᴴ = P0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P0, Matrix.conjTranspose_apply]
theorem P1_adjoint : P1ᴴ = P1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Matrix.conjTranspose_apply]

/-! ## The inner product -/

/-- The inner product of two complex vectors, `Σ_i conj (u i) * v i`. -/
def braket {n : ℕ} (u v : V n) : ℂ := star u ⬝ᵥ v

theorem braket_add_right {n : ℕ} (u v w : V n) : braket u (v + w) = braket u v + braket u w := by
  simp [braket, dotProduct_add]
theorem braket_add_left {n : ℕ} (u v w : V n) : braket (u + v) w = braket u w + braket v w := by
  simp [braket, add_dotProduct]
theorem braket_smul_right {n : ℕ} (a : ℂ) (u v : V n) : braket u (a • v) = a * braket u v := by
  simp [braket, dotProduct_smul]
theorem braket_smul_left {n : ℕ} (a : ℂ) (u v : V n) :
    braket (a • u) v = starRingEnd ℂ a * braket u v := by
  simp [braket, smul_dotProduct]
theorem braket_mulVec {n : ℕ} (A : M n) (u v : V n) : braket u (A *ᵥ v) = braket (Aᴴ *ᵥ u) v := by
  simp [braket, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
theorem braket_ket0_ket0 : braket ket0 ket0 = 1 := by
  simp [braket, ket0, dotProduct, Fin.sum_univ_two]
theorem braket_kprod {m n : ℕ} (u u' : V m) (v v' : V n) :
    braket (kprod u v) (kprod u' v') = braket u u' * braket v v' := by
  simp only [braket, dotProduct, kprod, Pi.star_apply, star_mul']
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring
theorem conj_c : starRingEnd ℂ c = c := by
  simp [c]

/-! ## Inequalities

The order is Mathlib's order on the complex numbers: `a ≤ b` when the real parts satisfy
it and the imaginary parts are equal. -/

open scoped ComplexOrder

theorem braket_self_nonneg {n : ℕ} (u : V n) : 0 ≤ braket u u := dotProduct_star_self_nonneg u

theorem braket_self_eq_zero {n : ℕ} (u : V n) (h : braket u u = 0) : u = 0 :=
  dotProduct_star_self_eq_zero.mp h

theorem braket_conj_symm {n : ℕ} (u v : V n) : starRingEnd ℂ (braket u v) = braket v u := by
  rw [braket, braket, starRingEnd_apply, ← Matrix.star_dotProduct]

/-! ## The model -/

/-- The complex matrices, with the Pauli matrices by their entries, satisfy every rule the
game assumes. -/
def matrixModel : QI.Model where
  K := ℂ
  Mat := M
  Vec := V
  ringK := ring ℂ
  ringMat n := ring (M n)
  groupVec n := addGroup (V n)
  modMat n := module (M n)
  modVec n := module (V n)
  mul_comm a b := _root_.mul_comm a b
  I := Complex.I
  I_mul_I := Complex.I_mul_I
  two := 2
  two_mul a := _root_.two_mul a
  c := c
  c_norm := c_norm
  two_smul A := _root_.two_smul ℂ A
  smul_mul_assoc a A B := _root_.smul_mul_assoc a A B
  mul_smul_comm a A B := _root_.mul_smul_comm a A B
  X := X
  Z := Z
  Y := Y
  H := H
  X_sq := X_sq
  Z_sq := Z_sq
  X_mul_Z := X_mul_Z
  Y_def := rfl
  H_def := rfl
  kron := kron
  kron_mul := kron_mul
  one_kron_one := one_kron_one
  neg_kron := neg_kron
  kron_neg := kron_neg
  add_kron := add_kron
  kron_add := kron_add
  smul_kron := smul_kron
  kron_smul := kron_smul
  trace := Matrix.trace
  trace_kron := trace_kron
  trace_mul_comm A B := Matrix.trace_mul_comm A B
  trace_add A B := Matrix.trace_add A B
  trace_smul a A := Matrix.trace_smul a A
  adjoint A := Aᴴ
  adjoint_kron := adjoint_kron
  adjoint_mul A B := Matrix.conjTranspose_mul A B
  adjoint_adjoint A := Matrix.conjTranspose_conjTranspose A
  adjoint_one := Matrix.conjTranspose_one
  mulVec A u := A *ᵥ u
  mulVec_add A u v := Matrix.mulVec_add A u v
  mulVec_smul A a u := Matrix.mulVec_smul A a u
  mulVec_neg A u := Matrix.mulVec_neg u A
  mulVec_mulVec A B u := Matrix.mulVec_mulVec u A B
  one_mulVec u := Matrix.one_mulVec u
  add_mulVec A B u := Matrix.add_mulVec A B u
  smul_mulVec a A u := Matrix.smul_mulVec a A u
  neg_mulVec A u := Matrix.neg_mulVec u A
  kprod := kprod
  kron_mulVec := kron_mulVec
  neg_kprod := neg_kprod
  kprod_neg := kprod_neg
  ket0 := ket0
  ket1 := ket1
  X_ket0 := X_ket0
  X_ket1 := X_ket1
  Z_ket0 := Z_ket0
  Z_ket1 := Z_ket1
  Phi := Phi
  Phi_def := rfl
  cnj := starRingEnd ℂ
  conjMat := conjMat
  conjMat_one := conjMat_one
  conjMat_mul := conjMat_mul
  trace_conjMat := trace_conjMat
  trace_zero := Matrix.trace_zero _ _
  P0 := P0
  P1 := P1
  P0_sq := P0_sq
  P1_sq := P1_sq
  P0_mul_P1 := P0_mul_P1
  P1_mul_P0 := P1_mul_P0
  P0_add_P1 := P0_add_P1
  trace_P0 := trace_P0
  trace_P1 := trace_P1
  X_mul_P0 := X_mul_P0
  X_mul_P1 := X_mul_P1
  Z_mul_P0 := Z_mul_P0
  Z_mul_P1 := Z_mul_P1
  P0_ket0 := P0_ket0
  P0_ket1 := P0_ket1
  P1_ket0 := P1_ket0
  P1_ket1 := P1_ket1
  zero_kron := zero_kron
  kron_zero := kron_zero
  zero_kprod := zero_kprod
  kprod_zero := kprod_zero
  add_kprod := add_kprod
  kprod_add := kprod_add
  smul_kprod := smul_kprod
  kprod_smul := kprod_smul
  ptrace := ptrace
  ptrace_kron := ptrace_kron
  ptrace_add := ptrace_add
  ptrace_smul := ptrace_smul
  adjoint_add A B := Matrix.conjTranspose_add A B
  X_adjoint := X_adjoint
  P0_adjoint := P0_adjoint
  P1_adjoint := P1_adjoint
  inner := braket
  inner_add_right := braket_add_right
  inner_add_left := braket_add_left
  inner_smul_right := braket_smul_right
  inner_smul_left := braket_smul_left
  inner_mulVec := braket_mulVec
  inner_ket0_ket0 := braket_ket0_ket0
  inner_kprod := braket_kprod
  conj_c := conj_c
  one_ne_zero := _root_.one_ne_zero
  le a b := a ≤ b
  le_refl a := _root_.le_refl a
  le_trans _ _ _ h1 h2 := _root_.le_trans h1 h2
  le_antisymm _ _ h1 h2 := _root_.le_antisymm h1 h2
  add_nonneg _ _ ha hb := _root_.add_nonneg ha hb
  mul_nonneg _ _ ha hb := _root_.mul_nonneg ha hb
  le_add_of_nonneg_right _ _ hb := _root_.le_add_of_nonneg_right hb
  inner_conj_symm := braket_conj_symm
  inner_self_nonneg := braket_self_nonneg
  inner_self_eq_zero := braket_self_eq_zero

end

end QIModel
