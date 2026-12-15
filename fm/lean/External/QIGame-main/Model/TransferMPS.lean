import Model.Transfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Matrix Product State World, stated for complex matrices

The game defines word products, powers, finite sums and sums over configurations by its own
recursions. This file identifies each of them, in the matrix model, with Mathlib's:

* the word product of `w` with `(w.map A).prod`;
* the game's power with Mathlib's `A ^ n`;
* the game's `∑ s, f s` with Mathlib's `∑ s : Fin d, f s`;
* the sum over configurations of `n` sites with `∑ c : Fin n → Fin d, f (List.ofFn c)`.

The levels are then restated in Mathlib's terms and proved from the transferred theorems.
-/

open Matrix BigOperators

namespace QIModel

noncomputable section

variable {d D k : ℕ}

/-- The word product in the matrix model, as a term of Mathlib's matrix type. -/
abbrev wprodM (A : Fin d → M D) (w : List (Fin d)) : M D := T.QI.wprod matrixModel A w

theorem wprodM_eq (A : Fin d → M D) (w : List (Fin d)) : wprodM A w = (w.map A).prod := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    show A s * wprodM A w = _
    rw [ih, List.map_cons, List.prod_cons]

/-- The game's power in the matrix model is Mathlib's. -/
abbrev mpowM (A : M k) (n : ℕ) : M k := T.QI.mpow matrixModel A n

theorem mpow_eq (A : M k) (n : ℕ) : mpowM A n = A ^ n := by
  induction n with
  | zero => exact (pow_zero A).symm
  | succ n ih =>
    show A * mpowM A n = _
    rw [ih, pow_succ']

/-- The game's finite sum, for matrices, is Mathlib's. -/
theorem finSum_mat (f : Fin d → M k) :
    @QI.finSum (M k) (addGroup (M k)) d f = ∑ s, f s := by
  induction d with
  | zero => simp [QI.finSum]
  | succ d ih =>
    show f 0 + @QI.finSum (M k) (addGroup (M k)) d (fun i => f i.succ) = _
    rw [ih, Fin.sum_univ_succ]

/-- The game's finite sum, for numbers, is Mathlib's. -/
theorem finSum_num (f : Fin d → ℂ) :
    @QI.finSum ℂ (addGroup ℂ) d f = ∑ s, f s := by
  induction d with
  | zero => simp [QI.finSum]
  | succ d ih =>
    show f 0 + @QI.finSum ℂ (addGroup ℂ) d (fun i => f i.succ) = _
    rw [ih, Fin.sum_univ_succ]

/-- The game's sum over configurations, for matrices, is Mathlib's sum over all maps from
the `n` sites to the `d` values of the physical index. -/
theorem wsum_mat (n : ℕ) (f : List (Fin d) → M k) :
    @QI.wsum (M k) (addGroup (M k)) d n f = ∑ c : Fin n → Fin d, f (List.ofFn c) := by
  induction n generalizing f with
  | zero => simp [QI.wsum]
  | succ n ih =>
    show @QI.finSum (M k) (addGroup (M k)) d
      (fun s => @QI.wsum (M k) (addGroup (M k)) d n fun w => f (s :: w)) = _
    rw [finSum_mat]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, List.ofFn_succ]

/-- The same for sums of numbers. -/
theorem wsum_num (n : ℕ) (f : List (Fin d) → ℂ) :
    @QI.wsum ℂ (addGroup ℂ) d n f = ∑ c : Fin n → Fin d, f (List.ofFn c) := by
  induction n generalizing f with
  | zero => simp [QI.wsum]
  | succ n ih =>
    show @QI.finSum ℂ (addGroup ℂ) d
      (fun s => @QI.wsum ℂ (addGroup ℂ) d n fun w => f (s :: w)) = _
    rw [finSum_num]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, List.ofFn_succ]

/-! ## The levels -/

namespace Levels

theorem induction1 (A : Fin d → M D) (s t : Fin d) : ([s, t].map A).prod = A s * A t := by
  have h := T.QI.MyGame.Induction.level1 matrixModel A s t
  rw [show T.QI.wprod matrixModel A [s, t] = wprodM A [s, t] from rfl, wprodM_eq] at h
  exact h

theorem wprod_append (A : Fin d → M D) (u v : List (Fin d)) :
    ((u ++ v).map A).prod = (u.map A).prod * (v.map A).prod := by
  have h := T.QI.wprod_append matrixModel A u v
  rw [← wprodM_eq, ← wprodM_eq, ← wprodM_eq]
  exact h

/-! ### Logic World -/

theorem logic1 (A : M 2) (h : A * (H * X * H) = H * X * H * A) : A * Z = Z * A :=
  T.QI.MyGame.Logic.level1 matrixModel A h
theorem X_cancel (A B : M 2) (h : X * A = X * B) : A = B := T.QI.X_cancel matrixModel A B h
theorem comm_sq (A B : M 2) : A * B = B * A → A * (B * B) = B * B * A :=
  T.QI.comm_sq matrixModel A B
theorem comm_of_conj (A : M 2) (h : X * A * X = A) : X * A = A * X :=
  T.QI.comm_of_conj matrixModel A h
theorem logic5 (C : M 2) (h : ∀ A : M 2, C * A = A * C) : H * C * H = C :=
  T.QI.MyGame.Logic.level5 matrixModel C h
theorem logic6 : ∀ ψ : V 2, X *ᵥ (X *ᵥ ψ) = ψ := T.QI.MyGame.Logic.level6 matrixModel
theorem H_swap : H * X * H = Z ∧ H * Z * H = X := T.QI.H_swap matrixModel
theorem inv_mul {n : ℕ} (A B : M n) (h : A * A = 1 ∧ B * B = 1) :
    B * A * (A * B) = 1 ∧ A * B * (B * A) = 1 :=
  T.QI.inv_mul matrixModel A B h
/-- The object defined in the level `invXZ`, in the matrix model. -/
def invXZM : @QI.Inverse (M 2) (ring (M 2)) (X * Z) := T.QI.invXZ matrixModel

/-- It is `Z * X`, and it is an inverse of `X * Z` on both sides. -/
theorem invXZ_inv : @QI.Inverse.inv (M 2) (ring (M 2)) (X * Z) invXZM = Z * X := rfl
theorem invXZ_left : Z * X * (X * Z) = 1 :=
  @QI.Inverse.left (M 2) (ring (M 2)) (X * Z) invXZM
theorem invXZ_right : X * Z * (Z * X) = 1 :=
  @QI.Inverse.right (M 2) (ring (M 2)) (X * Z) invXZM
theorem syndrome {n : ℕ} : ∀ S F : M n, S * F = -(F * S) →
    ∀ ψ : V n, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = -(F *ᵥ ψ) := T.QI.syndrome matrixModel

/-! ### Induction World -/

theorem pow_add (A : M k) (m n : ℕ) : A ^ (m + n) = A ^ m * A ^ n := by
  have h : mpowM A (m + n) = mpowM A m * mpowM A n := T.QI.pow_add matrixModel A m n
  rw [mpow_eq, mpow_eq, mpow_eq] at h
  exact h


theorem induction4 (A : Fin d → M D) (N : M D) :
    Matrix.trace (∑ s, A s * N) = Matrix.trace (N * ∑ s, A s) := by
  rw [← finSum_mat, ← finSum_mat]
  exact T.QI.MyGame.Induction.level4 matrixModel A N

theorem sum_cyclic (A B : Fin d → M D) (N : M D) :
    Matrix.trace (∑ s, A s * N * B s) = Matrix.trace ((∑ s, B s * A s) * N) := by
  rw [← finSum_mat, ← finSum_mat]
  exact T.QI.sum_cyclic matrixModel A B N

/-! ### Quantum Circuit World -/

/-- The controlled-NOT gate as a complex 4 × 4 matrix, the first qubit being the control. -/
def CNOT : M (2 * 2) := kron P0 1 + kron P1 X

theorem CNOT_ket0 (v : V 2) : CNOT *ᵥ kprod ket0 v = kprod ket0 v := T.QI.CNOT_ket0 matrixModel v
theorem CNOT_ket1 (v : V 2) : CNOT *ᵥ kprod ket1 v = kprod ket1 (X *ᵥ v) :=
  T.QI.CNOT_ket1 matrixModel v
theorem CNOT_sq : CNOT * CNOT = 1 := T.QI.CNOT_sq matrixModel
theorem CNOT_X : CNOT * kron X 1 = kron X X * CNOT := T.QI.CNOT_X matrixModel
theorem bell_undo : kron H 1 * CNOT * (CNOT * kron H 1) = 1 ∧
    CNOT * kron H 1 * (kron H 1 * CNOT) = 1 := T.QI.bell_undo matrixModel
theorem H_ket0 : H *ᵥ ket0 = c • (ket0 + ket1) := T.QI.H_ket0 matrixModel
theorem bell_prep : CNOT *ᵥ (kron H 1 *ᵥ kprod ket0 ket0) = Phi := T.QI.bell_prep matrixModel

/-- The object defined in the level `bellInv`, in the matrix model. -/
def bellInvM : @QI.Inverse (M (2 * 2)) (ring (M (2 * 2))) (CNOT * kron H 1) :=
  T.QI.bellInv matrixModel

/-- It is the circuit in the opposite order, and it is an inverse on both sides. -/
theorem bellInv_inv :
    @QI.Inverse.inv (M (2 * 2)) (ring (M (2 * 2))) (CNOT * kron H 1) bellInvM = kron H 1 * CNOT :=
  rfl
theorem bellInv_left : kron H 1 * CNOT * (CNOT * kron H 1) = 1 :=
  @QI.Inverse.left (M (2 * 2)) (ring (M (2 * 2))) (CNOT * kron H 1) bellInvM
theorem bellInv_right : CNOT * kron H 1 * (kron H 1 * CNOT) = 1 :=
  @QI.Inverse.right (M (2 * 2)) (ring (M (2 * 2))) (CNOT * kron H 1) bellInvM

theorem decode_X : kron H 1 * CNOT * kron X 1 * CNOT * kron H 1 = kron Z X :=
  T.QI.decode_X matrixModel
theorem dense : (kron H 1 * CNOT) *ᵥ Phi = kprod ket0 ket0 ∧
    (kron H 1 * CNOT) *ᵥ (kron X 1 *ᵥ Phi) = kprod ket0 ket1 := T.QI.dense matrixModel

/-- In entries: the controlled-NOT exchanges the last two basis states. -/
theorem CNOT_entries : CNOT = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [CNOT, kron_apply, P0, P1, X, finProdFinEquiv, Fin.divNat, Fin.modNat, Matrix.one_apply]

/-! ### Stabilizer Code World -/

/-- The two checks of the three-qubit code, the error and the logical operator, as complex
8 × 8 matrices. -/
def S1 : M (2 * 2 * 2) := kron (kron Z Z) (1 : M 2)
def S2 : M (2 * 2 * 2) := kron (kron (1 : M 2) Z) Z
def X1 : M (2 * 2 * 2) := kron (kron X (1 : M 2)) (1 : M 2)
def XXX : M (2 * 2 * 2) := kron (kron X X) X
def k000 : V (2 * 2 * 2) := kprod (kprod ket0 ket0) ket0
def k111 : V (2 * 2 * 2) := kprod (kprod ket1 ket1) ket1

theorem ZZI_comm_IZZ : S1 * S2 = S2 * S1 := T.QI.ZZI_comm_IZZ matrixModel
theorem code_states : S1 *ᵥ k000 = k000 ∧ S1 *ᵥ k111 = k111 := T.QI.code_states matrixModel
theorem fixed_add {n : ℕ} (S : M n) (ψ φ : V n) (a b : ℂ) (hψ : S *ᵥ ψ = ψ) (hφ : S *ᵥ φ = φ) :
    S *ᵥ (a • ψ + b • φ) = a • ψ + b • φ := T.QI.fixed_add matrixModel S ψ φ a b hψ hφ
theorem ZZI_anti_X1 : S1 * X1 = -(X1 * S1) := T.QI.ZZI_anti_X1 matrixModel
theorem IZZ_comm_X1 : S2 * X1 = X1 * S2 := T.QI.IZZ_comm_X1 matrixModel
theorem comm_fixed {n : ℕ} : ∀ S F : M n, S * F = F * S →
    ∀ ψ : V n, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = F *ᵥ ψ := T.QI.comm_fixed matrixModel
theorem syndrome_X1 : ∀ ψ : V (2 * 2 * 2), S1 *ᵥ ψ = ψ → S2 *ᵥ ψ = ψ →
    S1 *ᵥ (X1 *ᵥ ψ) = -(X1 *ᵥ ψ) ∧ S2 *ᵥ (X1 *ᵥ ψ) = X1 *ᵥ ψ := T.QI.syndrome_X1 matrixModel
theorem recover (ψ : V (2 * 2 * 2)) : X1 *ᵥ (X1 *ᵥ ψ) = ψ := T.QI.recover matrixModel ψ
theorem XXX_comm : XXX * S1 = S1 * XXX ∧ XXX * S2 = S2 * XXX := T.QI.XXX_comm matrixModel
theorem logicalX : ∃ L : M (2 * 2 * 2),
    L * S1 = S1 * L ∧ L * S2 = S2 * L ∧ L *ᵥ k000 = k111 ∧ L *ᵥ k111 = k000 :=
  T.QI.logicalX matrixModel

/-! ### Quantum Channel World -/

/-- Dephasing of a qubit as a map on complex 2 × 2 matrices. -/
def dephase (ρ : M 2) : M 2 := P0 * ρ * P0 + P1 * ρ * P1

theorem unitary_trace {n : ℕ} (U ρ : M n) (h : Uᴴ * U = 1) :
    Matrix.trace (U * ρ * Uᴴ) = Matrix.trace ρ := T.QI.unitary_trace matrixModel U ρ h
theorem kraus_trace {n : ℕ} (K L ρ : M n) (h : Kᴴ * K + Lᴴ * L = 1) :
    Matrix.trace (K * ρ * Kᴴ + L * ρ * Lᴴ) = Matrix.trace ρ :=
  T.QI.kraus_trace matrixModel K L ρ h
theorem dephase_kraus : ∃ K L : M 2, Kᴴ * K + Lᴴ * L = 1 ∧
    ∀ ρ : M 2, K * ρ * Kᴴ + L * ρ * Lᴴ = dephase ρ := T.QI.dephase_kraus matrixModel
theorem dephase_trace (ρ : M 2) : Matrix.trace (dephase ρ) = Matrix.trace ρ :=
  T.QI.dephase_trace matrixModel ρ
theorem dephase_acts : dephase X = 0 ∧ dephase P0 = P0 := T.QI.dephase_acts matrixModel
theorem ptrace_prod {m n : ℕ} (ρ : M m) (σ : M n) (h : Matrix.trace σ = 1) :
    ptrace (kron ρ σ) = ρ := T.QI.ptrace_prod matrixModel ρ σ h
theorem CNOT_adjoint : CNOTᴴ = CNOT := T.QI.CNOT_adjoint matrixModel
theorem CNOT_env (ρ : M 2) :
    CNOT * kron ρ P0 = kron (P0 * ρ) P0 + kron (P1 * ρ) (P1 * X) := T.QI.CNOT_env matrixModel ρ
theorem joint (ρ : M 2) : CNOT * kron ρ P0 * CNOT =
    kron (P0 * ρ * P0) P0 + kron (P0 * ρ * P1) (P0 * X)
      + (kron (P1 * ρ * P0) (P1 * X) + kron (P1 * ρ * P1) P1) := T.QI.joint matrixModel ρ
theorem dilation : ∃ σ : M 2, σᴴ = σ ∧ σ * σ = σ ∧ Matrix.trace σ = 1 ∧
    ∀ ρ : M 2, ptrace (CNOT * kron ρ σ * CNOTᴴ) = dephase ρ := T.QI.dilation matrixModel

/-! ### Registers of any number of qubits (Induction World, Repetition Code World)

The register objects are the game's own recursive definitions, read in the matrix model. -/

/-- `A` on each of `n + 1` sites, as a complex matrix. -/
abbrev tpowM {k : ℕ} (A : M k) (n : ℕ) : M (QI.cdim k n) := T.QI.tpow matrixModel A n
/-- The product vector with `v` on each of `n + 1` sites. -/
abbrev kpowM {k : ℕ} (v : V k) (n : ℕ) : V (QI.cdim k n) := T.QI.kpow matrixModel v n
/-- `A` on site `i` of `n + 1` sites, the identity elsewhere; the identity for `i > n`. -/
abbrev siteM {k : ℕ} (n i : ℕ) (A : M k) : M (QI.cdim k n) := T.QI.site matrixModel n i A
/-- The GHZ vector of `n + 1` qubits. -/
abbrev ghzM (n : ℕ) : V (QI.cdim 2 n) := T.QI.ghzState matrixModel n

theorem tpow_mul {k : ℕ} (A B : M k) (n : ℕ) : tpowM A n * tpowM B n = tpowM (A * B) n :=
  T.QI.tpow_mul matrixModel A B n
theorem tpow_sq {k : ℕ} (A : M k) (h : A * A = 1) (n : ℕ) : tpowM A n * tpowM A n = 1 :=
  T.QI.tpow_sq matrixModel A h n

/-- The object defined in the level `flipInv`, in the matrix model. -/
def flipInvM (n : ℕ) : @QI.Inverse (M (QI.cdim 2 n)) (ring (M (QI.cdim 2 n))) (tpowM X n) :=
  T.QI.flipInv matrixModel n

/-- It is the flip itself, and it is an inverse on both sides. -/
theorem flipInv_inv (n : ℕ) :
    @QI.Inverse.inv (M (QI.cdim 2 n)) (ring (M (QI.cdim 2 n))) (tpowM X n) (flipInvM n) = tpowM X n :=
  rfl
theorem flipInv_left (n : ℕ) : tpowM X n * tpowM X n = 1 :=
  @QI.Inverse.left (M (QI.cdim 2 n)) (ring (M (QI.cdim 2 n))) (tpowM X n) (flipInvM n)

theorem tpow_mulVec {k : ℕ} (A : M k) (v : V k) (n : ℕ) : tpowM A n *ᵥ kpowM v n = kpowM (A *ᵥ v) n :=
  T.QI.tpow_mulVec matrixModel A v n
theorem X_all_GHZ (n : ℕ) : tpowM X n *ᵥ ghzM n = ghzM n := T.QI.X_all_GHZ matrixModel n
theorem site_sq (n i : ℕ) : siteM n i X * siteM n i X = 1 := T.QI.site_sq matrixModel n i
theorem far_comm {n i j : ℕ} (h : i ≠ j) : siteM n i X * siteM n j Z = siteM n j Z * siteM n i X :=
  T.QI.far_comm matrixModel h
theorem same_anti {n i : ℕ} (h : i ≤ n) : siteM n i X * siteM n i Z = -(siteM n i Z * siteM n i X) :=
  T.QI.same_anti matrixModel h
theorem check_anti {n i : ℕ} (h : i + 1 ≤ n) :
    siteM n i Z * siteM n (i + 1) Z * siteM n i X = -(siteM n i X * (siteM n i Z * siteM n (i + 1) Z)) :=
  T.QI.check_anti matrixModel h
theorem Z_site_zeros {n i : ℕ} : siteM n i Z *ᵥ kpowM ket0 n = kpowM ket0 n :=
  T.QI.Z_site_zeros matrixModel
theorem Z_site_ones {n i : ℕ} (h : i ≤ n) : siteM n i Z *ᵥ kpowM ket1 n = -kpowM ket1 n :=
  T.QI.Z_site_ones matrixModel h
theorem syndrome_n {n i : ℕ} (h : i + 1 ≤ n) (ψ : V (QI.cdim 2 n))
    (hψ : (siteM n i Z * siteM n (i + 1) Z) *ᵥ ψ = ψ) :
    (siteM n i Z * siteM n (i + 1) Z) *ᵥ (siteM n i X *ᵥ ψ) = -(siteM n i X *ᵥ ψ) :=
  T.QI.syndrome_n matrixModel h ψ hψ
theorem check_GHZ {n i : ℕ} (h : i + 1 ≤ n) : (siteM n i Z * siteM n (i + 1) Z) *ᵥ ghzM n = ghzM n :=
  T.QI.check_GHZ matrixModel h
theorem X_all_comm_check {n i : ℕ} (h : i + 1 ≤ n) :
    tpowM X n * (siteM n i Z * siteM n (i + 1) Z) = siteM n i Z * siteM n (i + 1) Z * tpowM X n :=
  T.QI.X_all_comm_check matrixModel h
theorem logical_X_n (n : ℕ) : ∃ L : M (QI.cdim 2 n), L * L = 1
    ∧ (∀ i, i + 1 ≤ n → L * (siteM n i Z * siteM n (i + 1) Z) = siteM n i Z * siteM n (i + 1) Z * L)
    ∧ L *ᵥ kpowM ket0 n = kpowM ket1 n ∧ L *ᵥ kpowM ket1 n = kpowM ket0 n :=
  T.QI.logical_X_n matrixModel n

/-! ### Measurement World -/

/-- The state `|+⟩` as a complex vector. -/
def ketp : V 2 := c • (ket0 + ket1)

theorem basis_orth : braket ket0 (X *ᵥ ket0) = 0 := T.QI.basis_orth matrixModel
theorem unitary_inner {n : ℕ} (U : M n) (u v : V n) (h : Uᴴ * U = 1) :
    braket (U *ᵥ u) (U *ᵥ v) = braket u v := T.QI.unitary_inner matrixModel U u v h
theorem ketp_norm : braket ketp ketp = 1 := T.QI.ketp_norm matrixModel
theorem super_norm {n : ℕ} (u v : V n) (hu : braket u u = 1) (hv : braket v v = 1)
    (huv : braket u v = 0) (hvu : braket v u = 0) : braket (c • (u + v)) (c • (u + v)) = 1 :=
  T.QI.super_norm matrixModel u v hu hv huv hvu
theorem two_outcomes {n : ℕ} (P Q : M n) (ψ : V n) (h : P + Q = 1) :
    (Pᴴ = P → P * P = P → braket (P *ᵥ ψ) (P *ᵥ ψ) = braket ψ (P *ᵥ ψ))
      ∧ braket ψ (P *ᵥ ψ) + braket ψ (Q *ᵥ ψ) = braket ψ ψ :=
  T.QI.two_outcomes matrixModel P Q ψ h
theorem born_half : braket ketp (P0 *ᵥ ketp) = c * c := T.QI.born_half matrixModel
theorem eigen_orth {n : ℕ} {S : M n} {ψ φ : V n} (hS : Sᴴ = S) (hψ : S *ᵥ ψ = ψ)
    (hφ : S *ᵥ φ = -φ) : braket ψ φ = 0 := T.QI.eigen_orth matrixModel hS hψ hφ
theorem error_orth {n : ℕ} {S F : M n} {ψ : V n} (hS : Sᴴ = S) (hSF : S * F = -(F * S))
    (hψ : S *ᵥ ψ = ψ) : braket ψ (F *ᵥ ψ) = 0 := T.QI.error_orth matrixModel hS hSF hψ
theorem Phi_norm : braket Phi Phi = 1 := T.QI.Phi_norm matrixModel
theorem bell_correlation : braket Phi (kron X 1 *ᵥ Phi) = 0 ∧ braket Phi (kron X X *ᵥ Phi) = 1 :=
  T.QI.bell_correlation matrixModel

/-! ### Probability World

The order is Mathlib's order on the complex numbers: `0 ≤ z` when `z` is real and not
negative. -/

section Probability
open scoped ComplexOrder

theorem c_ne_zero : c ≠ 0 := T.QI.c_ne_zero matrixModel
theorem ne_zero_of_norm {n : ℕ} (ψ : V n) (h : braket ψ ψ = 1) : ψ ≠ 0 :=
  T.QI.ne_zero_of_norm matrixModel ψ h
theorem ket0_ne_ket1 : ket0 ≠ ket1 := T.QI.ket0_ne_ket1 matrixModel
theorem error_changes {n : ℕ} {S F : M n} {ψ : V n} (hS : Sᴴ = S) (hSF : S * F = -(F * S))
    (hψ : S *ᵥ ψ = ψ) (hn : braket ψ ψ = 1) : F *ᵥ ψ ≠ ψ :=
  T.QI.error_changes matrixModel hS hSF hψ hn
theorem expect_real {n : ℕ} (A : M n) (ψ : V n) (hA : Aᴴ = A) :
    starRingEnd ℂ (braket ψ (A *ᵥ ψ)) = braket ψ (A *ᵥ ψ) := T.QI.expect_real matrixModel A ψ hA
theorem mixture_nonneg (a b p q : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ a * p + b * q := T.QI.mixture_nonneg matrixModel a b p q ha hb hp hq
theorem prob_nonneg {n : ℕ} {P : M n} (ψ : V n) (hP : Pᴴ = P) (hPP : P * P = P) :
    0 ≤ braket ψ (P *ᵥ ψ) := T.QI.prob_nonneg matrixModel ψ hP hPP
theorem prob_le_one {n : ℕ} {P Q : M n} (ψ : V n) (h : P + Q = 1) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hn : braket ψ ψ = 1) : braket ψ (P *ᵥ ψ) ≤ 1 :=
  T.QI.prob_le_one matrixModel ψ h hQ hQQ hn
theorem certain_outcome {n : ℕ} {P Q : M n} (ψ : V n) (h : P + Q = 1) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hq : braket ψ (Q *ᵥ ψ) = 0) : P *ᵥ ψ = ψ :=
  T.QI.certain_outcome matrixModel ψ h hQ hQQ hq
theorem X_Z_not_comm : X * Z ≠ Z * X := T.QI.X_Z_not_comm matrixModel

end Probability

/-! ### Matrix Product State World -/

theorem amp_rotate (A : Fin d → M D) (s : Fin d) (w : List (Fin d)) :
    Matrix.trace (((s :: w).map A).prod) = Matrix.trace (((w ++ [s]).map A).prod) := by
  rw [← wprodM_eq, ← wprodM_eq]
  exact T.QI.amp_rotate matrixModel A s w

theorem gauge_wprod (A B : Fin d → M D) (S S' : M D) (h1 : S * S' = 1) (h2 : S' * S = 1)
    (hB : ∀ s, B s = S * A s * S') (w : List (Fin d)) :
    (w.map B).prod = S * (w.map A).prod * S' := by
  rw [← wprodM_eq, ← wprodM_eq]
  exact T.QI.gauge_wprod matrixModel A B S S' h1 h2 hB w

theorem gauge_amp (A B : Fin d → M D) (S S' : M D) (h1 : S * S' = 1) (h2 : S' * S = 1)
    (hB : ∀ s, B s = S * A s * S') (w : List (Fin d)) :
    Matrix.trace ((w.map B).prod) = Matrix.trace ((w.map A).prod) := by
  rw [← wprodM_eq, ← wprodM_eq]
  exact T.QI.gauge_amp matrixModel A B S S' h1 h2 hB w

/-- The GHZ tensor as matrices. -/
def ghz : Fin 2 → M 2 := fun s => if s = 0 then P0 else P1

theorem wprod_idem (A : Fin d → M D) (s : Fin d) (h : A s * A s = A s) (n : ℕ) :
    ((List.replicate (n + 1) s).map A).prod = A s := by
  rw [← wprodM_eq]
  exact T.QI.wprod_idem matrixModel A s h n

theorem ghz_amp (n : ℕ) (w : List (Fin 2)) :
    Matrix.trace (((List.replicate (n + 1) 0).map ghz).prod) = 1
      ∧ Matrix.trace (((0 :: 1 :: w).map ghz).prod) = 0 := by
  rw [← wprodM_eq, ← wprodM_eq]
  exact T.QI.ghz_amp matrixModel n w

theorem canonical (A : Fin d → M D) (h : ∑ s, (A s)ᴴ * A s = 1) (X : M D) :
    Matrix.trace (∑ s, A s * X * (A s)ᴴ) = Matrix.trace X := by
  rw [← finSum_mat] at h ⊢
  exact T.QI.canonical matrixModel A h X

theorem prob_eq (A : Fin d → M D) (w : List (Fin d)) :
    Matrix.trace ((w.map A).prod) * starRingEnd ℂ (Matrix.trace ((w.map A).prod)) =
      Matrix.trace (kron ((w.map A).prod) (conjMat ((w.map A).prod))) := by
  rw [← wprodM_eq]
  exact T.QI.prob_eq matrixModel A w

theorem dbl_cons (A : Fin d → M D) (s : Fin d) (w : List (Fin d)) :
    kron (((s :: w).map A).prod) (conjMat (((s :: w).map A).prod)) =
      kron (A s) (conjMat (A s)) * kron ((w.map A).prod) (conjMat ((w.map A).prod)) := by
  rw [← wprodM_eq, ← wprodM_eq]
  exact T.QI.dbl_cons matrixModel A s w

theorem dbl_sum (A : Fin d → M D) (n : ℕ) :
    ∑ c : Fin n → Fin d,
        kron (((List.ofFn c).map A).prod) (conjMat (((List.ofFn c).map A).prod)) =
      (∑ s, kron (A s) (conjMat (A s))) ^ n := by
  have h : @QI.wsum (M (D * D)) (addGroup (M (D * D))) d n
        (fun w => kron (wprodM A w) (conjMat (wprodM A w))) =
      mpowM (@QI.finSum (M (D * D)) (addGroup (M (D * D))) d
        (fun s => kron (A s) (conjMat (A s)))) n :=
    T.QI.dbl_sum matrixModel A n
  rw [wsum_mat, mpow_eq, finSum_mat] at h
  simpa only [wprodM_eq] using h

/-- The closing theorem of Matrix Product State World: the sum over all configurations of
`n` sites of `|tr (A^{s₁} ⋯ A^{sₙ})|²` is the trace of the `n`-th power of the transfer
matrix `Σ_s A^s ⊗ conj (A^s)`. -/
theorem norm_sq (A : Fin d → M D) (n : ℕ) :
    ∑ c : Fin n → Fin d, Matrix.trace (((List.ofFn c).map A).prod) *
        starRingEnd ℂ (Matrix.trace (((List.ofFn c).map A).prod)) =
      Matrix.trace ((∑ s, kron (A s) (conjMat (A s))) ^ n) := by
  have h : @QI.wsum ℂ (addGroup ℂ) d n
        (fun w => Matrix.trace (wprodM A w) * starRingEnd ℂ (Matrix.trace (wprodM A w))) =
      Matrix.trace (mpowM (@QI.finSum (M (D * D)) (addGroup (M (D * D))) d
        (fun s => kron (A s) (conjMat (A s)))) n) :=
    T.QI.norm_sq matrixModel A n
  rw [wsum_num, mpow_eq, finSum_mat] at h
  simpa only [wprodM_eq] using h

/-! ### Matrix Product State World II: the vector of the state

The vector of a matrix product state with a boundary matrix is the game's own recursive
definition, read in the matrix model. The two theorems after it state the game's recursion
with Mathlib's operations. They determine the vector for every number of qubits; they do
not prove separately that it is the sum over configurations with the coefficients
`trace (B * A s₀ * ⋯ * A sₙ)`. -/

/-- The vector of the matrix product state of `A` on `n + 1` qubits with boundary matrix `B`. -/
abbrev mpsVecM (A : Fin 2 → M D) (n : ℕ) (B : M D) : V (QI.cdim 2 n) :=
  T.QI.mpsVec matrixModel A n B

/-- The basis vector with the label `s`, as a complex vector. -/
abbrev bketM (s : Fin 2) : V 2 := T.QI.bket matrixModel s

theorem bket_zero : bketM 0 = ket0 := rfl
theorem bket_one : bketM 1 = ket1 := rfl

theorem mpsVec_zero (A : Fin 2 → M D) (B : M D) :
    mpsVecM A 0 B = Matrix.trace (B * A 0) • ket0 + Matrix.trace (B * A 1) • ket1 := by
  have h := @QI.sum_two (V 2) (addGroup (V 2)) (fun s => Matrix.trace (B * A s) • bketM s)
  rw [bket_zero, bket_one] at h
  exact (T.QI.mpsVec_zero matrixModel A B).trans h
theorem mpsVec_succ (A : Fin 2 → M D) (n : ℕ) (B : M D) :
    mpsVecM A (n + 1) B =
      kprod (mpsVecM A n (A 0 * B)) ket0 + kprod (mpsVecM A n (A 1 * B)) ket1 := by
  have h := @QI.sum_two (V (QI.cdim 2 n * 2)) (addGroup (V (QI.cdim 2 n * 2)))
    (fun s => kprod (mpsVecM A n (A s * B)) (bketM s))
  rw [bket_zero, bket_one] at h
  exact (T.QI.mpsVec_succ matrixModel A n B).trans h

theorem ghz_one_site (B : M 2) :
    mpsVecM ghz 0 B = Matrix.trace (B * P0) • ket0 + Matrix.trace (B * P1) • ket1 :=
  T.QI.ghz_one_site matrixModel B
theorem trace_same {n : ℕ} {P : M n} (h : P * P = P) (B : M n) :
    Matrix.trace (P * B * P) = Matrix.trace (B * P) := T.QI.trace_same matrixModel h B
theorem trace_diff {n : ℕ} {P Q : M n} (h : Q * P = 0) (B : M n) :
    Matrix.trace (P * B * Q) = 0 := T.QI.trace_diff matrixModel h B
theorem ghz_step (n : ℕ) (B : M 2) :
    mpsVecM ghz (n + 1) B =
      kprod (mpsVecM ghz n (P0 * B)) ket0 + kprod (mpsVecM ghz n (P1 * B)) ket1 :=
  T.QI.ghz_step matrixModel n B
theorem ghz_vec_boundary (n : ℕ) : ∀ B : M 2,
    mpsVecM ghz n B =
      Matrix.trace (B * P0) • kpowM ket0 n + Matrix.trace (B * P1) • kpowM ket1 n :=
  T.QI.ghz_vec_boundary matrixModel n
theorem ghz_vec (n : ℕ) : mpsVecM ghz n 1 = kpowM ket0 n + kpowM ket1 n :=
  T.QI.ghz_vec matrixModel n
theorem ghz_mps (n : ℕ) :
    ghzM n = c • mpsVecM ghz n 1 ∧ tpowM X n *ᵥ mpsVecM ghz n 1 = mpsVecM ghz n 1 :=
  T.QI.ghz_mps matrixModel n

end Levels

end

end QIModel

open Lean Elab Command in
/-- Check that every theorem of `QIModel.Levels` uses only Lean's three standard axioms. -/
elab "check_level_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, info) in env.constants.map₂.toList ++ env.constants.map₁.toList do
    if (`QIModel.Levels).isPrefixOf c && (info matches .thmInfo _) && !c.isInternal then
      let ax ← Lean.collectAxioms c
      for a in ax do
        unless allowed.contains a do
          throwError "{c} uses the axiom {a}"
      n := n + 1
  -- the proof that a model exists must not use the postulate that one exists
  for a in (← Lean.collectAxioms ``QIModel.matrixModel) do
    unless allowed.contains a do
      throwError "matrixModel uses the axiom {a}"
  logInfo m!"{n} level theorems for complex matrices, and the matrix model itself; axioms used: only propext, Classical.choice, Quot.sound"

check_level_axioms
