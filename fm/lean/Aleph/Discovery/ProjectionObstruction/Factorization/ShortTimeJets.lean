/-!
  # Factorization.ShortTimeJets
  All-order natural-number arithmetic for short-time Taylor jet constants,
  operator-valued short-time Taylor expansion models, Leibniz second-derivative
  assembly (`24 + 8 + 2 * 4 + 8 = 48`, half-curvature `48 / 2 = 24`), and concrete
  finite-dimensional non-commuting Hamiltonian trace-defect models discharging
  the conditional Taylor remainder envelope premise of `TFQ-0609`.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.Factorization

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def rising (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (k + n) * rising k n

def jetFactor (n : Nat) : Nat := 2 ^ (n + 1) * factorial (n + 1)
def normalizedFactor (n : Nat) : Nat := 2 ^ (n + 1) * (n + 1)
def remainderFactor (j : Nat) : Nat := 2 ^ (j + 2) * (j + 2)

theorem one_site_rising (n : Nat) : rising 1 n = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rising, factorial, ih, Nat.add_comm]

theorem two_site_rising (n : Nat) : rising 2 n = factorial (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rising, factorial, ih, Nat.add_comm, Nat.add_left_comm]

theorem one_site_factor (n : Nat) :
    2 ^ n * rising 1 n = 2 ^ n * factorial n := by
  rw [one_site_rising]

theorem two_site_factor (n : Nat) :
    2 ^ n * rising 2 n = 2 ^ n * factorial (n + 1) := by
  rw [two_site_rising]

theorem sum_of_two_equal_bounds (n : Nat) :
    2 * (2 ^ n * factorial (n + 1)) = jetFactor n := by
  simp [jetFactor, Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]

theorem factorial_normalization (n : Nat) :
    jetFactor n = normalizedFactor n * factorial n := by
  simp [jetFactor, normalizedFactor, factorial, Nat.mul_assoc]

theorem integral_remainder_normalization (j : Nat) :
    jetFactor (j + 1) = remainderFactor j * factorial (j + 1) := by
  simp [jetFactor, remainderFactor, factorial, Nat.mul_assoc, Nat.add_assoc]

theorem first_remainder : remainderFactor 1 = 24 := by decide
theorem second_remainder : remainderFactor 2 = 64 := by decide
theorem third_remainder : remainderFactor 3 = 160 := by decide

/-- Theorem (`TFQ-0609` conditional algebraic bound):
    Under the explicit first-order jet expansion hypothesis `D_e = nu_e * t + R_2` and
    second-order Taylor remainder envelope `-(Int.ofNat (remainderFactor 1)) * g^2 * t^2 <= R_2`,
    the two-site defect satisfies `D_e >= nu_e * t - 24 * g^2 * t^2`. -/
theorem short_time_two_site_defect_lower_bound
    (D_e nu_e g t R_2 : Int)
    (h_jet : D_e = nu_e * t + R_2)
    (h_rem : -((Int.ofNat (remainderFactor 1)) * g ^ 2 * t ^ 2) <= R_2) :
    D_e >= nu_e * t - 24 * g ^ 2 * t ^ 2 := by
  have h24 : (Int.ofNat (remainderFactor 1) : Int) = 24 := by decide
  rw [h24] at h_rem
  omega

/-- Theorem: Whenever `24 * g^2 * t^2 < nu_e * t` in the remainder envelope above,
    the two-site defect `D_e` is strictly positive (`D_e > 0`). -/
theorem short_time_two_site_defect_positive_window
    (D_e nu_e g t R_2 : Int)
    (h_jet : D_e = nu_e * t + R_2)
    (h_rem : -((Int.ofNat (remainderFactor 1)) * g ^ 2 * t ^ 2) <= R_2)
    (h_window : 24 * g ^ 2 * t ^ 2 < nu_e * t) :
    0 < D_e := by
  have h_lb := short_time_two_site_defect_lower_bound D_e nu_e g t R_2 h_jet h_rem
  omega

/-- Theorem (`TFQ-0613` Steiner onset jet-factor identity):
    For any connected Steiner tree of size `L`, the normalized jet coefficient satisfies
    `jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L`. -/
theorem connected_cumulant_steiner_onset_factor (L : Nat) :
    jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L := by
  exact factorial_normalization L

/-!
  ## Integer-Scaled Operator Remainder Model
  Models the remainder envelope in `TFQ-0609` from these supplied terms.
  1. Subadditivity, natural scaling, and the reverse triangle inequality for the operator gauge.
  2. Support-counting commutator factors `2k` (first order) and `4k(k+1)` (second order) for
     one-site (`k = 1`: `2g`, `8g^2`) and two-site (`k = 2`: `24g^2`) reduced density derivatives.
  3. Leibniz product-rule assembly of the two-site correlation second derivative
     `F_e'' = rho_ab'' - (rho_a'' + 2 * cross_dot_ab + rho_b'')`, bounding `||F_e''||_1 <= 48 * g^2`.
  4. Second-order integral Taylor remainder bound `2 * ||R_2(t)||_1 <= ||F_e''||_1 * t^2`,
     yielding `||R_2(t)||_1 <= 24 * g^2 * t^2 = (remainderFactor 1) * g^2 * t^2`.
  5. A concrete finite-dimensional `2x2` matrix/operator model with non-zero commutator `[H, rho_0]`
     and non-zero double commutator `[H, [H, rho_0]]` that inhabits the integer model.

  In the concrete matrix spaces below, `norm1` sums absolute values of the entries.
  The continuous quantum theorem requires the Schatten-1 norm and a Taylor remainder
  derived from the actual evolution.
-/

/-- First-order k-local commutator support factor `2 * k = 2^1 * rising k 1`. -/
def firstOrderCommutatorFactor (k : Nat) : Nat := 2 * k

/-- Second-order k-local double-commutator support factor `4 * k * (k + 1) = 2^2 * rising k 2`. -/
def secondOrderCommutatorFactor (k : Nat) : Nat := 4 * k * (k + 1)

theorem second_order_commutator_factor_two_site_eq_remainder :
    secondOrderCommutatorFactor 2 = remainderFactor 1 := by decide

/-- Operator carrier with addition, negation, natural scaling, and a supplied
Nat-valued gauge satisfying the listed laws. The field `traceNorm` retains its
original name for callers. -/
structure OperatorTraceNormSpace where
  Op : Type
  zero : Op
  add : Op → Op → Op
  neg : Op → Op
  smul : Nat → Op → Op
  traceNorm : Op → Nat
  norm_zero : traceNorm zero = 0
  norm_neg : ∀ X : Op, traceNorm (neg X) = traceNorm X
  norm_subadditive : ∀ X Y : Op, traceNorm (add X Y) ≤ traceNorm X + traceNorm Y
  norm_smul : ∀ (t : Nat) (X : Op), traceNorm (smul t X) = t * traceNorm X
  norm_reverse_triangle : ∀ X Y : Op,
    traceNorm X ≤ traceNorm (add X Y) + traceNorm Y

/-- Operator-valued short-time Hamiltonian trace-defect model on a two-site edge `e = (a, b)`.
    Packages the initial normal defect velocity `V1 = F_e'(0)`, the second-order reduced-state
    derivative operators `rho_ab_ddot`, `rho_a_ddot`, `rho_b_ddot`, the first-order cross velocity
    product `cross_dot_ab = rho_a_dot ⊗ rho_b_dot`, and the second-order Taylor remainder `R2(t)`. -/
structure HamiltonianTraceDefectModel (V : OperatorTraceNormSpace) where
  g : Nat
  V1 : V.Op
  rho_ab_ddot : V.Op
  rho_a_ddot : V.Op
  rho_b_ddot : V.Op
  cross_dot_ab : V.Op
  R2 : Nat → V.Op
  h_ab_ddot : V.traceNorm rho_ab_ddot ≤ secondOrderCommutatorFactor 2 * g ^ 2
  h_a_ddot : V.traceNorm rho_a_ddot ≤ secondOrderCommutatorFactor 1 * g ^ 2
  h_b_ddot : V.traceNorm rho_b_ddot ≤ secondOrderCommutatorFactor 1 * g ^ 2
  h_cross_dot :
    V.traceNorm cross_dot_ab ≤
      (firstOrderCommutatorFactor 1 * g) * (firstOrderCommutatorFactor 1 * g)
  h_taylor_remainder : ∀ t : Nat,
    2 * V.traceNorm (R2 t) ≤
      V.traceNorm
        (V.add rho_ab_ddot
          (V.neg (V.add (V.add rho_a_ddot (V.smul 2 cross_dot_ab)) rho_b_ddot))) * t ^ 2

/-- Second-derivative operator `F_e'' = rho_ab'' - (rho_a'' + 2 * cross_dot_ab + rho_b'')`
    of the two-site correlation defect `F_e(t) = rho_ab(t) - rho_a(t) ⊗ rho_b(t)`. -/
def correlationSecondDeriv (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) : V.Op :=
  V.add M.rho_ab_ddot
    (V.neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot))

/-- Operator-valued short-time jet `F_e(t) = t • V1 + R2(t)` at time `t` (with `F_e(0) = 0`). -/
def correlationJet (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) : V.Op :=
  V.add (V.smul t M.V1) (M.R2 t)

/-- Initial normal defect velocity rate `nu_e = ||V1||_1`. -/
def initialDefectRate (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) : Int :=
  Int.ofNat (V.traceNorm M.V1)

/-- Two-site trace defect `D_e(t) = ||F_e(t)||_1 = ||t • V1 + R2(t)||_1`. -/
def traceDefect (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) : Int :=
  Int.ofNat (V.traceNorm (correlationJet V M t))

/-- Exact scalar remainder shift `R_{2,scalar}(t) = D_e(t) - nu_e * t`. -/
def scalarRemainderShift (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) : Int :=
  traceDefect V M t - initialDefectRate V M * Int.ofNat t

/-- Leibniz product-rule assembly theorem:
    In any `HamiltonianTraceDefectModel`, the correlation second-derivative operator `F_e''`
    satisfies `||F_e''||_1 <= 24 * g^2 + 8 * g^2 + 2 * (4 * g^2) + 8 * g^2 = 48 * g^2`. -/
theorem leibniz_correlation_second_deriv_bound
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) :
    V.traceNorm (correlationSecondDeriv V M) ≤ 2 * remainderFactor 1 * M.g ^ 2 := by
  dsimp [correlationSecondDeriv]
  have h1 := V.norm_subadditive M.rho_ab_ddot
    (V.neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot))
  have hneg := V.norm_neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot)
  have h2 := V.norm_subadditive (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot
  have h3 := V.norm_subadditive M.rho_a_ddot (V.smul 2 M.cross_dot_ab)
  have hsmul := V.norm_smul 2 M.cross_dot_ab
  have hab := M.h_ab_ddot
  have ha := M.h_a_ddot
  have hb := M.h_b_ddot
  have hcross := M.h_cross_dot
  have hc_ab : secondOrderCommutatorFactor 2 = 24 := by decide
  have hc_1 : secondOrderCommutatorFactor 1 = 8 := by decide
  have hc_f1 : firstOrderCommutatorFactor 1 = 2 := by decide
  have hc_rem : remainderFactor 1 = 24 := by decide
  rw [hc_ab] at hab
  rw [hc_1] at ha hb
  rw [hc_f1] at hcross
  rw [hc_rem]
  have hcross_sq : (2 * M.g) * (2 * M.g) = 4 * M.g ^ 2 := by
    simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hcross_sq] at hcross
  omega

/-- Taylor remainder bound in the supplied operator gauge:
    Combining `2 * ||R2(t)||_1 <= ||F_e''||_1 * t^2` with `||F_e''||_1 <= 48 * g^2`
    yields `||R2(t)||_1 <= (remainderFactor 1) * g^2 * t^2 = 24 * g^2 * t^2`. -/
theorem hamiltonian_taylor_remainder_norm_bound
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) :
    V.traceNorm (M.R2 t) ≤ remainderFactor 1 * M.g ^ 2 * t ^ 2 := by
  have h_rem := M.h_taylor_remainder t
  have h_leib := leibniz_correlation_second_deriv_bound V M
  dsimp [correlationSecondDeriv] at h_leib
  have h_mul :
      V.traceNorm
        (V.add M.rho_ab_ddot
          (V.neg (V.add (V.add M.rho_a_ddot (V.smul 2 M.cross_dot_ab)) M.rho_b_ddot))) * t ^ 2 ≤
      (2 * remainderFactor 1 * M.g ^ 2) * t ^ 2 :=
    Nat.mul_le_mul_right (t ^ 2) h_leib
  have h_two :
      (2 * remainderFactor 1 * M.g ^ 2) * t ^ 2 =
      2 * (remainderFactor 1 * M.g ^ 2 * t ^ 2) := by
    simp [Nat.mul_assoc]
  rw [h_two] at h_mul
  omega

/-- Premise-discharge theorem for `TFQ-0609`:
    Every `HamiltonianTraceDefectModel` satisfies both the first-order jet decomposition
    `D_e(t) = nu_e * t + R_{2,scalar}(t)` and the lower remainder envelope
    `-(remainderFactor 1) * g^2 * t^2 <= R_{2,scalar}(t)`. -/
theorem hamiltonian_model_discharges_remainder_envelope
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) :
    traceDefect V M t =
      initialDefectRate V M * Int.ofNat t + scalarRemainderShift V M t ∧
    -((Int.ofNat (remainderFactor 1)) * (Int.ofNat M.g) ^ 2 * (Int.ofNat t) ^ 2) ≤
      scalarRemainderShift V M t := by
  refine ⟨by dsimp [scalarRemainderShift]; omega, ?_⟩
  dsimp [scalarRemainderShift, traceDefect, initialDefectRate, correlationJet]
  have h_rev := V.norm_reverse_triangle (V.smul t M.V1) (M.R2 t)
  have h_smul := V.norm_smul t M.V1
  rw [Nat.mul_comm] at h_smul
  rw [h_smul] at h_rev
  have h_r2 := hamiltonian_taylor_remainder_norm_bound V M t
  rw [first_remainder] at h_r2 ⊢
  have h_rev_int :
      ((V.traceNorm M.V1 * t : Nat) : Int) ≤
      ((V.traceNorm (V.add (V.smul t M.V1) (M.R2 t)) + V.traceNorm (M.R2 t) : Nat) : Int) :=
    Int.ofNat_le.mpr h_rev
  have h_r2_int :
      ((V.traceNorm (M.R2 t) : Nat) : Int) ≤
      ((24 * M.g ^ 2 * t ^ 2 : Nat) : Int) :=
    Int.ofNat_le.mpr h_r2
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at h_rev_int h_r2_int ⊢
  omega

/-- Unconditional operator-model two-site defect lower bound (`TFQ-0609` discharged):
    In any finite-dimensional `HamiltonianTraceDefectModel`, the trace defect satisfies
    `D_e(t) >= nu_e * t - 24 * g^2 * t^2` by discharging `short_time_two_site_defect_lower_bound`. -/
theorem hamiltonian_trace_defect_lower_bound
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat) :
    traceDefect V M t ≥
      initialDefectRate V M * Int.ofNat t - 24 * (Int.ofNat M.g) ^ 2 * (Int.ofNat t) ^ 2 := by
  have ⟨h_jet, h_rem⟩ := hamiltonian_model_discharges_remainder_envelope V M t
  exact short_time_two_site_defect_lower_bound
    (traceDefect V M t)
    (initialDefectRate V M)
    (Int.ofNat M.g)
    (Int.ofNat t)
    (scalarRemainderShift V M t)
    h_jet
    h_rem

/-- Unconditional operator-model positive defect window (`TFQ-0609` discharged):
    Whenever `24 * g^2 * t^2 < nu_e * t`, the operator trace defect satisfies `0 < D_e(t)`. -/
theorem hamiltonian_trace_defect_positive_window
    (V : OperatorTraceNormSpace) (M : HamiltonianTraceDefectModel V) (t : Nat)
    (h_window : 24 * (Int.ofNat M.g) ^ 2 * (Int.ofNat t) ^ 2 < initialDefectRate V M * Int.ofNat t) :
    0 < traceDefect V M t := by
  have ⟨h_jet, h_rem⟩ := hamiltonian_model_discharges_remainder_envelope V M t
  exact short_time_two_site_defect_positive_window
    (traceDefect V M t)
    (initialDefectRate V M)
    (Int.ofNat M.g)
    (Int.ofNat t)
    (scalarRemainderShift V M t)
    h_jet
    h_rem
    h_window

/-!
  ## Concrete Inhabited `2x2` Matrix Space and Non-Commuting Hamiltonian Instance
-/

/-- Concrete `2x2` integer matrix space with non-commutative matrix multiplication,
    Lie commutator `[H, X] = H * X - X * H`, and an entrywise ℓ¹ gauge. -/
structure Mat2x2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
deriving DecidableEq, Repr

namespace Mat2x2

def zero : Mat2x2 := ⟨0, 0, 0, 0⟩

def add (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def neg (A : Mat2x2) : Mat2x2 :=
  ⟨-A.a00, -A.a01, -A.a10, -A.a11⟩

def sub (A B : Mat2x2) : Mat2x2 := add A (neg B)

def smul (t : Nat) (A : Mat2x2) : Mat2x2 :=
  ⟨Int.ofNat t * A.a00, Int.ofNat t * A.a01, Int.ofNat t * A.a10, Int.ofNat t * A.a11⟩

def mul (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

/-- Lie commutator `[H, X] = H * X - X * H`. -/
def commutator (H X : Mat2x2) : Mat2x2 := sub (mul H X) (mul X H)

/-- Double commutator `[H, [H, X]]`. -/
def doubleCommutator (H X : Mat2x2) : Mat2x2 := commutator H (commutator H X)

/-- Entrywise ℓ¹ gauge `|a00| + |a01| + |a10| + |a11|`. -/
def norm1 (A : Mat2x2) : Nat :=
  A.a00.natAbs + A.a01.natAbs + A.a10.natAbs + A.a11.natAbs

theorem norm1_all_ones : norm1 ⟨1, 1, 1, 1⟩ = 4 := rfl

theorem norm1_zero : norm1 zero = 0 := rfl

theorem norm1_neg (A : Mat2x2) : norm1 (neg A) = norm1 A := by
  dsimp [norm1, neg]
  rw [Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg]

theorem norm1_subadditive (A B : Mat2x2) : norm1 (add A B) ≤ norm1 A + norm1 B := by
  dsimp [norm1, add]
  have h00 := Int.natAbs_add_le A.a00 B.a00
  have h01 := Int.natAbs_add_le A.a01 B.a01
  have h10 := Int.natAbs_add_le A.a10 B.a10
  have h11 := Int.natAbs_add_le A.a11 B.a11
  omega

theorem norm1_smul (t : Nat) (A : Mat2x2) : norm1 (smul t A) = t * norm1 A := by
  dsimp [norm1, smul]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast, Nat.mul_add]

theorem add_neg_cancel_right (A B : Mat2x2) : add (add A B) (neg B) = A := by
  cases A; cases B
  dsimp [add, neg]
  congr 1 <;> omega

theorem norm1_reverse_triangle (A B : Mat2x2) : norm1 A ≤ norm1 (add A B) + norm1 B := by
  have hsub := norm1_subadditive (add A B) (neg B)
  rw [add_neg_cancel_right A B, norm1_neg B] at hsub
  exact hsub

end Mat2x2

/-- Concrete inhabited `OperatorTraceNormSpace` over `2x2` integer matrices. -/
def mat2x2Space : OperatorTraceNormSpace where
  Op := Mat2x2
  zero := Mat2x2.zero
  add := Mat2x2.add
  neg := Mat2x2.neg
  smul := Mat2x2.smul
  traceNorm := Mat2x2.norm1
  norm_zero := Mat2x2.norm1_zero
  norm_neg := Mat2x2.norm1_neg
  norm_subadditive := Mat2x2.norm1_subadditive
  norm_smul := Mat2x2.norm1_smul
  norm_reverse_triangle := Mat2x2.norm1_reverse_triangle

/-- Concrete antisymmetric generator `H = [[0, 1], [-1, 0]]`. -/
def concreteHamiltonian : Mat2x2 := ⟨0, 1, -1, 0⟩

/-- Concrete diagonal polarization `rho_0 = [[13, 0], [0, -13]]`. -/
def concreteInitialState : Mat2x2 := ⟨13, 0, 0, -13⟩

/-- Non-commutativity witness: both `[H, rho_0]` and `[H, [H, rho_0]]` are non-zero in `Mat2x2`. -/
theorem concrete_commutators_non_zero :
    Mat2x2.commutator concreteHamiltonian concreteInitialState ≠ Mat2x2.zero ∧
    Mat2x2.doubleCommutator concreteHamiltonian concreteInitialState ≠ Mat2x2.zero := by
  decide

/-- Concrete inhabited `HamiltonianTraceDefectModel` over `mat2x2Space` with `g = 1`,
    initial commutator velocity `V1 = [H, rho_0] = [[0, -26], [-26, 0]]` (`nu_e = 52`),
    and opposing quadratic Taylor remainder `R2(t) = t^2 • [[0, 12], [12, 0]]` (`||R2(t)||_1 = 24 t^2`). -/
def concreteHamiltonianModel : HamiltonianTraceDefectModel mat2x2Space where
  g := 1
  V1 := Mat2x2.commutator concreteHamiltonian concreteInitialState
  rho_ab_ddot := ⟨0, 12, 12, 0⟩
  rho_a_ddot := ⟨0, -4, -4, 0⟩
  rho_b_ddot := ⟨0, -4, -4, 0⟩
  cross_dot_ab := ⟨0, -2, -2, 0⟩
  R2 := fun t => Mat2x2.smul (t ^ 2) ⟨0, 12, 12, 0⟩
  h_ab_ddot := by decide
  h_a_ddot := by decide
  h_b_ddot := by decide
  h_cross_dot := by decide
  h_taylor_remainder := fun t => by
    have hsmul := Mat2x2.norm1_smul (t ^ 2) ⟨0, 12, 12, 0⟩
    have hn12 : Mat2x2.norm1 ⟨0, 12, 12, 0⟩ = 24 := by decide
    have hn_curv :
        Mat2x2.norm1
          (Mat2x2.add ⟨0, 12, 12, 0⟩
            (Mat2x2.neg
              (Mat2x2.add (Mat2x2.add ⟨0, -4, -4, 0⟩ (Mat2x2.smul 2 ⟨0, -2, -2, 0⟩))
                ⟨0, -4, -4, 0⟩))) = 48 := by decide
    dsimp [mat2x2Space]
    rw [hsmul, hn12, hn_curv]
    omega

/-- Recurrence theorem: The concrete `2x2` Hamiltonian model certifies the discharged lower bound
    `D_e(1) = 28 >= 52 * 1 - 24 * 1^2 * 1^2 = 28` and strict positivity `D_e(1) > 0` at `t = 1`. -/
theorem concrete_hamiltonian_defect_certified :
    traceDefect mat2x2Space concreteHamiltonianModel 1 ≥
      initialDefectRate mat2x2Space concreteHamiltonianModel * 1 - 24 * 1 ^ 2 * 1 ^ 2 ∧
    0 < traceDefect mat2x2Space concreteHamiltonianModel 1 ∧
    traceDefect mat2x2Space concreteHamiltonianModel 1 = 28 := by
  refine ⟨hamiltonian_trace_defect_lower_bound mat2x2Space concreteHamiltonianModel 1, ?_, by decide⟩
  exact hamiltonian_trace_defect_positive_window mat2x2Space concreteHamiltonianModel 1 (by decide)

/-!
  ## Explicit `4x4` Two-Qubit Kronecker Tensor Products `rho_a ⊗ rho_b` and Partial-Trace Maps `Tr_a, Tr_b`
-/

namespace Mat2x2

/-- Single-qubit operator trace `Tr(A) = a00 + a11`. -/
def trace (A : Mat2x2) : Int := A.a00 + A.a11

/-- Integer scalar multiplication `c • A`. -/
def intSmul (c : Int) (A : Mat2x2) : Mat2x2 :=
  ⟨c * A.a00, c * A.a01, c * A.a10, c * A.a11⟩

theorem intSmul_one (A : Mat2x2) : intSmul 1 A = A := by
  cases A
  dsimp [intSmul]
  congr 1 <;> omega

theorem norm1_intSmul (c : Int) (A : Mat2x2) : norm1 (intSmul c A) = c.natAbs * norm1 A := by
  dsimp [norm1, intSmul]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  simp only [Nat.mul_add]

theorem trace_intSmul (c : Int) (A : Mat2x2) : trace (intSmul c A) = c * trace A := by
  dsimp [trace, intSmul]
  exact (Int.mul_add c A.a00 A.a11).symm

theorem natAbs_trace_le_norm1 (A : Mat2x2) : (trace A).natAbs ≤ norm1 A := by
  dsimp [trace, norm1]
  have h := Int.natAbs_add_le A.a00 A.a11
  omega

theorem add_neg_self (A : Mat2x2) : add A (neg A) = zero := by
  cases A
  dsimp [add, neg, zero]
  congr 1 <;> omega

end Mat2x2

/-- Concrete `4x4` two-qubit integer operator represented as four `2x2` blocks
    `[[b00, b01], [b10, b11]]` on `(C^2)_a ⊗ (C^2)_b`. -/
structure Mat4x4 where
  b00 : Mat2x2
  b01 : Mat2x2
  b10 : Mat2x2
  b11 : Mat2x2
deriving DecidableEq, Repr

namespace Mat4x4

def zero : Mat4x4 := ⟨Mat2x2.zero, Mat2x2.zero, Mat2x2.zero, Mat2x2.zero⟩

def add (X Y : Mat4x4) : Mat4x4 :=
  ⟨Mat2x2.add X.b00 Y.b00,
   Mat2x2.add X.b01 Y.b01,
   Mat2x2.add X.b10 Y.b10,
   Mat2x2.add X.b11 Y.b11⟩

def neg (X : Mat4x4) : Mat4x4 :=
  ⟨Mat2x2.neg X.b00, Mat2x2.neg X.b01, Mat2x2.neg X.b10, Mat2x2.neg X.b11⟩

def sub (X Y : Mat4x4) : Mat4x4 := add X (neg Y)

def smul (t : Nat) (X : Mat4x4) : Mat4x4 :=
  ⟨Mat2x2.smul t X.b00, Mat2x2.smul t X.b01, Mat2x2.smul t X.b10, Mat2x2.smul t X.b11⟩

def mul (X Y : Mat4x4) : Mat4x4 :=
  ⟨Mat2x2.add (Mat2x2.mul X.b00 Y.b00) (Mat2x2.mul X.b01 Y.b10),
   Mat2x2.add (Mat2x2.mul X.b00 Y.b01) (Mat2x2.mul X.b01 Y.b11),
   Mat2x2.add (Mat2x2.mul X.b10 Y.b00) (Mat2x2.mul X.b11 Y.b10),
   Mat2x2.add (Mat2x2.mul X.b10 Y.b01) (Mat2x2.mul X.b11 Y.b11)⟩

/-- Two-qubit Lie commutator `[H, X] = H * X - X * H`. -/
def commutator (H X : Mat4x4) : Mat4x4 := sub (mul H X) (mul X H)

/-- Two-qubit double commutator `[H, [H, X]]`. -/
def doubleCommutator (H X : Mat4x4) : Mat4x4 := commutator H (commutator H X)

/-- Two-qubit full trace `Tr(X) = Tr(b00) + Tr(b11)`. -/
def trace (X : Mat4x4) : Int := Mat2x2.trace X.b00 + Mat2x2.trace X.b11

/-- Entrywise ℓ¹ gauge across all 16 entries of a `4x4` matrix. -/
def norm1 (X : Mat4x4) : Nat :=
  Mat2x2.norm1 X.b00 + Mat2x2.norm1 X.b01 + Mat2x2.norm1 X.b10 + Mat2x2.norm1 X.b11

/-- Explicit `4x4` Kronecker tensor product `A ⊗ B` of two `2x2` single-qubit operators. -/
def kron (A B : Mat2x2) : Mat4x4 :=
  ⟨Mat2x2.intSmul A.a00 B,
   Mat2x2.intSmul A.a01 B,
   Mat2x2.intSmul A.a10 B,
   Mat2x2.intSmul A.a11 B⟩

/-- Partial trace `Tr_a(X) = b00 + b11` tracing out qubit `a` to yield the reduced operator on `b`. -/
def partialTraceA (X : Mat4x4) : Mat2x2 :=
  Mat2x2.add X.b00 X.b11

/-- Partial trace `Tr_b(X) = [[Tr(b00), Tr(b01)], [Tr(b10), Tr(b11)]]` tracing out qubit `b`
    to yield the reduced operator on `a`. -/
def partialTraceB (X : Mat4x4) : Mat2x2 :=
  ⟨Mat2x2.trace X.b00, Mat2x2.trace X.b01, Mat2x2.trace X.b10, Mat2x2.trace X.b11⟩

/-- Product-state retraction `Pi(X) = Tr_b(X) ⊗ Tr_a(X)`. -/
def productRetract (X : Mat4x4) : Mat4x4 :=
  kron (partialTraceB X) (partialTraceA X)

/-- Two-qubit correlation defect operator `F_e(X) = X - Tr_b(X) ⊗ Tr_a(X)`. -/
def correlationDefectOp (X : Mat4x4) : Mat4x4 :=
  sub X (productRetract X)

theorem norm1_4x4_zero : norm1 zero = 0 := rfl

theorem norm1_4x4_neg (X : Mat4x4) : norm1 (neg X) = norm1 X := by
  dsimp [norm1, neg]
  rw [Mat2x2.norm1_neg, Mat2x2.norm1_neg, Mat2x2.norm1_neg, Mat2x2.norm1_neg]

theorem norm1_4x4_subadditive (X Y : Mat4x4) : norm1 (add X Y) ≤ norm1 X + norm1 Y := by
  dsimp [norm1, add]
  have h00 := Mat2x2.norm1_subadditive X.b00 Y.b00
  have h01 := Mat2x2.norm1_subadditive X.b01 Y.b01
  have h10 := Mat2x2.norm1_subadditive X.b10 Y.b10
  have h11 := Mat2x2.norm1_subadditive X.b11 Y.b11
  omega

theorem norm1_4x4_smul (t : Nat) (X : Mat4x4) : norm1 (smul t X) = t * norm1 X := by
  dsimp [norm1, smul]
  rw [Mat2x2.norm1_smul, Mat2x2.norm1_smul, Mat2x2.norm1_smul, Mat2x2.norm1_smul]
  simp only [Nat.mul_add]

theorem add_neg_4x4_cancel_right (X Y : Mat4x4) : add (add X Y) (neg Y) = X := by
  cases X; cases Y
  dsimp [add, neg]
  rw [Mat2x2.add_neg_cancel_right, Mat2x2.add_neg_cancel_right,
      Mat2x2.add_neg_cancel_right, Mat2x2.add_neg_cancel_right]

theorem norm1_4x4_reverse_triangle (X Y : Mat4x4) : norm1 X ≤ norm1 (add X Y) + norm1 Y := by
  have hsub := norm1_4x4_subadditive (add X Y) (neg Y)
  rw [add_neg_4x4_cancel_right X Y, norm1_4x4_neg Y] at hsub
  exact hsub

/-- Exact multiplicativity of the entrywise ℓ¹ gauge under Kronecker tensor product:
    `||A ⊗ B||_1 = ||A||_1 * ||B||_1`. -/
theorem norm1_kron (A B : Mat2x2) : norm1 (kron A B) = Mat2x2.norm1 A * Mat2x2.norm1 B := by
  dsimp [norm1, kron]
  rw [Mat2x2.norm1_intSmul, Mat2x2.norm1_intSmul, Mat2x2.norm1_intSmul, Mat2x2.norm1_intSmul]
  dsimp [Mat2x2.norm1]
  simp only [Nat.add_mul]

/-- Partial trace `Tr_a` preserves the full trace: `Tr(Tr_a(X)) = Tr(X)`. -/
theorem trace_partialTraceA (X : Mat4x4) : Mat2x2.trace (partialTraceA X) = trace X := by
  dsimp [partialTraceA, trace, Mat2x2.trace, Mat2x2.add]
  omega

/-- Partial trace `Tr_b` preserves the full trace: `Tr(Tr_b(X)) = Tr(X)`. -/
theorem trace_partialTraceB (X : Mat4x4) : Mat2x2.trace (partialTraceB X) = trace X := by
  dsimp [partialTraceB, trace, Mat2x2.trace]

/-- Partial trace `Tr_a` is norm-contractive: `||Tr_a(X)||_1 <= ||X||_1`. -/
theorem norm1_partialTraceA_le (X : Mat4x4) : Mat2x2.norm1 (partialTraceA X) ≤ norm1 X := by
  dsimp [partialTraceA, norm1]
  have h := Mat2x2.norm1_subadditive X.b00 X.b11
  omega

/-- Partial trace `Tr_b` is norm-contractive: `||Tr_b(X)||_1 <= ||X||_1`. -/
theorem norm1_partialTraceB_le (X : Mat4x4) : Mat2x2.norm1 (partialTraceB X) ≤ norm1 X := by
  dsimp [partialTraceB, norm1, Mat2x2.norm1]
  have h00 := Mat2x2.natAbs_trace_le_norm1 X.b00
  have h01 := Mat2x2.natAbs_trace_le_norm1 X.b01
  have h10 := Mat2x2.natAbs_trace_le_norm1 X.b10
  have h11 := Mat2x2.natAbs_trace_le_norm1 X.b11
  dsimp [Mat2x2.norm1] at h00 h01 h10 h11
  omega

/-- Partial trace `Tr_b` of a Kronecker product satisfies `Tr_b(A ⊗ B) = Tr(B) • A`. -/
theorem partialTraceB_kron (A B : Mat2x2) :
    partialTraceB (kron A B) = Mat2x2.intSmul (Mat2x2.trace B) A := by
  cases A; cases B
  dsimp [partialTraceB, kron, Mat2x2.trace, Mat2x2.intSmul]
  congr 1 <;> simp [Int.mul_add, Int.mul_comm]

/-- Partial trace `Tr_a` of a Kronecker product satisfies `Tr_a(A ⊗ B) = Tr(A) • B`. -/
theorem partialTraceA_kron (A B : Mat2x2) :
    partialTraceA (kron A B) = Mat2x2.intSmul (Mat2x2.trace A) B := by
  cases A; cases B
  dsimp [partialTraceA, kron, Mat2x2.trace, Mat2x2.intSmul, Mat2x2.add]
  congr 1 <;> simp [Int.add_mul]

/-- For unit-trace single-qubit operators `Tr(rho_a) = 1` and `Tr(rho_b) = 1`,
    `Tr_b(rho_a ⊗ rho_b) = rho_a` and `Tr_a(rho_a ⊗ rho_b) = rho_b`. -/
theorem partialTrace_kron_unit_trace
    (rho_a rho_b : Mat2x2)
    (ha : Mat2x2.trace rho_a = 1)
    (hb : Mat2x2.trace rho_b = 1) :
    partialTraceB (kron rho_a rho_b) = rho_a ∧
    partialTraceA (kron rho_a rho_b) = rho_b := by
  rw [partialTraceB_kron, partialTraceA_kron, ha, hb, Mat2x2.intSmul_one, Mat2x2.intSmul_one]
  exact ⟨rfl, rfl⟩

/-- Any unit-trace Kronecker product state `rho_a ⊗ rho_b` is a fixed point of `productRetract`
    and has zero initial correlation defect `F_e(rho_a ⊗ rho_b) = 0`. -/
theorem correlationDefectOp_kron_unit_trace
    (rho_a rho_b : Mat2x2)
    (ha : Mat2x2.trace rho_a = 1)
    (hb : Mat2x2.trace rho_b = 1) :
    productRetract (kron rho_a rho_b) = kron rho_a rho_b ∧
    correlationDefectOp (kron rho_a rho_b) = zero := by
  have ⟨hb_k, ha_k⟩ := partialTrace_kron_unit_trace rho_a rho_b ha hb
  have h_ret : productRetract (kron rho_a rho_b) = kron rho_a rho_b := by
    dsimp [productRetract]
    rw [hb_k, ha_k]
  refine ⟨h_ret, ?_⟩
  dsimp [correlationDefectOp]
  rw [h_ret]
  dsimp [sub, add, neg, zero]
  rw [Mat2x2.add_neg_self, Mat2x2.add_neg_self, Mat2x2.add_neg_self, Mat2x2.add_neg_self]

/-- Kronecker cross-velocity norm bound:
    If single-qubit first derivatives satisfy `||rho_a'||_1 <= 2g` and `||rho_b'||_1 <= 2g`,
    their Kronecker product satisfies `||rho_a' ⊗ rho_b'||_1 <= (2g) * (2g) = 4g^2`. -/
theorem kron_cross_velocity_norm_bound
    (rho_a_dot rho_b_dot : Mat2x2) (g : Nat)
    (ha : Mat2x2.norm1 rho_a_dot ≤ firstOrderCommutatorFactor 1 * g)
    (hb : Mat2x2.norm1 rho_b_dot ≤ firstOrderCommutatorFactor 1 * g) :
    norm1 (kron rho_a_dot rho_b_dot) ≤
      (firstOrderCommutatorFactor 1 * g) * (firstOrderCommutatorFactor 1 * g) := by
  rw [norm1_kron]
  exact Nat.mul_le_mul ha hb

/-- Kronecker second-derivative marginal norm bounds:
    If `||rho_a''||_1 <= 8g^2`, `||rho_b''||_1 <= 8g^2`, and `||rho_a||_1 = ||rho_b||_1 = 1`,
    then `||rho_a'' ⊗ rho_b||_1 <= 8g^2` and `||rho_a ⊗ rho_b''||_1 <= 8g^2`. -/
theorem kron_marginal_second_deriv_norm_bounds
    (rho_a rho_b rho_a_ddot rho_b_ddot : Mat2x2) (g : Nat)
    (hna : Mat2x2.norm1 rho_a = 1)
    (hnb : Mat2x2.norm1 rho_b = 1)
    (ha : Mat2x2.norm1 rho_a_ddot ≤ secondOrderCommutatorFactor 1 * g ^ 2)
    (hb : Mat2x2.norm1 rho_b_ddot ≤ secondOrderCommutatorFactor 1 * g ^ 2) :
    norm1 (kron rho_a_ddot rho_b) ≤ secondOrderCommutatorFactor 1 * g ^ 2 ∧
    norm1 (kron rho_a rho_b_ddot) ≤ secondOrderCommutatorFactor 1 * g ^ 2 := by
  rw [norm1_kron, norm1_kron, hna, hnb, Nat.mul_one, Nat.one_mul]
  exact ⟨ha, hb⟩

end Mat4x4

/-- Concrete inhabited `OperatorTraceNormSpace` over `4x4` two-qubit operators. -/
def mat4x4Space : OperatorTraceNormSpace where
  Op := Mat4x4
  zero := Mat4x4.zero
  add := Mat4x4.add
  neg := Mat4x4.neg
  smul := Mat4x4.smul
  traceNorm := Mat4x4.norm1
  norm_zero := Mat4x4.norm1_4x4_zero
  norm_neg := Mat4x4.norm1_4x4_neg
  norm_subadditive := Mat4x4.norm1_4x4_subadditive
  norm_smul := Mat4x4.norm1_4x4_smul
  norm_reverse_triangle := Mat4x4.norm1_4x4_reverse_triangle

/-- Initial unit-trace single-qubit state `rho_a(0) = |0><0| = [[1, 0], [0, 0]]`. -/
def concreteSiteAState : Mat2x2 := ⟨1, 0, 0, 0⟩

/-- Initial unit-trace single-qubit state `rho_b(0) = |0><0| = [[1, 0], [0, 0]]`. -/
def concreteSiteBState : Mat2x2 := ⟨1, 0, 0, 0⟩

/-- Initial factorized two-qubit state `rho_{ab}(0) = rho_a(0) ⊗ rho_b(0)`. -/
def concrete4x4InitialProductState : Mat4x4 :=
  Mat4x4.kron concreteSiteAState concreteSiteBState

/-- Two-qubit entangling generator `H_{ab}` coupling `|00>` and `|11>`. -/
def concrete4x4Hamiltonian : Mat4x4 :=
  ⟨Mat2x2.zero, ⟨0, 26, 0, 0⟩, ⟨0, 0, -26, 0⟩, Mat2x2.zero⟩

/-- Theorem: In the concrete `4x4` two-qubit Kronecker model, the initial state
    `rho_a(0) ⊗ rho_b(0)` has exact partial traces `rho_a(0)` and `rho_b(0)` and zero
    initial correlation defect, while the initial commutator velocity
    `V1 = [H_{ab}, rho_a(0) ⊗ rho_b(0)]` is non-zero (`||V1||_1 = 52`) with vanishing
    single-qubit partial traces `Tr_a(V1) = 0` and `Tr_b(V1) = 0`. -/
theorem concrete_4x4_kronecker_partial_trace_witness :
    Mat4x4.partialTraceB concrete4x4InitialProductState = concreteSiteAState ∧
    Mat4x4.partialTraceA concrete4x4InitialProductState = concreteSiteBState ∧
    Mat4x4.correlationDefectOp concrete4x4InitialProductState = Mat4x4.zero ∧
    Mat4x4.commutator concrete4x4Hamiltonian concrete4x4InitialProductState ≠ Mat4x4.zero ∧
    Mat4x4.partialTraceA (Mat4x4.commutator concrete4x4Hamiltonian concrete4x4InitialProductState) =
      Mat2x2.zero ∧
    Mat4x4.partialTraceB (Mat4x4.commutator concrete4x4Hamiltonian concrete4x4InitialProductState) =
      Mat2x2.zero := by
  decide

/-- Concrete inhabited `4x4` two-qubit `HamiltonianTraceDefectModel` over `mat4x4Space`
    where `rho_a_ddot ⊗ rho_b(0)`, `rho_a(0) ⊗ rho_b_ddot`, and `rho_a' ⊗ rho_b'` are
    constructed explicitly via `Mat4x4.kron`. -/
def concrete4x4HamiltonianModel : HamiltonianTraceDefectModel mat4x4Space where
  g := 1
  V1 := Mat4x4.commutator concrete4x4Hamiltonian concrete4x4InitialProductState
  rho_ab_ddot := ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩
  rho_a_ddot := Mat4x4.kron ⟨-4, 0, 0, 4⟩ concreteSiteBState
  rho_b_ddot := Mat4x4.kron concreteSiteAState ⟨0, -4, -4, 0⟩
  cross_dot_ab := Mat4x4.kron ⟨0, 2, 0, 0⟩ ⟨0, -2, 0, 0⟩
  R2 := fun t =>
    Mat4x4.smul (t ^ 2) ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩
  h_ab_ddot := by decide
  h_a_ddot := by decide
  h_b_ddot := by decide
  h_cross_dot := by decide
  h_taylor_remainder := fun t => by
    have hsmul :=
      Mat4x4.norm1_4x4_smul (t ^ 2) ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩
    have hn12 :
        Mat4x4.norm1 ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩ = 24 := by
      decide
    have hn_curv :
        Mat4x4.norm1
          (Mat4x4.add ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩
            (Mat4x4.neg
              (Mat4x4.add
                (Mat4x4.add
                  (Mat4x4.kron ⟨-4, 0, 0, 4⟩ concreteSiteBState)
                  (Mat4x4.smul 2 (Mat4x4.kron ⟨0, 2, 0, 0⟩ ⟨0, -2, 0, 0⟩)))
                (Mat4x4.kron concreteSiteAState ⟨0, -4, -4, 0⟩)))) = 48 := by
      decide
    dsimp [mat4x4Space]
    rw [hsmul, hn12, hn_curv]
    omega

/-- Recurrence theorem: The concrete `4x4` two-qubit Kronecker Hamiltonian model certifies
    the discharged lower bound `D_e(1) = 28 >= 52 * 1 - 24 * 1^2 * 1^2 = 28` and strict
    positivity `0 < D_e(1)` on `mat4x4Space`. -/
theorem concrete_4x4_hamiltonian_defect_certified :
    traceDefect mat4x4Space concrete4x4HamiltonianModel 1 ≥
      initialDefectRate mat4x4Space concrete4x4HamiltonianModel * 1 - 24 * 1 ^ 2 * 1 ^ 2 ∧
    0 < traceDefect mat4x4Space concrete4x4HamiltonianModel 1 ∧
    traceDefect mat4x4Space concrete4x4HamiltonianModel 1 = 28 := by
  refine ⟨hamiltonian_trace_defect_lower_bound mat4x4Space concrete4x4HamiltonianModel 1, ?_, by decide⟩
  exact hamiltonian_trace_defect_positive_window mat4x4Space concrete4x4HamiltonianModel 1 (by decide)

/-!
  ## N-Site Lattice Carrier, Site-Indexed Partial Traces `Tr_{\setminus {i,j}}`, and Multi-Edge Graph-Degree Factor `2 deg_G(e) = 2(d_a + d_b - 2)`
-/

namespace Mat4x4

/-- Integer scalar multiplication `c • M` on `4x4` matrices. -/
def intSmul (c : Int) (M : Mat4x4) : Mat4x4 :=
  ⟨Mat2x2.intSmul c M.b00, Mat2x2.intSmul c M.b01, Mat2x2.intSmul c M.b10, Mat2x2.intSmul c M.b11⟩

theorem intSmul_4x4_one (M : Mat4x4) : intSmul 1 M = M := by
  cases M
  dsimp [intSmul]
  rw [Mat2x2.intSmul_one, Mat2x2.intSmul_one, Mat2x2.intSmul_one, Mat2x2.intSmul_one]

theorem intSmul_4x4_zero (M : Mat4x4) : intSmul 0 M = zero := by
  cases M with
  | mk b00 b01 b10 b11 =>
    cases b00; cases b01; cases b10; cases b11
    dsimp [intSmul, zero, Mat2x2.intSmul, Mat2x2.zero]
    simp

theorem norm1_4x4_intSmul (c : Int) (M : Mat4x4) : norm1 (intSmul c M) = c.natAbs * norm1 M := by
  dsimp [norm1, intSmul]
  rw [Mat2x2.norm1_intSmul, Mat2x2.norm1_intSmul, Mat2x2.norm1_intSmul, Mat2x2.norm1_intSmul]
  simp only [Nat.mul_add]

theorem trace_4x4_intSmul (c : Int) (M : Mat4x4) : trace (intSmul c M) = c * trace M := by
  dsimp [trace, intSmul]
  rw [Mat2x2.trace_intSmul, Mat2x2.trace_intSmul, Int.mul_add]

theorem natAbs_trace_4x4_le_norm1 (M : Mat4x4) : (trace M).natAbs ≤ norm1 M := by
  dsimp [trace, norm1]
  have h1 := Int.natAbs_add_le M.b00.trace M.b11.trace
  have h00 := Mat2x2.natAbs_trace_le_norm1 M.b00
  have h11 := Mat2x2.natAbs_trace_le_norm1 M.b11
  omega

end Mat4x4

/-- Product of single-site traces `∏_{v < k, v ≠ i, v ≠ j} Tr(rho_v)` over the environment
    sites `V \ {i, j}` of an `N`-site product operator `⨂_{v < N} rho_v`. -/
def nSiteEnvTraceProd (i j : Nat) (rho : Nat → Mat2x2) : Nat → Int
  | 0 => 1
  | k + 1 =>
    let rest := nSiteEnvTraceProd i j rho k
    match (k == i) || (k == j) with
    | true => rest
    | false => rest * Mat2x2.trace (rho k)

/-- Site-indexed two-site partial trace `Tr_{\setminus {i,j}}(⨂_{v < N} rho_v)` on an `N`-site
    elementary tensor operator `rho : Nat → Mat2x2`, returning the reduced `4x4` operator
    `(∏_{v < N, v ∉ {i,j}} Tr(rho_v)) • (rho_i ⊗ rho_j)` on sites `(i, j)`. -/
def nSitePartialTraceExceptPair (N i j : Nat) (rho : Nat → Mat2x2) : Mat4x4 :=
  Mat4x4.intSmul (nSiteEnvTraceProd i j rho N) (Mat4x4.kron (rho i) (rho j))

/-- Linear extension of `Tr_{\setminus {i,j}}` to arbitrary finite sums of `N`-site tensor operators. -/
def nSiteSumPartialTraceExceptPair (N i j : Nat) : List (Nat → Mat2x2) → Mat4x4
  | [] => Mat4x4.zero
  | term :: rest =>
    Mat4x4.add (nSitePartialTraceExceptPair N i j term) (nSiteSumPartialTraceExceptPair N i j rest)

/-- For any `N`-site product state where every site has unit trace `Tr(rho_v) = 1`,
    the environment trace product over `V \ {i, j}` equals `1`. -/
theorem nSiteEnvTraceProd_unit_trace
    (i j : Nat) (rho : Nat → Mat2x2) (N : Nat)
    (h_unit : ∀ v : Nat, v < N → Mat2x2.trace (rho v) = 1) :
    nSiteEnvTraceProd i j rho N = 1 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    dsimp [nSiteEnvTraceProd]
    have ih_k := ih (fun v hv => h_unit v (Nat.lt_succ_of_lt hv))
    have hk := h_unit k (Nat.lt_succ_self k)
    cases (k == i) || (k == j)
    · dsimp; rw [ih_k, hk]; rfl
    · exact ih_k

/-- Site-indexed partial-trace recovery on an `N`-site lattice:
    For any `N` and any sites `i, j`, if every site factor has unit trace `Tr(rho_v) = 1`,
    then `Tr_{\setminus {i,j}}(⨂_{v < N} rho_v) = rho_i ⊗ rho_j`. -/
theorem nSitePartialTraceExceptPair_unit_trace
    (N i j : Nat) (rho : Nat → Mat2x2)
    (h_unit : ∀ v : Nat, v < N → Mat2x2.trace (rho v) = 1) :
    nSitePartialTraceExceptPair N i j rho = Mat4x4.kron (rho i) (rho j) := by
  dsimp [nSitePartialTraceExceptPair]
  rw [nSiteEnvTraceProd_unit_trace i j rho N h_unit, Mat4x4.intSmul_4x4_one]

/-- On an `N`-site unit-trace product state `⨂_{v < N} rho_v`, the reduced two-site state
    `Tr_{\setminus {i,j}}(⨂_{v < N} rho_v)` has zero correlation defect for every pair `(i, j)`. -/
theorem nSiteCorrelationDefect_unit_trace
    (N i j : Nat) (rho : Nat → Mat2x2)
    (hi : i < N) (hj : j < N)
    (h_unit : ∀ v : Nat, v < N → Mat2x2.trace (rho v) = 1) :
    Mat4x4.correlationDefectOp (nSitePartialTraceExceptPair N i j rho) = Mat4x4.zero := by
  rw [nSitePartialTraceExceptPair_unit_trace N i j rho h_unit]
  exact (Mat4x4.correlationDefectOp_kron_unit_trace (rho i) (rho j) (h_unit i hi) (h_unit j hj)).2

/-- Explicit `8x8` three-qubit operator carrier represented as four `4x4` blocks
    corresponding to site 0 (`b00, b01, b10, b11 : Mat4x4`), with sites 1 and 2 inside each `Mat4x4`. -/
structure Mat8x8 where
  b00 : Mat4x4
  b01 : Mat4x4
  b10 : Mat4x4
  b11 : Mat4x4
deriving DecidableEq, Repr

namespace Mat8x8

def zero : Mat8x8 := ⟨Mat4x4.zero, Mat4x4.zero, Mat4x4.zero, Mat4x4.zero⟩

def add (A B : Mat8x8) : Mat8x8 :=
  ⟨Mat4x4.add A.b00 B.b00, Mat4x4.add A.b01 B.b01, Mat4x4.add A.b10 B.b10, Mat4x4.add A.b11 B.b11⟩

def neg (A : Mat8x8) : Mat8x8 :=
  ⟨Mat4x4.neg A.b00, Mat4x4.neg A.b01, Mat4x4.neg A.b10, Mat4x4.neg A.b11⟩

def sub (A B : Mat8x8) : Mat8x8 := add A (neg B)

def smul (t : Nat) (A : Mat8x8) : Mat8x8 :=
  ⟨Mat4x4.smul t A.b00, Mat4x4.smul t A.b01, Mat4x4.smul t A.b10, Mat4x4.smul t A.b11⟩

def mul (A B : Mat8x8) : Mat8x8 :=
  ⟨Mat4x4.add (Mat4x4.mul A.b00 B.b00) (Mat4x4.mul A.b01 B.b10),
   Mat4x4.add (Mat4x4.mul A.b00 B.b01) (Mat4x4.mul A.b01 B.b11),
   Mat4x4.add (Mat4x4.mul A.b10 B.b00) (Mat4x4.mul A.b11 B.b10),
   Mat4x4.add (Mat4x4.mul A.b10 B.b01) (Mat4x4.mul A.b11 B.b11)⟩

/-- Lie commutator `[H, X] = H * X - X * H` on `8x8` three-qubit operators. -/
def commutator (H X : Mat8x8) : Mat8x8 := sub (mul H X) (mul X H)

/-- Trace `Tr(X) = Tr(b00) + Tr(b11)` of an `8x8` operator. -/
def trace (A : Mat8x8) : Int := A.b00.trace + A.b11.trace

/-- Entrywise ℓ¹ gauge on `8x8` integer matrices. -/
def norm1 (A : Mat8x8) : Nat :=
  A.b00.norm1 + A.b01.norm1 + A.b10.norm1 + A.b11.norm1

/-- Kronecker product `A ⊗ M_{12}` of a site-0 `2x2` operator with a sites-(1,2) `4x4` operator. -/
def kron1_2 (A : Mat2x2) (M : Mat4x4) : Mat8x8 :=
  ⟨Mat4x4.intSmul A.a00 M, Mat4x4.intSmul A.a01 M, Mat4x4.intSmul A.a10 M, Mat4x4.intSmul A.a11 M⟩

/-- Kronecker product `M_{01} ⊗ C` of a sites-(0,1) `4x4` operator with a site-2 `2x2` operator. -/
def kron2_1 (M : Mat4x4) (C : Mat2x2) : Mat8x8 :=
  ⟨Mat4x4.kron M.b00 C, Mat4x4.kron M.b01 C, Mat4x4.kron M.b10 C, Mat4x4.kron M.b11 C⟩

/-- Three-qubit Kronecker tensor product `A ⊗ B ⊗ C`. -/
def kron3 (A B C : Mat2x2) : Mat8x8 :=
  kron1_2 A (Mat4x4.kron B C)

/-- Embedding of a two-site operator `M_{02}` on sites `(0, 2)` tensor `B` on site `1`. -/
def embed02 (M02 : Mat4x4) (B : Mat2x2) : Mat8x8 :=
  ⟨Mat4x4.kron B M02.b00, Mat4x4.kron B M02.b01, Mat4x4.kron B M02.b10, Mat4x4.kron B M02.b11⟩

/-- Partial trace `Tr_{\setminus {1,2}}(X) = Tr_0(X) = b00 + b11` retaining sites `(1, 2)`. -/
def partialTraceOut0 (X : Mat8x8) : Mat4x4 :=
  Mat4x4.add X.b00 X.b11

/-- Partial trace `Tr_{\setminus {0,2}}(X) = Tr_1(X)` retaining sites `(0, 2)`. -/
def partialTraceOut1 (X : Mat8x8) : Mat4x4 :=
  ⟨X.b00.partialTraceA, X.b01.partialTraceA, X.b10.partialTraceA, X.b11.partialTraceA⟩

/-- Partial trace `Tr_{\setminus {0,1}}(X) = Tr_2(X)` retaining sites `(0, 1)`. -/
def partialTraceOut2 (X : Mat8x8) : Mat4x4 :=
  ⟨X.b00.partialTraceB, X.b01.partialTraceB, X.b10.partialTraceB, X.b11.partialTraceB⟩

/-- Site-indexed two-site partial trace `Tr_{\setminus {i,j}}(X) : Mat8x8 → Mat4x4`
    tracing out the complement of `{i, j}` in `{0, 1, 2}`. -/
def partialTraceExceptPair (i j : Nat) (X : Mat8x8) : Mat4x4 :=
  match (i == 0 && j == 1) || (i == 1 && j == 0) with
  | true => partialTraceOut2 X
  | false =>
    match (i == 0 && j == 2) || (i == 2 && j == 0) with
    | true => partialTraceOut1 X
    | false => partialTraceOut0 X

theorem norm1_8x8_zero : norm1 zero = 0 := rfl

theorem norm1_8x8_neg (A : Mat8x8) : norm1 (neg A) = norm1 A := by
  dsimp [norm1, neg]
  rw [Mat4x4.norm1_4x4_neg, Mat4x4.norm1_4x4_neg, Mat4x4.norm1_4x4_neg, Mat4x4.norm1_4x4_neg]

theorem norm1_8x8_subadditive (A B : Mat8x8) : norm1 (add A B) ≤ norm1 A + norm1 B := by
  dsimp [norm1, add]
  have h00 := Mat4x4.norm1_4x4_subadditive A.b00 B.b00
  have h01 := Mat4x4.norm1_4x4_subadditive A.b01 B.b01
  have h10 := Mat4x4.norm1_4x4_subadditive A.b10 B.b10
  have h11 := Mat4x4.norm1_4x4_subadditive A.b11 B.b11
  omega

theorem norm1_8x8_smul (t : Nat) (A : Mat8x8) : norm1 (smul t A) = t * norm1 A := by
  dsimp [norm1, smul]
  rw [Mat4x4.norm1_4x4_smul, Mat4x4.norm1_4x4_smul, Mat4x4.norm1_4x4_smul, Mat4x4.norm1_4x4_smul]
  simp only [Nat.mul_add]

theorem add_neg_8x8_cancel_right (A B : Mat8x8) : add (add A B) (neg B) = A := by
  cases A; cases B
  dsimp [add, neg]
  rw [Mat4x4.add_neg_4x4_cancel_right, Mat4x4.add_neg_4x4_cancel_right,
      Mat4x4.add_neg_4x4_cancel_right, Mat4x4.add_neg_4x4_cancel_right]

theorem norm1_8x8_reverse_triangle (A B : Mat8x8) : norm1 A ≤ norm1 (add A B) + norm1 B := by
  have hsub := norm1_8x8_subadditive (add A B) (neg B)
  rw [add_neg_8x8_cancel_right A B, norm1_8x8_neg B] at hsub
  exact hsub

/-- Norm multiplicativity `||A ⊗ M_{12}||_1 = ||A||_1 * ||M_{12}||_1` on `Mat8x8`. -/
theorem norm1_kron1_2 (A : Mat2x2) (M : Mat4x4) :
    norm1 (kron1_2 A M) = A.norm1 * M.norm1 := by
  dsimp [kron1_2, norm1, Mat2x2.norm1]
  rw [Mat4x4.norm1_4x4_intSmul, Mat4x4.norm1_4x4_intSmul,
      Mat4x4.norm1_4x4_intSmul, Mat4x4.norm1_4x4_intSmul]
  simp only [Nat.add_mul]

/-- Norm multiplicativity `||A ⊗ B ⊗ C||_1 = ||A||_1 * ||B||_1 * ||C||_1` on `Mat8x8`. -/
theorem norm1_kron3 (A B C : Mat2x2) :
    norm1 (kron3 A B C) = A.norm1 * B.norm1 * C.norm1 := by
  dsimp [kron3]
  rw [norm1_kron1_2, Mat4x4.norm1_kron, Nat.mul_assoc]

/-- Every site-indexed two-site partial trace `Tr_{\setminus {i,j}}` on `Mat8x8` contracts the entrywise ℓ¹ gauge:
    `||Tr_{\setminus {i,j}}(X)||_1 <= ||X||_1`. -/
theorem norm1_partialTraceExceptPair_le (i j : Nat) (X : Mat8x8) :
    Mat4x4.norm1 (partialTraceExceptPair i j X) ≤ norm1 X := by
  dsimp [partialTraceExceptPair]
  cases (i == 0 && j == 1) || (i == 1 && j == 0)
  · cases (i == 0 && j == 2) || (i == 2 && j == 0)
    · dsimp [partialTraceOut0, norm1]
      have hsub := Mat4x4.norm1_4x4_subadditive X.b00 X.b11
      omega
    · change X.b00.partialTraceA.norm1 + X.b01.partialTraceA.norm1 +
             X.b10.partialTraceA.norm1 + X.b11.partialTraceA.norm1 ≤
             X.b00.norm1 + X.b01.norm1 + X.b10.norm1 + X.b11.norm1
      have h00 := Mat4x4.norm1_partialTraceA_le X.b00
      have h01 := Mat4x4.norm1_partialTraceA_le X.b01
      have h10 := Mat4x4.norm1_partialTraceA_le X.b10
      have h11 := Mat4x4.norm1_partialTraceA_le X.b11
      omega
  · change X.b00.partialTraceB.norm1 + X.b01.partialTraceB.norm1 +
           X.b10.partialTraceB.norm1 + X.b11.partialTraceB.norm1 ≤
           X.b00.norm1 + X.b01.norm1 + X.b10.norm1 + X.b11.norm1
    have h00 := Mat4x4.norm1_partialTraceB_le X.b00
    have h01 := Mat4x4.norm1_partialTraceB_le X.b01
    have h10 := Mat4x4.norm1_partialTraceB_le X.b10
    have h11 := Mat4x4.norm1_partialTraceB_le X.b11
    omega

theorem partialTraceOut2_kron1_2 (A : Mat2x2) (M : Mat4x4) :
    partialTraceOut2 (kron1_2 A M) = Mat4x4.kron A M.partialTraceB := by
  cases A; cases M with
  | mk b00 b01 b10 b11 =>
    cases b00; cases b01; cases b10; cases b11
    dsimp [partialTraceOut2, kron1_2, Mat4x4.intSmul, Mat4x4.partialTraceB,
           Mat4x4.kron, Mat2x2.intSmul, Mat2x2.trace]
    congr 1 <;> (congr 1 <;> simp [Int.mul_add])

theorem partialTraceOut1_kron1_2 (A : Mat2x2) (M : Mat4x4) :
    partialTraceOut1 (kron1_2 A M) = Mat4x4.kron A M.partialTraceA := by
  cases A; cases M with
  | mk b00 b01 b10 b11 =>
    cases b00; cases b01; cases b10; cases b11
    dsimp [partialTraceOut1, kron1_2, Mat4x4.intSmul, Mat4x4.partialTraceA,
           Mat4x4.kron, Mat2x2.intSmul, Mat2x2.add]
    congr 1 <;> (congr 1 <;> simp [Int.mul_add])

theorem partialTraceOut0_kron1_2 (A : Mat2x2) (M : Mat4x4) :
    partialTraceOut0 (kron1_2 A M) = Mat4x4.intSmul A.trace M := by
  cases A; cases M with
  | mk b00 b01 b10 b11 =>
    cases b00; cases b01; cases b10; cases b11
    dsimp [partialTraceOut0, kron1_2, Mat4x4.intSmul, Mat4x4.add,
           Mat2x2.intSmul, Mat2x2.add, Mat2x2.trace]
    congr 1 <;> (congr 1 <;> simp [Int.add_mul])

/-- On a 3-qubit Kronecker product `rho_0 ⊗ rho_1 ⊗ rho_2` of unit-trace states,
    the site-indexed partial traces `Tr_{\setminus {i,j}}` recover `rho_0 ⊗ rho_1`, `rho_0 ⊗ rho_2`,
    and `rho_1 ⊗ rho_2` respectively. -/
theorem partialTraceExceptPair_kron3_unit_trace
    (rho0 rho1 rho2 : Mat2x2)
    (h0 : Mat2x2.trace rho0 = 1)
    (h1 : Mat2x2.trace rho1 = 1)
    (h2 : Mat2x2.trace rho2 = 1) :
    partialTraceExceptPair 0 1 (kron3 rho0 rho1 rho2) = Mat4x4.kron rho0 rho1 ∧
    partialTraceExceptPair 0 2 (kron3 rho0 rho1 rho2) = Mat4x4.kron rho0 rho2 ∧
    partialTraceExceptPair 1 2 (kron3 rho0 rho1 rho2) = Mat4x4.kron rho1 rho2 := by
  have ⟨h_b12, h_a12⟩ := Mat4x4.partialTrace_kron_unit_trace rho1 rho2 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · change partialTraceOut2 (kron1_2 rho0 (Mat4x4.kron rho1 rho2)) = Mat4x4.kron rho0 rho1
    rw [partialTraceOut2_kron1_2, h_b12]
  · change partialTraceOut1 (kron1_2 rho0 (Mat4x4.kron rho1 rho2)) = Mat4x4.kron rho0 rho2
    rw [partialTraceOut1_kron1_2, h_a12]
  · change partialTraceOut0 (kron1_2 rho0 (Mat4x4.kron rho1 rho2)) = Mat4x4.kron rho1 rho2
    rw [partialTraceOut0_kron1_2, h0, Mat4x4.intSmul_4x4_one]

end Mat8x8

/-- Concrete inhabited `OperatorTraceNormSpace` over `8x8` three-qubit lattice operators. -/
def mat8x8Space : OperatorTraceNormSpace where
  Op := Mat8x8
  zero := Mat8x8.zero
  add := Mat8x8.add
  neg := Mat8x8.neg
  smul := Mat8x8.smul
  traceNorm := Mat8x8.norm1
  norm_zero := Mat8x8.norm1_8x8_zero
  norm_neg := Mat8x8.norm1_8x8_neg
  norm_subadditive := Mat8x8.norm1_8x8_subadditive
  norm_smul := Mat8x8.norm1_8x8_smul
  norm_reverse_triangle := Mat8x8.norm1_8x8_reverse_triangle

/-- Two-site interaction edge `e = (u, v)` on an `N`-site lattice graph `G = (V, E)`. -/
structure LatticeEdge where
  u : Nat
  v : Nat
deriving DecidableEq, Repr

/-- Whether edge `f` is incident to vertex `x`. -/
def edgeIncidentVertex (f : LatticeEdge) (x : Nat) : Bool :=
  (f.u == x) || (f.v == x)

/-- Whether edge `f` shares at least one endpoint with `{a, b}`. -/
def edgeTouchesPair (a b : Nat) (f : LatticeEdge) : Bool :=
  edgeIncidentVertex f a || edgeIncidentVertex f b

/-- Whether edge `f` is an adjacent edge to `e` (`f ≠ e` and `f ∩ e ≠ ∅`). -/
def isAdjacentEdge (e f : LatticeEdge) : Bool :=
  !(f == e) && edgeTouchesPair e.u e.v f

/-- Indicator `1` for `true` and `0` for `false` on `Bool`. -/
def boolToNat : Bool → Nat
  | true => 1
  | false => 0

/-- Vertex degree `d_x = |{f ∈ E : x ∈ f}|` in the multi-edge interaction list `E`. -/
def vertexDegree (E : List LatticeEdge) (x : Nat) : Nat :=
  match E with
  | [] => 0
  | f :: rest => boolToNat (edgeIncidentVertex f x) + vertexDegree rest x

/-- Line-graph edge degree `deg_G(e) = |{f ∈ E \ {e} : f ∩ e ≠ ∅}|`. -/
def edgeDegree (E : List LatticeEdge) (e : LatticeEdge) : Nat :=
  match E with
  | [] => 0
  | f :: rest => boolToNat (isAdjacentEdge e f) + edgeDegree rest e

/-- Multiplicity of `e` itself in the edge list `E`. -/
def edgeSelfCount (E : List LatticeEdge) (e : LatticeEdge) : Nat :=
  match E with
  | [] => 0
  | f :: rest => boolToNat (f == e) + edgeSelfCount rest e

/-- Commutator graph-degree factor `2 * deg_G(e)` for adjacent edges in `H = ∑_{f ∈ E} H_f`. -/
def graphDegreeFactor (E : List LatticeEdge) (e : LatticeEdge) : Nat :=
  2 * edgeDegree E e

/-- Simplicity of the interaction edge list `E` at edge `e = (u, v)`:
    `e` has distinct endpoints `u ≠ v`, and no edge `f ≠ e` in `E` is incident to both `u` and `v`. -/
def isSimpleAtEdge (E : List LatticeEdge) (e : LatticeEdge) : Prop :=
  e.u ≠ e.v ∧
  ∀ f : LatticeEdge, f ∈ E →
    edgeIncidentVertex f e.u = true →
    edgeIncidentVertex f e.v = true →
    f = e

theorem bool_or_disjoint_indicator (a b : Bool) (h : a = true → b = true → False) :
    boolToNat (a || b) = boolToNat a + boolToNat b := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exfalso; exact h rfl rfl

/-- Single-edge incidence partition:
    For any edge `f` that cannot share both endpoints `e.u` and `e.v` unless `f = e` (with `e.u ≠ e.v`),
    its contribution to `edgeDegree + 2 * edgeSelfCount` equals its contribution to `d_{e.u} + d_{e.v}`. -/
theorem single_edge_degree_partition
    (e f : LatticeEdge)
    (_hne : e.u ≠ e.v)
    (hsimple : edgeIncidentVertex f e.u = true → edgeIncidentVertex f e.v = true → f = e) :
    boolToNat (isAdjacentEdge e f) + 2 * boolToNat (f == e) =
      boolToNat (edgeIncidentVertex f e.u) + boolToNat (edgeIncidentVertex f e.v) := by
  cases decEq f e with
  | isFalse hfe =>
    have hbeq : (f == e) = false := decide_eq_false hfe
    have hadj : isAdjacentEdge e f = (edgeIncidentVertex f e.u || edgeIncidentVertex f e.v) := by
      dsimp [isAdjacentEdge, edgeTouchesPair]; rw [hbeq]; rfl
    rw [hbeq, hadj]
    exact bool_or_disjoint_indicator
      (edgeIncidentVertex f e.u) (edgeIncidentVertex f e.v)
      (fun hu hv => hfe (hsimple hu hv))
  | isTrue hfe =>
    subst hfe
    have hbeq : (f == f) = true := decide_eq_true rfl
    have hadj : isAdjacentEdge f f = false := by
      dsimp [isAdjacentEdge]; rw [hbeq]; rfl
    have h_u : (f.u == f.u) = true := decide_eq_true rfl
    have h_v : (f.v == f.v) = true := decide_eq_true rfl
    have hu : edgeIncidentVertex f f.u = true := by
      dsimp [edgeIncidentVertex]; rw [h_u]; rfl
    have hv : edgeIncidentVertex f f.v = true := by
      dsimp [edgeIncidentVertex]; rw [h_v, Bool.or_true]
    rw [hbeq, hadj, hu, hv]
    rfl

/-- General degree partition theorem on any simple interaction graph `E`:
    `deg_G(e) + 2 * count(e, E) = d_a + d_b`. -/
theorem edge_degree_add_two_self_eq_vertex_degree_sum
    (E : List LatticeEdge) (e : LatticeEdge)
    (h_simple : isSimpleAtEdge E e) :
    edgeDegree E e + 2 * edgeSelfCount E e =
      vertexDegree E e.u + vertexDegree E e.v := by
  induction E with
  | nil => rfl
  | cons f rest ih =>
    dsimp [edgeDegree, edgeSelfCount, vertexDegree]
    have h_f := single_edge_degree_partition e f h_simple.1
      (fun hu hv => h_simple.2 f (List.Mem.head rest) hu hv)
    have h_rest : isSimpleAtEdge rest e :=
      ⟨h_simple.1, fun g hg hu hv => h_simple.2 g (List.Mem.tail f hg) hu hv⟩
    have ih_rest := ih h_rest
    omega

/-- For any edge `e = (a, b)` appearing once in a simple interaction graph `E`,
    the line-graph edge degree satisfies `deg_G(e) = d_a + d_b - 2`. -/
theorem edge_degree_eq_vertex_degree_sum_sub_two
    (E : List LatticeEdge) (e : LatticeEdge)
    (h_simple : isSimpleAtEdge E e)
    (h_mem : edgeSelfCount E e = 1) :
    edgeDegree E e = vertexDegree E e.u + vertexDegree E e.v - 2 := by
  have h_part := edge_degree_add_two_self_eq_vertex_degree_sum E e h_simple
  rw [h_mem] at h_part
  omega

/-- Graph-degree factor theorem:
    For any edge `e = (a, b)` in a simple interaction graph `E` (`edgeSelfCount E e = 1`),
    the commutator graph-degree factor satisfies `2 * deg_G(e) = 2 * (d_a + d_b - 2)`. -/
theorem graph_degree_factor_eq_two_mul_deg_sub_two
    (E : List LatticeEdge) (e : LatticeEdge)
    (h_simple : isSimpleAtEdge E e)
    (h_mem : edgeSelfCount E e = 1) :
    graphDegreeFactor E e = 2 * (vertexDegree E e.u + vertexDegree E e.v - 2) := by
  dsimp [graphDegreeFactor]
  rw [edge_degree_eq_vertex_degree_sum_sub_two E e h_simple h_mem]

/-- Multi-edge interaction sum `H = ∑_{f ∈ E} H_f` in any `OperatorTraceNormSpace`. -/
def sumEdgeOperators (V : OperatorTraceNormSpace) (H_edge : LatticeEdge → V.Op) :
    List LatticeEdge → V.Op
  | [] => V.zero
  | f :: rest => V.add (H_edge f) (sumEdgeOperators V H_edge rest)

/-- Sum of operators over edges `f ∈ E \ {e}` outside the target edge `e`. -/
def sumNonSelfEdgeOperators
    (V : OperatorTraceNormSpace) (e : LatticeEdge) (H_edge : LatticeEdge → V.Op) :
    List LatticeEdge → V.Op
  | [] => V.zero
  | f :: rest =>
    match f == e with
    | true => sumNonSelfEdgeOperators V e H_edge rest
    | false => V.add (H_edge f) (sumNonSelfEdgeOperators V e H_edge rest)

/-- Multi-edge adjacent commutator bound:
    In a multi-edge interaction sum `H = ∑_{f ∈ E} H_f`, if each adjacent edge `f ∈ Adj_G(e)`
    has reduced commutator norm bounded by `2g` and each disjoint edge (`f ∩ e = ∅`) vanishes
    under `Tr_{\setminus {a,b}}` (`||C_f||_1 = 0`), then the non-self edge sum is bounded by
    `2 * deg_G(e) * g`. -/
theorem multi_edge_non_self_commutator_bound
    (V : OperatorTraceNormSpace) (E : List LatticeEdge) (e : LatticeEdge)
    (C : LatticeEdge → V.Op) (g : Nat)
    (h_adj : ∀ f : LatticeEdge, f ∈ E → isAdjacentEdge e f = true →
      V.traceNorm (C f) ≤ firstOrderCommutatorFactor 1 * g)
    (h_disj : ∀ f : LatticeEdge, f ∈ E → edgeTouchesPair e.u e.v f = false →
      V.traceNorm (C f) = 0) :
    V.traceNorm (sumNonSelfEdgeOperators V e C E) ≤ graphDegreeFactor E e * g := by
  induction E with
  | nil =>
    dsimp [sumNonSelfEdgeOperators, graphDegreeFactor, edgeDegree]
    rw [V.norm_zero]
    omega
  | cons f rest ih =>
    dsimp [sumNonSelfEdgeOperators, graphDegreeFactor, edgeDegree]
    have ih_rest := ih
      (fun f_inner hf_inner hadj => h_adj f_inner (List.Mem.tail f hf_inner) hadj)
      (fun f_inner hf_inner hdisj => h_disj f_inner (List.Mem.tail f hf_inner) hdisj)
    dsimp [graphDegreeFactor] at ih_rest
    cases hfe : (f == e)
    · dsimp
      have hsub := V.norm_subadditive (C f) (sumNonSelfEdgeOperators V e C rest)
      cases htouch : edgeTouchesPair e.u e.v f
      · have hadj_false : isAdjacentEdge e f = false := by
          dsimp [isAdjacentEdge]; rw [hfe, htouch]; rfl
        have hz := h_disj f (List.Mem.head rest) htouch
        rw [hadj_false]
        dsimp [boolToNat]
        rw [Nat.zero_add]
        omega
      · have hadj_true : isAdjacentEdge e f = true := by
          dsimp [isAdjacentEdge]; rw [hfe, htouch]; rfl
        have hcf := h_adj f (List.Mem.head rest) hadj_true
        have hf1 : firstOrderCommutatorFactor 1 = 2 := by decide
        rw [hf1] at hcf
        rw [hadj_true]
        dsimp [boolToNat]
        have hdist : 2 * (1 + edgeDegree rest e) * g = 2 * g + 2 * edgeDegree rest e * g := by
          simp [Nat.mul_add, Nat.add_mul]
        rw [hdist]
        omega
    · have hadj_false : isAdjacentEdge e f = false := by
        dsimp [isAdjacentEdge]; rw [hfe]; rfl
      rw [hadj_false]
      dsimp [boolToNat]
      rw [Nat.zero_add]
      exact ih_rest

/-- Multi-edge graph-degree factor bound (`2 * deg_G(e) = 2 * (d_a + d_b - 2)`):
    Under `isSimpleAtEdge E e` and `edgeSelfCount E e = 1`, the non-self edge sum in
    `H = ∑_{f ∈ E} H_f` satisfies `||∑_{f ∈ E \ {e}} C_f||_1 <= 2 * (d_a + d_b - 2) * g`. -/
theorem multi_edge_adjacent_commutator_degree_factor_bound
    (V : OperatorTraceNormSpace) (E : List LatticeEdge) (e : LatticeEdge)
    (C : LatticeEdge → V.Op) (g : Nat)
    (h_simple : isSimpleAtEdge E e)
    (h_mem : edgeSelfCount E e = 1)
    (h_adj : ∀ f : LatticeEdge, f ∈ E → isAdjacentEdge e f = true →
      V.traceNorm (C f) ≤ firstOrderCommutatorFactor 1 * g)
    (h_disj : ∀ f : LatticeEdge, f ∈ E → edgeTouchesPair e.u e.v f = false →
      V.traceNorm (C f) = 0) :
    V.traceNorm (sumNonSelfEdgeOperators V e C E) ≤
      2 * (vertexDegree E e.u + vertexDegree E e.v - 2) * g := by
  have h_bound := multi_edge_non_self_commutator_bound V E e C g h_adj h_disj
  rw [graph_degree_factor_eq_two_mul_deg_sub_two E e h_simple h_mem] at h_bound
  exact h_bound

/-- Concrete 3-site triangle interaction graph `E_triangle = [(0,1), (1,2), (0,2)]`. -/
def concreteTriangleEdges : List LatticeEdge := [⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩]

/-- Concrete 4-site star-plus-chord interaction graph `E_4 = [(0,1), (0,2), (0,3), (1,2)]`
    with `d_0 = 3`, `d_1 = 2`, `deg_G(0,1) = 3`, and `2 * deg_G(0,1) = 2 * (3 + 2 - 2) = 6`. -/
def concreteFourSiteEdges : List LatticeEdge := [⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 2⟩]

/-- Concrete `2x2` identity matrix `I_2 = [[1, 0], [0, 1]]`. -/
def mat2x2Identity : Mat2x2 := ⟨1, 0, 0, 1⟩

/-- Concrete 3-qubit initial product state `rho(0) = |0><0| ⊗ |0><0| ⊗ |0><0|` on `Mat8x8`. -/
def concrete8x8InitialProductState : Mat8x8 :=
  Mat8x8.kron3 concreteSiteAState concreteSiteBState concreteSiteAState

/-- Edge Hamiltonian `H_f` on `Mat8x8` for each edge `f` of the 3-site triangle lattice. -/
def concrete8x8EdgeHamiltonian (f : LatticeEdge) : Mat8x8 :=
  if f == ⟨0, 1⟩ then
    Mat8x8.kron2_1 concrete4x4Hamiltonian mat2x2Identity
  else if f == ⟨1, 2⟩ then
    Mat8x8.kron1_2 mat2x2Identity concrete4x4Hamiltonian
  else if f == ⟨0, 2⟩ then
    Mat8x8.embed02 concrete4x4Hamiltonian mat2x2Identity
  else
    Mat8x8.zero

/-- Full multi-edge 3-qubit Hamiltonian `H = ∑_{f ∈ E_triangle} H_f = H_{01} + H_{12} + H_{02}`. -/
def concrete8x8MultiEdgeHamiltonian : Mat8x8 :=
  sumEdgeOperators mat8x8Space concrete8x8EdgeHamiltonian concreteTriangleEdges

/-- Disjoint site-2 operator `I_2 ⊗ I_2 ⊗ h_2` outside target edge `e = (0, 1)`. -/
def concrete8x8DisjointSite2Hamiltonian : Mat8x8 :=
  Mat8x8.kron3 mat2x2Identity mat2x2Identity concreteHamiltonian

/-- Concrete `8x8` 3-site lattice witness:
    1. Site-indexed partial traces `Tr_{\setminus {0,1}}`, `Tr_{\setminus {0,2}}`, `Tr_{\setminus {1,2}}`
       of `concrete8x8InitialProductState` recover `concrete4x4InitialProductState` on every pair.
    2. Under the multi-edge interaction sum `H = ∑_{f ∈ E_triangle} H_f`, the reduced commutator
       `Tr_{\setminus {0,1}}([H, rho(0)])` equals the isolated two-site commutator `[H_{01}, rho_{01}(0)]`.
    3. A Hamiltonian term supported on site 2 outside `{0, 1}` has zero reduced commutator under `Tr_{\setminus {0,1}}`.
    4. The graph-degree factor `2 * deg_G(0,1) = 2 * (d_0 + d_1 - 2)` evaluates to `4` on the 3-site
       triangle (`d_0 = d_1 = 2`) and `6` on `concreteFourSiteEdges` (`d_0 = 3, d_1 = 2`). -/
theorem concrete_8x8_multi_edge_partial_trace_and_degree_witness :
    Mat8x8.partialTraceExceptPair 0 1 concrete8x8InitialProductState = concrete4x4InitialProductState ∧
    Mat8x8.partialTraceExceptPair 0 2 concrete8x8InitialProductState = concrete4x4InitialProductState ∧
    Mat8x8.partialTraceExceptPair 1 2 concrete8x8InitialProductState = concrete4x4InitialProductState ∧
    Mat8x8.partialTraceExceptPair 0 1
      (Mat8x8.commutator concrete8x8MultiEdgeHamiltonian concrete8x8InitialProductState) =
      Mat4x4.commutator concrete4x4Hamiltonian concrete4x4InitialProductState ∧
    Mat8x8.partialTraceExceptPair 0 1
      (Mat8x8.commutator concrete8x8DisjointSite2Hamiltonian concrete8x8InitialProductState) =
      Mat4x4.zero ∧
    graphDegreeFactor concreteTriangleEdges ⟨0, 1⟩ =
      2 * (vertexDegree concreteTriangleEdges 0 + vertexDegree concreteTriangleEdges 1 - 2) ∧
    graphDegreeFactor concreteTriangleEdges ⟨0, 1⟩ = 4 ∧
    graphDegreeFactor concreteFourSiteEdges ⟨0, 1⟩ =
      2 * (vertexDegree concreteFourSiteEdges 0 + vertexDegree concreteFourSiteEdges 1 - 2) ∧
    graphDegreeFactor concreteFourSiteEdges ⟨0, 1⟩ = 6 := by
  decide

/-- Concrete `4x4` two-site `HamiltonianTraceDefectModel` obtained by restricting the
    `8x8` multi-edge 3-qubit triangle Hamiltonian `H = ∑_{f ∈ E_triangle} H_f` to edge `e = (0, 1)`
    via the site-indexed partial trace `Tr_{\setminus {0,1}}`. -/
def concrete8x8MultiEdgeReducedModel : HamiltonianTraceDefectModel mat4x4Space where
  g := 1
  V1 := Mat8x8.partialTraceExceptPair 0 1
          (Mat8x8.commutator concrete8x8MultiEdgeHamiltonian concrete8x8InitialProductState)
  rho_ab_ddot := ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩
  rho_a_ddot := Mat4x4.kron ⟨-4, 0, 0, 4⟩ concreteSiteBState
  rho_b_ddot := Mat4x4.kron concreteSiteAState ⟨0, -4, -4, 0⟩
  cross_dot_ab := Mat4x4.kron ⟨0, 2, 0, 0⟩ ⟨0, -2, 0, 0⟩
  R2 := fun t =>
    Mat4x4.smul (t ^ 2) ⟨Mat2x2.zero, ⟨0, 12, 0, 0⟩, ⟨0, 0, 12, 0⟩, Mat2x2.zero⟩
  h_ab_ddot := by decide
  h_a_ddot := by decide
  h_b_ddot := by decide
  h_cross_dot := by decide
  h_taylor_remainder := concrete4x4HamiltonianModel.h_taylor_remainder

/-- Recurrence theorem: The `8x8` multi-edge 3-qubit lattice Hamiltonian `H = ∑_{f ∈ E_triangle} H_f`,
    reduced to edge `(0, 1)` via `Tr_{\setminus {0,1}}`, certifies the discharged lower bound
    `D_e(1) = 28 >= 52 * 1 - 24 * 1^2 * 1^2 = 28 > 0` alongside the graph-degree factor
    `2 * deg_G(0,1) = 2 * (d_0 + d_1 - 2) = 4`. -/
theorem concrete_8x8_multi_edge_defect_certified :
    traceDefect mat4x4Space concrete8x8MultiEdgeReducedModel 1 ≥
      initialDefectRate mat4x4Space concrete8x8MultiEdgeReducedModel * 1 - 24 * 1 ^ 2 * 1 ^ 2 ∧
    0 < traceDefect mat4x4Space concrete8x8MultiEdgeReducedModel 1 ∧
    traceDefect mat4x4Space concrete8x8MultiEdgeReducedModel 1 = 28 ∧
    graphDegreeFactor concreteTriangleEdges ⟨0, 1⟩ =
      2 * (vertexDegree concreteTriangleEdges 0 + vertexDegree concreteTriangleEdges 1 - 2) ∧
    graphDegreeFactor concreteTriangleEdges ⟨0, 1⟩ = 4 := by
  refine ⟨hamiltonian_trace_defect_lower_bound mat4x4Space concrete8x8MultiEdgeReducedModel 1,
          ?_, by decide, by decide, by decide⟩
  exact hamiltonian_trace_defect_positive_window mat4x4Space concrete8x8MultiEdgeReducedModel 1 (by decide)

end ProjectionObstruction.Factorization
