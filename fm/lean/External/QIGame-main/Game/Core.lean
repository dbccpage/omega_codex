import Mathlib.Tactic.Have

/-!
# The objects of the game, without Mathlib's mathematics

Following the Natural Number Game, the game loads no algebra, numbers or matrices from
Mathlib, only one small tactic file. Loading Mathlib's matrices costs about half a minute
per level on a player's PC.

The numbers, operators and states of the game are therefore symbols. Everything known about
them is collected in one structure, `QI.Model`: a type of numbers, a type of `n × n`
matrices and a type of vectors for each `n`, the operations on them, the named operators and
states, and every rule handed to the player. The game works in one model fixed once and for
all by `opaque`. Lean's kernel never unfolds an `opaque` constant, so the only facts about
the model that a proof can use are the fields of `Model`.

What this does and does not give. A statement proved in the game is a statement about
`theModel`. `Model/Transfer.lean` turns every such proof into a proof for an arbitrary
model, checked by Lean's kernel, and specialises it to the complex matrices; each level is
restated there with Mathlib's operations.

`opaque` needs to know that some model exists. Among the rules is `1 ≠ 0`, so a model
needs numbers, matrices and tensor products, which the game does not load. That a model
exists is therefore postulated (`Model.exists`, the only axiom of the game); the proof is
`QIModel.matrixModel` in `Model/Matrices.lean`. The transferred theorems take the model as
an argument and do not use the postulate.
-/

namespace QI

/-! ## Three small classes, so that one rule name serves numbers, matrices and vectors -/

/-- A type with addition, negation and zero satisfying the rules of an abelian group. -/
class AddGroup (V : Type) extends Add V, Neg V where
  zero : V
  add_assoc : ∀ a b c : V, a + b + c = a + (b + c)
  add_comm : ∀ a b : V, a + b = b + a
  zero_add : ∀ a : V, zero + a = a
  add_zero : ∀ a : V, a + zero = a
  neg_add_cancel : ∀ a : V, -a + a = zero
  add_neg_cancel : ∀ a : V, a + -a = zero
  neg_add_cancel_left : ∀ a b : V, -a + (a + b) = b
  add_neg_cancel_left : ∀ a b : V, a + (-a + b) = b
  neg_neg : ∀ a : V, - -a = a

instance {V : Type} [AddGroup V] : OfNat V 0 := ⟨AddGroup.zero⟩

/-- A ring, not assumed commutative. -/
class Ring (R : Type) extends AddGroup R, Mul R where
  one : R
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, one * a = a
  mul_one : ∀ a : R, a * one = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  mul_neg : ∀ a b : R, a * -b = -(a * b)
  neg_mul : ∀ a b : R, -a * b = -(a * b)
  zero_mul : ∀ a : R, toAddGroup.zero * a = toAddGroup.zero
  mul_zero : ∀ a : R, a * toAddGroup.zero = toAddGroup.zero

instance {R : Type} [Ring R] : OfNat R 1 := ⟨Ring.one⟩

/-- Multiplication of the elements of `M` by numbers from `K`. -/
class Module (K M : Type) [Ring K] [AddGroup M] extends SMul K M where
  smul_smul : ∀ (a b : K) (x : M), a • b • x = (a * b) • x
  one_smul : ∀ x : M, (1 : K) • x = x
  smul_add : ∀ (a : K) (x y : M), a • (x + y) = a • x + a • y
  add_smul : ∀ (a b : K) (x : M), (a + b) • x = a • x + b • x
  neg_smul : ∀ (a : K) (x : M), -a • x = -(a • x)
  smul_neg : ∀ (a : K) (x : M), a • -x = -(a • x)

/-! ## Everything the game assumes -/

/-- The numbers, matrices, vectors, named objects and rules of the game. -/
structure Model where
  /-- the numbers -/
  K : Type
  /-- the `n × n` matrices -/
  Mat : Nat → Type
  /-- the vectors with `n` components -/
  Vec : Nat → Type
  [ringK : Ring K]
  [ringMat : ∀ n, Ring (Mat n)]
  [groupVec : ∀ n, AddGroup (Vec n)]
  [modMat : ∀ n, Module K (Mat n)]
  [modVec : ∀ n, Module K (Vec n)]
  -- numbers
  mul_comm : ∀ a b : K, a * b = b * a
  I : K
  I_mul_I : I * I = -1
  two : K
  two_mul : ∀ a : K, two * a = a + a
  c : K
  c_norm : c * c * two = 1
  -- numbers and matrix products
  two_smul : ∀ {n} (A : Mat n), two • A = A + A
  smul_mul_assoc : ∀ {n} (a : K) (A B : Mat n), a • A * B = a • (A * B)
  mul_smul_comm : ∀ {n} (a : K) (A B : Mat n), A * a • B = a • (A * B)
  -- single-qubit operators
  X : Mat 2
  Z : Mat 2
  Y : Mat 2
  H : Mat 2
  X_sq : X * X = 1
  Z_sq : Z * Z = 1
  X_mul_Z : X * Z = -(Z * X)
  Y_def : Y = I • (X * Z)
  H_def : H = c • (X + Z)
  -- tensor product of matrices
  kron : ∀ {m n}, Mat m → Mat n → Mat (m * n)
  kron_mul : ∀ {m n} (A : Mat m) (B : Mat n) (C : Mat m) (D : Mat n),
    kron A B * kron C D = kron (A * C) (B * D)
  one_kron_one : ∀ {m n}, kron (1 : Mat m) (1 : Mat n) = 1
  neg_kron : ∀ {m n} (A : Mat m) (B : Mat n), kron (-A) B = -kron A B
  kron_neg : ∀ {m n} (A : Mat m) (B : Mat n), kron A (-B) = -kron A B
  add_kron : ∀ {m n} (A A' : Mat m) (B : Mat n), kron (A + A') B = kron A B + kron A' B
  kron_add : ∀ {m n} (A : Mat m) (B B' : Mat n), kron A (B + B') = kron A B + kron A B'
  smul_kron : ∀ {m n} (a : K) (A : Mat m) (B : Mat n), kron (a • A) B = a • kron A B
  kron_smul : ∀ {m n} (a : K) (A : Mat m) (B : Mat n), kron A (a • B) = a • kron A B
  -- trace
  trace : ∀ {n}, Mat n → K
  trace_kron : ∀ {m n} (A : Mat m) (B : Mat n), trace (kron A B) = trace A * trace B
  trace_mul_comm : ∀ {n} (A B : Mat n), trace (A * B) = trace (B * A)
  trace_add : ∀ {n} (A B : Mat n), trace (A + B) = trace A + trace B
  trace_smul : ∀ {n} (a : K) (A : Mat n), trace (a • A) = a * trace A
  -- adjoint
  adjoint : ∀ {n}, Mat n → Mat n
  adjoint_kron : ∀ {m n} (A : Mat m) (B : Mat n), adjoint (kron A B) = kron (adjoint A) (adjoint B)
  adjoint_mul : ∀ {n} (A B : Mat n), adjoint (A * B) = adjoint B * adjoint A
  adjoint_adjoint : ∀ {n} (A : Mat n), adjoint (adjoint A) = A
  adjoint_one : ∀ {n}, adjoint (1 : Mat n) = 1
  -- matrices acting on vectors
  mulVec : ∀ {n}, Mat n → Vec n → Vec n
  mulVec_add : ∀ {n} (A : Mat n) (u v : Vec n), mulVec A (u + v) = mulVec A u + mulVec A v
  mulVec_smul : ∀ {n} (A : Mat n) (a : K) (u : Vec n), mulVec A (a • u) = a • mulVec A u
  mulVec_neg : ∀ {n} (A : Mat n) (u : Vec n), mulVec A (-u) = -mulVec A u
  mulVec_mulVec : ∀ {n} (A B : Mat n) (u : Vec n), mulVec A (mulVec B u) = mulVec (A * B) u
  one_mulVec : ∀ {n} (u : Vec n), mulVec 1 u = u
  add_mulVec : ∀ {n} (A B : Mat n) (u : Vec n), mulVec (A + B) u = mulVec A u + mulVec B u
  smul_mulVec : ∀ {n} (a : K) (A : Mat n) (u : Vec n), mulVec (a • A) u = a • mulVec A u
  neg_mulVec : ∀ {n} (A : Mat n) (u : Vec n), mulVec (-A) u = -mulVec A u
  -- tensor product of vectors
  kprod : ∀ {m n}, Vec m → Vec n → Vec (m * n)
  kron_mulVec : ∀ {m n} (A : Mat m) (B : Mat n) (u : Vec m) (v : Vec n),
    mulVec (kron A B) (kprod u v) = kprod (mulVec A u) (mulVec B v)
  neg_kprod : ∀ {m n} (u : Vec m) (v : Vec n), kprod (-u) v = -kprod u v
  kprod_neg : ∀ {m n} (u : Vec m) (v : Vec n), kprod u (-v) = -kprod u v
  -- single-qubit and two-qubit states
  ket0 : Vec 2
  ket1 : Vec 2
  X_ket0 : mulVec X ket0 = ket1
  X_ket1 : mulVec X ket1 = ket0
  Z_ket0 : mulVec Z ket0 = ket0
  Z_ket1 : mulVec Z ket1 = -ket1
  Phi : Vec (2 * 2)
  Phi_def : Phi = c • (kprod ket0 ket0 + kprod ket1 ket1)
  -- complex conjugation of numbers and, entry by entry, of matrices (no transpose)
  cnj : K → K
  conjMat : ∀ {n}, Mat n → Mat n
  conjMat_one : ∀ {n}, conjMat (1 : Mat n) = 1
  conjMat_mul : ∀ {n} (A B : Mat n), conjMat (A * B) = conjMat A * conjMat B
  trace_conjMat : ∀ {n} (A : Mat n), trace (conjMat A) = cnj (trace A)
  trace_zero : ∀ {n}, trace (0 : Mat n) = 0
  -- the projectors onto |0⟩ and |1⟩
  P0 : Mat 2
  P1 : Mat 2
  P0_sq : P0 * P0 = P0
  P1_sq : P1 * P1 = P1
  P0_mul_P1 : P0 * P1 = 0
  P1_mul_P0 : P1 * P0 = 0
  P0_add_P1 : P0 + P1 = 1
  trace_P0 : trace P0 = 1
  trace_P1 : trace P1 = 1
  -- the projectors and the Pauli operators, and their action on the basis states
  X_mul_P0 : X * P0 = P1 * X
  X_mul_P1 : X * P1 = P0 * X
  Z_mul_P0 : Z * P0 = P0
  Z_mul_P1 : Z * P1 = -P1
  P0_ket0 : mulVec P0 ket0 = ket0
  P0_ket1 : mulVec P0 ket1 = 0
  P1_ket0 : mulVec P1 ket0 = 0
  P1_ket1 : mulVec P1 ket1 = ket1
  -- zero and linearity for the two tensor products
  zero_kron : ∀ {m n} (B : Mat n), kron (0 : Mat m) B = 0
  kron_zero : ∀ {m n} (A : Mat m), kron A (0 : Mat n) = 0
  zero_kprod : ∀ {m n} (v : Vec n), kprod (0 : Vec m) v = 0
  kprod_zero : ∀ {m n} (u : Vec m), kprod u (0 : Vec n) = 0
  add_kprod : ∀ {m n} (u u' : Vec m) (v : Vec n), kprod (u + u') v = kprod u v + kprod u' v
  kprod_add : ∀ {m n} (u : Vec m) (v v' : Vec n), kprod u (v + v') = kprod u v + kprod u v'
  smul_kprod : ∀ {m n} (a : K) (u : Vec m) (v : Vec n), kprod (a • u) v = a • kprod u v
  kprod_smul : ∀ {m n} (a : K) (u : Vec m) (v : Vec n), kprod u (a • v) = a • kprod u v
  -- partial trace over the second factor
  ptrace : ∀ {m n}, Mat (m * n) → Mat m
  ptrace_kron : ∀ {m n} (A : Mat m) (B : Mat n), ptrace (kron A B) = trace B • A
  ptrace_add : ∀ {m n} (A B : Mat (m * n)), ptrace (A + B) = ptrace A + ptrace B
  ptrace_smul : ∀ {m n} (a : K) (A : Mat (m * n)), ptrace (a • A) = a • ptrace A
  -- the adjoint of a sum, and the Hermitian named operators
  adjoint_add : ∀ {n} (A B : Mat n), adjoint (A + B) = adjoint A + adjoint B
  X_adjoint : adjoint X = X
  P0_adjoint : adjoint P0 = P0
  P1_adjoint : adjoint P1 = P1
  -- the inner product of two vectors, antilinear in the first argument
  inner : ∀ {n}, Vec n → Vec n → K
  inner_add_right : ∀ {n} (u v w : Vec n), inner u (v + w) = inner u v + inner u w
  inner_add_left : ∀ {n} (u v w : Vec n), inner (u + v) w = inner u w + inner v w
  inner_smul_right : ∀ {n} (a : K) (u v : Vec n), inner u (a • v) = a * inner u v
  inner_smul_left : ∀ {n} (a : K) (u v : Vec n), inner (a • u) v = cnj a * inner u v
  inner_mulVec : ∀ {n} (A : Mat n) (u v : Vec n), inner u (mulVec A v) = inner (mulVec (adjoint A) u) v
  inner_ket0_ket0 : inner ket0 ket0 = 1
  inner_kprod : ∀ {m n} (u u' : Vec m) (v v' : Vec n),
    inner (kprod u v) (kprod u' v') = inner u u' * inner v v'
  conj_c : cnj c = c
  -- inequalities: the numbers are not all equal, and some of them are real and not negative
  one_ne_zero : (1 : K) ≠ 0
  /-- `le a b` reads `a ≤ b`. In the intended model `b - a` is real and not negative. -/
  le : K → K → Prop
  -- `le` is a partial order. The first three rules are not handed to the player yet;
  -- `le_antisymm` with `1 ≠ 0` excludes the order in which everything is `≤` everything.
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  add_nonneg : ∀ a b : K, le 0 a → le 0 b → le 0 (a + b)
  mul_nonneg : ∀ a b : K, le 0 a → le 0 b → le 0 (a * b)
  le_add_of_nonneg_right : ∀ a b : K, le 0 b → le a (a + b)
  -- the inner product: conjugate symmetry, positivity, definiteness
  inner_conj_symm : ∀ {n} (u v : Vec n), cnj (inner u v) = inner v u
  inner_self_nonneg : ∀ {n} (u : Vec n), le 0 (inner u u)
  inner_self_eq_zero : ∀ {n} (u : Vec n), inner u u = 0 → u = 0

/-! ## A model exists: the one postulate of the game -/

/-- The postulate of the game: the rules collected in `Model` can be satisfied. The
one-point model, in which all numbers are equal, fails the rule `1 ≠ 0`. A model of complex
matrices is verified in a separate development, `QIModel.matrixModel` in
`Model/Matrices.lean`, so that the game itself can stay free of Mathlib. That proof does
not use this postulate; `Model/TransferMPS.lean` checks it. -/
axiom Model.exists : Nonempty Model

/-- The model in which the game is played. Nothing is known about it beyond the fields of
`Model`. -/
noncomputable opaque theModel : Model := Classical.choice Model.exists

-- The chosen model is noncomputable, and so is everything built on it.
noncomputable section

/-! ## The types of the game -/

/-- The numbers of the game. In the intended model they are the complex numbers. -/
def Scalar : Type := theModel.K

@[inherit_doc] scoped notation "ℂ" => Scalar

/-- The `n × n` matrices of the game. -/
def Mat (n : Nat) : Type := theModel.Mat n

/-- The vectors with `n` components. -/
def Vec (n : Nat) : Type := theModel.Vec n

/-- A single-qubit operator: a 2×2 matrix. -/
abbrev Op := Mat 2

/-- A single-qubit state. -/
abbrev Ket := Vec 2

/-- A two-qubit state. -/
abbrev Ket2 := Vec (2 * 2)

instance : Ring ℂ := theModel.ringK
instance (n : Nat) : Ring (Mat n) := theModel.ringMat n
instance (n : Nat) : AddGroup (Vec n) := theModel.groupVec n
instance (n : Nat) : Module ℂ (Mat n) := theModel.modMat n
instance (n : Nat) : Module ℂ (Vec n) := theModel.modVec n

/-! ## General rules of algebra -/

section rules
variable {V R M : Type}

theorem add_assoc [AddGroup V] (a b c : V) : a + b + c = a + (b + c) := AddGroup.add_assoc a b c
theorem add_comm [AddGroup V] (a b : V) : a + b = b + a := AddGroup.add_comm a b
theorem zero_add [AddGroup V] (a : V) : 0 + a = a := AddGroup.zero_add a
theorem add_zero [AddGroup V] (a : V) : a + 0 = a := AddGroup.add_zero a
theorem neg_add_cancel [AddGroup V] (a : V) : -a + a = 0 := AddGroup.neg_add_cancel a
theorem add_neg_cancel [AddGroup V] (a : V) : a + -a = 0 := AddGroup.add_neg_cancel a
theorem neg_add_cancel_left [AddGroup V] (a b : V) : -a + (a + b) = b :=
  AddGroup.neg_add_cancel_left a b
theorem add_neg_cancel_left [AddGroup V] (a b : V) : a + (-a + b) = b :=
  AddGroup.add_neg_cancel_left a b
theorem neg_neg [AddGroup V] (a : V) : - -a = a := AddGroup.neg_neg a

theorem mul_assoc [Ring R] (a b c : R) : a * b * c = a * (b * c) := Ring.mul_assoc a b c
theorem one_mul [Ring R] (a : R) : 1 * a = a := Ring.one_mul a
theorem mul_one [Ring R] (a : R) : a * 1 = a := Ring.mul_one a
theorem mul_add [Ring R] (a b c : R) : a * (b + c) = a * b + a * c := Ring.mul_add a b c
theorem add_mul [Ring R] (a b c : R) : (a + b) * c = a * c + b * c := Ring.add_mul a b c
theorem mul_neg [Ring R] (a b : R) : a * -b = -(a * b) := Ring.mul_neg a b
theorem neg_mul [Ring R] (a b : R) : -a * b = -(a * b) := Ring.neg_mul a b
theorem zero_mul [Ring R] (a : R) : 0 * a = 0 := Ring.zero_mul a
theorem mul_zero [Ring R] (a : R) : a * 0 = 0 := Ring.mul_zero a

theorem smul_smul [Ring R] [AddGroup M] [Module R M] (a b : R) (x : M) :
    a • b • x = (a * b) • x := Module.smul_smul a b x
theorem one_smul [Ring R] [AddGroup M] [Module R M] (x : M) : (1 : R) • x = x :=
  Module.one_smul x
theorem smul_add [Ring R] [AddGroup M] [Module R M] (a : R) (x y : M) :
    a • (x + y) = a • x + a • y := Module.smul_add a x y
theorem add_smul [Ring R] [AddGroup M] [Module R M] (a b : R) (x : M) :
    (a + b) • x = a • x + b • x := Module.add_smul a b x
theorem neg_smul [Ring R] [AddGroup M] [Module R M] (a : R) (x : M) : -a • x = -(a • x) :=
  Module.neg_smul a x
theorem smul_neg [Ring R] [AddGroup M] [Module R M] (a : R) (x : M) : a • -x = -(a • x) :=
  Module.smul_neg a x

end rules

/-! ## Numbers -/

/-- The imaginary unit. -/
def I : ℂ := theModel.I

/-- The number two. -/
instance : OfNat ℂ 2 := ⟨theModel.two⟩

/-- The normalisation constant `1/√2` of the Hadamard operator. -/
def c : ℂ := theModel.c

theorem mul_comm (a b : ℂ) : a * b = b * a := theModel.mul_comm a b
theorem I_mul_I : I * I = -1 := theModel.I_mul_I
theorem two_mul (a : ℂ) : 2 * a = a + a := theModel.two_mul a
/-- The normalisation of `c`: twice its square is one. -/
theorem c_norm : c * c * 2 = 1 := theModel.c_norm

section matrices
variable {m n : Nat}

theorem two_smul (A : Mat n) : (2 : ℂ) • A = A + A := theModel.two_smul A
theorem smul_mul_assoc (a : ℂ) (A B : Mat n) : a • A * B = a • (A * B) :=
  theModel.smul_mul_assoc a A B
theorem mul_smul_comm (a : ℂ) (A B : Mat n) : A * a • B = a • (A * B) :=
  theModel.mul_smul_comm a A B
theorem smul_mul_smul_comm (a b : ℂ) (A B : Mat n) : a • A * b • B = (a * b) • (A * B) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-! ## Single-qubit operators -/

/-- The Pauli operator `X` (bit flip). -/
def X : Op := theModel.X
/-- The Pauli operator `Z` (phase flip). -/
def Z : Op := theModel.Z
/-- The Pauli operator `Y`, equal to `I • (X * Z)`. -/
def Y : Op := theModel.Y
/-- The Hadamard operator, equal to `c • (X + Z)`. -/
def H : Op := theModel.H

theorem X_sq : X * X = 1 := theModel.X_sq
theorem Z_sq : Z * Z = 1 := theModel.Z_sq
theorem X_mul_Z : X * Z = -(Z * X) := theModel.X_mul_Z
theorem Y_def : Y = I • (X * Z) := theModel.Y_def
theorem H_def : H = c • (X + Z) := theModel.H_def

/-! ## Tensor product, trace, adjoint -/

/-- The tensor product of two matrices: `A` acts on the first factor and `B` on the second. -/
def kron (A : Mat m) (B : Mat n) : Mat (m * n) := theModel.kron A B

@[inherit_doc] scoped infixl:68 " ⊗ " => kron

/-- The trace of a matrix. -/
def trace (A : Mat n) : ℂ := theModel.trace A

/-- The adjoint (conjugate transpose) of a matrix. -/
def adjoint (A : Mat n) : Mat n := theModel.adjoint A

@[inherit_doc] scoped postfix:1024 "ᴴ" => adjoint

theorem kron_mul (A : Mat m) (B : Mat n) (C : Mat m) (D : Mat n) :
    (A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D) := theModel.kron_mul A B C D
theorem one_kron_one : (1 : Mat m) ⊗ (1 : Mat n) = 1 := theModel.one_kron_one
theorem neg_kron (A : Mat m) (B : Mat n) : (-A) ⊗ B = -(A ⊗ B) := theModel.neg_kron A B
theorem kron_neg (A : Mat m) (B : Mat n) : A ⊗ (-B) = -(A ⊗ B) := theModel.kron_neg A B
theorem add_kron (A A' : Mat m) (B : Mat n) : (A + A') ⊗ B = A ⊗ B + A' ⊗ B :=
  theModel.add_kron A A' B
theorem kron_add (A : Mat m) (B B' : Mat n) : A ⊗ (B + B') = A ⊗ B + A ⊗ B' :=
  theModel.kron_add A B B'
theorem smul_kron (a : ℂ) (A : Mat m) (B : Mat n) : (a • A) ⊗ B = a • (A ⊗ B) :=
  theModel.smul_kron a A B
theorem kron_smul (a : ℂ) (A : Mat m) (B : Mat n) : A ⊗ (a • B) = a • (A ⊗ B) :=
  theModel.kron_smul a A B

theorem trace_kron (A : Mat m) (B : Mat n) : trace (A ⊗ B) = trace A * trace B :=
  theModel.trace_kron A B
theorem trace_mul_comm (A B : Mat n) : trace (A * B) = trace (B * A) :=
  theModel.trace_mul_comm A B
theorem trace_add (A B : Mat n) : trace (A + B) = trace A + trace B := theModel.trace_add A B
theorem trace_smul (a : ℂ) (A : Mat n) : trace (a • A) = a * trace A := theModel.trace_smul a A

theorem adjoint_kron (A : Mat m) (B : Mat n) : (A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ := theModel.adjoint_kron A B
theorem adjoint_mul (A B : Mat n) : (A * B)ᴴ = Bᴴ * Aᴴ := theModel.adjoint_mul A B
theorem adjoint_adjoint (A : Mat n) : Aᴴᴴ = A := theModel.adjoint_adjoint A
theorem adjoint_one : (1 : Mat n)ᴴ = 1 := theModel.adjoint_one

/-! ## States -/

/-- A matrix applied to a vector. -/
def mulVec (A : Mat n) (u : Vec n) : Vec n := theModel.mulVec A u

@[inherit_doc] scoped infixr:73 " *ᵥ " => mulVec

/-- The tensor product of two vectors. -/
def kprod (u : Vec m) (v : Vec n) : Vec (m * n) := theModel.kprod u v

@[inherit_doc] scoped infixl:68 " ⊗ᵥ " => kprod

theorem mulVec_add (A : Mat n) (u v : Vec n) : A *ᵥ (u + v) = A *ᵥ u + A *ᵥ v :=
  theModel.mulVec_add A u v
theorem mulVec_smul (A : Mat n) (a : ℂ) (u : Vec n) : A *ᵥ (a • u) = a • (A *ᵥ u) :=
  theModel.mulVec_smul A a u
theorem mulVec_neg (A : Mat n) (u : Vec n) : A *ᵥ (-u) = -(A *ᵥ u) := theModel.mulVec_neg A u
theorem mulVec_mulVec (A B : Mat n) (u : Vec n) : A *ᵥ (B *ᵥ u) = (A * B) *ᵥ u :=
  theModel.mulVec_mulVec A B u
theorem one_mulVec (u : Vec n) : (1 : Mat n) *ᵥ u = u := theModel.one_mulVec u
theorem add_mulVec (A B : Mat n) (u : Vec n) : (A + B) *ᵥ u = A *ᵥ u + B *ᵥ u :=
  theModel.add_mulVec A B u
theorem smul_mulVec (a : ℂ) (A : Mat n) (u : Vec n) : (a • A) *ᵥ u = a • (A *ᵥ u) :=
  theModel.smul_mulVec a A u
theorem neg_mulVec (A : Mat n) (u : Vec n) : (-A) *ᵥ u = -(A *ᵥ u) := theModel.neg_mulVec A u

theorem kron_mulVec (A : Mat m) (B : Mat n) (u : Vec m) (v : Vec n) :
    (A ⊗ B) *ᵥ (u ⊗ᵥ v) = (A *ᵥ u) ⊗ᵥ (B *ᵥ v) := theModel.kron_mulVec A B u v
theorem neg_kprod (u : Vec m) (v : Vec n) : (-u) ⊗ᵥ v = -(u ⊗ᵥ v) := theModel.neg_kprod u v
theorem kprod_neg (u : Vec m) (v : Vec n) : u ⊗ᵥ (-v) = -(u ⊗ᵥ v) := theModel.kprod_neg u v

end matrices

/-- The basis state `|0⟩`. -/
def ket0 : Ket := theModel.ket0
/-- The basis state `|1⟩`. -/
def ket1 : Ket := theModel.ket1

theorem X_ket0 : X *ᵥ ket0 = ket1 := theModel.X_ket0
theorem X_ket1 : X *ᵥ ket1 = ket0 := theModel.X_ket1
theorem Z_ket0 : Z *ᵥ ket0 = ket0 := theModel.Z_ket0
theorem Z_ket1 : Z *ᵥ ket1 = -ket1 := theModel.Z_ket1

/-- The Bell state `(|00⟩ + |11⟩)/√2`. -/
def Phi : Ket2 := theModel.Phi

theorem Phi_def : Phi = c • (ket0 ⊗ᵥ ket0 + ket1 ⊗ᵥ ket1) := theModel.Phi_def

/-! ## Complex conjugation -/

/-- Complex conjugation: of a number, or of a matrix entry by entry (without transposing). -/
class Conj (α : Type) where
  /-- Complex conjugation. -/
  conj : α → α

export Conj (conj)

instance : Conj ℂ := ⟨theModel.cnj⟩
instance (n : Nat) : Conj (Mat n) := ⟨theModel.conjMat⟩

theorem conj_one {n : Nat} : conj (1 : Mat n) = 1 := theModel.conjMat_one
theorem conj_mul {n : Nat} (A B : Mat n) : conj (A * B) = conj A * conj B :=
  theModel.conjMat_mul A B
theorem trace_conj {n : Nat} (A : Mat n) : trace (conj A) = conj (trace A) :=
  theModel.trace_conjMat A
theorem trace_zero {n : Nat} : trace (0 : Mat n) = 0 := theModel.trace_zero

/-! ## The projectors onto the basis states -/

/-- The projector `|0⟩⟨0|`. -/
def P0 : Op := theModel.P0
/-- The projector `|1⟩⟨1|`. -/
def P1 : Op := theModel.P1

theorem P0_sq : P0 * P0 = P0 := theModel.P0_sq
theorem P1_sq : P1 * P1 = P1 := theModel.P1_sq
theorem P0_mul_P1 : P0 * P1 = 0 := theModel.P0_mul_P1
theorem P1_mul_P0 : P1 * P0 = 0 := theModel.P1_mul_P0
theorem P0_add_P1 : P0 + P1 = 1 := theModel.P0_add_P1
theorem trace_P0 : trace P0 = 1 := theModel.trace_P0
theorem trace_P1 : trace P1 = 1 := theModel.trace_P1

theorem X_mul_P0 : X * P0 = P1 * X := theModel.X_mul_P0
theorem X_mul_P1 : X * P1 = P0 * X := theModel.X_mul_P1
theorem Z_mul_P0 : Z * P0 = P0 := theModel.Z_mul_P0
theorem Z_mul_P1 : Z * P1 = -P1 := theModel.Z_mul_P1
theorem P0_ket0 : P0 *ᵥ ket0 = ket0 := theModel.P0_ket0
theorem P0_ket1 : P0 *ᵥ ket1 = 0 := theModel.P0_ket1
theorem P1_ket0 : P1 *ᵥ ket0 = 0 := theModel.P1_ket0
theorem P1_ket1 : P1 *ᵥ ket1 = ket1 := theModel.P1_ket1

/-! ## Zero and linearity for the two tensor products -/

theorem zero_kron {m n : Nat} (B : Mat n) : (0 : Mat m) ⊗ B = 0 := theModel.zero_kron B
theorem kron_zero {m n : Nat} (A : Mat m) : A ⊗ (0 : Mat n) = 0 := theModel.kron_zero A
theorem zero_kprod {m n : Nat} (v : Vec n) : (0 : Vec m) ⊗ᵥ v = 0 := theModel.zero_kprod v
theorem kprod_zero {m n : Nat} (u : Vec m) : u ⊗ᵥ (0 : Vec n) = 0 := theModel.kprod_zero u
theorem add_kprod {m n : Nat} (u u' : Vec m) (v : Vec n) : (u + u') ⊗ᵥ v = u ⊗ᵥ v + u' ⊗ᵥ v :=
  theModel.add_kprod u u' v
theorem kprod_add {m n : Nat} (u : Vec m) (v v' : Vec n) : u ⊗ᵥ (v + v') = u ⊗ᵥ v + u ⊗ᵥ v' :=
  theModel.kprod_add u v v'
theorem smul_kprod {m n : Nat} (a : ℂ) (u : Vec m) (v : Vec n) : (a • u) ⊗ᵥ v = a • (u ⊗ᵥ v) :=
  theModel.smul_kprod a u v
theorem kprod_smul {m n : Nat} (a : ℂ) (u : Vec m) (v : Vec n) : u ⊗ᵥ (a • v) = a • (u ⊗ᵥ v) :=
  theModel.kprod_smul a u v

/-! ## The partial trace, and more about the adjoint -/

/-- The partial trace over the second factor of a tensor product. -/
def ptrace {m n : Nat} (A : Mat (m * n)) : Mat m := theModel.ptrace A

@[inherit_doc] scoped prefix:max "tr₂ " => ptrace

theorem ptrace_kron {m n : Nat} (A : Mat m) (B : Mat n) : tr₂ (A ⊗ B) = trace B • A :=
  theModel.ptrace_kron A B
theorem ptrace_add {m n : Nat} (A B : Mat (m * n)) : tr₂ (A + B) = tr₂ A + tr₂ B :=
  theModel.ptrace_add A B
theorem ptrace_smul {m n : Nat} (a : ℂ) (A : Mat (m * n)) : tr₂ (a • A) = a • tr₂ A :=
  theModel.ptrace_smul a A

theorem adjoint_add {n : Nat} (A B : Mat n) : (A + B)ᴴ = Aᴴ + Bᴴ := theModel.adjoint_add A B
theorem X_adjoint : Xᴴ = X := theModel.X_adjoint
theorem P0_adjoint : P0ᴴ = P0 := theModel.P0_adjoint
theorem P1_adjoint : P1ᴴ = P1 := theModel.P1_adjoint

/-- Multiplying by the number zero gives zero. Proved from the rules above. -/
theorem zero_smul [AddGroup M] [Module ℂ M] (A : M) : (0 : ℂ) • A = 0 := by
  rw [← add_neg_cancel (1 : ℂ), add_smul, neg_smul, add_neg_cancel]

/-- `⟨0|X|0⟩ = 0`. Proved from the rules above. -/
theorem trace_P0_X : trace (P0 * X) = 0 := by
  rw [← P0_sq, mul_assoc, trace_mul_comm]
  rw [mul_assoc, X_mul_P0, ← mul_assoc]
  rw [P0_mul_P1, zero_mul, trace_zero]

/-- `⟨1|X|1⟩ = 0`. Proved from the rules above. -/
theorem trace_P1_X : trace (P1 * X) = 0 := by
  rw [← P1_sq, mul_assoc, trace_mul_comm]
  rw [mul_assoc, X_mul_P1, ← mul_assoc]
  rw [P1_mul_P0, zero_mul, trace_zero]

/-- Dephasing of a qubit: the diagonal part of `ρ` in the basis `|0⟩`, `|1⟩`. -/
def dephase (ρ : Op) : Op := P0 * ρ * P0 + P1 * ρ * P1

theorem dephase_def (ρ : Op) : dephase ρ = P0 * ρ * P0 + P1 * ρ * P1 := rfl

/-! ## The inner product -/

/-- The inner product of two vectors, `⟨u|v⟩`: antilinear in `u`, linear in `v`. -/
def inner {n : Nat} (u v : Vec n) : ℂ := theModel.inner u v

@[inherit_doc] scoped notation "⟪" u ", " v "⟫" => inner u v

section inner
variable {m n : Nat}

theorem inner_add_right (u v w : Vec n) : ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫ :=
  theModel.inner_add_right u v w
theorem inner_add_left (u v w : Vec n) : ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫ :=
  theModel.inner_add_left u v w
theorem inner_smul_right (a : ℂ) (u v : Vec n) : ⟪u, a • v⟫ = a * ⟪u, v⟫ :=
  theModel.inner_smul_right a u v
theorem inner_smul_left (a : ℂ) (u v : Vec n) : ⟪a • u, v⟫ = conj a * ⟪u, v⟫ :=
  theModel.inner_smul_left a u v
theorem inner_mulVec (A : Mat n) (u v : Vec n) : ⟪u, A *ᵥ v⟫ = ⟪Aᴴ *ᵥ u, v⟫ :=
  theModel.inner_mulVec A u v
theorem inner_ket0_ket0 : ⟪ket0, ket0⟫ = 1 := theModel.inner_ket0_ket0
theorem inner_kprod (u u' : Vec m) (v v' : Vec n) : ⟪u ⊗ᵥ v, u' ⊗ᵥ v'⟫ = ⟪u, u'⟫ * ⟪v, v'⟫ :=
  theModel.inner_kprod u u' v v'
/-- The number `c = 1/√2` is real. -/
theorem conj_c : conj c = c := theModel.conj_c

/-! What follows is proved from the rules above. -/

theorem inner_mulVec_left (A : Mat n) (u v : Vec n) : ⟪A *ᵥ u, v⟫ = ⟪u, Aᴴ *ᵥ v⟫ := by
  rw [inner_mulVec, adjoint_adjoint]

theorem inner_zero_right (u : Vec n) : ⟪u, (0 : Vec n)⟫ = 0 := by
  have h : ⟪u, (0 : Vec n)⟫ + ⟪u, (0 : Vec n)⟫ = ⟪u, (0 : Vec n)⟫ := by
    rw [← inner_add_right, add_zero]
  calc ⟪u, (0 : Vec n)⟫ = -⟪u, (0 : Vec n)⟫ + (⟪u, (0 : Vec n)⟫ + ⟪u, (0 : Vec n)⟫) :=
        (neg_add_cancel_left _ _).symm
    _ = -⟪u, (0 : Vec n)⟫ + ⟪u, (0 : Vec n)⟫ := by rw [h]
    _ = 0 := neg_add_cancel _

theorem inner_zero_left (v : Vec n) : ⟪(0 : Vec n), v⟫ = 0 := by
  have h : ⟪(0 : Vec n), v⟫ + ⟪(0 : Vec n), v⟫ = ⟪(0 : Vec n), v⟫ := by
    rw [← inner_add_left, add_zero]
  calc ⟪(0 : Vec n), v⟫ = -⟪(0 : Vec n), v⟫ + (⟪(0 : Vec n), v⟫ + ⟪(0 : Vec n), v⟫) :=
        (neg_add_cancel_left _ _).symm
    _ = -⟪(0 : Vec n), v⟫ + ⟪(0 : Vec n), v⟫ := by rw [h]
    _ = 0 := neg_add_cancel _

theorem inner_neg_right (u v : Vec n) : ⟪u, -v⟫ = -⟪u, v⟫ := by
  rw [← one_smul (R := ℂ) v, ← neg_smul, inner_smul_right, inner_smul_right, neg_mul]

theorem inner_neg_left (u v : Vec n) : ⟪-u, v⟫ = -⟪u, v⟫ := by
  have h : ⟪-u, v⟫ + ⟪u, v⟫ = 0 := by rw [← inner_add_left, neg_add_cancel, inner_zero_left]
  calc ⟪-u, v⟫ = ⟪-u, v⟫ + (⟪u, v⟫ + -⟪u, v⟫) := by rw [add_neg_cancel, add_zero]
    _ = (⟪-u, v⟫ + ⟪u, v⟫) + -⟪u, v⟫ := (add_assoc _ _ _).symm
    _ = -⟪u, v⟫ := by rw [h, zero_add]

end inner

theorem inner_ket0_ket1 : ⟪ket0, ket1⟫ = 0 := by
  have h : ⟪ket0, P0 *ᵥ ket1⟫ = ⟪ket0, ket1⟫ := by rw [inner_mulVec, P0_adjoint, P0_ket0]
  rw [← h, P0_ket1, inner_zero_right]

theorem inner_ket1_ket1 : ⟪ket1, ket1⟫ = 1 := by
  rw [← X_ket0, inner_mulVec, X_adjoint, mulVec_mulVec, X_sq, one_mulVec, inner_ket0_ket0]

theorem inner_ket1_ket0 : ⟪ket1, ket0⟫ = 0 := by
  have h : ⟪ket1, X *ᵥ ket1⟫ = 0 := by rw [inner_mulVec, X_adjoint, X_ket1, inner_ket0_ket1]
  rw [X_ket1] at h
  exact h

/-- `Z` is Hermitian. Proved from `Z + P1 = P0` and the Hermitian projectors. -/
theorem Z_adjoint : Zᴴ = Z := by
  have e : Z = P0 + -P1 := by
    calc Z = Z * 1 := (mul_one Z).symm
      _ = Z * (P0 + P1) := by rw [P0_add_P1]
      _ = P0 + -P1 := by rw [mul_add, Z_mul_P0, Z_mul_P1]
  have hs : Z + P1 = P0 := by rw [e, add_assoc, neg_add_cancel, add_zero]
  have ha : Zᴴ + P1 = P0 := by
    have h := congrArg adjoint hs
    rw [adjoint_add, P1_adjoint, P0_adjoint] at h
    exact h
  calc Zᴴ = Zᴴ + (P1 + -P1) := by rw [add_neg_cancel, add_zero]
    _ = (Zᴴ + P1) + -P1 := (add_assoc _ _ _).symm
    _ = P0 + -P1 := by rw [ha]
    _ = Z := e.symm

/-- A number equal to its own negative is zero: `2` can be divided out, since
`c * c * 2 = 1`. -/
theorem eq_zero_of_neg_eq (x : ℂ) (h : -x = x) : x = 0 := by
  have h2 : x + x = 0 := by rw [← neg_add_cancel x, h]
  rw [← one_mul x, ← c_norm, mul_assoc, two_mul, h2, mul_zero]

/-! ## Inequalities -/

/-- `a ≤ b` for numbers. In the intended model, the complex numbers, it means that
`b - a` is real and not negative; so `0 ≤ z` says that `z` is real and `z ≥ 0`. -/
instance : LE ℂ := ⟨theModel.le⟩

/-- The numbers of the game are not all equal. -/
theorem one_ne_zero : (1 : ℂ) ≠ 0 := theModel.one_ne_zero
theorem zero_ne_one : (0 : ℂ) ≠ 1 := fun h => one_ne_zero h.symm
theorem le_refl (a : ℂ) : a ≤ a := theModel.le_refl a
theorem le_trans {a b c : ℂ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := theModel.le_trans a b c h1 h2
theorem le_antisymm {a b : ℂ} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := theModel.le_antisymm a b h1 h2
theorem add_nonneg {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := theModel.add_nonneg a b ha hb
theorem mul_nonneg {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := theModel.mul_nonneg a b ha hb
theorem le_add_of_nonneg_right {a b : ℂ} (hb : 0 ≤ b) : a ≤ a + b :=
  theModel.le_add_of_nonneg_right a b hb

/-- Exchanging the two vectors conjugates the inner product. -/
theorem inner_conj_symm {n : Nat} (u v : Vec n) : conj ⟪u, v⟫ = ⟪v, u⟫ := theModel.inner_conj_symm u v
/-- The squared length of a vector is real and not negative. -/
theorem inner_self_nonneg {n : Nat} (u : Vec n) : 0 ≤ ⟪u, u⟫ := theModel.inner_self_nonneg u
/-- Only the zero vector has length zero. -/
theorem inner_self_eq_zero {n : Nat} {u : Vec n} (h : ⟪u, u⟫ = 0) : u = 0 :=
  theModel.inner_self_eq_zero u h

/-- The state `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
def ketp : Ket := c • (ket0 + ket1)

theorem ketp_def : ketp = c • (ket0 + ket1) := rfl

/-! ## The controlled-NOT gate -/

/-- The controlled-NOT gate: nothing happens when the first qubit is `|0⟩`, and the second
qubit is flipped when the first is `|1⟩`. -/
def CNOT : Mat (2 * 2) := P0 ⊗ 1 + P1 ⊗ X

theorem CNOT_def : CNOT = P0 ⊗ 1 + P1 ⊗ X := rfl

end

end QI
