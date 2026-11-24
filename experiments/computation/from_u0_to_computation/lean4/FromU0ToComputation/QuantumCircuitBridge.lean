/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

set_option autoImplicit false

/-!
# Exact Algebraic Quantum Circuit Bridge (`ℤ[i]` and Cleared `2^k` Denominators)

Mechanizes an exact cleared-denominator quantum circuit semantics over the
Gaussian integers `GI := Int × Int` (`ℤ[i]`) with dyadic scaling `2^scaleExp2`:
1. Exact `GI` ring & conjugation identities (`conj_mul_self`, `normSq_nonneg`).
2. General `ScaledUnitary scaleExp2 U` (`U† U = 2^scaleExp2 · I` and
   `U U† = 2^scaleExp2 · I`) for arbitrary finite dimension `N`:
   - `dual_action`: `⟨u, A v⟩ = ⟨A† u, v⟩`
   - `scaledUnitary_compose`: `ScaledUnitary k₁ A → ScaledUnitary k₂ B → ScaledUnitary (k₁ + k₂) (A B)`
   - `scaledUnitary_normSq`: `‖U v‖² = 2^k · ‖v‖²`
3. Elementary gates (`X`, `Z`, `S`, `H2`, `CNOT`, `CZ`, `H2All`, `CCZ`, `Toffoli`)
   and their exact unitarity witnesses.
4. Full 16-oracle Deutsch–Jozsa 1-query separation (`n = 2` qubits, `N = 4`)
   contrasted against single-query classical indistinguishability
   (`classical_single_query_cannot_separate`).
5. Gate-compiled `N = 4` Grover 1-step amplification across all 4 target states
   (`grover_n4_one_step_all_targets`, `grover_n4_target_normSq_all`), plus a
   `QSqrt2I` (`ℤ[√2, i]`) eighth-turn check (`T² = S`) illustrating the single
   quadratic-irrational extension above `ℤ[i]`.

Epistemic scope fence: all Deutsch–Jozsa and Grover witnesses here are
fixed-width (`n = 2`, `N = 4`) exact algebraic circuits over `ℤ[i]` with cleared
`2^k` denominators. They do NOT construct uniform polynomial-size `BQP` circuit
families (`OWE-60`) and do NOT resolve `NP` versus `BQP` (`tfq_2617`).

Anchors in the root estate: `Computation.BooleFromDifference` (`DER-183`),
`BookedPhase.{Kernel,Clifford,CCZCompiler,Unitarity}` (`DER-9800`–`DER-9818`),
`CheapPhases.EighthTurnBoundary` (`DER-9823`), `Computation.RationalCircuitError`
(`DER-16211`, `OWE-60`), `DiscreteGroverSearch`, and `tfq_2617`.

Core Lean 4.33.0 only; zero Mathlib; axioms subset of `[propext, Quot.sound]`.
-/

namespace FromU0ToComputation.QuantumCircuitBridge

/-! ## 1. Exact Gaussian Integers `GI` (`ℤ[i]`) -/

/-- Exact Gaussian integer `re + im · i`. -/
structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def negOne : GI := ⟨-1, 0⟩
def imag : GI := ⟨0, 1⟩
def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GI) : GI := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def normSq (a : GI) : Int := a.re * a.re + a.im * a.im
def ofInt (n : Int) : GI := ⟨n, 0⟩

theorem add_zero (a : GI) : add a zero = a := by
  cases a; simp [add, zero]

theorem zero_add (a : GI) : add zero a = a := by
  cases a; simp [add, zero]

theorem add_comm (a b : GI) : add a b = add b a := by
  cases a; cases b; simp only [add]; congr 1 <;> omega

theorem add_assoc (a b c : GI) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add]; congr 1 <;> omega

theorem mul_zero (a : GI) : mul a zero = zero := by
  cases a; simp [mul, zero]

theorem zero_mul (a : GI) : mul zero a = zero := by
  cases a; simp [mul, zero]

theorem mul_one (a : GI) : mul a one = a := by
  cases a; simp [mul, one]

theorem one_mul (a : GI) : mul one a = a := by
  cases a; simp [mul, one]

theorem mul_comm (a b : GI) : mul a b = mul b a := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [mul]
  congr 1
  · rw [Int.mul_comm ar br, Int.mul_comm ai bi]
  · rw [Int.mul_comm ar bi, Int.mul_comm ai br, Int.add_comm]

theorem mul_add (a b c : GI) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  simp only [mul, add]
  congr 1
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

theorem add_mul (a b c : GI) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm a c, mul_comm b c]

theorem mul_assoc (a b c : GI) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  simp only [mul]
  congr 1
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    simp only [Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    simp only [Int.mul_assoc]
    omega

theorem conj_zero : conj zero = zero := rfl

theorem conj_one : conj one = one := rfl

theorem conj_add (a b : GI) : conj (add a b) = add (conj a) (conj b) := by
  cases a; cases b; simp only [conj, add]; congr 1; omega

theorem conj_mul (a b : GI) : conj (mul a b) = mul (conj a) (conj b) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [conj, mul]
  congr 1
  · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [Int.neg_mul, Int.mul_neg]; omega

theorem conj_conj (a : GI) : conj (conj a) = a := by
  cases a; simp only [conj, Int.neg_neg]

theorem conj_ofInt (c : Int) : conj (ofInt c) = ofInt c := by
  simp [conj, ofInt]

theorem conj_mul_self (a : GI) : mul (conj a) a = ofInt (normSq a) := by
  cases a with | mk ar ai =>
  simp only [conj, mul, ofInt, normSq]
  congr 1
  · simp only [Int.neg_mul, Int.sub_neg]
  · simp only [Int.neg_mul, Int.mul_comm ai ar]; omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    show 0 ≤ Int.negSucc n * Int.negSucc n
    rw [Int.negSucc_mul_negSucc]
    exact Int.natCast_nonneg _

theorem normSq_nonneg (a : GI) : 0 ≤ normSq a := by
  cases a with | mk ar ai =>
  exact Int.add_nonneg (int_sq_nonneg ar) (int_sq_nonneg ai)

theorem ofInt_mul (x y : Int) : mul (ofInt x) (ofInt y) = ofInt (x * y) := by
  simp [mul, ofInt]

theorem ofInt_add (x y : Int) : add (ofInt x) (ofInt y) = ofInt (x + y) := by
  simp [add, ofInt]

end GI

/-! ## 2. Finite Vectors, Matrices, Inner Products, and Scaled Unitarity -/

abbrev QVec (N : Nat) := Fin N → GI
abbrev QMat (N : Nat) := Fin N → Fin N → GI

def giSum : (n : Nat) → (Fin n → GI) → GI
  | 0, _ => GI.zero
  | n + 1, f => GI.add (f 0) (giSum n (fun i => f i.succ))

def intSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + intSum n (fun i => f i.succ)

theorem giSum_zero (n : Nat) : giSum n (fun _ => GI.zero) = GI.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [giSum, ih, GI.add_zero]

theorem giSum_congr {n : Nat} {f g : Fin n → GI} (h : ∀ i, f i = g i) :
    giSum n f = giSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [giSum]
    rw [h 0, ih (fun i => h i.succ)]

theorem intSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [h 0, ih (fun i => h i.succ)]

theorem giSum_add {n : Nat} (f g : Fin n → GI) :
    giSum n (fun i => GI.add (f i) (g i)) = GI.add (giSum n f) (giSum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [giSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [GI.add_assoc, ← GI.add_assoc (g 0), GI.add_comm (g 0), GI.add_assoc, ← GI.add_assoc]

theorem giSum_mul_left {n : Nat} (c : GI) (f : Fin n → GI) :
    giSum n (fun i => GI.mul c (f i)) = GI.mul c (giSum n f) := by
  induction n with
  | zero => simp [giSum, GI.mul_zero]
  | succ n ih =>
    simp only [giSum]
    rw [ih (fun i => f i.succ), ← GI.mul_add]

theorem giSum_mul_right {n : Nat} (f : Fin n → GI) (c : GI) :
    giSum n (fun i => GI.mul (f i) c) = GI.mul (giSum n f) c := by
  induction n with
  | zero => simp [giSum, GI.zero_mul]
  | succ n ih =>
    simp only [giSum]
    rw [ih (fun i => f i.succ), ← GI.add_mul]

theorem giSum_conj {n : Nat} (f : Fin n → GI) :
    GI.conj (giSum n f) = giSum n (fun i => GI.conj (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [giSum, GI.conj_add]
    rw [ih (fun i => f i.succ)]

theorem giSum_swap {m n : Nat} (f : Fin m → Fin n → GI) :
    giSum m (fun i => giSum n (fun j => f i j)) =
    giSum n (fun j => giSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [giSum]
    exact (giSum_zero n).symm
  | succ m ih =>
    simp only [giSum]
    rw [ih (fun i j => f i.succ j), ← giSum_add]

theorem giSum_ofInt {n : Nat} (f : Fin n → Int) :
    giSum n (fun i => GI.ofInt (f i)) = GI.ofInt (intSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [giSum, intSum]
    rw [ih (fun i => f i.succ), GI.ofInt_add]

theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum n (fun i => c * f i) = c * intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i => f i.succ), Int.mul_add]

theorem giSum_single {n : Nat} (k : Fin n) (f : Fin n → GI)
    (hzero : ∀ j, j ≠ k → f j = GI.zero) :
    giSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [giSum]
      have hrest : giSum n (fun i => f i.succ) = GI.zero := by
        rw [giSum_congr (fun i => hzero i.succ (Fin.succ_ne_zero i)), giSum_zero]
      rw [hrest, GI.add_zero]
    | succ k' =>
      simp only [giSum]
      have h0 : f 0 = GI.zero := hzero 0 (Fin.succ_ne_zero k').symm
      have hih := ih k' (fun i => f i.succ) (fun j hj =>
        hzero j.succ (fun h => hj (Fin.succ_inj.mp h)))
      rw [h0, GI.zero_add, hih]

def matMul {N : Nat} (A B : QMat N) : QMat N :=
  fun i k => giSum N (fun j => GI.mul (A i j) (B j k))

def matStar {N : Nat} (A : QMat N) : QMat N :=
  fun i j => GI.conj (A j i)

def matVec {N : Nat} (A : QMat N) (v : QVec N) : QVec N :=
  fun i => giSum N (fun j => GI.mul (A i j) (v j))

def hermInner {N : Nat} (u v : QVec N) : GI :=
  giSum N (fun i => GI.mul (GI.conj (u i)) (v i))

def vecNormSq {N : Nat} (v : QVec N) : Int :=
  intSum N (fun i => GI.normSq (v i))

def scaleEye (N : Nat) (c : Int) : QMat N :=
  fun i j => if i = j then GI.ofInt c else GI.zero

/-- Scaled unitarity with cleared `2^scaleExp2` denominator:
    `U† U = 2^scaleExp2 · I` and `U U† = 2^scaleExp2 · I`. -/
def ScaledUnitary {N : Nat} (scaleExp2 : Nat) (U : QMat N) : Prop :=
  (∀ i j, matMul (matStar U) U i j = scaleEye N ((2 ^ scaleExp2 : Nat) : Int) i j) ∧
  (∀ i j, matMul U (matStar U) i j = scaleEye N ((2 ^ scaleExp2 : Nat) : Int) i j)

theorem hermInner_diag {N : Nat} (v : QVec N) :
    hermInner v v = GI.ofInt (vecNormSq v) := by
  simp only [hermInner, vecNormSq]
  rw [giSum_congr (fun i => GI.conj_mul_self (v i)), giSum_ofInt]

theorem dual_action {N : Nat} (A : QMat N) (u v : QVec N) :
    hermInner u (matVec A v) = hermInner (matVec (matStar A) u) v := by
  simp only [hermInner, matVec, matStar]
  have hL : (fun i => GI.mul (GI.conj (u i)) (giSum N (fun j => GI.mul (A i j) (v j)))) =
      (fun i => giSum N (fun j => GI.mul (GI.conj (u i)) (GI.mul (A i j) (v j)))) := by
    funext i
    rw [← giSum_mul_left]
  rw [giSum_congr (fun i => congrFun hL i), giSum_swap]
  apply giSum_congr
  intro j
  rw [giSum_conj, ← giSum_mul_right]
  apply giSum_congr
  intro i
  rw [GI.conj_mul, GI.conj_conj, ← GI.mul_assoc,
      GI.mul_comm (GI.conj (u i)) (A i j), GI.mul_assoc]

theorem matVec_mul {N : Nat} (A B : QMat N) (v : QVec N) (i : Fin N) :
    matVec A (matVec B v) i = matVec (matMul A B) v i := by
  simp only [matVec, matMul]
  have h1 : giSum N (fun j => GI.mul (A i j) (giSum N (fun k => GI.mul (B j k) (v k)))) =
      giSum N (fun j => giSum N (fun k => GI.mul (A i j) (GI.mul (B j k) (v k)))) :=
    giSum_congr (fun j => (giSum_mul_left _ _).symm)
  rw [h1, giSum_swap]
  apply giSum_congr
  intro k
  rw [← giSum_mul_right]
  apply giSum_congr
  intro j
  rw [GI.mul_assoc]

theorem matMul_assoc {N : Nat} (A B C : QMat N) (i l : Fin N) :
    matMul (matMul A B) C i l = matMul A (matMul B C) i l := by
  simp only [matMul]
  have h1 : giSum N (fun k => GI.mul (giSum N (fun j => GI.mul (A i j) (B j k))) (C k l)) =
      giSum N (fun k => giSum N (fun j => GI.mul (GI.mul (A i j) (B j k)) (C k l))) :=
    giSum_congr (fun k => (giSum_mul_right _ _).symm)
  rw [h1, giSum_swap]
  apply giSum_congr
  intro j
  rw [← giSum_mul_left]
  apply giSum_congr
  intro k
  rw [GI.mul_assoc]

theorem matStar_mul {N : Nat} (A B : QMat N) (i j : Fin N) :
    matStar (matMul A B) i j = matMul (matStar B) (matStar A) i j := by
  simp only [matStar, matMul]
  rw [giSum_conj]
  apply giSum_congr
  intro k
  rw [GI.conj_mul, GI.mul_comm]

theorem matMul_scaleEye_left {N : Nat} (c : Int) (A : QMat N) (i j : Fin N) :
    matMul (scaleEye N c) A i j = GI.mul (GI.ofInt c) (A i j) := by
  simp only [matMul, scaleEye]
  rw [giSum_single i (fun k => GI.mul (if i = k then GI.ofInt c else GI.zero) (A k j))]
  · simp
  · intro k hk
    have hne : i ≠ k := hk.symm
    simp [hne, GI.zero_mul]

theorem matMul_scaleEye_right {N : Nat} (A : QMat N) (c : Int) (i j : Fin N) :
    matMul A (scaleEye N c) i j = GI.mul (A i j) (GI.ofInt c) := by
  simp only [matMul, scaleEye]
  rw [giSum_single j (fun k => GI.mul (A i k) (if k = j then GI.ofInt c else GI.zero))]
  · simp
  · intro k hk
    simp [hk, GI.mul_zero]

theorem matMul_congr_left {N : Nat} {A A' B : QMat N} (h : ∀ i j, A i j = A' i j)
    (i j : Fin N) : matMul A B i j = matMul A' B i j := by
  simp only [matMul]
  exact giSum_congr (fun k => by rw [h i k])

theorem matMul_congr_right {N : Nat} {A B B' : QMat N} (h : ∀ i j, B i j = B' i j)
    (i j : Fin N) : matMul A B i j = matMul A B' i j := by
  simp only [matMul]
  exact giSum_congr (fun k => by rw [h k j])

/-- Scaled unitarity composes additively in the dyadic exponent:
    `ScaledUnitary k₁ A → ScaledUnitary k₂ B → ScaledUnitary (k₁ + k₂) (A B)`. -/
theorem scaledUnitary_compose {N : Nat} {k₁ k₂ : Nat} {A B : QMat N}
    (hA : ScaledUnitary k₁ A) (hB : ScaledUnitary k₂ B) :
    ScaledUnitary (k₁ + k₂) (matMul A B) := by
  have hpow : ((2 ^ (k₁ + k₂) : Nat) : Int) = ((2 ^ k₁ : Nat) : Int) * ((2 ^ k₂ : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]
  constructor
  · intro i j
    calc
      matMul (matStar (matMul A B)) (matMul A B) i j
          = matMul (matMul (matStar B) (matStar A)) (matMul A B) i j :=
            matMul_congr_left (matStar_mul A B) i j
      _ = matMul (matStar B) (matMul (matStar A) (matMul A B)) i j :=
            matMul_assoc _ _ _ i j
      _ = matMul (matStar B) (matMul (matMul (matStar A) A) B) i j :=
            matMul_congr_right (fun x y => (matMul_assoc _ _ _ x y).symm) i j
      _ = matMul (matStar B) (matMul (scaleEye N ((2 ^ k₁ : Nat) : Int)) B) i j :=
            matMul_congr_right (fun x y => matMul_congr_left hA.1 x y) i j
      _ = matMul (matStar B) (fun x y => GI.mul (GI.ofInt ((2 ^ k₁ : Nat) : Int)) (B x y)) i j :=
            matMul_congr_right (matMul_scaleEye_left _ B) i j
      _ = GI.mul (GI.ofInt ((2 ^ k₁ : Nat) : Int)) (matMul (matStar B) B i j) := by
            simp only [matMul, ← giSum_mul_left]
            exact giSum_congr (fun k => by
              rw [← GI.mul_assoc, GI.mul_comm (matStar B i k) _, GI.mul_assoc])
      _ = GI.mul (GI.ofInt ((2 ^ k₁ : Nat) : Int)) (scaleEye N ((2 ^ k₂ : Nat) : Int) i j) := by
            rw [hB.1 i j]
      _ = scaleEye N ((2 ^ (k₁ + k₂) : Nat) : Int) i j := by
            simp only [scaleEye]
            split
            · rw [GI.ofInt_mul, hpow]
            · exact GI.mul_zero _
  · intro i j
    calc
      matMul (matMul A B) (matStar (matMul A B)) i j
          = matMul (matMul A B) (matMul (matStar B) (matStar A)) i j :=
            matMul_congr_right (matStar_mul A B) i j
      _ = matMul A (matMul B (matMul (matStar B) (matStar A))) i j :=
            matMul_assoc _ _ _ i j
      _ = matMul A (matMul (matMul B (matStar B)) (matStar A)) i j :=
            matMul_congr_right (fun x y => (matMul_assoc _ _ _ x y).symm) i j
      _ = matMul A (matMul (scaleEye N ((2 ^ k₂ : Nat) : Int)) (matStar A)) i j :=
            matMul_congr_right (fun x y => matMul_congr_left hB.2 x y) i j
      _ = matMul A (fun x y => GI.mul (GI.ofInt ((2 ^ k₂ : Nat) : Int)) (matStar A x y)) i j :=
            matMul_congr_right (matMul_scaleEye_left _ (matStar A)) i j
      _ = GI.mul (GI.ofInt ((2 ^ k₂ : Nat) : Int)) (matMul A (matStar A) i j) := by
            simp only [matMul, ← giSum_mul_left]
            exact giSum_congr (fun k => by
              rw [← GI.mul_assoc, GI.mul_comm (A i k) _, GI.mul_assoc])
      _ = GI.mul (GI.ofInt ((2 ^ k₂ : Nat) : Int)) (scaleEye N ((2 ^ k₁ : Nat) : Int) i j) := by
            rw [hA.2 i j]
      _ = scaleEye N ((2 ^ (k₁ + k₂) : Nat) : Int) i j := by
            simp only [scaleEye]
            split
            · rw [GI.ofInt_mul, Int.mul_comm, hpow]
            · exact GI.mul_zero _

/-- Exact squared-norm scaling under a `ScaledUnitary` operator. -/
theorem scaledUnitary_normSq {N : Nat} {k : Nat} {U : QMat N}
    (hU : ScaledUnitary k U) (v : QVec N) :
    vecNormSq (matVec U v) = ((2 ^ k : Nat) : Int) * vecNormSq v := by
  have h1 : GI.ofInt (vecNormSq (matVec U v)) = hermInner (matVec U v) (matVec U v) :=
    (hermInner_diag (matVec U v)).symm
  have h2 : hermInner (matVec U v) (matVec U v) =
      hermInner (matVec (matMul (matStar U) U) v) v := by
    rw [dual_action]
    simp only [hermInner]
    exact giSum_congr (fun i => by rw [matVec_mul (matStar U) U v i])
  have h3 : matVec (matMul (matStar U) U) v =
      fun i => GI.mul (GI.ofInt ((2 ^ k : Nat) : Int)) (v i) := by
    funext i
    have hcongr : matVec (matMul (matStar U) U) v i =
        matVec (scaleEye N ((2 ^ k : Nat) : Int)) v i := by
      simp only [matVec]
      exact giSum_congr (fun j => by rw [hU.1 i j])
    rw [hcongr]
    simp only [matVec, scaleEye]
    rw [giSum_single i (fun j => GI.mul (if i = j then GI.ofInt ((2 ^ k : Nat) : Int) else GI.zero) (v j))]
    · simp
    · intro j hj
      have hne : i ≠ j := hj.symm
      simp [hne, GI.zero_mul]
  have h4 : hermInner (fun i => GI.mul (GI.ofInt ((2 ^ k : Nat) : Int)) (v i)) v =
      GI.ofInt (((2 ^ k : Nat) : Int) * vecNormSq v) := by
    simp only [hermInner, vecNormSq]
    rw [giSum_congr (fun i => by
      rw [GI.conj_mul, GI.conj_ofInt, GI.mul_assoc,
          GI.conj_mul_self, GI.ofInt_mul])]
    rw [giSum_ofInt, intSum_mul_left]
  have htot := h1.trans (h2.trans (by rw [h3, h4]))
  exact congrArg GI.re htot

/-! ## 3. Elementary Gate Matrices (`X`, `Z`, `S`, `H2`, `CNOT`, `CZ`, `H2All`, `CCZ`, `Toffoli`) -/

/-- General diagonal sign/phase gate `diag(phase i)` where `normSq (phase i) = 1`. -/
theorem diagPhase_unitary {N : Nat} (phase : Fin N → GI)
    (hunit : ∀ i, GI.mul (GI.conj (phase i)) (phase i) = GI.one) :
    ScaledUnitary 0 (fun i j => if i = j then phase i else GI.zero) := by
  have hmul_conj : ∀ i, GI.mul (phase i) (GI.conj (phase i)) = GI.one := fun i => by
    rw [GI.mul_comm]; exact hunit i
  constructor
  · intro i j
    simp only [matMul, matStar, scaleEye]
    by_cases hij : i = j
    · subst hij
      rw [giSum_single i]
      · simp [hunit i, GI.one, GI.ofInt]
      · intro k hk
        have hki : k ≠ i := hk
        simp [hki, GI.conj_zero, GI.zero_mul]
    · have hz : ∀ k, GI.mul (GI.conj (if k = i then phase k else GI.zero))
          (if k = j then phase k else GI.zero) = GI.zero := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hij, GI.mul_zero]
        · simp [hki, GI.conj_zero, GI.zero_mul]
      rw [giSum_congr hz, giSum_zero]
      simp [hij]
  · intro i j
    simp only [matMul, matStar, scaleEye]
    by_cases hij : i = j
    · subst hij
      rw [giSum_single i]
      · simp [hmul_conj i, GI.one, GI.ofInt]
      · intro k hk
        have hik : i ≠ k := hk.symm
        simp [hik, GI.zero_mul]
    · have hz : ∀ k, GI.mul (if i = k then phase i else GI.zero)
          (GI.conj (if j = k then phase j else GI.zero)) = GI.zero := by
        intro k
        by_cases hik : i = k
        · subst hik
          have hjk : j ≠ i := fun h => hij h.symm
          simp [hjk, GI.conj_zero, GI.mul_zero]
        · simp [hik, GI.zero_mul]
      rw [giSum_congr hz, giSum_zero]
      simp [hij]

/-- Involution permutation matrix from `σ : Fin N → Fin N` with `σ (σ i) = i`. -/
theorem involPerm_unitary {N : Nat} (σ : Fin N → Fin N) (hinv : ∀ i, σ (σ i) = i) :
    ScaledUnitary 0 (fun i j => if σ i = j then GI.one else GI.zero) := by
  let P : QMat N := fun i j => if σ i = j then GI.one else GI.zero
  have hstep : ∀ i j, matMul (matStar P) P i j = scaleEye N 1 i j := by
    intro i j
    simp only [matMul, matStar, P, scaleEye]
    by_cases hij : i = j
    · subst hij
      rw [giSum_single (σ i)]
      · rw [hinv i]
        simp only [if_true, GI.conj_one, GI.one_mul]
        rfl
      · intro k hk
        have hne : σ k ≠ i := fun h => hk (by rw [← h, hinv k])
        simp [hne, GI.conj_zero, GI.zero_mul]
    · have hz : ∀ k, GI.mul (GI.conj (if σ k = i then GI.one else GI.zero))
          (if σ k = j then GI.one else GI.zero) = GI.zero := by
        intro k
        by_cases hki : σ k = i
        · have hkj : σ k ≠ j := fun h => hij (hki.symm.trans h)
          simp [hkj, GI.mul_zero]
        · simp [hki, GI.conj_zero, GI.zero_mul]
      rw [giSum_congr hz, giSum_zero]
      simp [hij]
  constructor
  · exact hstep
  · intro i j
    have hsym : ∀ a b, P a b = matStar P a b := fun a b => by
      simp only [P, matStar]
      by_cases h : σ a = b
      · subst h; simp [hinv a, GI.conj_one]
      · have h2 : σ b ≠ a := fun h' => h (by rw [← h', hinv b])
        simp [h, h2, GI.conj_zero]
    rw [matMul_congr_left hsym, matMul_congr_right (fun a b => (hsym a b).symm)]
    exact hstep i j

def matX : QMat 2 := fun i j => if (⟨1 - i.val, by omega⟩ : Fin 2) = j then GI.one else GI.zero
def matZ : QMat 2 := fun i j => if i = j then (if i = 0 then GI.one else GI.negOne) else GI.zero
def matS : QMat 2 := fun i j => if i = j then (if i = 0 then GI.one else GI.imag) else GI.zero
def matH2 : QMat 2 := fun i j => if i = 1 ∧ j = 1 then GI.negOne else GI.one

def matCNOT : QMat 4 := fun i j =>
  let σ : Fin 4 → Fin 4 := fun x => match x.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  if σ i = j then GI.one else GI.zero

def matCZ : QMat 4 := fun i j =>
  if i = j then (if i = 3 then GI.negOne else GI.one) else GI.zero

def matH2All : QMat 4 := fun i j =>
  let b0 := (i.val % 2 == 1) && (j.val % 2 == 1)
  let b1 := (i.val / 2 == 1) && (j.val / 2 == 1)
  if b0 != b1 then GI.negOne else GI.one

def matCCZ : QMat 8 := fun i j =>
  if i = j then (if i = 7 then GI.negOne else GI.one) else GI.zero

def matToffoli : QMat 8 := fun i j =>
  let σ : Fin 8 → Fin 8 := fun x => match x.val with
    | 6 => 7 | 7 => 6 | _ => x
  if σ i = j then GI.one else GI.zero

theorem matX_unitary : ScaledUnitary 0 matX :=
  involPerm_unitary (fun x => ⟨1 - x.val, by omega⟩) (by decide)

theorem matZ_unitary : ScaledUnitary 0 matZ :=
  diagPhase_unitary (fun i => if i = 0 then GI.one else GI.negOne) (by decide)

theorem matS_unitary : ScaledUnitary 0 matS :=
  diagPhase_unitary (fun i => if i = 0 then GI.one else GI.imag) (by decide)

theorem matH2_scaled_unitary : ScaledUnitary 1 matH2 := by
  constructor <;> decide

theorem matCNOT_unitary : ScaledUnitary 0 matCNOT :=
  involPerm_unitary (fun x => match x.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) (by decide)

theorem matCZ_unitary : ScaledUnitary 0 matCZ :=
  diagPhase_unitary (fun i => if i = 3 then GI.negOne else GI.one) (by decide)

theorem matH2All_scaled_unitary : ScaledUnitary 2 matH2All := by
  constructor <;> decide

theorem matCCZ_unitary : ScaledUnitary 0 matCCZ :=
  diagPhase_unitary (fun i => if i = 7 then GI.negOne else GI.one) (by decide)

theorem matToffoli_unitary : ScaledUnitary 0 matToffoli :=
  involPerm_unitary (fun x => match x.val with | 6 => 7 | 7 => 6 | _ => x) (by decide)

/-! ## 4. Deutsch–Jozsa 1-Query Separation (`n = 2`, `N = 4`) -/

/-- Exact phase oracle `|x⟩ ↦ (-1)^{f(x)} |x⟩` on `N = 4`. -/
def phaseOracle (f : Fin 4 → Bool) : QMat 4 :=
  fun i j => if i = j then (if f i then GI.negOne else GI.one) else GI.zero

theorem phaseOracle_unitary (f : Fin 4 → Bool) : ScaledUnitary 0 (phaseOracle f) :=
  diagPhase_unitary (fun i => if f i then GI.negOne else GI.one)
    (fun i => by cases f i <;> decide)

/-- Compiled Deutsch–Jozsa circuit `H2^{⊗2} · O_f · H2^{⊗2}` (scaled by `2^2 = 4`,
    squared-norm factor `2^4 = 16`). -/
def djMatrix (f : Fin 4 → Bool) : QMat 4 :=
  matMul matH2All (matMul (phaseOracle f) matH2All)

theorem djMatrix_scaled_unitary (f : Fin 4 → Bool) : ScaledUnitary 4 (djMatrix f) :=
  scaledUnitary_compose matH2All_scaled_unitary
    (scaledUnitary_compose (phaseOracle_unitary f) matH2All_scaled_unitary)

def basis0 : QVec 4 := fun i => if i = 0 then GI.one else GI.zero

def djState (f : Fin 4 → Bool) : QVec 4 := matVec (djMatrix f) basis0

def IsConstant (f : Fin 4 → Bool) : Bool :=
  (f 0 == f 1) && (f 0 == f 2) && (f 0 == f 3)

def trueCount4 (f : Fin 4 → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat

def IsBalanced (f : Fin 4 → Bool) : Bool :=
  trueCount4 f == 2

def fnOf4 (b : Bool × Bool × Bool × Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => b.1
  | ⟨1, _⟩ => b.2.1
  | ⟨2, _⟩ => b.2.2.1
  | ⟨3, _⟩ => b.2.2.2

theorem fnOf4_eta (f : Fin 4 → Bool) : f = fnOf4 (f 0, f 1, f 2, f 3) := by
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => omega

/-- Constant-oracle Deutsch–Jozsa certificate: for all constant `f : Fin 4 → Bool`,
    100% of amplitude sits on `|00⟩` (`±4`), and every non-zero state has amplitude `0`. -/
theorem deutsch_jozsa_constant_cert :
    ∀ f : Fin 4 → Bool, IsConstant f = true →
      (djState f 0 = GI.ofInt 4 ∨ djState f 0 = GI.ofInt (-4)) ∧
      (∀ i : Fin 4, i ≠ 0 → djState f i = GI.zero) := by
  intro f hf
  have hf' : IsConstant (fnOf4 (f 0, f 1, f 2, f 3)) = true := by
    rw [← fnOf4_eta f]; exact hf
  have hgoal : (djState (fnOf4 (f 0, f 1, f 2, f 3)) 0 = GI.ofInt 4 ∨
      djState (fnOf4 (f 0, f 1, f 2, f 3)) 0 = GI.ofInt (-4)) ∧
      (∀ i : Fin 4, i ≠ 0 → djState (fnOf4 (f 0, f 1, f 2, f 3)) i = GI.zero) := by
    generalize f 0 = b0 at hf' ⊢
    generalize f 1 = b1 at hf' ⊢
    generalize f 2 = b2 at hf' ⊢
    generalize f 3 = b3 at hf' ⊢
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (revert hf'; decide)
  rw [fnOf4_eta f]
  exact hgoal

/-- Balanced-oracle Deutsch–Jozsa certificate: for all 6 balanced `f : Fin 4 → Bool`,
    amplitude on `|00⟩` vanishes identically (`0`). -/
theorem deutsch_jozsa_balanced_cert :
    ∀ f : Fin 4 → Bool, IsBalanced f = true → djState f 0 = GI.zero := by
  intro f hf
  have hf' : IsBalanced (fnOf4 (f 0, f 1, f 2, f 3)) = true := by
    rw [← fnOf4_eta f]; exact hf
  have hgoal : djState (fnOf4 (f 0, f 1, f 2, f 3)) 0 = GI.zero := by
    generalize f 0 = b0 at hf' ⊢
    generalize f 1 = b1 at hf' ⊢
    generalize f 2 = b2 at hf' ⊢
    generalize f 3 = b3 at hf' ⊢
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (revert hf'; decide)
  rw [fnOf4_eta f]
  exact hgoal

/-- Classical single-query indistinguishability: for any single query index `q : Fin 4`,
    there exist a constant function `fc` and a balanced function `fb` agreeing on `q`. -/
theorem classical_single_query_cannot_separate :
    ∀ q : Fin 4, ∃ fc fb : Fin 4 → Bool,
      IsConstant fc = true ∧ IsBalanced fb = true ∧ fc q = fb q := by
  rintro ⟨v, hv⟩
  match v with
  | 0 =>
    exact ⟨fnOf4 (true, true, true, true), fnOf4 (true, true, false, false),
      rfl, rfl, rfl⟩
  | 1 =>
    exact ⟨fnOf4 (true, true, true, true), fnOf4 (true, true, false, false),
      rfl, rfl, rfl⟩
  | 2 =>
    exact ⟨fnOf4 (true, true, true, true), fnOf4 (false, false, true, true),
      rfl, rfl, rfl⟩
  | 3 =>
    exact ⟨fnOf4 (true, true, true, true), fnOf4 (false, false, true, true),
      rfl, rfl, rfl⟩
  | n + 4 =>
    exact False.elim (Nat.not_lt.2 (Nat.le_add_left 4 n) hv)

/-! ## 5. Gate-Compiled `N = 4` Grover 1-Step Amplification (All 4 Targets) -/

/-- Diffusion operator compiled from `H2^{⊗2} · O_{≠0} · H2^{⊗2}` (`ScaledUnitary 4`). -/
def groverDiffuser2 : QMat 4 :=
  djMatrix (fun x => decide (x ≠ 0))

theorem groverDiffuser2_scaled_unitary : ScaledUnitary 4 groverDiffuser2 :=
  djMatrix_scaled_unitary _

/-- Full 1-step Grover circuit `G_w := D · O_w · H2^{⊗2}` (`ScaledUnitary 6`, vector scale `8`). -/
def groverCircuit (w : Fin 4) : QMat 4 :=
  matMul groverDiffuser2 (matMul (phaseOracle (fun x => decide (x = w))) matH2All)

theorem groverCircuit_scaled_unitary (w : Fin 4) : ScaledUnitary 6 (groverCircuit w) :=
  scaledUnitary_compose groverDiffuser2_scaled_unitary
    (scaledUnitary_compose (phaseOracle_unitary _) matH2All_scaled_unitary)

/-- Exact 1-step Grover amplitude concentration for every target `w : Fin 4`. -/
theorem grover_n4_one_step_all_targets :
    ∀ w : Fin 4,
      matVec (groverCircuit w) basis0 w = GI.ofInt 8 ∧
      (∀ y : Fin 4, y ≠ w → matVec (groverCircuit w) basis0 y = GI.zero) := by
  decide

/-- Exact 100% squared-norm concentration on target `w` after 1 Grover step. -/
theorem grover_n4_target_normSq_all :
    ∀ w : Fin 4,
      GI.normSq (matVec (groverCircuit w) basis0 w) =
      vecNormSq (matVec (groverCircuit w) basis0) := by
  decide

/-! ## 6. Algebraic Extension Note (`ℤ[√2, i]`) & Epistemic Scope Fence -/

/-- Exact element `c0 + c1*i + d0*√2 + d1*i√2` over `ℤ[√2, i]` (with cleared dyadic scale),
    showing where the eighth-turn `T` gate sits relative to `ℤ[i]` (`CheapPhases.EighthTurnBoundary`). -/
structure QSqrt2I where
  c0 : Int
  c1 : Int
  d0 : Int
  d1 : Int
  deriving DecidableEq, Repr

def qSqrt2IMul (a b : QSqrt2I) : QSqrt2I :=
  ⟨ a.c0 * b.c0 - a.c1 * b.c1 + 2 * (a.d0 * b.d0 - a.d1 * b.d1),
    a.c0 * b.c1 + a.c1 * b.c0 + 2 * (a.d0 * b.d1 + a.d1 * b.d0),
    a.c0 * b.d0 - a.c1 * b.d1 + a.d0 * b.c0 - a.d1 * b.c1,
    a.c0 * b.d1 + a.c1 * b.d0 + a.d0 * b.c1 + a.d1 * b.c0 ⟩

/-- Cleared-denominator `2 * ζ_8 = √2 + i√2` satisfies `(2 * ζ_8)^2 = 4 * i = 4 * S_11`. -/
theorem eighth_turn_squares_to_quarter_turn :
    let twoZeta8 : QSqrt2I := ⟨0, 0, 1, 1⟩
    let fourI : QSqrt2I := ⟨0, 4, 0, 0⟩
    qSqrt2IMul twoZeta8 twoZeta8 = fourI := by
  decide

/-- Explicit non-uniformity fence: fixed-width `N = 4` exact algebraic witnesses do
    not establish uniform `BQP` circuit families (`OWE-60`) or `NP vs BQP` (`tfq_2617`). -/
def quantumBridgeScopeNote : String :=
  "Fixed-width (n=2, N=4) exact Z[i] witnesses; excludes uniform BQP (OWE-60) and NP vs BQP (tfq_2617)."

end FromU0ToComputation.QuantumCircuitBridge
