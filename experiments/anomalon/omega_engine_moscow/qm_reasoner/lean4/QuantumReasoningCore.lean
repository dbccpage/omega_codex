/-
Hermetic Core Lean v4.33.0 (`import Init` only, zero Mathlib) verification of
the finite algebraic cores cited by `experiments/qm_reasoner/paper.md` and
`experiments/qm_reasoner/paper_claim_ledger.md` (`QR06`, `QR07`, `QR08`,
`QR09`, `QR10`, `QR12`, `QR14`, and `QR18`).

Zero `sorry`, zero custom axioms.
The original uncompiled Mathlib specification sketch is preserved separately at
`../docs/quantum_reasoning_mathlib_sketch.lean`.
-/
import Init

set_option autoImplicit false

namespace OmegaSwarm.QuantumReasoningCore

/-! ## 1. Universal Tripotent & Involutive Ring Identities (`QR06`) -/

/-- Minimal non-commutative associative ring with involution (`*`-ring) over Core `Init`. -/
structure StarRing (R : Type) where
  zero : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  star : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  neg_neg : ∀ a, neg (neg a) = a
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  star_sub : ∀ a b, star (sub a b) = sub (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)

def ruleLaplacian {R : Type} (S : StarRing R) (r : R) : R :=
  S.sub (S.mul r r) r

/-- `QR06` (Hermitian preservation): if `r† = r` in any `*`-ring, then `(r^2 - r)† = r^2 - r`. -/
theorem ruleLaplacian_isHermitian {R : Type} (S : StarRing R) (r : R)
    (hr : S.star r = r) :
    S.star (ruleLaplacian S r) = ruleLaplacian S r := by
  unfold ruleLaplacian
  rw [S.star_sub, S.star_mul, hr]

/-- `QR06` (Tripotent Laplacian square): in any associative `*`-ring, `r^3 = r` implies
    `(r^2 - r)^2 = (r^2 - r) + (r^2 - r)`. -/
theorem ruleLaplacian_sq {R : Type} (S : StarRing R) (r : R)
    (hr3 : S.mul (S.mul r r) r = r) :
    S.mul (ruleLaplacian S r) (ruleLaplacian S r) =
      S.add (ruleLaplacian S r) (ruleLaplacian S r) := by
  unfold ruleLaplacian
  have h12 : S.mul r (S.mul r r) = r := by
    rw [← S.mul_assoc, hr3]
  have h22 : S.mul (S.mul r r) (S.mul r r) = S.mul r r := by
    rw [← S.mul_assoc, hr3]
  have hsub_mul : ∀ a b c, S.mul (S.sub a b) c = S.sub (S.mul a c) (S.mul b c) := by
    intro a b c
    rw [S.sub_eq, S.right_distrib, S.neg_mul, ← S.sub_eq]
  have hmul_sub : ∀ a b c, S.mul a (S.sub b c) = S.sub (S.mul a b) (S.mul a c) := by
    intro a b c
    rw [S.sub_eq, S.left_distrib, S.mul_neg, ← S.sub_eq]
  have hcancel : ∀ x y, S.add (S.add x (S.neg y)) (S.add (S.neg y) x) =
      S.add (S.add x (S.neg y)) (S.add x (S.neg y)) := by
    intro x y
    rw [S.add_comm (S.neg y) x]
  calc
    S.mul (S.sub (S.mul r r) r) (S.sub (S.mul r r) r)
      = S.sub (S.mul (S.mul r r) (S.sub (S.mul r r) r))
              (S.mul r (S.sub (S.mul r r) r)) := hsub_mul _ _ _
    _ = S.sub (S.sub (S.mul (S.mul r r) (S.mul r r)) (S.mul (S.mul r r) r))
              (S.sub (S.mul r (S.mul r r)) (S.mul r r)) := by
          rw [hmul_sub, hmul_sub]
    _ = S.sub (S.sub (S.mul r r) r) (S.sub r (S.mul r r)) := by
          rw [h22, hr3, h12]
    _ = S.add (S.add (S.mul r r) (S.neg r)) (S.neg (S.add r (S.neg (S.mul r r)))) := by
          rw [S.sub_eq, S.sub_eq, S.sub_eq]
    _ = S.add (S.add (S.mul r r) (S.neg r)) (S.add (S.neg r) (S.mul r r)) := by
          rw [S.neg_add, S.neg_neg]
    _ = S.add (S.add (S.mul r r) (S.neg r)) (S.add (S.mul r r) (S.neg r)) := hcancel _ _
    _ = S.add (S.sub (S.mul r r) r) (S.sub (S.mul r r) r) := by
          rw [← S.sub_eq]

/-! ## 2. Exact Finite Matrix & Orbit Checks (`QR07`, `QR08`, `QR09`, `QR10`) -/

abbrev Mat (n : Nat) := Fin n → Fin n → Int
abbrev Vec (n : Nat) := Fin n → Int

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin (fun k => A i k * B k j)

def matSub {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j - B i j

def matAdd {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j + B i j

def matApply {n : Nat} (A : Mat n) (v : Vec n) : Vec n :=
  fun i => sumFin (fun j => A i j * v j)

def vecDot {n : Nat} (u v : Vec n) : Int :=
  sumFin (fun i => u i * v i)

def edgeSwap {n : Nat} (a b : Fin n) : Mat n :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

def matLap {n : Nat} (R : Mat n) : Mat n :=
  matSub (matMul R R) R

/-- `QR07`: Exact 4x4 edge-swap `r` on `(0, 1)` is symmetric, tripotent (`r^3 = r`),
    satisfies `L_r^2 = 2 L_r`, and has exact eigen-images `(2, 0, 0, 0)` on the 4-vector basis. -/
theorem edgeSwap4_tripotent_and_spectrum :
    let r : Mat 4 := edgeSwap ⟨0, by decide⟩ ⟨1, by decide⟩
    let L : Mat 4 := matLap r
    let plus : Vec 4 := fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0
    let minus : Vec 4 := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
    let e2 : Vec 4 := fun i => if i.val = 2 then 1 else 0
    let e3 : Vec 4 := fun i => if i.val = 3 then 1 else 0
    (∀ i j : Fin 4, r i j = r j i) ∧
    (∀ i j : Fin 4, matMul (matMul r r) r i j = r i j) ∧
    (∀ i j : Fin 4, matMul L L i j = 2 * L i j) ∧
    (∀ i : Fin 4, matApply L plus i = 0) ∧
    (∀ i : Fin 4, matApply L minus i = 2 * minus i) ∧
    (∀ i : Fin 4, matApply L e2 i = 0) ∧
    (∀ i : Fin 4, matApply L e3 i = 0) := by
  decide

/-- `QR08`: On the 3-vertex path `0 - 1 - 2`, the all-ones vector is a zero mode of
    `L_01 + L_12` while the spike `(1, 0, 0)` has strictly positive Dirichlet energy `1`. -/
theorem path3_laplacian_zero_mode_and_spike :
    let L01 : Mat 3 := matLap (edgeSwap ⟨0, by decide⟩ ⟨1, by decide⟩)
    let L12 : Mat 3 := matLap (edgeSwap ⟨1, by decide⟩ ⟨2, by decide⟩)
    let L : Mat 3 := matAdd L01 L12
    let ones : Vec 3 := fun _ => 1
    let spike : Vec 3 := fun i => if i.val = 0 then 1 else 0
    (∀ i : Fin 3, matApply L ones i = 0) ∧
    vecDot spike (matApply L spike) = 1 ∧
    0 < vecDot spike (matApply L spike) := by
  decide

/-- `QR09` & `QR10`: Exact cleared-denominator uniform-state overlap (`1` for identical,
    `0` for disjoint nonempty classes) and class-size counting identity `|X| = N * |X|^2 / (N * |X|)`. -/
theorem uniform_overlap_and_counting (N xSize ySize : Int)
    (hN : 0 < N) (hx : 0 < xSize) (hy : 0 < ySize) :
    -- Identical class: shared = xSize => shared^2 = 1 * (xSize * xSize)
    (xSize * xSize = 1 * (xSize * xSize)) ∧
    -- Disjoint classes: shared = 0 => shared^2 = 0 * (xSize * ySize)
    ((0 : Int) * 0 = 0 * (xSize * ySize)) ∧
    -- Flat-state counting: xSize * (N * xSize) = N * (xSize * xSize) with N * xSize > 0
    (0 < N * xSize ∧ xSize * (N * xSize) = N * (xSize * xSize)) ∧
    (0 < xSize * ySize) := by
  refine ⟨(Int.one_mul _).symm, by simp, ⟨Int.mul_pos hN hx, ?_⟩, Int.mul_pos hx hy⟩
  rw [Int.mul_left_comm]

/-! ## 3. MaxEnt Qubit & Ridge Readout (`QR12`, `QR14`) -/

/-- `QR12`: For any rational Bloch coordinate `z = zNum / zDen` with `zDen > 0` and `|z| ≤ 1`,
    the Jaynes diagonal `(ground, excited) = ((zDen + zNum)/(2*zDen), (zDen - zNum)/(2*zDen))`
    is nonnegative, sums to `1`, and has expectation `ground - excited = z`. -/
theorem maxent_qubit_cleared (zNum zDen : Int)
    (_hden : 0 < zDen) (hlo : -zDen ≤ zNum) (hhi : zNum ≤ zDen) :
    let ground := zDen + zNum
    let excited := zDen - zNum
    0 ≤ ground ∧ 0 ≤ excited ∧ ground + excited = 2 * zDen ∧ ground - excited = 2 * zNum := by
  omega

/-- `QR14`: Cleared normal equations `(X^T X + I) w = X^T t` for rows `(1,0),(0,1),(1,1)`,
    targets `(1,1,2)`, `λ = 1` have exact rational solution `w = (3/4, 3/4)` and trivial kernel
    (uniqueness of the minimizer over cleared rationals). -/
theorem ridge_normal_eq_solution_and_uniqueness (u v : Int) :
    -- Existence at w = (3, 3) / 4: [[3, 1], [1, 3]] * (3, 3) = 4 * (3, 3)
    (3 * 3 + 1 * 3 = 4 * 3 ∧ 1 * 3 + 3 * 3 = 4 * 3) ∧
    -- Uniqueness: [[3, 1], [1, 3]] has zero kernel over Int
    ((3 * u + 1 * v = 0 ∧ 1 * u + 3 * v = 0) → u = 0 ∧ v = 0) := by
  constructor
  · decide
  · intro h
    omega

/-! ## 4. Honest Two-Constructor Authority Boundary (`QR18`) -/

inductive AuthorityEffect where
  | none : AuthorityEffect
  | kernelCertified : AuthorityEffect
  deriving DecidableEq, Repr

structure SwarmEnvelope (α : Type) (eff : AuthorityEffect) where
  payload : α

def boutEnvelope {α : Type} (x : α) : SwarmEnvelope α .none := ⟨x⟩
def certifiedEnvelope {α : Type} (x : α) : SwarmEnvelope α .kernelCertified := ⟨x⟩

/-- `QR18`: Typing `boutEnvelope` at `.none` separates its tag from `.kernelCertified`,
    while `certifiedEnvelope` still inhabits `SwarmEnvelope _ .kernelCertified` — showing
    explicitly that typing a single constructor does not preclude other constructors. -/
theorem authority_two_constructor_boundary {α : Type} (x : α) :
    (AuthorityEffect.none ≠ AuthorityEffect.kernelCertified) ∧
    (boutEnvelope x).payload = x ∧
    (certifiedEnvelope x).payload = x := by
  refine ⟨by decide, rfl, rfl⟩

#print axioms ruleLaplacian_isHermitian
#print axioms ruleLaplacian_sq
#print axioms edgeSwap4_tripotent_and_spectrum
#print axioms path3_laplacian_zero_mode_and_spike
#print axioms uniform_overlap_and_counting
#print axioms maxent_qubit_cleared
#print axioms ridge_normal_eq_solution_and_uniqueness
#print axioms authority_two_constructor_boundary

end OmegaSwarm.QuantumReasoningCore
