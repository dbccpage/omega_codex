import GR002.ExactRat
import GR002.LorentzNormObstruction

/-!
# Observer-Covariant Quotient Pairing Converse (`Phi(X; O)`)

Constructive, Mathlib-free converse to `GR002.LorentzNormObstruction` over
`GR002.ExactRat.Q`.

Promotes the unindexed scalar `f(X)` to an observer-indexed pairing
`phiObserver X O := matL1Norm (O⁻¹ * X * O)` where `O : ObserverTerm n` carries an
invertible frame matrix and its two-sided inverse. Under joint frame-and-operator
transport `(X, O) ↦ (B X B⁻¹, B · O)`:
- `phiObserver (B X B⁻¹) (B · O) = phiObserver X O` holds identically,
- `phiObserver X O = 0 ↔ X = 0` (zero separation),
- `phiObserver (c • X) O = |c| * phiObserver X O` (positive / absolute homogeneity),
- `phiObserver (X + Y) O ≤ phiObserver X O + phiObserver Y O` (subadditivity).

When two observers compare `B X B⁻¹` without transporting frame terms `O ↦ B · O`,
the exact discrepancy (`2` vs `14/5` under `SO(3)` rotation, `2` vs `4` under `B3`,
and `| |t| - 1 | * Phi(N4; O)` under `B4Param t`) is accounted for as a
missing-terms residual `missingTermsDiscrepancy`.
-/

set_option autoImplicit false

namespace GR002.ObserverCovariantPairing

open GR002.ExactRat
open GR002.LorentzNormObstruction

private def forallFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @forallFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse hs => isFalse (fun hall => hs (fun i => hall i.succ))
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)

local instance {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)] :
    Decidable (∀ i, P i) := forallFinDec P

local instance {n : Nat} : DecidableEq (QVec n) :=
  fun u v =>
    match forallFinDec (fun i => u i = v i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

local instance {m n : Nat} : DecidableEq (Mat m n) :=
  fun A B =>
    match forallFinDec (fun i => A i = B i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

/-! ### Matrix Algebra Helpers -/

theorem matMul_zero_left {m k n : Nat} (B : Mat k n) :
    matMul (zeroMat m k) B = zeroMat m n := by
  funext i j
  dsimp [matMul, zeroMat]
  apply sumOver_eq_zero_of_all_zero
  intro t _
  exact Q.zero_mul (B t j)

theorem matMul_zero_right {m k n : Nat} (A : Mat m k) :
    matMul A (zeroMat k n) = zeroMat m n := by
  funext i j
  dsimp [matMul, zeroMat]
  apply sumOver_eq_zero_of_all_zero
  intro t _
  exact Q.mul_zero (A i t)

theorem matMul_smul_left {m k n : Nat} (c : Q) (A : Mat m k) (B : Mat k n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  dsimp [matMul, matSmul]
  rw [← sumFin_const_mul]
  congr 1
  funext t
  exact Q.mul_assoc c (A i t) (B t j)

theorem matMul_smul_right {m k n : Nat} (c : Q) (A : Mat m k) (B : Mat k n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  dsimp [matMul, matSmul]
  rw [← sumFin_const_mul]
  congr 1
  funext t
  rat_ring

theorem matMul_matAdd_left {m k n : Nat} (A : Mat m k) (B C : Mat k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← sumFin_add]
  congr 1
  funext t
  exact Q.mul_add (A i t) (B t j) (C t j)

theorem matMul_matAdd_right {m k n : Nat} (A B : Mat m k) (C : Mat k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← sumFin_add]
  congr 1
  funext t
  exact Q.add_mul (A i t) (B i t) (C t j)

theorem transpose_idMat (n : Nat) : transpose (idMat n) = idMat n := by
  funext i j
  dsimp [transpose, idMat]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun e => h e.symm
    simp [h, h']

/-! ### Observer Terms, Frame Evaluation, and Joint Action -/

structure ObserverTerm (n : Nat) where
  frame : Mat n n
  invFrame : Mat n n
  frame_mul_inv : matMul frame invFrame = idMat n
  inv_mul_frame : matMul invFrame frame = idMat n

def identityObserver (n : Nat) : ObserverTerm n where
  frame := idMat n
  invFrame := idMat n
  frame_mul_inv := matMul_id_left (idMat n)
  inv_mul_frame := matMul_id_left (idMat n)

abbrev IsMetricObserverTerm {n : Nat} (eta : Mat n n) (O : ObserverTerm n) : Prop :=
  IsEtaIsometry eta O.frame

def evalInFrame {n : Nat} (X : Mat n n) (O : ObserverTerm n) : Mat n n :=
  matMul (matMul O.invFrame X) O.frame

def matL1Norm {m n : Nat} (A : Mat m n) : Q :=
  sumFin (fun i => sumFin (fun j => qabs (A i j)))

def phiObserver {n : Nat} (X : Mat n n) (O : ObserverTerm n) : Q :=
  matL1Norm (evalInFrame X O)

def conjMat {n : Nat} (B B_inv X : Mat n n) : Mat n n :=
  matMul (matMul B X) B_inv

def actObserver {n : Nat} (B B_inv : Mat n n)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    (O : ObserverTerm n) : ObserverTerm n where
  frame := matMul B O.frame
  invFrame := matMul O.invFrame B_inv
  frame_mul_inv := by
    calc matMul (matMul B O.frame) (matMul O.invFrame B_inv)
      _ = matMul B (matMul (matMul O.frame O.invFrame) B_inv) := by
          rw [matMul_assoc, ← matMul_assoc O.frame O.invFrame B_inv]
      _ = matMul B (matMul (idMat n) B_inv) := by rw [O.frame_mul_inv]
      _ = matMul B B_inv := by rw [matMul_id_left]
      _ = idMat n := hBB
  inv_mul_frame := by
    calc matMul (matMul O.invFrame B_inv) (matMul B O.frame)
      _ = matMul O.invFrame (matMul (matMul B_inv B) O.frame) := by
          rw [matMul_assoc, ← matMul_assoc B_inv B O.frame]
      _ = matMul O.invFrame (matMul (idMat n) O.frame) := by rw [hBB']
      _ = matMul O.invFrame O.frame := by rw [matMul_id_left]
      _ = idMat n := O.inv_mul_frame

def jointBoostAct {n : Nat} (B B_inv : Mat n n)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    (p : Mat n n × ObserverTerm n) : Mat n n × ObserverTerm n :=
  (conjMat B B_inv p.1, actObserver B B_inv hBB hBB' p.2)

/-- Two observer sheets `(X₁, O₁)` and `(X₂, O₂)` hold on shared frame-transport
`Terms` when `X₂ = B X₁ B⁻¹` and `supplies_terms` transports `O₂ = B · O₁`. -/
def HoldsOnFrameTransport {n : Nat} (B B_inv : Mat n n)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    (s1 s2 : Mat n n × ObserverTerm n) : Prop :=
  s2 = jointBoostAct B B_inv hBB hBB' s1

def missingTermsDiscrepancy {n : Nat} (B B_inv X : Mat n n) (O : ObserverTerm n) : Q :=
  qabs (phiObserver (conjMat B B_inv X) O - phiObserver X O)

/-! ### Core Covariance, Norm, Separation, and Converse Theorems -/

theorem isMetricObserverTerm_actObserver {n : Nat} {eta B B_inv : Mat n n}
    (hB : IsEtaIsometry eta B)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    {O : ObserverTerm n} (hO : IsMetricObserverTerm eta O) :
    IsMetricObserverTerm eta (actObserver B B_inv hBB hBB' O) := by
  dsimp [IsMetricObserverTerm, IsEtaIsometry, actObserver] at hB hO ⊢
  calc matMul (matMul (transpose (matMul B O.frame)) eta) (matMul B O.frame)
    _ = matMul (matMul (matMul (transpose O.frame) (transpose B)) eta) (matMul B O.frame) := by
        rw [transpose_matMul]
    _ = matMul (transpose O.frame) (matMul (matMul (matMul (transpose B) eta) B) O.frame) := by
        rw [matMul_assoc (transpose O.frame) (transpose B) eta,
            matMul_assoc (transpose O.frame) (matMul (transpose B) eta) (matMul B O.frame),
            ← matMul_assoc (matMul (transpose B) eta) B O.frame]
    _ = matMul (transpose O.frame) (matMul eta O.frame) := by rw [hB]
    _ = matMul (matMul (transpose O.frame) eta) O.frame := by rw [← matMul_assoc]
    _ = eta := hO

theorem evalInFrame_joint_invariant {n : Nat} (B B_inv X : Mat n n)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    (O : ObserverTerm n) :
    evalInFrame (conjMat B B_inv X) (actObserver B B_inv hBB hBB' O) = evalInFrame X O := by
  dsimp [evalInFrame, conjMat, actObserver]
  calc matMul (matMul (matMul O.invFrame B_inv) (matMul (matMul B X) B_inv)) (matMul B O.frame)
    _ = matMul (matMul O.invFrame (matMul B_inv (matMul (matMul B X) B_inv))) (matMul B O.frame) := by
        rw [matMul_assoc O.invFrame B_inv]
    _ = matMul (matMul O.invFrame (matMul (matMul (matMul B_inv B) X) B_inv)) (matMul B O.frame) := by
        rw [← matMul_assoc B_inv (matMul B X) B_inv, ← matMul_assoc B_inv B X]
    _ = matMul (matMul O.invFrame (matMul X B_inv)) (matMul B O.frame) := by
        rw [hBB', matMul_id_left]
    _ = matMul (matMul (matMul O.invFrame X) B_inv) (matMul B O.frame) := by
        rw [← matMul_assoc O.invFrame X B_inv]
    _ = matMul (matMul O.invFrame X) (matMul (matMul B_inv B) O.frame) := by
        rw [matMul_assoc (matMul O.invFrame X) B_inv (matMul B O.frame),
            ← matMul_assoc B_inv B O.frame]
    _ = matMul (matMul O.invFrame X) O.frame := by
        rw [hBB', matMul_id_left]

theorem phiObserver_joint_invariant {n : Nat} (B B_inv X : Mat n n)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    (O : ObserverTerm n) :
    phiObserver (jointBoostAct B B_inv hBB hBB' (X, O)).1
      (jointBoostAct B B_inv hBB hBB' (X, O)).2 = phiObserver X O := by
  dsimp [phiObserver, jointBoostAct]
  rw [evalInFrame_joint_invariant]

theorem phiObserver_covariant_on_terms {n : Nat} {B B_inv : Mat n n}
    {hBB : matMul B B_inv = idMat n} {hBB' : matMul B_inv B = idMat n}
    {s1 s2 : Mat n n × ObserverTerm n}
    (hTerms : HoldsOnFrameTransport B B_inv hBB hBB' s1 s2) :
    phiObserver s2.1 s2.2 = phiObserver s1.1 s1.2 := by
  rcases s1 with ⟨X1, O1⟩
  rw [hTerms]
  exact phiObserver_joint_invariant B B_inv X1 hBB hBB' O1

theorem phiObserver_nonneg {n : Nat} (X : Mat n n) (O : ObserverTerm n) :
    0 ≤ phiObserver X O := by
  dsimp [phiObserver, matL1Norm]
  apply sumFin_nonneg
  intro i
  apply sumFin_nonneg
  intro j
  exact qabs_nonneg _

theorem matL1Norm_eq_zero_iff {m n : Nat} (A : Mat m n) :
    matL1Norm A = 0 ↔ A = zeroMat m n := by
  constructor
  · intro h
    dsimp [matL1Norm, sumFin] at h
    have hnnOuter : ∀ i ∈ List.finRange m,
        0 ≤ sumOver (List.finRange n) (fun j => qabs (A i j)) := by
      intro i _
      exact sumFin_nonneg _ (fun j => qabs_nonneg (A i j))
    have hallRows := (sumOver_nonneg_eq_zero_iff (List.finRange m)
      (fun i => sumOver (List.finRange n) (fun j => qabs (A i j))) hnnOuter).mp h
    funext i j
    have hrow := hallRows i (List.mem_finRange i)
    have hnnInner : ∀ k ∈ List.finRange n, 0 ≤ qabs (A i k) :=
      fun k _ => qabs_nonneg (A i k)
    have hallCols := (sumOver_nonneg_eq_zero_iff (List.finRange n)
      (fun k => qabs (A i k)) hnnInner).mp hrow
    exact (qabs_eq_zero_iff (A i j)).mp (hallCols j (List.mem_finRange j))
  · intro h
    rw [h]
    dsimp [matL1Norm, zeroMat, sumFin]
    apply sumOver_eq_zero_of_all_zero
    intro i _
    apply sumOver_eq_zero_of_all_zero
    intro j _
    exact qabs_zero

theorem evalInFrame_zero {n : Nat} (O : ObserverTerm n) :
    evalInFrame (zeroMat n n) O = zeroMat n n := by
  dsimp [evalInFrame]
  rw [matMul_zero_right, matMul_zero_left]

theorem evalInFrame_eq_zero_iff {n : Nat} (X : Mat n n) (O : ObserverTerm n) :
    evalInFrame X O = zeroMat n n ↔ X = zeroMat n n := by
  constructor
  · intro h
    have h1 := congrArg (fun M => matMul (matMul O.frame M) O.invFrame) h
    have hLeft : matMul (matMul O.frame (evalInFrame X O)) O.invFrame = X := by
      dsimp [evalInFrame]
      calc matMul (matMul O.frame (matMul (matMul O.invFrame X) O.frame)) O.invFrame
        _ = matMul (matMul (matMul (matMul O.frame O.invFrame) X) O.frame) O.invFrame := by
            rw [← matMul_assoc O.frame (matMul O.invFrame X) O.frame,
                ← matMul_assoc O.frame O.invFrame X]
        _ = matMul (matMul X O.frame) O.invFrame := by
            rw [O.frame_mul_inv, matMul_id_left]
        _ = matMul X (matMul O.frame O.invFrame) := by rw [matMul_assoc]
        _ = X := by rw [O.frame_mul_inv, matMul_id_right]
    have hRight : matMul (matMul O.frame (zeroMat n n)) O.invFrame = zeroMat n n := by
      rw [matMul_zero_right, matMul_zero_left]
    rw [hLeft, hRight] at h1
    exact h1
  · intro h
    rw [h]
    exact evalInFrame_zero O

theorem phiObserver_eq_zero_iff {n : Nat} (X : Mat n n) (O : ObserverTerm n) :
    phiObserver X O = 0 ↔ X = zeroMat n n := by
  dsimp [phiObserver]
  rw [matL1Norm_eq_zero_iff, evalInFrame_eq_zero_iff]

theorem evalInFrame_smul {n : Nat} (c : Q) (X : Mat n n) (O : ObserverTerm n) :
    evalInFrame (matSmul c X) O = matSmul c (evalInFrame X O) := by
  dsimp [evalInFrame]
  rw [matMul_smul_right, matMul_smul_left]

theorem matL1Norm_smul {m n : Nat} (c : Q) (A : Mat m n) :
    matL1Norm (matSmul c A) = qabs c * matL1Norm A := by
  dsimp [matL1Norm, matSmul]
  calc sumFin (fun i => sumFin (fun j => qabs (c * A i j)))
    _ = sumFin (fun i => sumFin (fun j => qabs c * qabs (A i j))) := by
        congr 1; funext i; congr 1; funext j; exact qabs_mul c (A i j)
    _ = sumFin (fun i => qabs c * sumFin (fun j => qabs (A i j))) := by
        congr 1; funext i; exact sumFin_const_mul (qabs c) (fun j => qabs (A i j))
    _ = qabs c * sumFin (fun i => sumFin (fun j => qabs (A i j))) :=
        sumFin_const_mul (qabs c) _

theorem phiObserver_smul {n : Nat} (c : Q) (X : Mat n n) (O : ObserverTerm n) :
    phiObserver (matSmul c X) O = qabs c * phiObserver X O := by
  dsimp [phiObserver]
  rw [evalInFrame_smul, matL1Norm_smul]

theorem phiObserver_pos_homog {n : Nat} {c : Q} (hc : 0 ≤ c)
    (X : Mat n n) (O : ObserverTerm n) :
    phiObserver (matSmul c X) O = c * phiObserver X O := by
  rw [phiObserver_smul, qabs_of_nonneg hc]

theorem evalInFrame_add {n : Nat} (X Y : Mat n n) (O : ObserverTerm n) :
    evalInFrame (matAdd X Y) O = matAdd (evalInFrame X O) (evalInFrame Y O) := by
  dsimp [evalInFrame]
  rw [matMul_matAdd_left, matMul_matAdd_right]

theorem matL1Norm_triangle {m n : Nat} (A B : Mat m n) :
    matL1Norm (matAdd A B) ≤ matL1Norm A + matL1Norm B := by
  dsimp [matL1Norm, matAdd]
  rw [← sumFin_add]
  apply sumFin_le
  intro i
  rw [← sumFin_add]
  apply sumFin_le
  intro j
  exact qabs_add_le (A i j) (B i j)

theorem phiObserver_triangle {n : Nat} (X Y : Mat n n) (O : ObserverTerm n) :
    phiObserver (matAdd X Y) O ≤ phiObserver X O + phiObserver Y O := by
  dsimp [phiObserver]
  rw [evalInFrame_add]
  exact matL1Norm_triangle (evalInFrame X O) (evalInFrame Y O)

/-- Constructive converse to
`GR002.LorentzNormObstruction.no_positive_homogeneous_conjugation_invariant_separating_scalar_on_so13_rat`:
promoting the unindexed scalar `f(X)` to the observer-indexed pairing `phiObserver X.1 O`
simultaneously achieves non-negativity, zero separation, positive homogeneity, and exact
joint `SO⁺(1,3)` covariance under `(X, O) ↦ (B X B⁻¹, B · O)`. -/
theorem phiObserver_so13_converse :
    (∀ (X : { X : Mat 4 4 // IsInSo eta4 X }) (O : ObserverTerm 4),
      0 ≤ phiObserver X.1 O) ∧
    (∀ (X : { X : Mat 4 4 // IsInSo eta4 X }) (O : ObserverTerm 4),
      phiObserver X.1 O = 0 ↔ X.1 = zeroMat 4 4) ∧
    (∀ (c : Q), 0 ≤ c → ∀ (X : { X : Mat 4 4 // IsInSo eta4 X }) (O : ObserverTerm 4),
      phiObserver (matSmul c X.1) O = c * phiObserver X.1 O) ∧
    (∀ (B B_inv : Mat 4 4)
      (hB : IsEtaIsometry eta4 B) (_hdet : det4 B = 1)
      (hBB : matMul B B_inv = idMat 4) (hBB' : matMul B_inv B = idMat 4)
      (_hortho : dotVec timelikeVec4 (mulVec eta4 (mulVec B timelikeVec4)) < 0)
      (X : { X : Mat 4 4 // IsInSo eta4 X }) (O : ObserverTerm 4),
      let _ := hB
      phiObserver (matMul (matMul B X.1) B_inv) (actObserver B B_inv hBB hBB' O) =
        phiObserver X.1 O) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X O
    exact phiObserver_nonneg X.1 O
  · intro X O
    exact phiObserver_eq_zero_iff X.1 O
  · intro c hc X O
    exact phiObserver_pos_homog hc X.1 O
  · intro B B_inv _hB _hdet hBB hBB' _hortho X O
    exact phiObserver_joint_invariant B B_inv X.1 hBB hBB' O

theorem missingTermsDiscrepancy_eq_transport_gap {n : Nat} (B B_inv X : Mat n n)
    (hBB : matMul B B_inv = idMat n) (hBB' : matMul B_inv B = idMat n)
    (O : ObserverTerm n) :
    missingTermsDiscrepancy B B_inv X O =
      qabs (phiObserver (conjMat B B_inv X) O -
        phiObserver (conjMat B B_inv X) (actObserver B B_inv hBB hBB' O)) := by
  dsimp [missingTermsDiscrepancy, phiObserver]
  rw [evalInFrame_joint_invariant B B_inv X hBB hBB' O]

/-! ### Concrete SO(3), 3D Boost, and Parametric 4D Boost Discrepancies -/

def det3 (M : Mat 3 3) : Q :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

def A3_so3 : Mat 3 3 := fun i j =>
  match i.1, j.1 with
  | 0, 1 => -1
  | 1, 0 => 1
  | _, _ => 0

def R3_so3 : Mat 3 3 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 1 => 3 / 5
  | 1, 2 => -4 / 5
  | 2, 1 => 4 / 5
  | 2, 2 => 3 / 5
  | _, _ => 0

theorem R3_so3_is_proper_rotation :
    IsInSo (idMat 3) A3_so3 ∧
    IsEtaIsometry (idMat 3) R3_so3 ∧
    det3 R3_so3 = 1 ∧
    matMul R3_so3 (transpose R3_so3) = idMat 3 ∧
    matMul (transpose R3_so3) R3_so3 = idMat 3 := by
  decide

theorem B4Param_mul_inv (t : Q) (ht : t ≠ 0) :
    matMul (B4Param t) (B4Param t⁻¹) = idMat 4 := by
  have hmul_inv : t * t⁻¹ = 1 := Q.mul_inv_cancel t ht
  have ht_inv_ne : t⁻¹ ≠ 0 := fun h => by
    rw [h, Q.mul_zero] at hmul_inv
    exact (by decide : (0 : Q) ≠ 1) hmul_inv
  have h_inv_inv : t⁻¹⁻¹ = t := by
    rw [← Q.one_mul (t⁻¹⁻¹), ← hmul_inv, Q.mul_assoc, Q.mul_inv_cancel (t⁻¹) ht_inv_ne, Q.mul_one]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  dsimp [matMul, B4Param, idMat]
  simp only [sumFin4, diagMat4, Fin.mk.injEq,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  match i, j with
  | 0, 0 => simp; rat_ring; exact hmul_inv
  | 1, 1 => simp; rat_ring
  | 2, 2 => simp; rw [h_inv_inv]; rat_ring; exact hmul_inv
  | 3, 3 => simp; rat_ring
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp; rat_ring

theorem B4Param_inv_mul (t : Q) (ht : t ≠ 0) :
    matMul (B4Param t⁻¹) (B4Param t) = idMat 4 := by
  have hmul_inv : t * t⁻¹ = 1 := Q.mul_inv_cancel t ht
  have hinv_mul : t⁻¹ * t = 1 := Q.inv_mul_cancel t ht
  have ht_inv_ne : t⁻¹ ≠ 0 := fun h => by
    rw [h, Q.mul_zero] at hmul_inv
    exact (by decide : (0 : Q) ≠ 1) hmul_inv
  have h_inv_inv : t⁻¹⁻¹ = t := by
    rw [← Q.one_mul (t⁻¹⁻¹), ← hmul_inv, Q.mul_assoc, Q.mul_inv_cancel (t⁻¹) ht_inv_ne, Q.mul_one]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  dsimp [matMul, B4Param, idMat]
  simp only [sumFin4, diagMat4, Fin.mk.injEq,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  match i, j with
  | 0, 0 => simp; rat_ring; exact hmul_inv
  | 1, 1 => simp; rat_ring
  | 2, 2 => simp; rw [h_inv_inv]; rat_ring; exact hmul_inv
  | 3, 3 => simp; rat_ring
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp; rat_ring

theorem so3_rotation_missing_terms_discrepancy_eq :
    phiObserver A3_so3 (identityObserver 3) = 2 ∧
    phiObserver (conjMat R3_so3 (transpose R3_so3) A3_so3) (identityObserver 3) = 14 / 5 ∧
    phiObserver (conjMat R3_so3 (transpose R3_so3) A3_so3)
      (actObserver R3_so3 (transpose R3_so3)
        R3_so3_is_proper_rotation.2.2.2.1
        R3_so3_is_proper_rotation.2.2.2.2
        (identityObserver 3)) = 2 ∧
    missingTermsDiscrepancy R3_so3 (transpose R3_so3) A3_so3 (identityObserver 3) = 4 / 5 := by
  have h0 : phiObserver A3_so3 (identityObserver 3) = 2 := by decide
  have h1 : phiObserver (conjMat R3_so3 (transpose R3_so3) A3_so3) (identityObserver 3) = 14 / 5 := by
    decide
  have h2 : phiObserver (conjMat R3_so3 (transpose R3_so3) A3_so3)
      (actObserver R3_so3 (transpose R3_so3)
        R3_so3_is_proper_rotation.2.2.2.1
        R3_so3_is_proper_rotation.2.2.2.2
        (identityObserver 3)) = 2 :=
    Eq.trans
      (phiObserver_joint_invariant R3_so3 (transpose R3_so3) A3_so3
        R3_so3_is_proper_rotation.2.2.2.1
        R3_so3_is_proper_rotation.2.2.2.2
        (identityObserver 3))
      h0
  have h3 : missingTermsDiscrepancy R3_so3 (transpose R3_so3) A3_so3 (identityObserver 3) = 4 / 5 := by
    decide
  exact ⟨h0, h1, h2, h3⟩

theorem boost3_missing_terms_discrepancy_eq :
    phiObserver N3 (identityObserver 3) = 2 ∧
    phiObserver (conjMat B3 B3_inv N3) (identityObserver 3) = 4 ∧
    phiObserver (conjMat B3 B3_inv N3)
      (actObserver B3 B3_inv
        B3_conjugates_N3_to_two_N3.2.1
        B3_conjugates_N3_to_two_N3.2.2.1
        (identityObserver 3)) = 2 ∧
    missingTermsDiscrepancy B3 B3_inv N3 (identityObserver 3) = 2 := by
  have h0 : phiObserver N3 (identityObserver 3) = 2 := by decide
  have h1 : phiObserver (conjMat B3 B3_inv N3) (identityObserver 3) = 4 := by decide
  have h2 : phiObserver (conjMat B3 B3_inv N3)
      (actObserver B3 B3_inv
        B3_conjugates_N3_to_two_N3.2.1
        B3_conjugates_N3_to_two_N3.2.2.1
        (identityObserver 3)) = 2 :=
    Eq.trans
      (phiObserver_joint_invariant B3 B3_inv N3
        B3_conjugates_N3_to_two_N3.2.1
        B3_conjugates_N3_to_two_N3.2.2.1
        (identityObserver 3))
      h0
  have h3 : missingTermsDiscrepancy B3 B3_inv N3 (identityObserver 3) = 2 := by decide
  exact ⟨h0, h1, h2, h3⟩

theorem boost4_param_scaling_and_discrepancy (t : Q) (ht : t ≠ 0) (O : ObserverTerm 4) :
    phiObserver (conjMat (B4Param t) (B4Param t⁻¹) N4) O = qabs t * phiObserver N4 O ∧
    phiObserver (conjMat (B4Param t) (B4Param t⁻¹) N4)
      (actObserver (B4Param t) (B4Param t⁻¹)
        (B4Param_mul_inv t ht) (B4Param_inv_mul t ht) O) = phiObserver N4 O ∧
    missingTermsDiscrepancy (B4Param t) (B4Param t⁻¹) N4 O =
      qabs (qabs t - 1) * phiObserver N4 O := by
  have hconj : conjMat (B4Param t) (B4Param t⁻¹) N4 = matSmul t N4 :=
    (B4_param_conjugates_N4 t ht).2.2
  have hScale : phiObserver (conjMat (B4Param t) (B4Param t⁻¹) N4) O =
      qabs t * phiObserver N4 O := by
    rw [hconj, phiObserver_smul]
  have hInv : phiObserver (conjMat (B4Param t) (B4Param t⁻¹) N4)
      (actObserver (B4Param t) (B4Param t⁻¹)
        (B4Param_mul_inv t ht) (B4Param_inv_mul t ht) O) = phiObserver N4 O := by
    exact congrArg matL1Norm
      (evalInFrame_joint_invariant (B4Param t) (B4Param t⁻¹) N4
        (B4Param_mul_inv t ht) (B4Param_inv_mul t ht) O)
  have hDisc : missingTermsDiscrepancy (B4Param t) (B4Param t⁻¹) N4 O =
      qabs (qabs t - 1) * phiObserver N4 O := by
    dsimp [missingTermsDiscrepancy]
    rw [hScale]
    have hfact : qabs t * phiObserver N4 O - phiObserver N4 O =
        (qabs t - 1) * phiObserver N4 O := by
      rat_ring
    rw [hfact, qabs_mul, qabs_of_nonneg (phiObserver_nonneg N4 O)]
  exact ⟨hScale, hInv, hDisc⟩

theorem missing_terms_discrepancy_eq (t : Q) (ht : t ≠ 0) :
    (phiObserver A3_so3 (identityObserver 3) = 2 ∧
     phiObserver (conjMat R3_so3 (transpose R3_so3) A3_so3) (identityObserver 3) = 14 / 5 ∧
     missingTermsDiscrepancy R3_so3 (transpose R3_so3) A3_so3 (identityObserver 3) = 4 / 5) ∧
    (phiObserver N3 (identityObserver 3) = 2 ∧
     phiObserver (conjMat B3 B3_inv N3) (identityObserver 3) = 4 ∧
     missingTermsDiscrepancy B3 B3_inv N3 (identityObserver 3) = 2) ∧
    (phiObserver N4 (identityObserver 4) = 2 ∧
     phiObserver (conjMat (B4Param t) (B4Param t⁻¹) N4) (identityObserver 4) = 2 * qabs t ∧
     phiObserver (conjMat (B4Param t) (B4Param t⁻¹) N4)
       (actObserver (B4Param t) (B4Param t⁻¹)
         (B4Param_mul_inv t ht) (B4Param_inv_mul t ht) (identityObserver 4)) = 2 ∧
     missingTermsDiscrepancy (B4Param t) (B4Param t⁻¹) N4 (identityObserver 4) =
       2 * qabs (qabs t - 1)) := by
  have hso3 := so3_rotation_missing_terms_discrepancy_eq
  have hb3 := boost3_missing_terms_discrepancy_eq
  have hN4 : phiObserver N4 (identityObserver 4) = 2 := by decide
  have hb4 := boost4_param_scaling_and_discrepancy t ht (identityObserver 4)
  refine ⟨⟨hso3.1, hso3.2.1, hso3.2.2.2⟩, ⟨hb3.1, hb3.2.1, hb3.2.2.2⟩, ?_⟩
  refine ⟨hN4, ?_, ?_, ?_⟩
  · rw [hb4.1, hN4, Q.mul_comm]
  · rw [hb4.2.1, hN4]
  · rw [hb4.2.2, hN4, Q.mul_comm]

end GR002.ObserverCovariantPairing
