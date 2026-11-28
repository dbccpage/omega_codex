/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

import FromU0ToComputation.QuantumCircuitBridge
import FromU0ToComputation.BoundaryProjectionBridge

set_option autoImplicit false

namespace FromU0ToComputation.SignedTensorReframing

open FromU0ToComputation.QuantumCircuitBridge
open FromU0ToComputation.BoundaryProjectionBridge

/-! ## Part 1. Boolean Polynomials, Signed Sums, and Parsimonious Width-4 CNF Mirror (`DER-193`) -/

abbrev Monomial := List Nat
abbrev Poly := List Monomial

def lookup (a : List Bool) (i : Nat) : Bool := a[i]?.getD false

def monoVal (x : List Bool) (mono : Monomial) : Bool := mono.all (lookup x)

def forcedY (x : List Bool) (p : Poly) : List Bool := p.map (monoVal x)

def evalPoly (x : List Bool) (p : Poly) : Bool := (forcedY x p).foldl xor false

def degree (p : Poly) : Nat := p.foldr (fun mono d => max mono.length d) 0

def WellFormed (n : Nat) (p : Poly) : Prop := ∀ mono ∈ p, ∀ i ∈ mono, i < n

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allVecs k).map (false :: ·) ++ (allVecs k).map (true :: ·)

def phaseSign (b : Bool) : Int := if b then -1 else 1

def zeros (n : Nat) (p : Poly) : Nat := (allVecs n).countP (fun x => !evalPoly x p)

def signedSum (n : Nat) (p : Poly) : Int :=
  ((allVecs n).map (fun x => phaseSign (evalPoly x p))).sum

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def litSat (a : List Bool) (l : Lit) : Bool := lookup a l.1 == l.2
def clauseSat (a : List Bool) (c : Clause) : Bool := c.any (litSat a)
def cnfSat (a : List Bool) (f : CNF) : Bool := f.all (clauseSat a)

def monoClauses (yv : Nat) (mono : Monomial) : CNF :=
  mono.map (fun i => [(yv, false), (i, true)]) ++ [(yv, true) :: mono.map (fun i => (i, false))]

def yBlock (n : Nat) : Nat → Poly → CNF
  | _, [] => []
  | j, mono :: rest => monoClauses (n + j) mono ++ yBlock n (j + 1) rest

def xorClauses (n m j : Nat) : CNF :=
  if j = 0 then [[(n + m, false), (n, true)], [(n + m, true), (n, false)]]
  else
    [[(n + m + j, false), (n + m + j - 1, true), (n + j, true)],
     [(n + m + j, false), (n + m + j - 1, false), (n + j, false)],
     [(n + m + j, true), (n + m + j - 1, false), (n + j, true)],
     [(n + m + j, true), (n + m + j - 1, true), (n + j, false)]]

def zBlock (n m : Nat) : CNF := (List.range m).flatMap (xorClauses n m)

def unitClause (n m : Nat) : CNF := if m = 0 then [] else [[(n + m + m - 1, false)]]

def cnf (n : Nat) (p : Poly) : CNF := yBlock n 0 p ++ zBlock n p.length ++ unitClause n p.length

def numVars (n : Nat) (p : Poly) : Nat := n + 2 * p.length

def models (n : Nat) (p : Poly) : Nat :=
  (allVecs (numVars n p)).countP (fun a => cnfSat a (cnf n p))

private theorem foldl_xor_init : ∀ (ys : List Bool) (init : Bool),
    ys.foldl xor init = xor init (ys.foldl xor false)
  | [], init => by cases init <;> rfl
  | y :: ys, init => by
    simp only [List.foldl]
    rw [foldl_xor_init ys (xor init y), foldl_xor_init ys (xor false y)]
    cases init <;> cases y <;> cases ys.foldl xor false <;> rfl

theorem evalPoly_nil (x : List Bool) : evalPoly x [] = false := rfl

theorem evalPoly_cons (x : List Bool) (m : Monomial) (p : Poly) :
    evalPoly x (m :: p) = xor (monoVal x m) (evalPoly x p) := by
  unfold evalPoly forcedY
  simp only [List.map_cons, List.foldl]
  rw [foldl_xor_init (p.map (monoVal x)) (xor false (monoVal x m))]
  cases monoVal x m <;> cases (p.map (monoVal x)).foldl xor false <;> rfl

theorem evalPoly_append (x : List Bool) (p q : Poly) :
    evalPoly x (p ++ q) = xor (evalPoly x p) (evalPoly x q) := by
  induction p with
  | nil => simp [evalPoly_nil]
  | cons m rest ih =>
    rw [List.cons_append, evalPoly_cons, evalPoly_cons, ih]
    cases monoVal x m <;> cases evalPoly x rest <;> cases evalPoly x q <;> rfl

theorem length_allVecs (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allVecs, ih, Nat.pow_succ]
    omega

theorem length_of_mem_allVecs : ∀ {n : Nat} {v : List Bool}, v ∈ allVecs n → v.length = n
  | 0, v, h => by simp [allVecs] at h; simp [h]
  | n + 1, v, h => by
    simp only [allVecs, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [length_of_mem_allVecs hw]

theorem signedSum_eq_two_mul_zeros_sub_pow (n : Nat) (p : Poly) :
    signedSum n p = 2 * ((zeros n p : Nat) : Int) - ((2 ^ n : Nat) : Int) := by
  unfold signedSum zeros
  have hlist : ∀ xs : List (List Bool),
      (xs.map (fun x => phaseSign (evalPoly x p))).sum =
        2 * ((xs.countP (fun x => !evalPoly x p) : Nat) : Int) - ((xs.length : Nat) : Int) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
      rw [ih]
      cases evalPoly x p <;> simp [phaseSign] <;> omega
  rw [hlist (allVecs n), length_allVecs]

/-! ## Part 2. General `n`-Qubit Hadamard-Diagonal-Hadamard Bridge (`FI-13`) -/

def zeroFin (n : Nat) : Fin (2 ^ n) :=
  ⟨0, Nat.pow_pos (by decide)⟩

def ketZero (n : Nat) : QVec (2 ^ n) :=
  fun i => if i = zeroFin n then GI.one else GI.zero

def vecOfFin : (n : Nat) → Fin (2 ^ n) → List Bool
  | 0, _ => []
  | n + 1, i =>
    if h : i.val < 2 ^ n then
      false :: vecOfFin n ⟨i.val, h⟩
    else
      true :: vecOfFin n ⟨i.val - 2 ^ n, by
        have hi := i.isLt
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        omega⟩

theorem vecOfFin_length : ∀ (n : Nat) (i : Fin (2 ^ n)), (vecOfFin n i).length = n
  | 0, _ => rfl
  | n + 1, i => by
    unfold vecOfFin
    split <;> simp [vecOfFin_length n]

theorem vecOfFin_zeroFin : ∀ n : Nat, vecOfFin n (zeroFin n) = List.replicate n false
  | 0 => rfl
  | n + 1 => by
    unfold vecOfFin zeroFin
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    simp only [dif_pos hpos, List.replicate_succ]
    congr 1
    exact vecOfFin_zeroFin n

def bitDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (bitDot as bs)

theorem bitDot_replicate_false_left : ∀ (n : Nat) (ys : List Bool),
    bitDot (List.replicate n false) ys = false
  | 0, _ => rfl
  | n + 1, [] => rfl
  | n + 1, _ :: ys => by
    simp [List.replicate_succ, bitDot, bitDot_replicate_false_left n ys]

theorem bitDot_replicate_false_right : ∀ (xs : List Bool) (n : Nat),
    bitDot xs (List.replicate n false) = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by
    simp [List.replicate_succ, bitDot, bitDot_replicate_false_right xs n]

def matH2Pow (n : Nat) : QMat (2 ^ n) :=
  fun i j => if bitDot (vecOfFin n i) (vecOfFin n j) then GI.negOne else GI.one

theorem matH2Pow_row_zero (n : Nat) (j : Fin (2 ^ n)) :
    matH2Pow n (zeroFin n) j = GI.one := by
  simp [matH2Pow, vecOfFin_zeroFin, bitDot_replicate_false_left]

theorem matH2Pow_col_zero (n : Nat) (i : Fin (2 ^ n)) :
    matH2Pow n i (zeroFin n) = GI.one := by
  simp [matH2Pow, vecOfFin_zeroFin, bitDot_replicate_false_right]

def diagPolyMat (n : Nat) (p : Poly) : QMat (2 ^ n) :=
  fun i j => if i = j then GI.ofInt (phaseSign (evalPoly (vecOfFin n i) p)) else GI.zero

theorem diagPolyMat_unitary (n : Nat) (p : Poly) :
    ScaledUnitary 0 (diagPolyMat n p) :=
  diagPhase_unitary (fun i => GI.ofInt (phaseSign (evalPoly (vecOfFin n i) p)))
    (fun i => by cases evalPoly (vecOfFin n i) p <;> decide)

def hadamardDiagHadamard (n : Nat) (p : Poly) : QMat (2 ^ n) :=
  matMul (matH2Pow n) (matMul (diagPolyMat n p) (matH2Pow n))

private theorem intSum_cast_eq {m k : Nat} (h : m = k) (f : Fin m → Int) :
    intSum m f = intSum k (fun i => f (Fin.cast h.symm i)) := by
  subst h; rfl

private theorem intSum_add_split : ∀ (m k : Nat) (f : Fin (m + k) → Int),
    intSum (m + k) f =
      intSum m (fun i => f ⟨i.val, by omega⟩) +
      intSum k (fun j => f ⟨m + j.val, by omega⟩)
  | 0, k, f => by
    have h0 : 0 + k = k := Nat.zero_add k
    rw [intSum_cast_eq h0 f]
    simp only [intSum, Int.zero_add]
    exact intSum_congr fun j => congrArg f (Fin.ext (by simp))
  | m + 1, k, f => by
    have hsucc : (m + 1) + k = (m + k) + 1 := by omega
    rw [intSum_cast_eq hsucc f]
    simp only [intSum]
    rw [intSum_add_split m k (fun i => f (Fin.cast hsucc.symm i.succ))]
    have hf0 : f (Fin.cast hsucc.symm 0) = f 0 := congrArg f (Fin.ext rfl)
    have h1 : intSum m (fun i => f (Fin.cast hsucc.symm (⟨i.val, by omega⟩ : Fin (m + k)).succ)) =
        intSum m (fun i => f ⟨i.succ.val, by omega⟩) :=
      intSum_congr fun i => congrArg f (Fin.ext rfl)
    have h2 : intSum k (fun j => f (Fin.cast hsucc.symm (⟨m + j.val, by omega⟩ : Fin (m + k)).succ)) =
        intSum k (fun j => f ⟨(m + 1) + j.val, by omega⟩) :=
      intSum_congr fun j => congrArg f (Fin.ext (by dsimp only [Fin.val_cast, Fin.val_succ]; omega))
    rw [hf0, h1, h2]
    have hf00 : f ⟨(0 : Fin (m + 1)).val, by omega⟩ = f 0 := congrArg f (Fin.ext rfl)
    rw [hf00]
    omega

private theorem list_sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem intSum_vecOfFin_eq_allVecs_sum : ∀ (n : Nat) (g : List Bool → Int),
    intSum (2 ^ n) (fun i => g (vecOfFin n i)) = ((allVecs n).map g).sum
  | 0, g => by
    simp [intSum, vecOfFin, allVecs]
  | n + 1, g => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [intSum_cast_eq hpow (fun i => g (vecOfFin (n + 1) i))]
    rw [intSum_add_split (2 ^ n) (2 ^ n)]
    have hleft : intSum (2 ^ n) (fun i => g (vecOfFin (n + 1) (Fin.cast hpow.symm ⟨i.val, by omega⟩))) =
        intSum (2 ^ n) (fun i => g (false :: vecOfFin n i)) := by
      apply intSum_congr
      intro i
      have hv : (Fin.cast hpow.symm (⟨i.val, by omega⟩ : Fin (2 ^ n + 2 ^ n))).val < 2 ^ n := i.isLt
      change g (if h : (Fin.cast hpow.symm ⟨i.val, by omega⟩).val < 2 ^ n then
          false :: vecOfFin n ⟨_, h⟩ else true :: vecOfFin n ⟨_, _⟩) = g (false :: vecOfFin n i)
      rw [dif_pos hv]
      have hsubL : (⟨(Fin.cast hpow.symm (⟨i.val, by omega⟩ : Fin (2 ^ n + 2 ^ n))).val, hv⟩ : Fin (2 ^ n)) = i :=
        Fin.ext rfl
      rw [hsubL]
    have hright : intSum (2 ^ n) (fun j => g (vecOfFin (n + 1) (Fin.cast hpow.symm ⟨2 ^ n + j.val, by omega⟩))) =
        intSum (2 ^ n) (fun j => g (true :: vecOfFin n j)) := by
      apply intSum_congr
      intro j
      have hnot : ¬ ((Fin.cast hpow.symm (⟨2 ^ n + j.val, by omega⟩ : Fin (2 ^ n + 2 ^ n))).val < 2 ^ n) := by
        dsimp only [Fin.val_cast]; omega
      change g (if h : (Fin.cast hpow.symm ⟨2 ^ n + j.val, by omega⟩).val < 2 ^ n then
          false :: vecOfFin n ⟨_, h⟩ else true :: vecOfFin n ⟨_, _⟩) = g (true :: vecOfFin n j)
      rw [dif_neg hnot]
      have hsub : (⟨(Fin.cast hpow.symm (⟨2 ^ n + j.val, by omega⟩ : Fin (2 ^ n + 2 ^ n))).val - 2 ^ n,
          by have hi := (Fin.cast hpow.symm (⟨2 ^ n + j.val, by omega⟩ : Fin (2 ^ n + 2 ^ n))).isLt; omega⟩ :
          Fin (2 ^ n)) = j := Fin.ext (by dsimp only [Fin.val_cast]; omega)
      rw [hsub]
    rw [hleft, hright,
        intSum_vecOfFin_eq_allVecs_sum n (fun v => g (false :: v)),
        intSum_vecOfFin_eq_allVecs_sum n (fun v => g (true :: v))]
    simp only [allVecs, List.map_append, List.map_map, Function.comp_def, list_sum_append]

theorem hadamardDiagHadamard_zero_zero_eq_signedSum (n : Nat) (p : Poly) :
    hadamardDiagHadamard n p (zeroFin n) (zeroFin n) = GI.ofInt (signedSum n p) := by
  unfold hadamardDiagHadamard
  simp only [matMul]
  have hinner : ∀ x : Fin (2 ^ n),
      giSum (2 ^ n) (fun y => GI.mul (diagPolyMat n p x y) (matH2Pow n y (zeroFin n))) =
        GI.ofInt (phaseSign (evalPoly (vecOfFin n x) p)) := by
    intro x
    rw [giSum_single x]
    · simp [diagPolyMat, matH2Pow_col_zero, GI.mul_one]
    · intro y hyx
      have hne : x ≠ y := fun h => hyx h.symm
      simp [diagPolyMat, hne, GI.zero_mul]
  have houter :
      giSum (2 ^ n) (fun x => GI.mul (matH2Pow n (zeroFin n) x)
        (giSum (2 ^ n) (fun y => GI.mul (diagPolyMat n p x y) (matH2Pow n y (zeroFin n))))) =
      giSum (2 ^ n) (fun x => GI.ofInt (phaseSign (evalPoly (vecOfFin n x) p))) := by
    apply giSum_congr
    intro x
    rw [matH2Pow_row_zero, hinner x, GI.one_mul]
  rw [houter, giSum_ofInt]
  unfold signedSum
  rw [intSum_vecOfFin_eq_allVecs_sum n (fun v => phaseSign (evalPoly v p))]

theorem hadamardDiagHadamard_ketZero_amp (n : Nat) (p : Poly) :
    matVec (hadamardDiagHadamard n p) (ketZero n) (zeroFin n) = GI.ofInt (signedSum n p) ∧
    hermInner (ketZero n) (matVec (hadamardDiagHadamard n p) (ketZero n)) =
      GI.ofInt (signedSum n p) := by
  have hmv : matVec (hadamardDiagHadamard n p) (ketZero n) (zeroFin n) =
      hadamardDiagHadamard n p (zeroFin n) (zeroFin n) := by
    unfold matVec ketZero
    rw [giSum_single (zeroFin n)]
    · simp [GI.mul_one]
    · intro j hj; simp [hj, GI.mul_zero]
  refine ⟨hmv.trans (hadamardDiagHadamard_zero_zero_eq_signedSum n p), ?_⟩
  unfold hermInner
  rw [giSum_single (zeroFin n)]
  · simp [ketZero, GI.conj_one, GI.one_mul, hmv, hadamardDiagHadamard_zero_zero_eq_signedSum]
  · intro j hj; simp [ketZero, hj, GI.conj_zero, GI.zero_mul]

/-- Explicit 3-qubit `H2^{⊗3} · CCZ · H2^{⊗3}` operator over `QuantumCircuitBridge` gates. -/
def matH3CCZH3 : QMat 8 :=
  matMul matH2Tensor3 (matMul matCCZ matH2Tensor3)

theorem matH2Tensor3_scaled_unitary : ScaledUnitary 3 matH2Tensor3 := by
  constructor <;> decide

theorem h3_ccz_h3_000 :
    matH3CCZH3 0 0 = ⟨6, 0⟩ ∧
    matVec matH3CCZH3 (basisVec8 0) 0 = ⟨6, 0⟩ ∧
    ScaledUnitary 6 matH3CCZH3 :=
  ⟨by decide, by decide,
   scaledUnitary_compose matH2Tensor3_scaled_unitary
     (scaledUnitary_compose matCCZ_unitary matH2Tensor3_scaled_unitary)⟩

theorem matH2Pow_agrees_with_bridge_gates :
    (∀ i j : Fin 2, matH2Pow 1 i j = matH2 i j) ∧
    (∀ i j : Fin 4, matH2Pow 2 i j = matH2All i j) ∧
    (∀ i j : Fin 8, matH2Pow 3 i j = matH2Tensor3 i j) ∧
    (∀ i j : Fin 2, diagPolyMat 1 [[0]] i j = matZ i j) ∧
    (∀ i j : Fin 4, diagPolyMat 2 [[0, 1]] i j = matCZ i j) ∧
    (∀ i j : Fin 8, diagPolyMat 3 [[0, 1, 2]] i j = matCCZ i j) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem hadamard_ccz_der193_tie_out :
    matH3CCZH3 0 0 = hadamardDiagHadamard 3 [[0, 1, 2]] (zeroFin 3) (zeroFin 3) ∧
    hadamardDiagHadamard 3 [[0, 1, 2]] (zeroFin 3) (zeroFin 3) = GI.ofInt (signedSum 3 [[0, 1, 2]]) ∧
    signedSum 3 [[0, 1, 2]] = 6 ∧
    models 3 [[0, 1, 2]] = 7 ∧
    (cnf 3 [[0, 1, 2]]).length = 7 ∧
    (cnf 3 [[0, 1, 2]]).all (fun c => decide (c.length ≤ 4)) = true ∧
    signedSum 3 [[0, 1, 2]] = 2 * ((models 3 [[0, 1, 2]] : Nat) : Int) - ((2 ^ 3 : Nat) : Int) ∧
    hadamardDiagHadamard 3 [[0, 1, 2], [0, 1], [2]] (zeroFin 3) (zeroFin 3) = GI.ofInt (-2) ∧
    signedSum 3 [[0, 1, 2], [0, 1], [2]] = -2 ∧
    models 3 [[0, 1, 2], [0, 1], [2]] = 3 ∧
    (cnf 3 [[0, 1, 2], [0, 1], [2]]).length = 20 := by
  have hs_mix : signedSum 3 [[0, 1, 2], [0, 1], [2]] = -2 := by decide
  refine ⟨by decide, hadamardDiagHadamard_zero_zero_eq_signedSum 3 [[0, 1, 2]],
    by decide, by decide, by decide, by decide, by decide, ?_, hs_mix, ?_, by decide⟩
  · rw [hadamardDiagHadamard_zero_zero_eq_signedSum 3 [[0, 1, 2], [0, 1], [2]], hs_mix]
  · set_option maxRecDepth 20000 in decide

/-! ## Part 3. Degree-`≤ 2` Polarization / Variable Elimination vs Degree-`3` CCZ Contrast -/

def liftPoly (q : Poly) : Poly := q.map (fun m => m.map Nat.succ)

def linearHeadPoly (a bPoly : Poly) : Poly :=
  (a.map (fun m => 0 :: m.map Nat.succ)) ++ liftPoly bPoly

private theorem monoVal_succ (b : Bool) (x' : List Bool) (m : Monomial) :
    monoVal (b :: x') (m.map Nat.succ) = monoVal x' m := by
  induction m with
  | nil => rfl
  | cons i rest ih =>
    simp only [monoVal, List.map_cons, List.all_cons] at ih ⊢
    have hl : lookup (b :: x') (i + 1) = lookup x' i := rfl
    rw [hl, ih]

theorem evalPoly_liftPoly (b : Bool) (x' : List Bool) (q : Poly) :
    evalPoly (b :: x') (liftPoly q) = evalPoly x' q := by
  induction q with
  | nil => rfl
  | cons m rest ih =>
    unfold liftPoly at ih ⊢
    rw [List.map_cons, evalPoly_cons, evalPoly_cons, monoVal_succ, ih]

theorem evalPoly_linearHeadPoly (a bPoly : Poly) (b : Bool) (x' : List Bool) :
    evalPoly (b :: x') (linearHeadPoly a bPoly) =
      xor (b && evalPoly x' a) (evalPoly x' bPoly) := by
  unfold linearHeadPoly
  rw [evalPoly_append, evalPoly_liftPoly]
  congr 1
  induction a with
  | nil => cases b <;> rfl
  | cons m rest ih =>
    rw [List.map_cons, evalPoly_cons, evalPoly_cons]
    have hm : monoVal (b :: x') (0 :: m.map Nat.succ) = (b && monoVal x' m) := by
      change (lookup (b :: x') 0 && monoVal (b :: x') (m.map Nat.succ)) = (b && monoVal x' m)
      rw [monoVal_succ]
      rfl
    rw [hm, ih]
    cases b <;> cases monoVal x' m <;> cases evalPoly x' rest <;> rfl

theorem signedSum_linearHead_elim (n : Nat) (a bPoly : Poly) :
    signedSum (n + 1) (linearHeadPoly a bPoly) =
      2 * (((allVecs n).filter (fun x' => !evalPoly x' a)).map
        (fun x' => phaseSign (evalPoly x' bPoly))).sum := by
  unfold signedSum
  simp only [allVecs, List.map_append, List.map_map, Function.comp_def, list_sum_append]
  have hpair : ∀ xs : List (List Bool),
      (xs.map (fun x' => phaseSign (evalPoly (false :: x') (linearHeadPoly a bPoly)))).sum +
      (xs.map (fun x' => phaseSign (evalPoly (true :: x') (linearHeadPoly a bPoly)))).sum =
      2 * ((xs.filter (fun x' => !evalPoly x' a)).map (fun x' => phaseSign (evalPoly x' bPoly))).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x' rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [evalPoly_linearHeadPoly a bPoly false x', evalPoly_linearHeadPoly a bPoly true x']
      have hrearr :
          (phaseSign (xor (false && evalPoly x' a) (evalPoly x' bPoly)) +
            (rest.map (fun y => phaseSign (evalPoly (false :: y) (linearHeadPoly a bPoly)))).sum) +
          (phaseSign (xor (true && evalPoly x' a) (evalPoly x' bPoly)) +
            (rest.map (fun y => phaseSign (evalPoly (true :: y) (linearHeadPoly a bPoly)))).sum) =
          (phaseSign (xor (false && evalPoly x' a) (evalPoly x' bPoly)) +
           phaseSign (xor (true && evalPoly x' a) (evalPoly x' bPoly))) +
          ((rest.map (fun y => phaseSign (evalPoly (false :: y) (linearHeadPoly a bPoly)))).sum +
           (rest.map (fun y => phaseSign (evalPoly (true :: y) (linearHeadPoly a bPoly)))).sum) := by
        omega
      rw [hrearr, ih]
      cases ha : evalPoly x' a <;> cases hb : evalPoly x' bPoly <;>
        simp [List.filter, ha, hb, phaseSign] <;> omega
  exact hpair (allVecs n)

def dicksonPairPoly (rest : Poly) : Poly :=
  linearHeadPoly [[0]] (liftPoly rest)

private theorem filter_eq_nil_of_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xr, h => by
    have hx : p x = false := h x (List.mem_cons_self ..)
    simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false]
    exact filter_eq_nil_of_false p xr (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem signedSum_dickson_pair (n : Nat) (rest : Poly) :
    signedSum (n + 2) (dicksonPairPoly rest) = 2 * signedSum n rest := by
  unfold dicksonPairPoly
  rw [signedSum_linearHead_elim (n + 1) [[0]] (liftPoly rest)]
  congr 1
  simp only [allVecs, List.filter_append]
  have hfalse : ((allVecs n).map (false :: ·)).filter (fun x' => !evalPoly x' [[0]]) =
      (allVecs n).map (false :: ·) := by
    apply List.filter_eq_self.mpr
    intro x' hx'
    rcases List.mem_map.mp hx' with ⟨w, _, rfl⟩
    rfl
  have htrue : ((allVecs n).map (true :: ·)).filter (fun x' => !evalPoly x' [[0]]) = [] := by
    apply filter_eq_nil_of_false
    intro x' hx'
    rcases List.mem_map.mp hx' with ⟨w, _, rfl⟩
    rfl
  rw [hfalse, htrue, List.append_nil, List.map_map, Function.comp_def]
  have heq : (fun w => phaseSign (evalPoly (false :: w) (liftPoly rest))) =
      (fun w => phaseSign (evalPoly w rest)) := by
    funext w; rw [evalPoly_liftPoly]
  rw [heq]
  rfl

def linearMonomials : Nat → List Bool → Poly
  | _, [] => []
  | idx, false :: rest => linearMonomials (idx + 1) rest
  | idx, true :: rest => [idx] :: linearMonomials (idx + 1) rest

def affinePoly (constBit : Bool) (mask : List Bool) : Poly :=
  (if constBit then [[]] else []) ++ linearMonomials 0 mask

theorem affinePoly_degree_le_one (c : Bool) (mask : List Bool) :
    degree (affinePoly c mask) ≤ 1 := by
  have hlin : ∀ (idx : Nat) (m : List Bool), degree (linearMonomials idx m) ≤ 1 := by
    intro idx m
    induction m generalizing idx with
    | nil => exact Nat.zero_le 1
    | cons b rest ih =>
      cases b
      · exact ih (idx + 1)
      · simp only [linearMonomials, degree, List.foldr_cons, List.length_singleton]
        have h := ih (idx + 1)
        unfold degree at h
        omega
  cases c
  · exact hlin 0 mask
  · simp only [affinePoly, ite_true, List.singleton_append, degree, List.foldr_cons, List.length_nil]
    have h := hlin 0 mask
    unfold degree at h
    omega

theorem signedSum_affinePoly_closed_form :
    ∀ (mask : List Bool) (c : Bool),
      signedSum mask.length (affinePoly c mask) =
        if mask.any (· == true) then 0
        else phaseSign c * ((2 ^ mask.length : Nat) : Int)
  | [], c => by
    cases c <;> decide
  | b :: rest, c => by
    have hshift : ∀ (idx : Nat) (m : List Bool),
        linearMonomials (idx + 1) m = liftPoly (linearMonomials idx m) := by
      intro idx m
      induction m generalizing idx with
      | nil => rfl
      | cons d rs ih =>
        cases d
        · exact ih (idx + 1)
        · simp [linearMonomials, liftPoly, ih (idx + 1)]
    have heval : ∀ (x : List Bool),
        evalPoly x (affinePoly c (b :: rest)) =
          evalPoly x (linearHeadPoly (if b then [[]] else []) (affinePoly c rest)) := by
      intro x
      cases b <;> cases c <;>
        simp [affinePoly, linearMonomials, linearHeadPoly, liftPoly, hshift 0 rest,
          evalPoly_cons, monoVal]
    have hsum_eq : signedSum (rest.length + 1) (affinePoly c (b :: rest)) =
        signedSum (rest.length + 1) (linearHeadPoly (if b then [[]] else []) (affinePoly c rest)) := by
      unfold signedSum
      congr 1
      apply List.map_congr_left
      intro x _; rw [heval x]
    simp only [List.length_cons]
    rw [hsum_eq, signedSum_linearHead_elim]
    cases b with
    | true =>
      have hnil : (allVecs rest.length).filter (fun x' => !evalPoly x' (if true then [[]] else [])) = [] :=
        filter_eq_nil_of_false _ _ (fun _ _ => rfl)
      rw [hnil]
      simp
    | false =>
      have hall : (allVecs rest.length).filter (fun x' => !evalPoly x' (if false then [[]] else [])) =
          allVecs rest.length := by
        apply List.filter_eq_self.mpr
        intro x' _; rfl
      rw [hall]
      have hfold : 2 * ((allVecs rest.length).map (fun x' => phaseSign (evalPoly x' (affinePoly c rest)))).sum =
          2 * signedSum rest.length (affinePoly c rest) := rfl
      rw [hfold, signedSum_affinePoly_closed_form rest c]
      have hany : ((false :: rest).any (· == true)) = rest.any (· == true) := rfl
      rw [hany]
      cases rest.any (· == true)
      · simp only [Nat.pow_succ]
        cases c <;> simp [phaseSign] <;> omega
      · simp

def flipBit : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | i + 1, b :: bs => b :: flipBit i bs

def diff1 (i : Nat) (f : List Bool → Bool) (x : List Bool) : Bool :=
  xor (f x) (f (flipBit i x))

def diff2 (i j : Nat) (f : List Bool → Bool) : List Bool → Bool :=
  diff1 i (diff1 j f)

def diff3 (i j k : Nat) (f : List Bool → Bool) : List Bool → Bool :=
  diff1 i (diff2 j k f)

private theorem flipBit_nil (r : Nat) : flipBit r [] = [] := by
  cases r <;> rfl

private theorem lookup_flipBit_ne (x : List Bool) : ∀ (r j : Nat), r ≠ j →
    lookup (flipBit r x) j = lookup x j := by
  induction x with
  | nil => intro r j _; rw [flipBit_nil]
  | cons b bs ih =>
    intro r j hne
    cases r with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ r' =>
      cases j with
      | zero => rfl
      | succ j' => exact ih r' j' (fun h => hne (congrArg Nat.succ h))

private theorem monoVal_flipBit_not_mem (x : List Bool) (r : Nat) :
    ∀ {m : Monomial}, r ∉ m → monoVal (flipBit r x) m = monoVal x m
  | [], _ => rfl
  | j :: js, hnot => by
    have hrj : r ≠ j := fun h => hnot (List.mem_cons.mpr (Or.inl h))
    have hrest : r ∉ js := fun h => hnot (List.mem_cons.mpr (Or.inr h))
    show (lookup (flipBit r x) j && monoVal (flipBit r x) js) = (lookup x j && monoVal x js)
    rw [lookup_flipBit_ne x r j hrj, monoVal_flipBit_not_mem x r hrest]

private theorem flipBit_comm (x : List Bool) : ∀ (i j : Nat),
    flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  induction x with
  | nil => intro i j; simp [flipBit_nil]
  | cons b bs ih =>
    intro i j
    cases i <;> cases j <;> simp [flipBit, ih]

private theorem diff1_xor (i : Nat) (f g : List Bool → Bool) (x : List Bool) :
    diff1 i (fun y => xor (f y) (g y)) x = xor (diff1 i f x) (diff1 i g x) := by
  unfold diff1
  dsimp only
  cases f x <;> cases g x <;> cases f (flipBit i x) <;> cases g (flipBit i x) <;> rfl

private theorem diff3_xor (f g : List Bool → Bool) (x : List Bool) :
    diff3 0 1 2 (fun y => xor (f y) (g y)) x = xor (diff3 0 1 2 f x) (diff3 0 1 2 g x) := by
  unfold diff3 diff2
  have h2 : diff1 2 (fun z => xor (f z) (g z)) = fun y => xor (diff1 2 f y) (diff1 2 g y) :=
    funext (diff1_xor 2 f g)
  rw [h2]
  have h1 : diff1 1 (fun z => xor (diff1 2 f z) (diff1 2 g z)) =
      fun y => xor (diff1 1 (diff1 2 f) y) (diff1 1 (diff1 2 g) y) :=
    funext (diff1_xor 1 (diff1 2 f) (diff1 2 g))
  rw [h1]
  exact diff1_xor 0 (diff1 1 (diff1 2 f)) (diff1 1 (diff1 2 g)) x

private theorem diff1_comm (i j : Nat) (f : List Bool → Bool) (x : List Bool) :
    diff1 i (diff1 j f) x = diff1 j (diff1 i f) x := by
  unfold diff1
  rw [flipBit_comm x j i]
  cases f x <;> cases f (flipBit j x) <;> cases f (flipBit i x) <;>
    cases f (flipBit i (flipBit j x)) <;> rfl

private theorem diff1_zero_of_not_mem (r : Nat) (m : Monomial) (hr : r ∉ m) :
    diff1 r (fun y => monoVal y m) = fun _ => false := by
  funext z
  unfold diff1
  dsimp only
  rw [monoVal_flipBit_not_mem z r hr]
  cases monoVal z m <;> rfl

private theorem monomial_len_le_two_misses_012 (m : Monomial) (hlen : m.length ≤ 2) :
    0 ∉ m ∨ 1 ∉ m ∨ 2 ∉ m := by
  by_cases h0 : 0 ∈ m
  · by_cases h1 : 1 ∈ m
    · by_cases h2 : 2 ∈ m
      · exfalso
        match m with
        | [] => cases h0
        | [a] =>
          simp at h0 h1
          omega
        | [a, b] =>
          simp at h0 h1 h2
          omega
        | _ :: _ :: _ :: _ =>
          simp at hlen
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  · exact Or.inl h0

theorem diff3_deg_le_two_eq_false (q : Poly) (hdeg : degree q ≤ 2) (x : List Bool) :
    diff3 0 1 2 (fun y => evalPoly y q) x = false := by
  induction q generalizing x with
  | nil => rfl
  | cons m rest ih =>
    simp only [degree, List.foldr_cons] at hdeg
    have hm : m.length ≤ 2 := by omega
    have hr : degree rest ≤ 2 := by unfold degree; omega
    have hcons : (fun y => evalPoly y (m :: rest)) =
        (fun y => xor (monoVal y m) (evalPoly y rest)) :=
      funext fun y => evalPoly_cons y m rest
    rw [hcons, diff3_xor, ih hr x, Bool.xor_false]
    rcases monomial_len_le_two_misses_012 m hm with h0 | h1 | h2
    · unfold diff3 diff2
      rw [diff1_comm 0 1]
      have hswap : diff1 1 (fun z => diff1 0 (diff1 2 (fun y => monoVal y m)) z) x =
          diff1 1 (diff1 2 (diff1 0 (fun y => monoVal y m))) x := by
        congr 1; funext z; exact diff1_comm 0 2 _ z
      have hstep : diff1 1 (diff1 0 (diff1 2 (fun y => monoVal y m))) x =
          diff1 1 (diff1 2 (diff1 0 (fun y => monoVal y m))) x := hswap
      rw [hstep, diff1_zero_of_not_mem 0 m h0]
      rfl
    · unfold diff3 diff2
      have hstep : diff1 0 (diff1 1 (diff1 2 (fun y => monoVal y m))) x =
          diff1 0 (diff1 2 (diff1 1 (fun y => monoVal y m))) x := by
        congr 1; funext z; exact diff1_comm 1 2 _ z
      rw [hstep, diff1_zero_of_not_mem 1 m h1]
      rfl
    · unfold diff3 diff2
      rw [diff1_zero_of_not_mem 2 m h2]
      rfl

theorem no_deg2_poly_agrees_with_ccz (q : Poly) (hdeg : degree q ≤ 2) :
    ¬ (∀ x ∈ allVecs 3, evalPoly x q = evalPoly x [[0, 1, 2]]) := by
  intro hagree
  have hmem : ∀ b0 b1 b2 : Bool, [b0, b1, b2] ∈ allVecs 3 := by
    intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hd_q : diff3 0 1 2 (fun y => evalPoly y q) [false, false, false] = false :=
    diff3_deg_le_two_eq_false q hdeg [false, false, false]
  have hd_eq : diff3 0 1 2 (fun y => evalPoly y q) [false, false, false] =
      diff3 0 1 2 (fun y => evalPoly y [[0, 1, 2]]) [false, false, false] := by
    unfold diff3 diff2 diff1
    simp only [flipBit, Bool.not_false]
    rw [hagree [false, false, false] (hmem _ _ _),
        hagree [false, false, true] (hmem _ _ _),
        hagree [false, true, false] (hmem _ _ _),
        hagree [false, true, true] (hmem _ _ _),
        hagree [true, false, false] (hmem _ _ _),
        hagree [true, false, true] (hmem _ _ _),
        hagree [true, true, false] (hmem _ _ _),
        hagree [true, true, true] (hmem _ _ _)]
  have hd_ccz : diff3 0 1 2 (fun y => evalPoly y [[0, 1, 2]]) [false, false, false] = true := by
    decide
  rw [hd_eq, hd_ccz] at hd_q
  cases hd_q

/-- Prefix-booking substitution on variable `0`, matching `BookedPhase.Kernel.restrictMono 1 [b]`. -/
def bookMono (b : Bool) (m : Monomial) : Option Monomial :=
  if m.all (fun i => decide (0 < i) || b) then
    some ((m.filter (fun i => decide (0 < i))).map (· - 1))
  else
    none

def bookHead (b : Bool) (p : Poly) : Poly :=
  p.filterMap (bookMono b)

private theorem monoVal_bookMono_aux (b : Bool) (x' : List Bool) :
    ∀ (m : Monomial),
      monoVal (b :: x') m =
        (m.all (fun i => decide (0 < i) || b) &&
         monoVal x' ((m.filter (fun i => decide (0 < i))).map (· - 1)))
  | [] => rfl
  | 0 :: rest => by
    have hrest := monoVal_bookMono_aux b x' rest
    show (b && monoVal (b :: x') rest) =
      (((false || b) && rest.all (fun i => decide (0 < i) || b)) &&
       monoVal x' (((0 :: rest).filter (fun i => decide (0 < i))).map (· - 1)))
    have hf : (0 :: rest).filter (fun i => decide (0 < i)) =
        rest.filter (fun i => decide (0 < i)) := rfl
    rw [hf, hrest]
    cases b <;> cases rest.all (fun i => decide (0 < i) || false) <;>
      cases rest.all (fun i => decide (0 < i) || true) <;>
      cases monoVal x' ((rest.filter (fun i => decide (0 < i))).map (· - 1)) <;> rfl
  | (k + 1) :: rest => by
    have hrest := monoVal_bookMono_aux b x' rest
    show (lookup x' k && monoVal (b :: x') rest) =
      (((true || b) && rest.all (fun i => decide (0 < i) || b)) &&
       (lookup x' k && monoVal x' ((rest.filter (fun i => decide (0 < i))).map (· - 1))))
    rw [hrest]
    cases lookup x' k <;> cases rest.all (fun i => decide (0 < i) || b) <;>
      cases monoVal x' ((rest.filter (fun i => decide (0 < i))).map (· - 1)) <;> rfl

theorem evalPoly_bookHead (b : Bool) (x' : List Bool) (p : Poly) :
    evalPoly x' (bookHead b p) = evalPoly (b :: x') p := by
  induction p with
  | nil => rfl
  | cons m rest ih =>
    rw [evalPoly_cons, monoVal_bookMono_aux b x' m]
    unfold bookHead bookMono
    rw [List.filterMap_cons]
    cases hm : m.all (fun i => decide (0 < i) || b) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.false_xor]
      exact ih
    | true =>
      simp only [ite_true, Bool.true_and, evalPoly_cons]
      unfold bookHead bookMono at ih
      rw [ih]

theorem signedSum_bookHead_split (n : Nat) (p : Poly) :
    signedSum (n + 1) p = signedSum n (bookHead false p) + signedSum n (bookHead true p) := by
  unfold signedSum
  simp only [allVecs, List.map_append, List.map_map, Function.comp_def, list_sum_append]
  have hf : (allVecs n).map (fun x => phaseSign (evalPoly (false :: x) p)) =
      (allVecs n).map (fun x => phaseSign (evalPoly x (bookHead false p))) := by
    apply List.map_congr_left
    intro x _; rw [evalPoly_bookHead]
  have ht : (allVecs n).map (fun x => phaseSign (evalPoly (true :: x) p)) =
      (allVecs n).map (fun x => phaseSign (evalPoly x (bookHead true p))) := by
    apply List.map_congr_left
    intro x _; rw [evalPoly_bookHead]
  rw [hf, ht]

theorem ccz_booking_and_spectrum_contrast :
    degree (bookHead false [[0, 1, 2]]) ≤ 2 ∧
    degree (bookHead true [[0, 1, 2]]) ≤ 2 ∧
    signedSum 2 (bookHead false [[0, 1, 2]]) = 4 ∧
    signedSum 2 (bookHead true [[0, 1, 2]]) = 2 ∧
    signedSum 3 [[0, 1, 2]] =
      signedSum 2 (bookHead false [[0, 1, 2]]) + signedSum 2 (bookHead true [[0, 1, 2]]) ∧
    ¬ ((4 : Int) ∣ signedSum 3 [[0, 1, 2]]) := by
  refine ⟨by decide, by decide, by decide, by decide, signedSum_bookHead_split 2 [[0, 1, 2]], by decide⟩

/-! ## Part 4. `ZeroSumFree`, 3-Bit Crossing `2X = R + C`, Nonnegative Rank Obstruction & DPR (`FI-14`) -/

def ZeroSumFree {α : Type} (M : CommAddMonoid α) : Prop :=
  ∀ a b : α, M.add a b = M.zero → a = M.zero ∧ b = M.zero

theorem boolOrMonoid_zeroSumFree : ZeroSumFree boolOrMonoid := by
  intro a b h
  cases a <;> cases b <;> simp [boolOrMonoid] at h ⊢

theorem natAddMonoid_zeroSumFree : ZeroSumFree natAddMonoid := by
  intro a b h
  exact Nat.add_eq_zero_iff.mp h

theorem intAddMonoid_not_zeroSumFree : ¬ ZeroSumFree intAddMonoid := by
  intro h
  have h1 := (h 1 (-1) (by decide)).1
  exact absurd h1 (by decide)

theorem giAddMonoid_not_zeroSumFree : ¬ ZeroSumFree giAddMonoid := by
  intro h
  have h1 := (h GI.one GI.negOne (by decide)).1
  exact absurd h1 (by decide)

theorem finSum_eq_zero_iff_of_zeroSumFree {α S : Type} (M : CommAddMonoid S)
    (hzsf : ZeroSumFree M) (xs : List α) (w : α → S) :
    finSum M xs w = M.zero ↔ (∀ x ∈ xs, w x = M.zero) := by
  induction xs with
  | nil =>
    simp [finSum]
  | cons x rest ih =>
    simp only [finSum, List.mem_cons]
    constructor
    · intro h
      obtain ⟨hx, hrest⟩ := hzsf (w x) (finSum M rest w) h
      intro y hy
      rcases hy with rfl | hyr
      · exact hx
      · exact (ih.mp hrest) y hyr
    · intro hall
      rw [hall x (Or.inl rfl), M.zero_add]
      exact ih.mpr (fun y hy => hall y (Or.inr hy))

theorem pushforward_eq_zero_iff_of_zeroSumFree {E B S : Type} [DecidableEq B]
    (M : CommAddMonoid S) (hzsf : ZeroSumFree M)
    (carrier : List E) (q : E → B) (w : E → S) (b : B) :
    pushforward M carrier q w b = M.zero ↔
      (∀ e ∈ carrier, q e = b → w e = M.zero) := by
  unfold pushforward
  rw [finSum_eq_zero_iff_of_zeroSumFree M hzsf]
  constructor
  · intro h e he hqb
    exact h e (List.mem_filter.mpr ⟨he, decide_eq_true hqb⟩)
  · intro h e he
    obtain ⟨hec, hqb⟩ := List.mem_filter.mp he
    exact h e hec (of_decide_eq_true hqb)

theorem pushforward_support_iff_zeroSumFree {S : Type} [DecidableEq S]
    (M : CommAddMonoid S) :
    (∀ {E B : Type} [DecidableEq B] (carrier : List E) (q : E → B) (w : E → S) (b : B),
      decide (pushforward M carrier q w b ≠ M.zero) =
        pushforward boolOrMonoid carrier q (fun e => decide (w e ≠ M.zero)) b) ↔
      ZeroSumFree M := by
  constructor
  · intro hcomm a b hab
    let q : Bool → Unit := fun _ => ()
    let w : Bool → S := fun x => if x then b else a
    have h := @hcomm Bool Unit inferInstance [false, true] q w ()
    have hpf : pushforward M [false, true] q w () = M.add a b := by
      unfold pushforward
      simp [finSum, q, w, M.add_zero]
    have hbool : pushforward boolOrMonoid [false, true] q (fun e => decide (w e ≠ M.zero)) () =
        (decide (a ≠ M.zero) || decide (b ≠ M.zero)) := by
      unfold pushforward
      simp [finSum, boolOrMonoid, q, w]
    rw [hpf, hab, decide_eq_false (fun hne => hne rfl), hbool] at h
    by_cases ha : a = M.zero
    · by_cases hb : b = M.zero
      · exact ⟨ha, hb⟩
      · simp [ha, hb] at h
    · simp [ha] at h
  · intro hzsf E B _ carrier q w b
    have hadd : ∀ x y : S, decide (M.add x y ≠ M.zero) =
        boolOrMonoid.add (decide (x ≠ M.zero)) (decide (y ≠ M.zero)) := by
      intro x y
      by_cases hxy : M.add x y = M.zero
      · obtain ⟨hx, hy⟩ := hzsf x y hxy
        rw [hxy, hx, hy]
        simp [boolOrMonoid]
      · by_cases hx : x = M.zero
        · by_cases hy : y = M.zero
          · exfalso; rw [hx, hy, M.add_zero] at hxy; exact hxy rfl
          · have hny : M.add M.zero y ≠ M.zero := by rw [M.zero_add]; exact hy
            rw [hx]
            simp [boolOrMonoid, hny, hy]
        · simp [boolOrMonoid, hxy, hx]
    exact pushforward_hom M boolOrMonoid (fun x => decide (x ≠ M.zero))
      (by simp [boolOrMonoid]) hadd carrier q w b

abbrev Bits3 := Bool × Bool × Bool
abbrev Quad3 := Bits3 × Bits3 × Bits3 × Bits3

def zeroBits3 : Bits3 := (false, false, false)

def xorBits3 (p q : Bits3) : Bits3 :=
  (xor p.1 q.1, xor p.2.1 q.2.1, xor p.2.2 q.2.2)

def octonionPhase (p q : Bits3) : Bool :=
  let (p1, p2, p3) := (p.1, p.2.1, p.2.2)
  let (q1, q2, q3) := (q.1, q.2.1, q.2.2)
  xor (xor (xor (xor (xor (xor (xor (xor
    (p1 && q1) (p1 && q2)) (p1 && q3))
    (p2 && q2)) (p2 && q3))
    (p3 && q3))
    (q1 && p2 && p3))
    (p1 && q2 && p3))
    (p1 && p2 && q3)

def octonionSign (p q : Bits3) : Int :=
  if octonionPhase p q then -1 else 1

def psiFactor (k p q : Bits3) : Int :=
  if xorBits3 p q == k then octonionSign p q else 0

def crossingX (x y u v : Bits3) : Int :=
  if x == v && y == u then 1 else 0

def pieceR (x y u v : Bits3) : Int :=
  if xorBits3 (xorBits3 x y) (xorBits3 u v) == zeroBits3 then
    octonionSign x y * octonionSign v u
  else 0

def pieceC (x y u v : Bits3) : Int :=
  if xorBits3 (xorBits3 x y) (xorBits3 u v) == zeroBits3 then
    octonionSign x u * octonionSign v y
  else 0

def allBits3 : List Bits3 :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def allPairs64 : List (Bits3 × Bits3) :=
  allBits3.flatMap fun x => allBits3.map fun y => (x, y)

def allQuad3 : List Quad3 :=
  allBits3.flatMap fun x =>
    allBits3.flatMap fun y =>
      allBits3.flatMap fun u =>
        allBits3.map fun v => (x, y, u, v)

private theorem forall_bits3_of_all (P : Bits3 → Bool) (h : allBits3.all P = true) :
    ∀ x : Bits3, P x = true := by
  simp only [allBits3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp_all

private theorem forall_quad3_of_all (P : Bits3 → Bits3 → Bits3 → Bits3 → Bool)
    (h : (allBits3.all fun x => allBits3.all fun y =>
            allBits3.all fun u => allBits3.all fun v => P x y u v) = true) :
    ∀ x y u v : Bits3, P x y u v = true := by
  intro x y u v
  have h1 := forall_bits3_of_all _ h x
  have h2 := forall_bits3_of_all _ h1 y
  have h3 := forall_bits3_of_all _ h2 u
  exact forall_bits3_of_all _ h3 v

theorem two_mul_crossingX_eq_pieceR_add_pieceC (x y u v : Bits3) :
    2 * crossingX x y u v = pieceR x y u v + pieceC x y u v := by
  have hcheck : (allBits3.all fun x => allBits3.all fun y =>
      allBits3.all fun u => allBits3.all fun v =>
        decide (2 * crossingX x y u v = pieceR x y u v + pieceC x y u v)) = true := by
    decide
  exact of_decide_eq_true (forall_quad3_of_all _ hcheck x y u v)

theorem pieceR_and_pieceC_eq_finSum_psi (x y u v : Bits3) :
    pieceR x y u v =
      finSum intAddMonoid allBits3 (fun k => psiFactor k x y * psiFactor k v u) ∧
    pieceC x y u v =
      finSum intAddMonoid allBits3 (fun k => psiFactor k x u * psiFactor k v y) := by
  have hcheck : (allBits3.all fun x => allBits3.all fun y =>
      allBits3.all fun u => allBits3.all fun v =>
        decide (pieceR x y u v =
          finSum intAddMonoid allBits3 (fun k => psiFactor k x y * psiFactor k v u) ∧
        pieceC x y u v =
          finSum intAddMonoid allBits3 (fun k => psiFactor k x u * psiFactor k v y))) = true := by
    decide
  exact of_decide_eq_true (forall_quad3_of_all _ hcheck x y u v)

/-! ### Division-Free `Int` Elimination and Nonnegative Factor-Rank Lower Bound (`≥ 64` vs `16`) -/

def HasRowFactorRank (T : Bits3 → Bits3 → Bits3 → Bits3 → Int) (r : Nat) : Prop :=
  ∃ (f g : Fin r → Bits3 × Bits3 → Int),
    ∀ x y u v : Bits3, T x y u v = intSum r (fun i => f i (x, y) * g i (u, v))

def HasColFactorRank (T : Bits3 → Bits3 → Bits3 → Bits3 → Int) (r : Nat) : Prop :=
  ∃ (f g : Fin r → Bits3 × Bits3 → Int),
    ∀ x y u v : Bits3, T x y u v = intSum r (fun i => f i (x, u) * g i (y, v))

theorem pieceR_row_rank_8_and_pieceC_col_rank_8 :
    HasRowFactorRank pieceR 8 ∧ HasColFactorRank pieceC 8 := by
  have hsum8 : ∀ (h : Bits3 → Int),
      finSum intAddMonoid allBits3 h = intSum 8 (fun i => h (decodeBits3 i)) := by
    intro h
    have d0 : decodeBits3 0 = (false, false, false) := rfl
    have d1 : decodeBits3 1 = (false, false, true) := rfl
    have d2 : decodeBits3 2 = (false, true, false) := rfl
    have d3 : decodeBits3 3 = (false, true, true) := rfl
    have d4 : decodeBits3 4 = (true, false, false) := rfl
    have d5 : decodeBits3 5 = (true, false, true) := rfl
    have d6 : decodeBits3 6 = (true, true, false) := rfl
    have d7 : decodeBits3 7 = (true, true, true) := rfl
    show h (false, false, false) + (h (false, false, true) + (h (false, true, false) +
      (h (false, true, true) + (h (true, false, false) + (h (true, false, true) +
      (h (true, true, false) + (h (true, true, true) + 0))))))) =
      h (decodeBits3 0) + (h (decodeBits3 1) + (h (decodeBits3 2) +
      (h (decodeBits3 3) + (h (decodeBits3 4) + (h (decodeBits3 5) +
      (h (decodeBits3 6) + (h (decodeBits3 7) + 0)))))))
    rw [d0, d1, d2, d3, d4, d5, d6, d7]
  refine ⟨⟨fun i p => psiFactor (decodeBits3 i) p.1 p.2,
           fun i q => psiFactor (decodeBits3 i) q.2 q.1, ?_⟩,
          ⟨fun i p => psiFactor (decodeBits3 i) p.1 p.2,
           fun i q => psiFactor (decodeBits3 i) q.2 q.1, ?_⟩⟩
  · intro x y u v
    rw [(pieceR_and_pieceC_eq_finSum_psi x y u v).1]
    exact hsum8 (fun k => psiFactor k x y * psiFactor k v u)
  · intro x y u v
    rw [(pieceR_and_pieceC_eq_finSum_psi x y u v).2]
    exact hsum8 (fun k => psiFactor k x u * psiFactor k v y)

private def findNonzeroFin : {n : Nat} → (Fin n → Int) → Option (Fin n)
  | 0, _ => none
  | _ + 1, f =>
    if f 0 != 0 then some 0
    else match findNonzeroFin (fun i => f i.succ) with
      | some j => some j.succ
      | none => none

private theorem findNonzeroFin_none : ∀ {n : Nat} {f : Fin n → Int},
    findNonzeroFin f = none → ∀ i, f i = 0
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
    unfold findNonzeroFin at h
    cases hf0 : (f 0 != 0) with
    | true => rw [hf0] at h; cases h
    | false =>
      rw [hf0] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hrec : findNonzeroFin (fun k => f k.succ) with
      | some _ => rw [hrec] at h; cases h
      | none =>
        cases i using Fin.cases with
        | zero =>
          by_cases hz : f 0 = 0
          · exact hz
          · simp [hz] at hf0
        | succ k => exact findNonzeroFin_none hrec k

private theorem findNonzeroFin_some : ∀ {n : Nat} {f : Fin n → Int} {j : Fin n},
    findNonzeroFin f = some j → f j ≠ 0
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, f, j, h => by
    unfold findNonzeroFin at h
    cases hf0 : (f 0 != 0) with
    | true =>
      rw [hf0, if_pos rfl] at h
      injection h with hj
      subst hj
      intro hz; simp [hz] at hf0
    | false =>
      rw [hf0] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hrec : findNonzeroFin (fun k => f k.succ) with
      | none => rw [hrec] at h; cases h
      | some k =>
        rw [hrec] at h
        injection h with hj
        subst hj
        exact @findNonzeroFin_some n (fun r => f r.succ) k hrec

private def skipIdx {m : Nat} (j₀ : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
  if h : k.val < j₀.val then ⟨k.val, Nat.lt_trans h j₀.isLt⟩
  else ⟨k.val + 1, by have := k.isLt; omega⟩

private theorem intSum_zero_fn : ∀ (n : Nat), intSum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [intSum, intSum_zero_fn n]

private theorem intSum_add_fn : ∀ (n : Nat) (f g : Fin n → Int),
    intSum n (fun i => f i + g i) = intSum n f + intSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [intSum, intSum_add_fn n (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem intSum_mul_right_fn : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    intSum n (fun i => f i * c) = intSum n f * c
  | 0, _, _ => by simp [intSum]
  | n + 1, f, c => by
    simp only [intSum, intSum_mul_right_fn n (fun i => f i.succ) c, Int.add_mul]

private theorem intSum_swap_fn : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    intSum m (fun i => intSum n (fun j => f i j)) =
      intSum n (fun j => intSum m (fun i => f i j))
  | 0, n, _ => (intSum_zero_fn n).symm
  | m + 1, n, f => by
    simp only [intSum]
    rw [intSum_swap_fn m n (fun i j => f i.succ j), ← intSum_add_fn]

private theorem intSum_single_fn : ∀ {n : Nat} (k : Fin n) (f : Fin n → Int),
    (∀ j, j ≠ k → f j = 0) → intSum n f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, hzero => by
    cases k using Fin.cases with
    | zero =>
      simp only [intSum]
      have hr : intSum n (fun i => f i.succ) = 0 := by
        rw [intSum_congr (fun i => hzero i.succ (Fin.succ_ne_zero i)), intSum_zero_fn]
      omega
    | succ k' =>
      simp only [intSum]
      have h0 : f 0 = 0 := hzero 0 (Fin.succ_ne_zero k').symm
      have hih := intSum_single_fn k' (fun i => f i.succ)
        (fun j hj => hzero j.succ (fun h => hj (Fin.succ_inj.mp h)))
      omega

private theorem intSum_extract : ∀ {m : Nat} (j₀ : Fin (m + 1)) (f : Fin (m + 1) → Int),
    intSum (m + 1) f = f j₀ + intSum m (fun k => f (skipIdx j₀ k))
  | 0, j₀, f => by
    have hj0 : j₀ = 0 := Fin.ext (by have := j₀.isLt; omega)
    subst hj0
    simp [intSum]
  | m + 1, j₀, f => by
    cases j₀ using Fin.cases with
    | zero => rfl
    | succ j₀' =>
      have hrec := @intSum_extract m j₀' (fun i => f i.succ)
      have hlhs : intSum (m + 2) f = f 0 + intSum (m + 1) (fun i => f i.succ) := rfl
      have hrhs : intSum (m + 1) (fun k => f (skipIdx j₀'.succ k)) =
          f (skipIdx j₀'.succ 0) + intSum m (fun i => f (skipIdx j₀'.succ i.succ)) := rfl
      rw [hlhs, hrec, hrhs]
      have hskip0 : skipIdx j₀'.succ 0 = 0 := by
        unfold skipIdx
        have hpos : (0 : Fin (m + 1)).val < j₀'.succ.val := Nat.zero_lt_succ _
        rw [dif_pos hpos]
        rfl
      have hskipS : ∀ k : Fin m, skipIdx j₀'.succ k.succ = (skipIdx j₀' k).succ := by
        intro k
        unfold skipIdx
        by_cases hk : k.val < j₀'.val
        · have hk' : k.succ.val < j₀'.succ.val := Nat.succ_lt_succ hk
          rw [dif_pos hk', dif_pos hk]; rfl
        · have hk' : ¬ (k.succ.val < j₀'.succ.val) := fun h => hk (Nat.lt_of_succ_lt_succ h)
          rw [dif_neg hk', dif_neg hk]; rfl
      rw [hskip0]
      have hcongr : intSum m (fun i => f (skipIdx j₀'.succ i.succ)) =
          intSum m (fun i => f (skipIdx j₀' i).succ) :=
        intSum_congr fun i => by rw [hskipS i]
      rw [hcongr]
      omega

/-- Constructive division-free `Int` linear dependence (`r < N`). -/
theorem int_linear_dep_of_lt :
    ∀ (r N : Nat), r < N → ∀ (v : Fin N → Fin r → Int),
      ∃ c : Fin N → Int, (∃ j : Fin N, c j ≠ 0) ∧
        ∀ i : Fin r, intSum N (fun j : Fin N => c j * v j i) = 0 := by
  intro r
  induction r with
  | zero =>
    intro N hlt _
    exact ⟨fun _ => 1, ⟨⟨0, hlt⟩, Int.one_ne_zero⟩, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro N hlt v
    cases N with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ m =>
      let a : Fin (m + 1) → Int := fun j => v j (Fin.last r)
      cases hnz : findNonzeroFin a with
      | none =>
        have ha0 : ∀ j, a j = 0 := findNonzeroFin_none hnz
        obtain ⟨c, hcnz, hcz⟩ := ih (m + 1) (by omega) (fun j i => v j i.castSucc)
        refine ⟨c, hcnz, fun i => ?_⟩
        by_cases hlast : i = Fin.last r
        · subst hlast
          have h0 : ∀ j, c j * v j (Fin.last r) = 0 := fun j => by
            have : v j (Fin.last r) = 0 := ha0 j
            rw [this, Int.mul_zero]
          rw [intSum_congr h0, intSum_zero_fn]
        · have hilt : i.val < r := by
            have := i.isLt
            have hne : i.val ≠ r := fun hv => hlast (Fin.ext hv)
            omega
          exact hcz ⟨i.val, hilt⟩
      | some j₀ =>
        have ha0 : a j₀ ≠ 0 := findNonzeroFin_some hnz
        let w : Fin m → Fin r → Int := fun k i =>
          a j₀ * v (skipIdx j₀ k) i.castSucc - a (skipIdx j₀ k) * v j₀ i.castSucc
        obtain ⟨d, ⟨k₀, hdk₀⟩, hdz⟩ := ih m (by omega) w
        let c : Fin (m + 1) → Int := fun j =>
          if h1 : j.val < j₀.val then a j₀ * d ⟨j.val, by omega⟩
          else if _ : j.val = j₀.val then -(intSum m (fun k : Fin m => d k * a (skipIdx j₀ k)))
          else a j₀ * d ⟨j.val - 1, by omega⟩
        have hc_j₀ : c j₀ = -(intSum m (fun k : Fin m => d k * a (skipIdx j₀ k))) := by
          unfold c
          rw [dif_neg (Nat.lt_irrefl j₀.val), dif_pos rfl]
        have hc_skip : ∀ k : Fin m, c (skipIdx j₀ k) = a j₀ * d k := by
          intro k
          unfold c skipIdx
          by_cases h : k.val < j₀.val
          · rw [dif_pos h, dif_pos h]
          · rw [dif_neg h, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
            have hsub : (⟨k.val + 1 - 1, by have := k.isLt; omega⟩ : Fin m) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
        refine ⟨c, ⟨skipIdx j₀ k₀, ?_⟩, fun i => ?_⟩
        · rw [hc_skip k₀]
          exact Int.mul_ne_zero ha0 hdk₀
        · rw [intSum_extract j₀ (fun j => c j * v j i), hc_j₀]
          have hskip_rw : intSum m (fun k : Fin m => c (skipIdx j₀ k) * v (skipIdx j₀ k) i) =
              intSum m (fun k : Fin m => (a j₀ * d k) * v (skipIdx j₀ k) i) :=
            intSum_congr fun k => by rw [hc_skip k]
          rw [hskip_rw]
          by_cases hlast : i = Fin.last r
          · subst hlast
            change -(intSum m fun k : Fin m => d k * a (skipIdx j₀ k)) * a j₀ +
              intSum m (fun k : Fin m => (a j₀ * d k) * a (skipIdx j₀ k)) = 0
            have hpull : intSum m (fun k : Fin m => (a j₀ * d k) * a (skipIdx j₀ k)) =
                a j₀ * intSum m (fun k : Fin m => d k * a (skipIdx j₀ k)) := by
              rw [← intSum_mul_left]
              exact intSum_congr fun k => Int.mul_assoc (a j₀) (d k) (a (skipIdx j₀ k))
            rw [hpull, Int.neg_mul, Int.mul_comm (intSum m _) (a j₀)]
            omega
          · have hilt : i.val < r := by
              have := i.isLt
              have hne : i.val ≠ r := fun hv => hlast (Fin.ext hv)
              omega
            let i' : Fin r := ⟨i.val, hilt⟩
            have hieq : i = i'.castSucc := Fin.ext rfl
            rw [hieq]
            have hneg : ∀ (n : Nat) (g : Fin n → Int), -(intSum n g) = intSum n (fun k => -(g k)) := by
              intro n g
              induction n with
              | zero => rfl
              | succ n ihn => unfold intSum; rw [Int.neg_add, ihn]
            have hdist : -(intSum m fun k : Fin m => d k * a (skipIdx j₀ k)) * v j₀ i'.castSucc =
                intSum m (fun k : Fin m => -(d k * (a (skipIdx j₀ k) * v j₀ i'.castSucc))) := by
              rw [Int.neg_mul, ← intSum_mul_right_fn, hneg]
              exact intSum_congr fun k => by rw [Int.mul_assoc]
            rw [hdist, ← intSum_add_fn]
            have hmatch : intSum m (fun k : Fin m =>
                -(d k * (a (skipIdx j₀ k) * v j₀ i'.castSucc)) +
                  (a j₀ * d k) * v (skipIdx j₀ k) i'.castSucc) =
                intSum m (fun k : Fin m => d k * w k i') := by
              apply intSum_congr
              intro k
              unfold w
              rw [Int.mul_sub, Int.mul_comm (a j₀) (d k), Int.mul_assoc]
              omega
            rw [hmatch]
            exact hdz i'

/-- Diagonal submatrix rank lower bound (task: exact integer bilinear factorization of an `m × m`
    nonzero-diagonal matrix; comparisonClass: rank-`r` integer factorizations `f, g`; costMeasure:
    inner factor dimension `r`). -/
theorem nonzero_diag_factor_rank_ge (m r : Nat) (diag : Fin m → Int)
    (hdiag : ∀ a : Fin m, diag a ≠ 0)
    (f g : Fin r → Fin m → Int)
    (hfac : ∀ a b : Fin m, (if a = b then diag a else 0) = intSum r (fun i => f i a * g i b)) :
    m ≤ r := by
  by_cases hle : m ≤ r
  · exact hle
  · exfalso
    obtain ⟨c, ⟨a₀, hca₀⟩, hcz⟩ := int_linear_dep_of_lt r m (by omega) (fun a i => f i a)
    have h1 : intSum m (fun a : Fin m => c a * (if a = a₀ then diag a else 0)) = c a₀ * diag a₀ := by
      rw [intSum_single_fn a₀]
      · simp
      · intro a hne; simp [hne]
    have h2 : intSum m (fun a : Fin m => c a * (if a = a₀ then diag a else 0)) = 0 := by
      have hsub : ∀ a : Fin m, c a * (if a = a₀ then diag a else 0) =
          intSum r (fun i => (c a * f i a) * g i a₀) := fun a => by
        rw [hfac a a₀, ← intSum_mul_left]
        exact intSum_congr fun i => (Int.mul_assoc (c a) (f i a) (g i a₀)).symm
      rw [intSum_congr hsub, intSum_swap_fn]
      have hz : ∀ i : Fin r, intSum m (fun a : Fin m => (c a * f i a) * g i a₀) = 0 := fun i => by
        rw [intSum_mul_right_fn, hcz i, Int.zero_mul]
      rw [intSum_congr hz, intSum_zero_fn]
    exact Int.mul_ne_zero hca₀ (hdiag a₀) (h1.symm.trans h2)

/-- Explicit `(task, comparisonClass, costMeasure)` triple required by `AGENTS.md` on lower bounds. -/
structure LowerBoundSpec where
  task : String
  comparisonClass : String
  costMeasure : String
  deriving DecidableEq, Repr

def nonnegCrossingLowerBoundSpec : LowerBoundSpec :=
  { task := "Decompose positive integer multiple alpha * crossingX = R' + C' on 3-bit tuples (alpha > 0)"
    comparisonClass := "Entrywise nonnegative integer tensors R', C' >= 0 (ZeroSumFree natAddMonoid cone)"
    costMeasure := "Directional factor-rank sum rRow + rCol where R' has row rank rRow and C' has column rank rCol" }

private theorem getElem_nodup_ne {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ (a b : Fin xs.length), a ≠ b → xs[a.val] ≠ xs[b.val]
  | [], _, a, _, _ => Fin.elim0 a
  | x :: xr, hnd, a, b, hne => by
    rw [List.nodup_cons] at hnd
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hne
      | succ b' =>
        intro heq
        have hx : x = xr[b'.val] := heq
        exact hnd.1 (hx ▸ List.getElem_mem _)
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        intro heq
        have hx : x = xr[a'.val] := heq.symm
        exact hnd.1 (hx ▸ List.getElem_mem _)
      | succ b' =>
        exact getElem_nodup_ne hnd.2 a' b' (fun h => hne (congrArg Fin.succ h))

private theorem filter_cover_length_le {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true ∨ q x = true) →
      xs.length ≤ (xs.filter p).length + (xs.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xr, hcov => by
    have hx := hcov x (List.mem_cons_self ..)
    have hrest := filter_cover_length_le p q xr (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
    cases hp : p x <;> cases hq : q x
    · rcases hx with hp' | hq' <;> simp_all
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega

private theorem nodup_filter_bool {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xr, hnd => by
    rw [List.nodup_cons] at hnd
    cases hp : p x with
    | false => simpa [List.filter_cons, hp] using nodup_filter_bool p hnd.2
    | true =>
      simp only [List.filter_cons, hp, ite_true, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_bool p hnd.2⟩

theorem nonneg_crossing_decomp_rank_sum_ge_64
    (R' C' : Bits3 → Bits3 → Bits3 → Bits3 → Int)
    (α : Int) (hα : 0 < α)
    (hnonneg : ∀ x y u v, 0 ≤ R' x y u v ∧ 0 ≤ C' x y u v)
    (hsum : ∀ x y u v, R' x y u v + C' x y u v = α * crossingX x y u v)
    (rRow rCol : Nat)
    (hRow : HasRowFactorRank R' rRow)
    (hCol : HasColFactorRank C' rCol) :
    nonnegCrossingLowerBoundSpec.costMeasure ≠ "" ∧
    (∀ x y u v, (u, v) ≠ (y, x) → R' x y u v = 0 ∧ C' x y u v = 0) ∧
    64 ≤ rRow + rCol := by
  have hconf : ∀ x y u v, (u, v) ≠ (y, x) → R' x y u v = 0 ∧ C' x y u v = 0 := by
    intro x y u v hne
    have hx0 : crossingX x y u v = 0 := by
      unfold crossingX
      by_cases hxv : (x == v) = true
      · by_cases hyu : (y == u) = true
        · exfalso
          have ex := eq_of_beq hxv
          have ey := eq_of_beq hyu
          exact hne (Prod.ext ey.symm ex.symm)
        · simp [hxv, hyu]
      · simp [hxv]
    have hs := hsum x y u v
    rw [hx0, Int.mul_zero] at hs
    have hn := hnonneg x y u v
    have hnat : (R' x y u v).toNat + (C' x y u v).toNat = 0 := by omega
    obtain ⟨hr0, hc0⟩ := natAddMonoid_zeroSumFree _ _ hnat
    exact ⟨by omega, by omega⟩
  have hpairs_nd : allPairs64.Nodup := by decide
  have hpairs_len : allPairs64.length = 64 := by decide
  let posR := allPairs64.filter (fun p => decide (0 < R' p.1 p.2 p.2 p.1))
  let posC := allPairs64.filter (fun p => decide (0 < C' p.1 p.2 p.2 p.1))
  have hcov : ∀ p ∈ allPairs64,
      decide (0 < R' p.1 p.2 p.2 p.1) = true ∨ decide (0 < C' p.1 p.2 p.2 p.1) = true := by
    intro p _
    have hs := hsum p.1 p.2 p.2 p.1
    have hx1 : crossingX p.1 p.2 p.2 p.1 = 1 := by simp [crossingX]
    rw [hx1, Int.mul_one] at hs
    by_cases hr : 0 < R' p.1 p.2 p.2 p.1
    · exact Or.inl (decide_eq_true hr)
    · exact Or.inr (decide_eq_true (by omega))
  have hsum64 : 64 ≤ posR.length + posC.length := by
    have hcov64 : allPairs64.length ≤ posR.length + posC.length :=
      filter_cover_length_le _ _ allPairs64 hcov
    rw [hpairs_len] at hcov64
    exact hcov64
  have hr_ge : posR.length ≤ rRow := by
    obtain ⟨f, g, hfg⟩ := hRow
    have hndR : posR.Nodup := nodup_filter_bool _ hpairs_nd
    exact nonzero_diag_factor_rank_ge posR.length rRow
      (fun a : Fin posR.length => R' posR[a.val].1 posR[a.val].2 posR[a.val].2 posR[a.val].1)
      (fun a : Fin posR.length => by
        have hmem : posR[a.val] ∈ posR := List.getElem_mem _
        have hpos : 0 < R' posR[a.val].1 posR[a.val].2 posR[a.val].2 posR[a.val].1 :=
          of_decide_eq_true (List.mem_filter.mp hmem).2
        omega)
      (fun (i : Fin rRow) (a : Fin posR.length) => f i posR[a.val])
      (fun (i : Fin rRow) (b : Fin posR.length) => g i (posR[b.val].2, posR[b.val].1))
      (fun (a b : Fin posR.length) => by
        rw [← hfg posR[a.val].1 posR[a.val].2 posR[b.val].2 posR[b.val].1]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab]
          have hne : posR[a.val] ≠ posR[b.val] := getElem_nodup_ne hndR a b hab
          have hne_swap : (posR[b.val].2, posR[b.val].1) ≠ (posR[a.val].2, posR[a.val].1) := by
            intro heq
            injection heq with h2 h1
            exact hne (Prod.ext h1.symm h2.symm)
          exact ((hconf _ _ _ _ hne_swap).1).symm)
  have hc_ge : posC.length ≤ rCol := by
    obtain ⟨f, g, hfg⟩ := hCol
    have hndC : posC.Nodup := nodup_filter_bool _ hpairs_nd
    exact nonzero_diag_factor_rank_ge posC.length rCol
      (fun a : Fin posC.length => C' posC[a.val].1 posC[a.val].2 posC[a.val].2 posC[a.val].1)
      (fun a : Fin posC.length => by
        have hmem : posC[a.val] ∈ posC := List.getElem_mem _
        have hpos : 0 < C' posC[a.val].1 posC[a.val].2 posC[a.val].2 posC[a.val].1 :=
          of_decide_eq_true (List.mem_filter.mp hmem).2
        omega)
      (fun (i : Fin rCol) (a : Fin posC.length) => f i posC[a.val])
      (fun (i : Fin rCol) (b : Fin posC.length) => g i (posC[b.val].2, posC[b.val].1))
      (fun (a b : Fin posC.length) => by
        rw [← hfg posC[a.val].1 posC[b.val].2 posC[a.val].2 posC[b.val].1]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab]
          have hne : posC[a.val] ≠ posC[b.val] := getElem_nodup_ne hndC a b hab
          have hne_swap : (posC[a.val].2, posC[b.val].1) ≠ (posC[b.val].2, posC[a.val].1) := by
            intro heq
            injection heq with h2 h1
            exact hne (Prod.ext h1.symm h2)
          exact ((hconf _ _ _ _ hne_swap).2).symm)
  exact ⟨by decide, hconf, by omega⟩

/-! ### Discovery-Projection-Reconstruction Schema & Qualifications (`FI-14`) -/

theorem pushforward_add {E B S : Type} [DecidableEq B]
    (M : CommAddMonoid S) (carrier : List E) (q : E → B) (w₁ w₂ : E → S) (b : B) :
    pushforward M carrier q (fun e => M.add (w₁ e) (w₂ e)) b =
      M.add (pushforward M carrier q w₁ b) (pushforward M carrier q w₂ b) := by
  unfold pushforward
  have hsum : ∀ xs : List E,
      finSum M xs (fun e => M.add (w₁ e) (w₂ e)) =
        M.add (finSum M xs w₁) (finSum M xs w₂) := by
    intro xs
    induction xs with
    | nil => simp [finSum, M.add_zero]
    | cons x xr ih =>
      simp only [finSum, ih]
      calc
        M.add (M.add (w₁ x) (w₂ x)) (M.add (finSum M xr w₁) (finSum M xr w₂))
          = M.add (w₁ x) (M.add (w₂ x) (M.add (finSum M xr w₁) (finSum M xr w₂))) := by
              rw [M.add_assoc (w₁ x)]
        _ = M.add (w₁ x) (M.add (M.add (w₂ x) (finSum M xr w₁)) (finSum M xr w₂)) := by
              rw [← M.add_assoc (w₂ x)]
        _ = M.add (w₁ x) (M.add (M.add (finSum M xr w₁) (w₂ x)) (finSum M xr w₂)) := by
              rw [M.add_comm (w₂ x) (finSum M xr w₁)]
        _ = M.add (w₁ x) (M.add (finSum M xr w₁) (M.add (w₂ x) (finSum M xr w₂))) := by
              rw [M.add_assoc (finSum M xr w₁)]
        _ = M.add (M.add (w₁ x) (finSum M xr w₁)) (M.add (w₂ x) (finSum M xr w₂)) := by
              rw [← M.add_assoc (w₁ x)]
  exact hsum _

theorem pushforward_int_smul {E B : Type} [DecidableEq B]
    (carrier : List E) (q : E → B) (c : Int) (w : E → Int) (b : B) :
    pushforward intAddMonoid carrier q (fun e => c * w e) b =
      c * pushforward intAddMonoid carrier q w b :=
  (pushforward_hom intAddMonoid intAddMonoid (fun z => c * z)
    (Int.mul_zero c) (Int.mul_add c) carrier q w b).symm

structure DiscoveryProjectionReconstruction (E Mid₁ Mid₂ Out : Type) where
  carrier : List E
  target : E → Int
  denom : Int
  coeff₁ : Int
  piece₁ : E → Int
  qMid₁ : E → Mid₁
  mids₁ : List Mid₁
  fOut₁ : Mid₁ → Out
  coeff₂ : Int
  piece₂ : E → Int
  qMid₂ : E → Mid₂
  mids₂ : List Mid₂
  fOut₂ : Mid₂ → Out
  qGlobal : E → Out

theorem dpr_two_branch_sound {E Mid₁ Mid₂ Out : Type}
    [DecidableEq Mid₁] [DecidableEq Mid₂] [DecidableEq Out]
    (S : DiscoveryProjectionReconstruction E Mid₁ Mid₂ Out)
    (hdecomp : ∀ e ∈ S.carrier, S.denom * S.target e = S.coeff₁ * S.piece₁ e + S.coeff₂ * S.piece₂ e)
    (hnd₁ : S.mids₁.Nodup) (hmem₁ : ∀ e ∈ S.carrier, S.qMid₁ e ∈ S.mids₁)
    (hf₁ : ∀ e, S.fOut₁ (S.qMid₁ e) = S.qGlobal e)
    (hnd₂ : S.mids₂.Nodup) (hmem₂ : ∀ e ∈ S.carrier, S.qMid₂ e ∈ S.mids₂)
    (hf₂ : ∀ e, S.fOut₂ (S.qMid₂ e) = S.qGlobal e)
    (out : Out) :
    S.denom * pushforward intAddMonoid S.carrier S.qGlobal S.target out =
      S.coeff₁ * pushforward intAddMonoid S.mids₁ S.fOut₁
          (pushforward intAddMonoid S.carrier S.qMid₁ S.piece₁) out +
      S.coeff₂ * pushforward intAddMonoid S.mids₂ S.fOut₂
          (pushforward intAddMonoid S.carrier S.qMid₂ S.piece₂) out := by
  rw [← pushforward_int_smul]
  have hcongr : pushforward intAddMonoid S.carrier S.qGlobal (fun e => S.denom * S.target e) out =
      pushforward intAddMonoid S.carrier S.qGlobal
        (fun e => S.coeff₁ * S.piece₁ e + S.coeff₂ * S.piece₂ e) out := by
    unfold pushforward
    apply finSum_congr
    intro e he
    exact hdecomp e (List.mem_filter.mp he).1
  rw [hcongr]
  change pushforward intAddMonoid S.carrier S.qGlobal
      (fun e => intAddMonoid.add (S.coeff₁ * S.piece₁ e) (S.coeff₂ * S.piece₂ e)) out = _
  rw [pushforward_add intAddMonoid]
  change (pushforward intAddMonoid S.carrier S.qGlobal (fun e => S.coeff₁ * S.piece₁ e) out) +
      (pushforward intAddMonoid S.carrier S.qGlobal (fun e => S.coeff₂ * S.piece₂ e) out) = _
  rw [pushforward_int_smul, pushforward_int_smul]
  have hq₁ : S.qGlobal = fun e => S.fOut₁ (S.qMid₁ e) := funext fun e => (hf₁ e).symm
  have hq₂ : S.qGlobal = fun e => S.fOut₂ (S.qMid₂ e) := funext fun e => (hf₂ e).symm
  have hc₁ := pushforward_comp intAddMonoid S.carrier S.mids₁ hnd₁ S.qMid₁ hmem₁ S.fOut₁ S.piece₁ out
  have hc₂ := pushforward_comp intAddMonoid S.carrier S.mids₂ hnd₂ S.qMid₂ hmem₂ S.fOut₂ S.piece₂ out
  rw [← hq₁] at hc₁
  rw [← hq₂] at hc₂
  rw [hc₁, hc₂]

def crossingXQuad (q : Quad3) : Int := crossingX q.1 q.2.1 q.2.2.1 q.2.2.2
def pieceRQuad (q : Quad3) : Int := pieceR q.1 q.2.1 q.2.2.1 q.2.2.2
def pieceCQuad (q : Quad3) : Int := pieceC q.1 q.2.1 q.2.2.1 q.2.2.2

def rowBoundary (q : Quad3) : Bits3 × Bits3 := (q.1, q.2.1)
def colBoundary (q : Quad3) : Bits3 × Bits3 := (q.1, q.2.2.1)

def crossingDPR (W : Quad3 → Int) :
    DiscoveryProjectionReconstruction Quad3 (Bits3 × Bits3) (Bits3 × Bits3) Unit where
  carrier := allQuad3
  target := fun q => W q * crossingXQuad q
  denom := 2
  coeff₁ := 1
  piece₁ := fun q => W q * pieceRQuad q
  qMid₁ := rowBoundary
  mids₁ := allPairs64
  fOut₁ := fun _ => ()
  coeff₂ := 1
  piece₂ := fun q => W q * pieceCQuad q
  qMid₂ := colBoundary
  mids₂ := allPairs64
  fOut₂ := fun _ => ()
  qGlobal := fun _ => ()

theorem crossingDPR_sound (W : Quad3 → Int) :
    2 * pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W q * crossingXQuad q) () =
      pushforward intAddMonoid allPairs64 (fun _ => ())
        (pushforward intAddMonoid allQuad3 rowBoundary (fun q => W q * pieceRQuad q)) () +
      pushforward intAddMonoid allPairs64 (fun _ => ())
        (pushforward intAddMonoid allQuad3 colBoundary (fun q => W q * pieceCQuad q)) () := by
  have hpairs_nd : allPairs64.Nodup := by decide
  have hmem_bits3 : ∀ b : Bits3, b ∈ allBits3 := by
    rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide
  have hmem_pairs : ∀ p : Bits3 × Bits3, p ∈ allPairs64 := by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, hmem_bits3 x, List.mem_map.mpr ⟨y, hmem_bits3 y, rfl⟩⟩
  have hdpr := dpr_two_branch_sound (crossingDPR W)
    (fun q _ => by
      dsimp [crossingDPR, crossingXQuad, pieceRQuad, pieceCQuad]
      have h2 := two_mul_crossingX_eq_pieceR_add_pieceC q.1 q.2.1 q.2.2.1 q.2.2.2
      calc
        2 * (W q * crossingX q.1 q.2.1 q.2.2.1 q.2.2.2)
          = (2 * W q) * crossingX q.1 q.2.1 q.2.2.1 q.2.2.2 := (Int.mul_assoc 2 (W q) _).symm
        _ = (W q * 2) * crossingX q.1 q.2.1 q.2.2.1 q.2.2.2 := by rw [Int.mul_comm 2 (W q)]
        _ = W q * (2 * crossingX q.1 q.2.1 q.2.2.1 q.2.2.2) := Int.mul_assoc (W q) 2 _
        _ = W q * (pieceR q.1 q.2.1 q.2.2.1 q.2.2.2 + pieceC q.1 q.2.1 q.2.2.1 q.2.2.2) := by rw [h2]
        _ = 1 * (W q * pieceR q.1 q.2.1 q.2.2.1 q.2.2.2) +
            1 * (W q * pieceC q.1 q.2.1 q.2.2.1 q.2.2.2) := by
            rw [Int.mul_add, Int.one_mul, Int.one_mul])
    hpairs_nd (fun q _ => hmem_pairs (rowBoundary q)) (fun _ => rfl)
    hpairs_nd (fun q _ => hmem_pairs (colBoundary q)) (fun _ => rfl)
    ()
  dsimp [crossingDPR] at hdpr
  rw [Int.one_mul, Int.one_mul] at hdpr
  exact hdpr

private theorem mem_allQuad3 (q : Quad3) : q ∈ allQuad3 := by
  have hb : ∀ b : Bits3, b ∈ allBits3 := by
    rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide
  rcases q with ⟨x, y, u, v⟩
  exact List.mem_flatMap.mpr ⟨x, hb x,
    List.mem_flatMap.mpr ⟨y, hb y,
      List.mem_flatMap.mpr ⟨u, hb u,
        List.mem_map.mpr ⟨v, hb v, rfl⟩⟩⟩⟩

private theorem nodup_flatMap_disjoint {α β : Type} :
    ∀ {xs : List α} (f : α → List β),
      xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, ∀ b : β, b ∈ f x₁ → b ∈ f x₂ → x₁ = x₂) →
      (xs.flatMap f).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | x :: xr, f, hnd, hfnd, hdisj => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hfnd x (List.mem_cons_self ..),
      nodup_flatMap_disjoint f hnd.2
        (fun y hy => hfnd y (List.mem_cons_of_mem _ hy))
        (fun y₁ hy₁ y₂ hy₂ b hb₁ hb₂ =>
          hdisj y₁ (List.mem_cons_of_mem _ hy₁) y₂ (List.mem_cons_of_mem _ hy₂) b hb₁ hb₂),
      ?_⟩
    intro b hb₁ b' hb₂ hbb'
    subst hbb'
    rcases List.mem_flatMap.mp hb₂ with ⟨y, hy, hby⟩
    have heq := hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) b hb₁ hby
    exact hnd.1 (heq ▸ hy)

private theorem map_nodup_of_inj {α β : Type} (g : α → β)
    (hinj : ∀ a₁ a₂, g a₁ = g a₂ → a₁ = a₂) :
    ∀ {xs : List α}, xs.Nodup → (xs.map g).Nodup
  | [], _ => List.nodup_nil
  | z :: zr, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, map_nodup_of_inj g hinj h.2⟩
    rintro ⟨w, hw, hgw⟩
    exact h.1 (hinj w z hgw ▸ hw)

private theorem allQuad3_nodup : allQuad3.Nodup := by
  have hb_nd : allBits3.Nodup := by decide
  apply nodup_flatMap_disjoint _ hb_nd
  · intro x _
    apply nodup_flatMap_disjoint _ hb_nd
    · intro y _
      apply nodup_flatMap_disjoint _ hb_nd
      · intro u _
        exact map_nodup_of_inj (fun v => (x, y, u, v))
          (fun _ _ h => by injection h with _ h2; injection h2 with _ h3; injection h3)
          hb_nd
      · intro u₁ _ u₂ _ q h₁ h₂
        rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨_, _, heq⟩
        injection heq with _ h2; injection h2 with _ h3; injection h3 with h4 _
        exact h4.symm
    · intro y₁ _ y₂ _ q h₁ h₂
      rcases List.mem_flatMap.mp h₁ with ⟨_, _, h₁'⟩
      rcases List.mem_map.mp h₁' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp h₂ with ⟨_, _, h₂'⟩
      rcases List.mem_map.mp h₂' with ⟨_, _, heq⟩
      injection heq with _ h2; injection h2 with h3 _
      exact h3.symm
  · intro x₁ _ x₂ _ q h₁ h₂
    rcases List.mem_flatMap.mp h₁ with ⟨_, _, h₁'⟩
    rcases List.mem_flatMap.mp h₁' with ⟨_, _, h₁''⟩
    rcases List.mem_map.mp h₁'' with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp h₂ with ⟨_, _, h₂'⟩
    rcases List.mem_flatMap.mp h₂' with ⟨_, _, h₂''⟩
    rcases List.mem_map.mp h₂'' with ⟨_, _, heq⟩
    injection heq with h3 _
    exact h3.symm

private theorem finSum_unit_indicator_aux {E : Type} [DecidableEq E] (e₀ : E) (f : E → Int) :
    ∀ {xs : List E}, xs.Nodup → e₀ ∈ xs →
      finSum intAddMonoid xs (fun e => (if e = e₀ then 1 else 0) * f e) = f e₀
  | [], _, hm => nomatch hm
  | x :: xr, h, hm => by
    rw [List.nodup_cons] at h
    by_cases hx : x = e₀
    · subst hx
      have hzero : finSum intAddMonoid xr (fun e => (if e = x then 1 else 0) * f e) = 0 := by
        rw [finSum_congr intAddMonoid xr (g := fun _ => 0)]
        · exact finSum_zero intAddMonoid xr
        · intro y hy
          have hne : y ≠ x := fun he => h.1 (he ▸ hy)
          simp [hne]
      change ((if x = x then 1 else 0) * f x) +
          finSum intAddMonoid xr (fun e => (if e = x then 1 else 0) * f e) = f x
      rw [if_pos rfl, Int.one_mul, hzero, Int.add_zero]
    · have hmr : e₀ ∈ xr := by
        rcases List.mem_cons.mp hm with rfl | hr
        · exact absurd rfl hx
        · exact hr
      change ((if x = e₀ then 1 else 0) * f x) +
          finSum intAddMonoid xr (fun e => (if e = e₀ then 1 else 0) * f e) = f e₀
      rw [if_neg hx, Int.zero_mul, Int.zero_add]
      exact finSum_unit_indicator_aux e₀ f h.2 hmr

private theorem pushforward_unit_indicator {E : Type} [DecidableEq E]
    (carrier : List E) (hnd : carrier.Nodup) (e₀ : E) (hmem : e₀ ∈ carrier) (f : E → Int) :
    pushforward intAddMonoid carrier (fun _ => ()) (fun e => (if e = e₀ then 1 else 0) * f e) () =
      f e₀ := by
  unfold pushforward
  have hfilt : carrier.filter (fun _ => decide (() = ())) = carrier := by
    apply List.filter_eq_self.mpr; intro _ _; rfl
  rw [hfilt]
  exact finSum_unit_indicator_aux e₀ f hnd hmem

/-- Qualification (a): Single-piece and combination-rule insufficiency (`R` alone or `C` alone
    does not determine `X`, and subtracting pieces breaks reconstruction). -/
theorem single_piece_insufficiency :
    ¬ DescendsAlong pieceRQuad crossingXQuad ∧
    ¬ DescendsAlong pieceCQuad crossingXQuad ∧
    ¬ DescendsAlong rowBoundary crossingXQuad ∧
    (∃ q : Quad3, pieceRQuad q - pieceCQuad q ≠ 2 * crossingXQuad q) ∧
    (∃ W₁ W₂ : Quad3 → Int,
      pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₁ q * pieceRQuad q) () =
        pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₂ q * pieceRQuad q) () ∧
      pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₁ q * crossingXQuad q) () ≠
        pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₂ q * crossingXQuad q) ()) ∧
    (∃ W₁ W₂ : Quad3 → Int,
      pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₁ q * pieceCQuad q) () =
        pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₂ q * pieceCQuad q) () ∧
      pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₁ q * crossingXQuad q) () ≠
        pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W₂ q * crossingXQuad q) ()) := by
  let qDiag : Quad3 := (zeroBits3, zeroBits3, zeroBits3, zeroBits3)
  let qOffR : Quad3 := (zeroBits3, (false, false, true), zeroBits3, (false, false, true))
  let qOffC : Quad3 := (zeroBits3, zeroBits3, (false, false, true), (false, false, true))
  refine ⟨?_, ?_, ?_, ⟨qDiag, by decide⟩, ?_, ?_⟩
  · rintro ⟨dec, hdec⟩
    have h1 := hdec qDiag
    have h2 := hdec qOffR
    have hr : pieceRQuad qDiag = pieceRQuad qOffR := by decide
    rw [hr] at h1
    have hx : crossingXQuad qDiag = crossingXQuad qOffR := h1.symm.trans h2
    exact absurd hx (by decide)
  · rintro ⟨dec, hdec⟩
    have h1 := hdec qDiag
    have h2 := hdec qOffC
    have hc : pieceCQuad qDiag = pieceCQuad qOffC := by decide
    rw [hc] at h1
    have hx : crossingXQuad qDiag = crossingXQuad qOffC := h1.symm.trans h2
    exact absurd hx (by decide)
  · rintro ⟨wBar, hw⟩
    have h1 := hw qDiag
    have h2 := hw qOffC
    have hr : rowBoundary qDiag = rowBoundary qOffC := rfl
    rw [hr] at h1
    have hx : crossingXQuad qDiag = crossingXQuad qOffC := h1.symm.trans h2
    exact absurd hx (by decide)
  · refine ⟨fun q => if q = qDiag then 1 else 0, fun q => if q = qOffR then 1 else 0, ?_, ?_⟩
    · dsimp only
      rw [pushforward_unit_indicator allQuad3 allQuad3_nodup qDiag (mem_allQuad3 qDiag) pieceRQuad,
          pushforward_unit_indicator allQuad3 allQuad3_nodup qOffR (mem_allQuad3 qOffR) pieceRQuad]
      decide
    · dsimp only
      rw [pushforward_unit_indicator allQuad3 allQuad3_nodup qDiag (mem_allQuad3 qDiag) crossingXQuad,
          pushforward_unit_indicator allQuad3 allQuad3_nodup qOffR (mem_allQuad3 qOffR) crossingXQuad]
      decide
  · refine ⟨fun q => if q = qDiag then 1 else 0, fun q => if q = qOffC then 1 else 0, ?_, ?_⟩
    · dsimp only
      rw [pushforward_unit_indicator allQuad3 allQuad3_nodup qDiag (mem_allQuad3 qDiag) pieceCQuad,
          pushforward_unit_indicator allQuad3 allQuad3_nodup qOffC (mem_allQuad3 qOffC) pieceCQuad]
      decide
    · dsimp only
      rw [pushforward_unit_indicator allQuad3 allQuad3_nodup qDiag (mem_allQuad3 qDiag) crossingXQuad,
          pushforward_unit_indicator allQuad3 allQuad3_nodup qOffC (mem_allQuad3 qOffC) crossingXQuad]
      decide

private theorem length_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xr ih => simp [List.flatMap_cons, ih]

private theorem countP_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map (fun x => (f x).countP p)).sum := by
  induction xs with
  | nil => rfl
  | cons x xr ih => simp [List.flatMap_cons, List.countP_append, ih]

/-- Qualification (b): Sign necessity (`|R| + |C| ≠ 2X` at `(000,000,001,001)` and on `448 / 4096` inputs). -/
theorem sign_necessity_witness_and_448_count :
    let qWit : Quad3 := (zeroBits3, zeroBits3, (false, false, true), (false, false, true))
    pieceRQuad qWit = -1 ∧
    pieceCQuad qWit = 1 ∧
    crossingXQuad qWit = 0 ∧
    ((pieceRQuad qWit).natAbs : Int) + ((pieceCQuad qWit).natAbs : Int) ≠ 2 * crossingXQuad qWit ∧
    allQuad3.length = 4096 ∧
    allQuad3.countP (fun q =>
      decide (((pieceRQuad q).natAbs : Int) + ((pieceCQuad q).natAbs : Int) ≠ 2 * crossingXQuad q)) = 448 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold allQuad3
    simp only [length_flatMap_eq_sum]
    decide
  · unfold allQuad3
    simp only [countP_flatMap_eq_sum, List.countP_map]
    decide

/-! ### Qualification (c): `Terms`, Dual Certificates, Constructive Party Pseudometrics & Capstone Boundary (`FI-11` / `FI-12` / `FI-14`) -/

/-- Agreement `Terms` between parties (open-ended list of shared rules; zero legacy wording). -/
structure Terms where
  termIds : List String
  carrierRule : String
  costRule : String
  deriving DecidableEq, Repr

/-- Supplies-terms edge witness (`source --[supplies_terms]--> target` when `source` covers `holds_on`). -/
def supplies_terms (supplied : Terms) (holds_on : List String) : Bool :=
  holds_on.all (fun t => supplied.termIds.contains t)

structure SemanticCert where
  denom : Nat
  branchCount : Nat
  checkedDomainSize : Nat
  retainsPiecesAndRule : Bool
  exactIdentityVerified : Bool
  deriving DecidableEq, Repr

structure DecompCostLedger where
  branchCount : Nat
  maxCoeffAbs : Nat
  branchArithOps : Nat
  peakMemoryEntries : Nat
  reconstructionOps : Nat
  deriving DecidableEq, Repr

def totalEvaluatedOps (L : DecompCostLedger) : Nat :=
  L.branchArithOps + L.reconstructionOps

inductive ResourceOutcome where
  | savingCertified
  | overheadDominates
  deriving DecidableEq, Repr

structure UpperResourceCert where
  familyName : String
  baselineMinOps : Nat
  baselineMinPeak : Nat
  ledger : DecompCostLedger
  outcome : ResourceOutcome
  deriving DecidableEq, Repr

def verifyUpperResourceCert (C : UpperResourceCert) : Bool :=
  (C.ledger.branchCount > 0) &&
  match C.outcome with
  | .savingCertified =>
      decide (totalEvaluatedOps C.ledger < C.baselineMinOps ∧
              C.ledger.peakMemoryEntries ≤ C.baselineMinPeak)
  | .overheadDominates =>
      decide (C.baselineMinOps ≤ totalEvaluatedOps C.ledger)

structure ObstructionResourceCert where
  spec : LowerBoundSpec
  lowerBoundValue : Nat
  proposedValue : Nat
  obstructed : Bool
  deriving DecidableEq, Repr

def verifyObstructionResourceCert (C : ObstructionResourceCert) : Bool :=
  decide (C.spec.task ≠ "") &&
  decide (C.spec.comparisonClass ≠ "") &&
  decide (C.spec.costMeasure ≠ "") &&
  (C.obstructed == decide (C.proposedValue < C.lowerBoundValue))

inductive ResourceCert where
  | upper (cert : UpperResourceCert)
  | obstruction (cert : ObstructionResourceCert)
  deriving DecidableEq, Repr

/-- Typed `Receipt` recording checked `SemanticCert` + `ResourceCert` against declared `holds_on` terms. -/
structure Receipt where
  holds_on : List String
  semantic : SemanticCert
  resource : ResourceCert
  deriving DecidableEq, Repr

def verifyReceipt (supplied : Terms) (R : Receipt) : Bool :=
  supplies_terms supplied R.holds_on &&
  decide (R.semantic.denom > 0) &&
  decide (R.semantic.branchCount > 0) &&
  R.semantic.retainsPiecesAndRule &&
  R.semantic.exactIdentityVerified &&
  match R.resource with
  | .upper u => verifyUpperResourceCert u
  | .obstruction o => verifyObstructionResourceCert o

/-- Exact nonnegative rational `num / den` (`den > 0`) for constructive party pseudometrics. -/
structure QNonNeg where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace QNonNeg

def zero : QNonNeg := ⟨0, 1, by decide⟩
def one : QNonNeg := ⟨1, 1, by decide⟩

def eqv (a b : QNonNeg) : Prop := a.num * b.den = b.num * a.den
def le (a b : QNonNeg) : Prop := a.num * b.den ≤ b.num * a.den

def add (a b : QNonNeg) : QNonNeg :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem eqv_refl (a : QNonNeg) : eqv a a := rfl

theorem eqv_symm {a b : QNonNeg} (h : eqv a b) : eqv b a := h.symm

theorem eqv_zero_iff (a : QNonNeg) : eqv a zero ↔ a.num = 0 := by
  unfold eqv zero
  dsimp only
  constructor <;> (intro h; omega)

end QNonNeg

/-- Constructive party pseudometric on `P` valued in `[0, 1] ∩ ℚ` (`QNonNeg`).
    Boundary note (`FI-12`, `FI-14`): finite tensor party pseudometrics track cut/flattening
    resources for computation and readout; they do not supply Lorentzian spacetime geometry or
    shared matter-geometry backreaction, and nonconstructive spectral points do not form an
    executable cost oracle. -/
structure PartyPseudometric (P : Type) where
  dist : P → P → QNonNeg
  dist_self : ∀ u : P, QNonNeg.eqv (dist u u) QNonNeg.zero
  dist_symm : ∀ u v : P, QNonNeg.eqv (dist u v) (dist v u)
  dist_triangle : ∀ u v w : P, QNonNeg.le (dist u w) (QNonNeg.add (dist u v) (dist v w))
  dist_le_one : ∀ u v : P, QNonNeg.le (dist u v) QNonNeg.one

/-- Explicit metric separation condition (`goo-pseudometric-separation-claim-gate`). -/
def PartyMetricSeparated {P : Type} (pm : PartyPseudometric P) : Prop :=
  ∀ u v : P, QNonNeg.eqv (pm.dist u v) QNonNeg.zero → u = v

/-- Zero-distance equivalence setoid `P / ~_0` on a constructive party pseudometric. -/
def partyZeroDistSetoid {P : Type} (pm : PartyPseudometric P) : Setoid P where
  r u v := QNonNeg.eqv (pm.dist u v) QNonNeg.zero
  iseqv :=
    { refl := pm.dist_self
      symm := fun {u v} h => by
        have hsym := pm.dist_symm v u
        rw [QNonNeg.eqv_zero_iff] at h ⊢
        unfold QNonNeg.eqv at hsym
        have hdu := (pm.dist u v).den_pos
        rw [h, Nat.zero_mul] at hsym
        cases hv : (pm.dist v u).num with
        | zero => rfl
        | succ k =>
          rw [hv] at hsym
          have hpos : 0 < (k + 1) * (pm.dist u v).den := Nat.mul_pos (Nat.succ_pos k) hdu
          omega
      trans := fun {u v w} huv hvw => by
        have htri := pm.dist_triangle u v w
        rw [QNonNeg.eqv_zero_iff] at huv hvw ⊢
        unfold QNonNeg.le QNonNeg.add at htri
        dsimp only at htri
        rw [huv, hvw, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_mul] at htri
        have hpos : 0 < (pm.dist u v).den * (pm.dist v w).den :=
          Nat.mul_pos (pm.dist u v).den_pos (pm.dist v w).den_pos
        cases huw : (pm.dist u w).num with
        | zero => rfl
        | succ k =>
          rw [huw] at htri
          have hgt : 0 < (k + 1) * ((pm.dist u v).den * (pm.dist v w).den) :=
            Nat.mul_pos (Nat.succ_pos k) hpos
          omega }

/-- Bipartition flattening-rank party pseudometric `d_π(u, v) = [π(u) ≠ π(v)]`. -/
def bipartitionPseudometric {P : Type} (π : P → Bool) : PartyPseudometric P where
  dist u v := if π u == π v then QNonNeg.zero else QNonNeg.one
  dist_self u := by simp [QNonNeg.eqv, QNonNeg.zero]
  dist_symm u v := by
    cases π u <;> cases π v <;> simp [QNonNeg.eqv, QNonNeg.zero, QNonNeg.one]
  dist_triangle u v w := by
    cases π u <;> cases π v <;> cases π w <;>
      simp [QNonNeg.le, QNonNeg.add, QNonNeg.zero, QNonNeg.one]
  dist_le_one u v := by
    cases π u <;> cases π v <;> simp [QNonNeg.le, QNonNeg.zero, QNonNeg.one]

/-- Row-cut bipartition `π_row : Fin 4 → Bool` (`0, 1 ↦ false` top row; `2, 3 ↦ true` bottom row). -/
def rowPartyCut (p : Fin 4) : Bool := decide (2 ≤ p.val)

theorem party_pseudometric_non_separation_and_dual_receipts :
    let dRow := bipartitionPseudometric rowPartyCut
    let hostTerms : Terms :=
      { termIds := ["S0_lean_core_host", "finite_tensor_contraction_cost"]
        carrierRule := "Exact Int / QNonNeg finite arrays"
        costRule := "Explicit DecompCostLedger and LowerBoundSpec triples" }
    let framed64Receipt : Receipt :=
      { holds_on := ["S0_lean_core_host", "finite_tensor_contraction_cost"]
        semantic := ⟨2, 2, 4096, true, true⟩
        resource := .upper
          { familyName := "FramedCrossing8(64,2,4)"
            baselineMinOps := 2751496192
            baselineMinPeak := 4194304
            ledger := ⟨2, 1, 2290091008, 2097152, 2⟩
            outcome := .savingCertified } }
    let ladderK4Receipt : Receipt :=
      { holds_on := ["S0_lean_core_host", "finite_tensor_contraction_cost"]
        semantic := ⟨2, 2, 4096, true, true⟩
        resource := .upper
          { familyName := "Ladder2x2(2,8)"
            baselineMinOps := 272
            baselineMinPeak := 16
            ledger := ⟨2, 1, 10304, 256, 2⟩
            outcome := .overheadDominates } }
    let nonnegObstructionReceipt : Receipt :=
      { holds_on := ["S0_lean_core_host"]
        semantic := ⟨2, 2, 4096, true, true⟩
        resource := .obstruction
          { spec := nonnegCrossingLowerBoundSpec
            lowerBoundValue := 64
            proposedValue := 16
            obstructed := true } }
    let dynamicsSeparateReceipt : Receipt :=
      { holds_on := ["S0_lean_core_host", "shared_matter_geometry_dynamics"]
        semantic := ⟨2, 2, 4096, true, true⟩
        resource := .upper
          { familyName := "FramedCrossing8(64,2,4)"
            baselineMinOps := 2751496192
            baselineMinPeak := 4194304
            ledger := ⟨2, 1, 2290091008, 2097152, 2⟩
            outcome := .savingCertified } }
    ((0 : Fin 4) ≠ 1 ∧ QNonNeg.eqv (dRow.dist 0 1) QNonNeg.zero ∧ QNonNeg.eqv (dRow.dist 0 3) QNonNeg.one) ∧
    ¬ PartyMetricSeparated dRow ∧
    verifyReceipt hostTerms framed64Receipt = true ∧
    verifyReceipt hostTerms ladderK4Receipt = true ∧
    verifyReceipt hostTerms nonnegObstructionReceipt = true ∧
    verifyReceipt hostTerms dynamicsSeparateReceipt = false := by
  refine ⟨⟨by decide, rfl, rfl⟩, ?_, by decide, by decide, by decide, by decide⟩
  intro hsep
  have h01 : (0 : Fin 4) = 1 := hsep 0 1 rfl
  exact absurd h01 (by decide)

end FromU0ToComputation.SignedTensorReframing
