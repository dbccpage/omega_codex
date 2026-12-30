import Aleph.Sciences.Relativity.HappyMincut
import Aleph.«1.2.0.0.41.ReportDescent»
import Reasoning.ReportClosure
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»
import Aleph.«1.1.0.0.28.FiniteHermitianization»

/-!
# HappyThreeReadings (`DER-15040..15042`, Hypothesis H Test 3 / `H_bridge`)

Three finite readings on the 6-pentagon, 20-boundary-qubit HaPPY patch
(`BlackHoles.HappyMincut`, `DER-12801`):
1. `DER-15040`: Signed stabilizer reference (`[[5,1,3]]` in `|0_L⟩`), Bell contraction with
   `Y^T = -Y`, cut-open side relations `(SideRows A, SideRows B)`, frozen partner-correction
   memory `M_partner` via `Reasoning.ReportDescent` on `Fin (2 ^ 20)`, plus the three
   mandatory controls (unfiltered Bell wires, two-wire symplectic loss `U = <X_1>, V = <Z_1 X_2>`,
   and literal complement-report control `M_comp = |A| - S_QM(A)`).
2. `DER-15041`: In Lean, verifies all `380` contiguous intervals and `410` minimizing cut
   masks against `intervalMincut`, `D_5` orbits, and `16` full certified `PartnerCert` +
   `ReportDescent` witness pairs (`8` deficit orbit reps, `6` equality reps, and `2`
   `D_5`-mapped `(0, 10)` images, checking `c - M_partner = (c - dim E) + dim(ker f)`,
   `c - S_QM = u + v - h - t`, `2^M_partner <= K` lower bounds, and `(m_0, r_0, d_0)`).
   The exhaustive `410/410` cut-pair audit runs in checked Rust (`happy_three_readings.rs`).
3. `DER-15042`: In Lean, certifies mechanism classification across the `8` deficit orbit-rep
   witness pairs (`8/8` missing `Z`-probe domain `c - dim E = 1`, `0/8` `ker f`, `8/8`
   `E`-probe classical cut-assignment collisions `(x_0, x_0 ^ v)`, `0/8` combined `A \cup B`
   collisions, `0/8` symplectic pairing; while exhaustive `70/70` and `35/70` counts run
   in checked Rust), strict cohomology gate (`H^1(star_6; F_2) = 0` vs explicit
   `(d_0, d_1, z, w)` witness on `C_3` and `twoLoopOneFace`), `|D_5| = 10` dihedral orbit
   partition (`380` intervals, `40` deficits in `[10, 10, 5, 10, 5]`), and core port of
   `TFQM@8938928218:lean4/AdsHappyToyNotDualityGap.lean` plus Gate 0 (`DER-15009`)
   Regge-to-cut correspondence bounds over `WitnessedDifference.FiniteHermitianization.Q`.

Terms used: `S0_lean_core_host` (`{propext, Quot.sound}` only, zero Mathlib).
-/

set_option autoImplicit false

namespace BlackHoles.HappyThreeReadings

open BlackHoles.HappyMincut
open OmegaCodex.Reasoning.ReportDescent
open OmegaCodex.Reasoning.ReportClosure
open WitnessedDifference.LocalGlobalObstructionSchema
open WitnessedDifference.FiniteHermitianization

/-! ## Section 0: Fast `List Bool` linear algebra & exact `Nat <-> List Bool` bridge -/

def listEnumAux {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: listEnumAux (i + 1) xs

def listEnum {α : Type} (xs : List α) : List (Nat × α) :=
  listEnumAux 0 xs

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

def boolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => boolAt bs n

def setBoolAt : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: bs, 0, v => v :: bs
  | b :: bs, n + 1, v => b :: setBoolAt bs n v

def dropAt : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: bs => bs
  | n + 1, b :: bs => b :: dropAt n bs

def xorB : List Bool → List Bool → List Bool
  | a :: as, b :: bs => xor a b :: xorB as bs
  | as, [] => as
  | [], bs => bs

theorem xorB_length : ∀ (a b : List Bool) (n : Nat),
    a.length = n → b.length = n → (xorB a b).length = n
  | [], [], 0, _, _ => rfl
  | [], _ :: _, 0, _, hb => by cases hb
  | _ :: _, [], 0, ha, _ => by cases ha
  | _ :: _, _, 0, ha, _ => by cases ha
  | [], [], n + 1, ha, _ => by cases ha
  | [], _ :: _, n + 1, ha, _ => by cases ha
  | _ :: _, [], n + 1, _, hb => by cases hb
  | a :: as, b :: bs, n + 1, ha, hb => by
      simp only [xorB, List.length_cons] at ha hb ⊢
      exact congrArg Nat.succ (xorB_length as bs n (Nat.succ.inj ha) (Nat.succ.inj hb))

def dotB : List Bool → List Bool → Bool
  | a :: as, b :: bs => xor (a && b) (dotB as bs)
  | _, _ => false

def popB : List Bool → Nat :=
  List.foldl (fun acc b => if b then acc + 1 else acc) 0

def firstTrueIdx : Nat → List Bool → Option Nat
  | _, [] => none
  | i, true :: _ => some i
  | i, false :: bs => firstTrueIdx (i + 1) bs

private theorem bool_xor_4 (x1 x2 y1 y2 : Bool) :
    xor (xor x1 x2) (xor y1 y2) = xor (xor x1 y1) (xor x2 y2) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem dotB_xor_left : ∀ (a1 a2 b : List Bool),
    a1.length = a2.length →
    dotB (xorB a1 a2) b = xor (dotB a1 b) (dotB a2 b)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], _ => rfl
  | x1 :: xs1, x2 :: xs2, y :: ys, h => by
      simp only [xorB, dotB]
      rw [dotB_xor_left xs1 xs2 ys (Nat.succ.inj h), Bool.and_xor_distrib_right, bool_xor_4]

theorem dotB_xor_right : ∀ (a b1 b2 : List Bool),
    b1.length = b2.length →
    dotB a (xorB b1 b2) = xor (dotB a b1) (dotB a b2)
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h
  | x :: xs, y1 :: ys1, y2 :: ys2, h => by
      simp only [xorB, dotB]
      rw [dotB_xor_right xs ys1 ys2 (Nat.succ.inj h), Bool.and_xor_distrib_left, bool_xor_4]

theorem dotB_rep_false_left : ∀ (n : Nat) (b : List Bool),
    dotB (List.replicate n false) b = false
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: bs => by
      simp only [List.replicate_succ, dotB, Bool.false_and, Bool.false_xor]
      exact dotB_rep_false_left n bs

theorem dotB_rep_false_right : ∀ (a : List Bool) (n : Nat),
    dotB a (List.replicate n false) = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, n + 1 => by
      simp only [List.replicate_succ, dotB, Bool.and_false, Bool.false_xor]
      exact dotB_rep_false_right as n

def boolsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolsToNat bs

def natToBools : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: natToBools n (m / 2)

theorem natToBools_length : ∀ (n m : Nat), (natToBools n m).length = n
  | 0, _ => rfl
  | n + 1, m => congrArg Nat.succ (natToBools_length n (m / 2))

theorem boolsToNat_lt : ∀ (bs : List Bool), boolsToNat bs < 2 ^ bs.length
  | [] => Nat.zero_lt_one
  | b :: bs => by
      have ih := boolsToNat_lt bs
      simp only [boolsToNat, List.length_cons, Nat.pow_succ]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [Nat.mul_comm 2 (boolsToNat bs)]
        exact Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)
      · simp only [↓reduceIte]
        have h2 : 2 * boolsToNat bs + 2 ≤ 2 * (2 ^ bs.length) := by
          have hle : boolsToNat bs + 1 ≤ 2 ^ bs.length := ih
          have hm : 2 * (boolsToNat bs + 1) ≤ 2 * 2 ^ bs.length := Nat.mul_le_mul_left 2 hle
          simpa [Nat.mul_add] using hm
        have hp : 1 + 2 * boolsToNat bs < 2 * boolsToNat bs + 2 := by
          rw [Nat.add_comm 1 (2 * boolsToNat bs)]
          exact Nat.add_lt_add_left (by decide : 1 < 2) _
        have hlt := Nat.lt_of_lt_of_le hp h2
        simpa [Nat.mul_comm] using hlt

private theorem bit_add_two_div (b : Bool) (y : Nat) :
    ((if b then 1 else 0) + 2 * y) / 2 = y := by
  cases b
  · rw [if_neg Bool.false_ne_true, Nat.zero_add, Nat.mul_comm, Nat.mul_div_left _ (by decide : 0 < 2)]
  · rw [if_pos rfl, Nat.add_comm 1 (2 * y), Nat.mul_add_div (by decide : 0 < 2) y 1]; rfl

theorem natToBools_boolsToNat : ∀ (bs : List Bool),
    natToBools bs.length (boolsToNat bs) = bs
  | [] => rfl
  | b :: bs => by
      simp only [List.length_cons, natToBools, boolsToNat, bit_add_two_div]
      have hhead : (((if b then 1 else 0) + 2 * boolsToNat bs) % 2 == 1) = b := by
        cases b
        · rw [if_neg Bool.false_ne_true, Nat.zero_add, Nat.mul_comm, Nat.mul_mod_left]; rfl
        · rw [if_pos rfl, Nat.add_comm 1 (2 * boolsToNat bs), Nat.mul_add_mod]; rfl
      rw [hhead, natToBools_boolsToNat bs]

theorem boolsToNat_inj : ∀ {b1 b2 : List Bool} {k : Nat},
    b1.length = k → b2.length = k → boolsToNat b1 = boolsToNat b2 → b1 = b2
  | b1, b2, k, h1, h2, heq => by
      have h := congrArg (natToBools k) heq
      rw [← h1, natToBools_boolsToNat b1, h1, ← h2, natToBools_boolsToNat b2] at h
      exact h

def allBoolVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let sub := allBoolVecs n
      (sub.map (false :: ·)) ++ (sub.map (true :: ·))

/-! ## Section 1: Signed Pauli Algebra (`GF(2)` x `Z/4`) & Bell Contraction (`Y^T = -Y`) -/

/-- Signed Pauli operator on `nq` qubits (`x, z : List Bool` of length `nq`, `ph : Fin 4` for `i^ph`). -/
structure SignedPauli where
  nq : Nat
  x : List Bool
  z : List Bool
  ph : Fin 4
  deriving DecidableEq, Repr

def spIdentity (nq : Nat) : SignedPauli :=
  ⟨nq, List.replicate nq false, List.replicate nq false, ⟨0, by decide⟩⟩

def spPauliAt (sp : SignedPauli) (q : Nat) : Nat :=
  (if boolAt sp.x q then 1 else 0) + (if boolAt sp.z q then 2 else 0)

def spSetPauli (sp : SignedPauli) (q p : Nat) : SignedPauli :=
  { sp with
    x := setBoolAt sp.x q ((p &&& 1) == 1),
    z := setBoolAt sp.z q ((p &&& 2) == 2) }

def spFromWords (ws : List Nat) (ph : Fin 4) : SignedPauli :=
  ⟨ws.length, ws.map (fun p => (p &&& 1) == 1), ws.map (fun p => (p &&& 2) == 2), ph⟩

def spCommutesAux : List Bool → List Bool → List Bool → List Bool → Bool → Bool
  | ax :: axs, az :: azs, bx :: bxs, bz :: bzs, par =>
      let hit := (ax && bz) != (az && bx)
      spCommutesAux axs azs bxs bzs (if hit then !par else par)
  | _, _, _, _, par => par

def spCommutes (a b : SignedPauli) : Bool :=
  spCommutesAux a.x a.z b.x b.z true

def spMulAux : List Bool → List Bool → List Bool → List Bool → Nat →
    (List Bool × List Bool × Nat)
  | ax :: axs, az :: azs, bx :: bxs, bz :: bzs, accPh =>
      let cx := xor ax bx
      let cz := xor az bz
      let dph :=
        (if ax && az then 1 else 0) +
        (if bx && bz then 1 else 0) +
        (if az && bx then 2 else 0) +
        (if cx && cz then 3 else 0)
      let (rxs, rzs, ph') := spMulAux axs azs bxs bzs (accPh + dph)
      (cx :: rxs, cz :: rzs, ph')
  | [], [], [], [], accPh => ([], [], accPh)
  | axs, azs, [], [], accPh => (axs, azs, accPh)
  | [], [], bxs, bzs, accPh => (bxs, bzs, accPh)
  | _, _, _, _, accPh => ([], [], accPh)

def spMul (a b : SignedPauli) : SignedPauli :=
  let (cx, cz, accPh) := spMulAux a.x a.z b.x b.z (a.ph.val + b.ph.val)
  let ph := accPh % 4
  ⟨max a.nq b.nq, cx, cz, ⟨ph, Nat.mod_lt _ (by decide)⟩⟩

def spDropPair (qa qb : Nat) (sp : SignedPauli) : SignedPauli :=
  let hi := max qa qb
  let lo := min qa qb
  ⟨sp.nq - 2, dropAt lo (dropAt hi sp.x), dropAt lo (dropAt hi sp.z), sp.ph⟩

def isIdPerm : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => i == x && isIdPerm (i + 1) xs

def spRemap (order : List Nat) (sp : SignedPauli) : SignedPauli :=
  if sp.x.length == sp.nq && sp.z.length == sp.nq && order.length == sp.nq && isIdPerm 0 order then sp
  else ⟨order.length, order.map (boolAt sp.x), order.map (boolAt sp.z), sp.ph⟩

/-- Explicit 2x2 matrix over `Z[i]` checking all 16 single-qubit Pauli products mod 4. -/
abbrev ZGauss := Int × Int
abbrev Mat2G := (ZGauss × ZGauss) × (ZGauss × ZGauss)

def gMul (a b : ZGauss) : ZGauss := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gAdd (a b : ZGauss) : ZGauss := (a.1 + b.1, a.2 + b.2)

def pauliMat2G : Nat → Mat2G
  | 0 => (((1, 0), (0, 0)), ((0, 0), (1, 0)))
  | 1 => (((0, 0), (1, 0)), ((1, 0), (0, 0)))
  | 2 => (((1, 0), (0, 0)), ((0, 0), (-1, 0)))
  | _ => (((0, 0), (0, -1)), ((0, 1), (0, 0)))

def mat2GMul (a b : Mat2G) : Mat2G :=
  ( (gAdd (gMul a.1.1 b.1.1) (gMul a.1.2 b.2.1), gAdd (gMul a.1.1 b.1.2) (gMul a.1.2 b.2.2)),
    (gAdd (gMul a.2.1 b.1.1) (gMul a.2.2 b.2.1), gAdd (gMul a.2.1 b.1.2) (gMul a.2.2 b.2.2)) )

def phaseToG : Fin 4 → ZGauss
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)

def scaleMat2G (s : ZGauss) (m : Mat2G) : Mat2G :=
  ((gMul s m.1.1, gMul s m.1.2), (gMul s m.2.1, gMul s m.2.2))

theorem pauli_mul_matches_2x2_matrices :
    ((List.range 4).all fun p1 =>
      (List.range 4).all fun p2 =>
        let prod := spMul (spFromWords [p1] ⟨0, by decide⟩) (spFromWords [p2] ⟨0, by decide⟩)
        mat2GMul (pauliMat2G p1) (pauliMat2G p2) ==
          scaleMat2G (phaseToG prod.ph) (pauliMat2G (spPauliAt prod 0))) = true := by
  decide

/-! ### Fast `List Bool` GF(2) Echelon & Full RREF with mask companions -/

def interleaveB : List Bool → List Bool → List Bool
  | x :: xs, z :: zs => x :: z :: interleaveB xs zs
  | _, _ => []

def spEncodeInterleaved (sp : SignedPauli) : List Bool :=
  interleaveB sp.x sp.z

def echelonInsertB : List (Nat × List Bool × List Bool) → List Bool → List Bool →
    List (Nat × List Bool × List Bool)
  | [], r, m =>
      match firstTrueIdx 0 r with
      | none => []
      | some pc => [(pc, r, m)]
  | (pc, br, bm) :: rest, r, m =>
      if boolAt r pc then
        (pc, br, bm) :: echelonInsertB rest (xorB r br) (xorB m bm)
      else
        (pc, br, bm) :: echelonInsertB rest r m

def unitBoolVec (len idx : Nat) : List Bool :=
  setBoolAt (List.replicate len false) idx true

def rrefFwdB (rows : List (List Bool)) : List (Nat × List Bool × List Bool) :=
  let nRows := rows.length
  (listEnum rows).foldl (fun acc (i, r) => echelonInsertB acc r (unitBoolVec nRows i)) []

def xorBOpt : List Bool → List Bool → List Bool
  | a :: as, b :: bs => xor a b :: xorBOpt as bs
  | xs, _ => xs

def stripPivotTail (piv : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: rest => stripPivotTail piv rest
  | (b :: bs) :: rest =>
      let r' := if b then xorBOpt bs piv else bs
      if r'.any (· == true) then r' :: stripPivotTail piv rest
      else stripPivotTail piv rest

def splitFirstColStep : List (List Bool) → List (List Bool) → Bool × List (List Bool)
  | [], acc => (false, acc)
  | [] :: rest, acc => splitFirstColStep rest acc
  | (b :: bs) :: rest, acc =>
      if b then (true, acc ++ stripPivotTail bs rest)
      else
        let acc' := if bs.any (· == true) then bs :: acc else acc
        splitFirstColStep rest acc'

def rankDropBAux : Nat → List (List Bool) → Nat → Nat
  | 0, _, rk => rk
  | _, [], rk => rk
  | fuel + 1, rows, rk =>
      let (found, next) := splitFirstColStep rows []
      rankDropBAux fuel next (if found then rk + 1 else rk)

def reduceStep (pm b cur : Nat) : Nat :=
  if cur == 0 then 0 else if (cur &&& pm) != 0 then cur ^^^ b else cur

def reduceNat (basis : List (Nat × Nat)) (r : Nat) : Nat :=
  basis.foldr (fun (pm, b) cur => reduceStep pm b cur) r

def insertPivotNat (basis : List (Nat × Nat)) (r : Nat) : List (Nat × Nat) :=
  if r == 0 then basis
  else
    let rRed := reduceNat basis r
    if rRed == 0 then basis else (rRed ^^^ (rRed &&& (rRed - 1)), rRed) :: basis

def gf2RankNat (rows : List Nat) : Nat :=
  (rows.foldl insertPivotNat []).length

private def packBoolRow : List Bool → Nat
  | [] => 0
  | b :: bs => (packBoolRow bs <<< 1) ||| (if b then 1 else 0)

def gf2RankB (rows : List (List Bool)) : Nat :=
  gf2RankNat (rows.map packBoolRow)

def splitFirstColB (col : Nat) : List (List Bool × List Bool) →
    Option ((List Bool × List Bool) × List (List Bool × List Bool))
  | [] => none
  | row :: rest =>
      if boolAt row.1 col then some (row, rest)
      else match splitFirstColB col rest with
        | none => none
        | some (p, rs) => some (p, row :: rs)

def rrefFullBAux (col : Nat) : Nat → List (List Bool × List Bool) →
    List (Nat × List Bool × List Bool) → List (Nat × List Bool × List Bool)
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, mat, acc =>
      match splitFirstColB col mat with
      | none => rrefFullBAux (col + 1) fuel mat acc
      | some (piv, rest) =>
          let rest' := rest.filterMap fun (r, m) =>
            let r1 := if boolAt r col then xorB r piv.1 else r
            if !(r1.any (· == true)) then none
            else
              let m1 := if boolAt r col then xorB m piv.2 else m
              some (r1, m1)
          let acc' := acc.map fun (pc, r, m) =>
            if boolAt r col then (pc, xorB r piv.1, xorB m piv.2) else (pc, r, m)
          rrefFullBAux (col + 1) fuel rest' ((col, piv.1, piv.2) :: acc')

def rrefFullB (nCols : Nat) (rows : List (List Bool)) : List (Nat × List Bool × List Bool) :=
  let nRows := rows.length
  let init := (listEnum rows).filterMap fun (i, r) =>
    if r.any (· == true) then some (r, unitBoolVec nRows i) else none
  rrefFullBAux 0 nCols init []

def composeSpByBools (gens : List SignedPauli) (nq : Nat) (mask : List Bool) : SignedPauli :=
  let rec go : List SignedPauli → List Bool → SignedPauli → SignedPauli
    | [], _, acc => acc
    | _, [], acc => acc
    | g :: gs, m :: ms, acc =>
        let acc' := if m then spMul acc g else acc
        go gs ms acc'
  go gens mask (spIdentity nq)

def reduceAgainstBasisB (basis : List (Nat × List Bool × List Bool))
    (mWidth : Nat) (tVec : List Bool) : List Bool × List Bool :=
  basis.foldl
    (fun (r, acc) (pc, brow, bmask) =>
      if boolAt r pc then (xorB r brow, xorB acc bmask) else (r, acc))
    (tVec, List.replicate mWidth false)

def spMulAuxFast : List Bool → List Bool → List Bool → List Bool → Nat →
    (List Bool × List Bool × Nat)
  | ax :: axs, az :: azs, bx :: bxs, bz :: bzs, accPh =>
      if !bx && !bz then
        let (rxs, rzs, ph') := spMulAuxFast axs azs bxs bzs accPh
        (ax :: rxs, az :: rzs, ph')
      else if !ax && !az then
        let (rxs, rzs, ph') := spMulAuxFast axs azs bxs bzs accPh
        (bx :: rxs, bz :: rzs, ph')
      else
        let cx := xor ax bx
        let cz := xor az bz
        let dph :=
          (if ax && az then 1 else 0) +
          (if bx && bz then 1 else 0) +
          (if az && bx then 2 else 0) +
          (if cx && cz then 3 else 0)
        let (rxs, rzs, ph') := spMulAuxFast axs azs bxs bzs (accPh + dph)
        (cx :: rxs, cz :: rzs, ph')
  | [], [], [], [], accPh => ([], [], accPh)
  | axs, azs, [], [], accPh => (axs, azs, accPh)
  | [], [], bxs, bzs, accPh => (bxs, bzs, accPh)
  | _, _, _, _, accPh => ([], [], accPh)

def spMulFast (a b : SignedPauli) : SignedPauli :=
  let (cx, cz, accPh) := spMulAuxFast a.x a.z b.x b.z (a.ph.val + b.ph.val)
  let ph := accPh % 4
  ⟨max a.nq b.nq, cx, cz, ⟨ph, Nat.mod_lt _ (by decide)⟩⟩

def composeSpByBoolsFast (gens : List SignedPauli) (nq : Nat) (mask : List Bool) : SignedPauli :=
  let rec go : List SignedPauli → List Bool → SignedPauli → SignedPauli
    | [], _, acc => acc
    | _, [], acc => acc
    | g :: gs, m :: ms, acc =>
        let acc' := if m then spMulFast acc g else acc
        go gs ms acc'
  go gens mask (spIdentity nq)

def spFirstXZ : Nat → List Bool → List Bool → Option (Nat × Bool)
  | q, x :: xs, z :: zs =>
      if x then some (q, false)
      else if z then some (q, true)
      else spFirstXZ (q + 1) xs zs
  | _, _, _ => none

def spTestXZ (q : Nat) (isZ : Bool) (sp : SignedPauli) : Bool :=
  if isZ then boolAt sp.z q else boolAt sp.x q

def spInsertBasis (basis : List (Nat × Bool × SignedPauli)) (g : SignedPauli) :
    List (Nat × Bool × SignedPauli) :=
  let cur := basis.foldl
    (fun acc (q, isZ, bsp) => if spTestXZ q isZ acc then spMulFast acc bsp else acc)
    g
  match spFirstXZ 0 cur.x cur.z with
  | none => basis
  | some (q, isZ) => basis ++ [(q, isZ, cur)]

def spBuildBasis (gens : List SignedPauli) : List (Nat × Bool × SignedPauli) :=
  gens.foldl spInsertBasis []

def spContainsFast (basis : List (Nat × Bool × SignedPauli)) (target : SignedPauli) : Bool :=
  let rem := basis.foldl
    (fun acc (q, isZ, bsp) => if spTestXZ q isZ acc then spMulFast acc bsp else acc)
    target
  !(rem.x.any (· == true)) && !(rem.z.any (· == true)) && (rem.ph.val == 0)

def solveUnsignedSignedB (gens : List SignedPauli) (target : SignedPauli) : Option SignedPauli :=
  let basis := rrefFwdB (gens.map spEncodeInterleaved)
  let (rem, mask) := reduceAgainstBasisB basis gens.length (spEncodeInterleaved target)
  if rem.any (· == true) then none else some (composeSpByBoolsFast gens target.nq mask)

def signedGroupContainsWithBasis (gens : List SignedPauli)
    (basis : List (Nat × List Bool × List Bool)) (target : SignedPauli) : Bool :=
  let (rem, mask) := reduceAgainstBasisB basis gens.length (spEncodeInterleaved target)
  if rem.any (· == true) then false
  else (composeSpByBoolsFast gens target.nq mask).ph == target.ph

def signedGroupContains (gens : List SignedPauli) (target : SignedPauli) : Bool :=
  match solveUnsignedSignedB gens target with
  | none => false
  | some prod => prod.ph == target.ph

/-- Bell contraction `⟨Phi+|_{qa, qb}` using `O(1)` wire anti-commutation tests, `O(nq)` clearing
without redundant `spMulFast`, and checking `Y^T = -Y` (`applyYT = true`). -/
def contractBellFast (applyYT : Bool) (qa qb : Nat) (gens : List SignedPauli) :
    Option (List SignedPauli) :=
  if qa == qb then none
  else match gens with
    | [] => none
    | g0 :: _ =>
        let nq := g0.nq
        if qa >= nq || qb >= nq || gens.length != nq then none
        else
          let bx := spSetPauli (spSetPauli (spIdentity nq) qa 1) qb 1
          let bz := spSetPauli (spSetPauli (spIdentity nq) qa 2) qb 2
          let imposeFast (cur : List SignedPauli) (isZProj : Bool) (proj : SignedPauli) :
              Option (List SignedPauli) :=
            let anti (g : SignedPauli) : Bool :=
              if isZProj then (boolAt g.x qa) != (boolAt g.x qb)
              else (boolAt g.z qa) != (boolAt g.z qb)
            match cur.find? anti with
            | some piv =>
                let mutIdx := cur.findIdx anti
                let rec upd (i : Nat) : List SignedPauli → List SignedPauli
                  | [] => []
                  | g :: gs =>
                      let g' :=
                        if i == mutIdx then proj
                        else if anti g then spMulFast g piv
                        else g
                      g' :: upd (i + 1) gs
                some (upd 0 cur)
            | none =>
                let basis := rrefFwdB (cur.map spEncodeInterleaved)
                let (rem, mask) := reduceAgainstBasisB basis cur.length (spEncodeInterleaved proj)
                if rem.any (· == true) then none
                else
                  let prod := composeSpByBoolsFast cur nq mask
                  if prod.ph != ⟨0, by decide⟩ then none
                  else
                    let repIdx := ((listEnum cur).find?
                      (fun (idx, g) => boolAt mask idx && g != bx)).map Prod.fst |>.getD 0
                    some ((listEnum cur).map fun (idx, g) => if idx == repIdx then proj else g)
          match imposeFast gens false bx with
          | none => none
          | some cur1 =>
              match imposeFast cur1 true bz with
              | none => none
              | some cur2 =>
                  let remaining := cur2.filter (fun g => g != bx && g != bz)
                  if remaining.length != nq - 2 then none
                  else
                    let cleared := remaining.map fun g =>
                      let ph' :=
                        if applyYT && boolAt g.x qa && boolAt g.z qa then
                          ⟨(g.ph.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
                        else g.ph
                      spDropPair qa qb ⟨g.nq, g.x, g.z, ph'⟩
                    some cleared

def tensorProdGens (left right : List SignedPauli) : List SignedPauli :=
  match left, right with
  | [], _ => right
  | _, [] => left
  | l0 :: _, r0 :: _ =>
      let nl := l0.nq
      let nr := r0.nq
      let nt := nl + nr
      let fx := List.replicate nl false
      let rx := List.replicate nr false
      (left.map fun g => ⟨nt, g.x ++ rx, g.z ++ rx, g.ph⟩) ++
      (right.map fun g => ⟨nt, fx ++ g.x, fx ++ g.z, g.ph⟩)

/-- Five `[[5,1,3]]` generators of one pentagon with bulk leg in `|0_L⟩`. -/
def pentagonSigned5 : List SignedPauli :=
  [ spFromWords [1, 2, 2, 1, 0] ⟨0, by decide⟩,
    spFromWords [0, 1, 2, 2, 1] ⟨0, by decide⟩,
    spFromWords [1, 0, 1, 2, 2] ⟨0, by decide⟩,
    spFromWords [2, 1, 0, 1, 2] ⟨0, by decide⟩,
    spFromWords [2, 2, 2, 2, 2] ⟨0, by decide⟩ ]

def encodeLocalFast (k : Nat) (pat : List (Nat × Nat)) : SignedPauli :=
  let pre := List.replicate (4 * k) false
  let post := List.replicate (4 * (4 - k)) false
  ⟨20, pre ++ (pat.map fun (x, _) => x == 1) ++ post,
       pre ++ (pat.map fun (_, z) => z == 1) ++ post, ⟨0, by decide⟩⟩

def encodeCentralFast (cpat : List (Nat × Nat)) : SignedPauli :=
  let (xs, zs) := (List.range 5).foldl
    (fun (accX, accZ) k =>
      let (cx, cz) := cpat.getD k (0, 0)
      let x1 := if cx == 1 then xorB accX (encodeLocalFast k pushXBlock).x else accX
      let z1 := if cx == 1 then xorB accZ (encodeLocalFast k pushXBlock).z else accZ
      let x2 := if cz == 1 then xorB x1 (encodeLocalFast k pushZBlock).x else x1
      let z2 := if cz == 1 then xorB z1 (encodeLocalFast k pushZBlock).z else z1
      (x2, z2))
    (List.replicate 20 false, List.replicate 20 false)
  ⟨20, xs, zs, ⟨0, by decide⟩⟩

/-- Canonical 20 signed generators matching `HappyMincut.boundaryGens20`, with `phase = 2` (`-1`)
on each third local generator (`g4 * ZZZZZ = - I Y Z Y I`). -/
def canonicalSignedGens20 : List SignedPauli :=
  ((List.range 5).flatMap fun k =>
    (listEnum localBlock3).map fun (j, pat) =>
      let sp := encodeLocalFast k pat
      let ph : Fin 4 := if j == 2 then ⟨2, by decide⟩ else ⟨0, by decide⟩
      ⟨20, sp.x, sp.z, ph⟩) ++
  (centralGens5.map encodeCentralFast)

def xzBoolsToNat40 : List Bool → List Bool → Nat
  | x :: xs, z :: zs => (if x then 1 else 0) + 2 * ((if z then 1 else 0) + 2 * xzBoolsToNat40 xs zs)
  | _, _ => 0

def unpackSP (nq : Nat) (t : Nat × Nat × Nat) : SignedPauli :=
  ⟨nq, natToBools nq t.1, natToBools nq t.2.1, ⟨t.2.2 % 4, Nat.mod_lt _ (by decide)⟩⟩

def canGensNat20 : List (Nat × Nat × Nat) :=
  [(9,6,0), (6,15,0), (5,7,2), (144,96,0), (96,240,0), (80,112,2), (2304,1536,0), (1536,3840,0), (1280,1792,2), (36864,24576,0), (24576,61440,0), (20480,28672,2), (589824,393216,0), (393216,983040,0), (327680,458752,2), (17748,14467,0), (283968,231472,0), (349188,557827,0), (344133,536632,0), (349525,559240,0)]

private abbrev T : Bool := true
private abbrev F : Bool := false

def canGensLit20 : List SignedPauli :=
  [ ⟨20, [T,F,F,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], [F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], [T,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [T,F,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], [T,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨2, by decide⟩⟩,
    ⟨20, [F,F,F,F,T,F,F,T,F,F,F,F,F,F,F,F,F,F,F,F], [F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F], [F,F,F,F,T,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,T,F,T,F,F,F,F,F,F,F,F,F,F,F,F,F], [F,F,F,F,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨2, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,T,F,F,T,F,F,F,F,F,F,F,F], [F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F], [F,F,F,F,F,F,F,F,T,T,T,T,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,T,F,T,F,F,F,F,F,F,F,F,F], [F,F,F,F,F,F,F,F,T,T,T,F,F,F,F,F,F,F,F,F], ⟨2, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,T,F,F,T,F,F,F,F], [F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F], [F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,T,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,T,F,T,F,F,F,F,F], [F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,F,F,F,F,F], ⟨2, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,F,F,T], [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F], [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,T], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,F,T,F], [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,F], ⟨2, by decide⟩⟩,
    ⟨20, [F,F,T,F,T,F,T,F,T,F,T,F,F,F,T,F,F,F,F,F], [T,T,F,F,F,F,F,T,F,F,F,T,T,T,F,F,F,F,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,F,F,F,F,T,F,T,F,T,F,T,F,T,F,F,F,T,F], [F,F,F,F,T,T,F,F,F,F,F,T,F,F,F,T,T,T,F,F], ⟨0, by decide⟩⟩,
    ⟨20, [F,F,T,F,F,F,F,F,F,F,T,F,T,F,T,F,T,F,T,F], [T,T,F,F,F,F,F,F,T,T,F,F,F,F,F,T,F,F,F,T], ⟨0, by decide⟩⟩,
    ⟨20, [T,F,T,F,F,F,T,F,F,F,F,F,F,F,T,F,T,F,T,F], [F,F,F,T,T,T,F,F,F,F,F,F,T,T,F,F,F,F,F,T], ⟨0, by decide⟩⟩,
    ⟨20, [T,F,T,F,T,F,T,F,T,F,T,F,T,F,T,F,T,F,T,F], [F,F,F,T,F,F,F,T,F,F,F,T,F,F,F,T,F,F,F,T], ⟨0, by decide⟩⟩ ]

theorem canonicalSignedGens20_eq_lit :
    canonicalSignedGens20 = canGensLit20 := by
  decide

theorem canonicalSignedGens20_matches_boundaryGens20 :
    canGensLit20.map (fun sp => xzBoolsToNat40 sp.x sp.z) = boundaryGens20 := by
  decide

/-- Incremental sewing of the 6-pentagon HaPPY patch (central contracted with each outer
pentagon immediately on attachment). -/
def sewFullHappyPatch (applyYT : Bool) : Option (List SignedPauli) :=
  let step (st : Option (List SignedPauli × List Nat)) (k : Nat) :
      Option (List SignedPauli × List Nat) :=
    match st with
    | none => none
    | some (gens, labels) =>
        let gs1 := tensorProdGens gens pentagonSigned5
        let ls1 := labels ++ [100 + k] ++ (List.range 4).map (fun j => 200 + 4 * k + j)
        match ls1.findIdx? (· == k), ls1.findIdx? (· == 100 + k) with
        | some qa, some qb =>
            match contractBellFast applyYT qa qb gs1 with
            | none => none
            | some gs2 =>
                let ls2 := ((listEnum ls1).filter (fun (i, _) => i != qa && i != qb)).map Prod.snd
                some (gs2, ls2)
        | _, _ => none
  match (List.range 5).foldl step (some (pentagonSigned5, List.range 5)) with
  | some (gens, _) => some gens
  | none => none

def allUpperCommutes (gs : List SignedPauli) : Bool :=
  let rec go : List SignedPauli → Bool
    | [] => true
    | g :: rest => rest.all (spCommutes g) && go rest
  go gs

def pop4 (n : Nat) : Nat :=
  (0x4332322132212110 >>> ((n &&& 15) <<< 2)) &&& 7

def pop5 (m : Nat) : Nat :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 1)

def pop20 (m : Nat) : Nat :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15) +
  pop4 ((m >>> 12) &&& 15) + pop4 ((m >>> 16) &&& 15)

def pop24 (m : Nat) : Nat :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15) +
  pop4 ((m >>> 12) &&& 15) + pop4 ((m >>> 16) &&& 15) + pop4 ((m >>> 20) &&& 15)

def firstBit40Fast (x : Nat) : Nat :=
  if x == 0 then 0
  else
    let (x, b) := if (x &&& 1048575) == 0 then (x >>> 20, 20) else (x, 0)
    let (x, b) := if (x &&& 1023) == 0 then (x >>> 10, b + 10) else (x, b)
    let (x, b) := if (x &&& 31) == 0 then (x >>> 5, b + 5) else (x, b)
    let (x, b) := if (x &&& 7) == 0 then (x >>> 3, b + 3) else (x, b)
    let (x, b) := if (x &&& 3) == 0 then (x >>> 2, b + 2) else (x, b)
    if (x &&& 1) == 0 then b + 1 else b

private theorem firstBit40Fast_ok :
    ((List.range 40).all fun b => firstBit40Fast (1 <<< b) == b) = true := by
  decide

private def nzPop24 (w : Nat) : Nat :=
  if w == 0 then 0 else pop24 w

private theorem nzPop24_eq (w : Nat) : nzPop24 w = pop24 w := by
  cases hw : (w == 0)
  · dsimp only [nzPop24]; rw [hw]; rfl
  · have hz : w = 0 := beq_iff_eq.mp hw
    dsimp only [nzPop24]; rw [hw, hz]; rfl

private def nzPop20 (w : Nat) : Nat :=
  if w == 0 then 0 else pop20 w

private theorem nzPop20_eq (w : Nat) : nzPop20 w = pop20 w := by
  cases hw : (w == 0)
  · dsimp only [nzPop20]; rw [hw]; rfl
  · have hz : w = 0 := beq_iff_eq.mp hw
    dsimp only [nzPop20]; rw [hw, hz]; rfl

def spnMul (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let cx := a.1 ^^^ b.1
  let cz := a.2.1 ^^^ b.2.1
  let dph :=
    nzPop24 (a.1 &&& a.2.1) +
    nzPop24 (b.1 &&& b.2.1) +
    2 * nzPop24 (a.2.1 &&& b.1) +
    3 * nzPop24 (cx &&& cz)
  (cx, cz, (a.2.2 + b.2.2 + dph) % 4)

private def spnMul20 (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let cx := a.1 ^^^ b.1
  let cz := a.2.1 ^^^ b.2.1
  let dph :=
    nzPop20 (a.1 &&& a.2.1) +
    nzPop20 (b.1 &&& b.2.1) +
    2 * nzPop20 (a.2.1 &&& b.1) +
    3 * nzPop20 (cx &&& cz)
  (cx, cz, (a.2.2 + b.2.2 + dph) % 4)

def spnBit (x q : Nat) : Bool := ((x >>> q) &&& 1) == 1

def spnAntiBit (qa : Nat) (isZ : Bool) (g : Nat × Nat × Nat) : Bool :=
  spnBit (if isZ then g.1 else g.2.1) qa

def dropBit (idx x : Nat) : Nat :=
  (x &&& ((1 <<< idx) - 1)) ||| ((x >>> (idx + 1)) <<< idx)

def spnDropPair (qa qb : Nat) (g : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let hi := max qa qb
  let lo := min qa qb
  (dropBit lo (dropBit hi g.1), dropBit lo (dropBit hi g.2.1), g.2.2)

def spnContractBell (applyYT : Bool) (qa qb nq : Nat) (gens : List (Nat × Nat × Nat)) :
    Option (List (Nat × Nat × Nat)) :=
  if qa == qb || qa >= nq || qb >= nq || gens.length != nq then none
  else
    let qaMask := 1 <<< qa
    let abMask := qaMask ||| (1 <<< qb)
    let bx : Nat × Nat × Nat := (abMask, 0, 0)
    let bz : Nat × Nat × Nat := (0, abMask, 0)
    let impose (cur : List (Nat × Nat × Nat)) (isZ : Bool) (proj : Nat × Nat × Nat) :
        Option (List (Nat × Nat × Nat)) :=
      let anti (g : Nat × Nat × Nat) : Bool :=
        let v := (if isZ then g.1 else g.2.1) &&& abMask
        v != 0 && v != abMask
      let rec findAnti (i : Nat) : List (Nat × Nat × Nat) → Option (Nat × (Nat × Nat × Nat))
        | [] => none
        | g :: gs => if anti g then some (i, g) else findAnti (i + 1) gs
      match findAnti 0 cur with
      | some (mutIdx, piv) =>
          let rec upd (i : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
            | [] => []
            | g :: gs =>
                (if i == mutIdx then proj else if anti g then (if nq ≤ 20 then spnMul20 g piv else spnMul g piv) else g) :: upd (i + 1) gs
          some (upd 0 cur)
      | none => none
    match impose gens false bx with
    | none => none
    | some cur1 =>
        match impose cur1 true bz with
        | none => none
        | some cur2 =>
            let rem := cur2.filter (fun g => g != bx && g != bz)
            if rem.length != nq - 2 then none
            else
              let hi := max qa qb
              let lo := min qa qb
              let hiMask := (1 <<< hi) - 1
              let loMask := (1 <<< lo) - 1
              let drop2 (x : Nat) : Nat :=
                let x1 := (x &&& hiMask) ||| ((x >>> (hi + 1)) <<< hi)
                (x1 &&& loMask) ||| ((x1 >>> (lo + 1)) <<< lo)
              some (rem.map fun g =>
                let ph' := if applyYT && (g.1 &&& qaMask) != 0 && (g.2.1 &&& qaMask) != 0 then (g.2.2 + 2) % 4 else g.2.2
                (drop2 g.1, drop2 g.2.1, ph'))

def spnTensorProd (nl : Nat) (left right : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  if left.isEmpty then right
  else if right.isEmpty then left
  else left ++ right.map (fun g => (g.1 <<< nl, g.2.1 <<< nl, g.2.2))

def remapPairs (order : List Nat) : List (Nat × Nat) :=
  let rec go (idx : Nat) : List Nat → List (Nat × Nat)
    | [] => []
    | q :: qs => (1 <<< q, 1 <<< idx) :: go (idx + 1) qs
  go 0 order

private def remapBits (pairs : List (Nat × Nat)) (w : Nat) : Nat :=
  if w == 0 then 0
  else
    let rec go : List (Nat × Nat) → Nat → Nat → Nat
      | [], _, acc => acc
      | _, 0, acc => acc
      | (qm, im) :: rest, rem, acc =>
          if (rem &&& qm) != 0 then go rest (rem ^^^ qm) (acc ||| im)
          else go rest rem acc
    go pairs w 0

def spnRemapMasks (pairs : List (Nat × Nat)) (g : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (remapBits pairs g.1, remapBits pairs g.2.1, g.2.2)

def spnRemap (order : List Nat) (g : Nat × Nat × Nat) : Nat × Nat × Nat :=
  spnRemapMasks (remapPairs order) g

def pent5Nat : List (Nat × Nat × Nat) := [(9, 6, 0), (18, 12, 0), (5, 24, 0), (10, 17, 0), (0, 31, 0)]
def bellNat : List (Nat × Nat × Nat) := [(3, 0, 0), (0, 3, 0)]

def spnTestXZ (q : Nat) (isZ : Bool) (g : Nat × Nat × Nat) : Bool :=
  (((if isZ then g.2.1 else g.1) >>> q) &&& 1) == 1

def spnFirstXZ (x z : Nat) : Option (Nat × Bool) :=
  let rec go : Nat → Nat → Nat → Nat → Option (Nat × Bool)
    | 0, _, _, _ => none
    | rem + 1, q, rx, rz =>
        if rx == 0 && rz == 0 then none
        else if rx % 2 == 1 then some (q, false)
        else if rz % 2 == 1 then some (q, true)
        else go rem (q + 1) (rx / 2) (rz / 2)
  go 20 0 x z

def spnInsertBasis20 (basis : List (Nat × Bool × Nat × Nat × Nat)) (g : Nat × Nat × Nat) :
    List (Nat × Bool × Nat × Nat × Nat) :=
  let cur := basis.foldl
    (fun acc (q, isZ, bg) => if spnTestXZ q isZ acc then spnMul acc bg else acc)
    g
  match spnFirstXZ cur.1 cur.2.1 with
  | none => basis
  | some (q, isZ) => basis ++ [(q, isZ, cur)]

def spnBuildBasis20 (gens : List (Nat × Nat × Nat)) : List (Nat × Bool × Nat × Nat × Nat) :=
  gens.foldl spnInsertBasis20 []

def spnContainsFast (basis : List (Nat × Bool × Nat × Nat × Nat)) (target : Nat × Nat × Nat) : Bool :=
  let rem := basis.foldl
    (fun acc (q, isZ, bg) => if spnTestXZ q isZ acc then spnMul acc bg else acc)
    target
  rem.1 == 0 && rem.2.1 == 0 && rem.2.2 % 4 == 0

def canBasisNat20 : List (Nat × Bool × Nat × Nat × Nat) :=
  [ (0, false, (9, 6, 0)), (0, true, (6, 15, 0)), (1, false, (10, 14, 2)),
    (4, false, (144, 96, 0)), (4, true, (96, 240, 0)), (5, false, (160, 224, 2)),
    (8, false, (2304, 1536, 0)), (8, true, (1536, 3840, 0)), (9, false, (2560, 3584, 2)),
    (12, false, (36864, 24576, 0)), (12, true, (24576, 61440, 0)), (13, false, (40960, 57344, 2)),
    (16, false, (589824, 393216, 0)), (16, true, (393216, 983040, 0)), (17, false, (655360, 917504, 2)),
    (1, true, (36040, 12002, 0)), (5, true, (576640, 192032, 0)), (6, false, (297024, 795328, 0)),
    (2, false, (558084, 142348, 0)), (10, false, (312320, 846848, 2)) ]

def unpackBasis20 (bs : List (Nat × Bool × Nat × Nat × Nat)) : List (Nat × Bool × SignedPauli) :=
  bs.map fun (q, isZ, t) => (q, isZ, unpackSP 20 t)

def basisBounds20 (bs : List (Nat × Bool × Nat × Nat × Nat)) : Prop :=
  ∀ p ∈ bs, p.1 < 20 ∧ p.2.2.1 < 1048576 ∧ p.2.2.2.1 < 1048576

private theorem nat_div2_lt {m k : Nat} (hm : m < 2 * k) : m / 2 < k := by
  cases h : decide (m / 2 < k) with
  | true => exact of_decide_eq_true h
  | false =>
      have hge : k ≤ m / 2 := Nat.le_of_not_lt (of_decide_eq_false h)
      have h2 : 2 * k ≤ m := by
        calc 2 * k ≤ 2 * (m / 2) := Nat.mul_le_mul_left 2 hge
          _ ≤ 2 * (m / 2) + m % 2 := Nat.le_add_right _ _
          _ = m := Nat.div_add_mod m 2
      exact False.elim (Nat.not_lt_of_ge h2 hm)

private theorem natToBools_zero (n : Nat) : natToBools n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [natToBools, List.replicate]; exact congrArg (false :: ·) ih

private theorem testBit_zero_eq (n : Nat) : (n % 2 == 1) = n.testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]

private theorem bit0_shiftRight_eq (x j : Nat) : (((x >>> j) &&& 1) == 1) = x.testBit j := by
  have ha : (x >>> j) &&& 1 = (x >>> j) % 2 := (Nat.and_comm (x >>> j) 1).trans (Nat.one_and_eq_mod_two _)
  rw [Nat.testBit, Nat.one_and_eq_mod_two, ha]
  have hlt : (x >>> j) % 2 < 2 := Nat.mod_lt _ (by decide)
  match hm : (x >>> j) % 2 with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => exact False.elim (Nat.not_le_of_lt hlt (by omega))

private theorem mod2_beq1_xor (a b : Nat) :
    ((a ^^^ b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  rw [testBit_zero_eq (a ^^^ b), testBit_zero_eq a, testBit_zero_eq b, Nat.testBit_xor]

private theorem natToBools_xor (n a b : Nat) :
    natToBools n (a ^^^ b) = xorB (natToBools n a) (natToBools n b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
      dsimp only [natToBools, xorB]
      rw [mod2_beq1_xor, Nat.xor_div_two]
      exact congrArg (xor (a % 2 == 1) (b % 2 == 1) :: ·) (ih (a / 2) (b / 2))

private theorem and_mod_two_pow (k a b : Nat) : (a &&& b) % 2 ^ k = (a % 2 ^ k) &&& (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

private theorem and_div_two_pow (k a b : Nat) : (a &&& b) / 2 ^ k = (a / 2 ^ k) &&& (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]

private theorem testBit_15 (i : Nat) : Nat.testBit 15 i = decide (i < 4) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 =>
      have hlt : 15 < 2 ^ (k + 4) := by
        have h4 : 2 ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left 4 k)
        have h16 : (16 : Nat) = 2 ^ 4 := rfl
        omega
      have hf : Nat.testBit 15 (k + 4) = false := Nat.testBit_lt_two_pow hlt
      have hd : decide (k + 4 < 4) = false := decide_eq_false (by omega)
      rw [hf, hd]

private theorem mod16_eq_and15 (x : Nat) : x &&& 15 = x % 16 := by
  apply Nat.eq_of_testBit_eq; intro i
  have h16 : (16 : Nat) = 2 ^ 4 := rfl
  rw [Nat.testBit_and, testBit_15, h16, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4 <;> simp [hi]

private theorem natToBools_4_split (k m : Nat) :
    natToBools (k + 4) m = natToBools 4 (m % 16) ++ natToBools k (m / 16) := by
  have h0 : (m % 16) % 2 = m % 2 := by omega
  have h1 : (m % 16) / 2 % 2 = m / 2 % 2 := by omega
  have h2 : (m % 16) / 2 / 2 % 2 = m / 2 / 2 % 2 := by omega
  have h3 : (m % 16) / 2 / 2 / 2 % 2 = m / 2 / 2 / 2 % 2 := by omega
  have hd : m / 2 / 2 / 2 / 2 = m / 16 := by omega
  dsimp only [natToBools]; rw [h0, h1, h2, h3, hd]; rfl

private theorem xor_mod2_eq_add_mod2 (a b : Nat) :
    xor (a % 2 == 1) (b % 2 == 1) = ((a + b) % 2 == 1) := by
  have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
  have h0 : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  rw [h0]
  match hm1 : a % 2, hm2 : b % 2 with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | k + 2, _ => exact False.elim (Nat.not_le_of_lt ha (by omega))
  | _, k + 2 => exact False.elim (Nat.not_le_of_lt hb (by omega))

def popBoolList : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + popBoolList xs
  | false :: xs => popBoolList xs

private theorem popBoolList_cons (b : Bool) (xs : List Bool) :
    popBoolList (b :: xs) = (if b then 1 else 0) + popBoolList xs := by
  cases b <;> simp [popBoolList, Nat.zero_add]

private theorem popBoolList_append (a b : List Bool) :
    popBoolList (a ++ b) = popBoolList a + popBoolList b := by
  induction a with
  | nil => simp [popBoolList]
  | cons x a ih => cases x <;> simp [popBoolList, ih, Nat.add_assoc]

private theorem popBoolList_4_mod16 :
    ((List.range 16).all fun x => popBoolList (natToBools 4 x) == pop4 x) = true := by
  decide

private theorem popBoolList_4_eq (x : Nat) : popBoolList (natToBools 4 x) = pop4 (x % 16) := by
  have hx : natToBools 4 x = natToBools 4 (x % 16) := by
    have a0 : (x % 16) % 2 = x % 2 := by omega
    have a1 : (x % 16) / 2 % 2 = x / 2 % 2 := by omega
    have a2 : (x % 16) / 2 / 2 % 2 = x / 2 / 2 % 2 := by omega
    have a3 : (x % 16) / 2 / 2 / 2 % 2 = x / 2 / 2 / 2 % 2 := by omega
    dsimp only [natToBools]; rw [a0, a1, a2, a3]
  rw [hx]
  have hm := List.all_eq_true.mp popBoolList_4_mod16 (x % 16) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
  exact beq_iff_eq.mp hm

private theorem popBoolList_natToBools_20 (x : Nat) (hx : x < 1048576) :
    popBoolList (natToBools 20 x) = pop20 x := by
  rw [natToBools_4_split 16 x, natToBools_4_split 12 (x / 16), natToBools_4_split 8 (x / 16 / 16),
      natToBools_4_split 4 (x / 16 / 16 / 16)]
  simp only [popBoolList_append, popBoolList_4_eq]
  have d4 : x / 16 = x >>> 4 := (Nat.shiftRight_eq_div_pow x 4).symm
  have d8 : x / 16 / 16 = x >>> 8 := by rw [Nat.div_div_eq_div_mul]; exact (Nat.shiftRight_eq_div_pow x 8).symm
  have d12 : x / 16 / 16 / 16 = x >>> 12 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact (Nat.shiftRight_eq_div_pow x 12).symm
  have d16 : x / 16 / 16 / 16 / 16 = x >>> 16 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact (Nat.shiftRight_eq_div_pow x 16).symm
  have h16lt : (x >>> 16) < 16 := by rw [← d16]; omega
  rw [d16, d12, d8, d4]
  simp only [Nat.mod_mod]
  rw [← mod16_eq_and15 x, ← mod16_eq_and15 (x >>> 4), ← mod16_eq_and15 (x >>> 8),
      ← mod16_eq_and15 (x >>> 12), Nat.mod_eq_of_lt h16lt]
  dsimp only [pop20]
  rw [mod16_eq_and15 (x >>> 16), Nat.mod_eq_of_lt h16lt]
  simp only [Nat.add_assoc]

private theorem pop24_lt_2_20 (x : Nat) (hx : x < 1048576) : pop24 x = pop20 x := by
  have hs : x >>> 20 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hx
  change pop20 x + pop4 ((x >>> 20) &&& 15) = pop20 x
  have hp : pop4 (0 &&& 15) = 0 := by decide
  rw [hs, hp, Nat.add_zero]

private theorem and_beq1_eq (a b : Nat) : ((a &&& b) % 2 == 1) = ((a % 2 == 1) && (b % 2 == 1)) := by
  rw [testBit_zero_eq (a &&& b), testBit_zero_eq a, testBit_zero_eq b, Nat.testBit_and]

private theorem sp_step_dph_cases :
    ∀ (a1 a2 b1 b2 : Bool),
    ((!b1 && !b2) = true →
      ((if a1 && a2 then 1 else 0) + (if b1 && b2 then 1 else 0) +
       2 * (if a2 && b1 then 1 else 0) + 3 * (if xor a1 b1 && xor a2 b2 then 1 else 0)) % 4 = 0) ∧
    ((!a1 && !a2) = true →
      ((if a1 && a2 then 1 else 0) + (if b1 && b2 then 1 else 0) +
       2 * (if a2 && b1 then 1 else 0) + 3 * (if xor a1 b1 && xor a2 b2 then 1 else 0)) % 4 = 0) := by
  intro a1 a2 b1 b2; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

private theorem spMulAuxFast_natToBools (n ax az bx bz acc : Nat) :
    let res := spMulAuxFast (natToBools n ax) (natToBools n az) (natToBools n bx) (natToBools n bz) acc
    res.1 = natToBools n (ax ^^^ bx) ∧
    res.2.1 = natToBools n (az ^^^ bz) ∧
    res.2.2 % 4 = (acc +
      popBoolList (natToBools n (ax &&& az)) +
      popBoolList (natToBools n (bx &&& bz)) +
      2 * popBoolList (natToBools n (az &&& bx)) +
      3 * popBoolList (natToBools n ((ax ^^^ bx) &&& (az ^^^ bz)))) % 4 := by
  induction n generalizing ax az bx bz acc with
  | zero => simp [spMulAuxFast, natToBools, popBoolList]
  | succ n ih =>
      dsimp only [natToBools, spMulAuxFast]
      have hdiv_and (u v : Nat) : (u &&& v) / 2 = (u / 2) &&& (v / 2) := and_div_two_pow 1 u v
      have hdiv_xor (u v : Nat) : (u ^^^ v) / 2 = (u / 2) ^^^ (v / 2) := Nat.xor_div_two
      simp only [mod2_beq1_xor, and_beq1_eq, hdiv_and, hdiv_xor, popBoolList_cons]
      generalize (ax % 2 == 1) = a1
      generalize (az % 2 == 1) = a2
      generalize (bx % 2 == 1) = b1
      generalize (bz % 2 == 1) = b2
      let k1 := popBoolList (natToBools n ((ax / 2) &&& (az / 2)))
      let k2 := popBoolList (natToBools n ((bx / 2) &&& (bz / 2)))
      let k3 := popBoolList (natToBools n ((az / 2) &&& (bx / 2)))
      let k4 := popBoolList (natToBools n (((ax / 2) ^^^ (bx / 2)) &&& ((az / 2) ^^^ (bz / 2))))
      let dBit := (if a1 && a2 then 1 else 0) + (if b1 && b2 then 1 else 0) +
                  2 * (if a2 && b1 then 1 else 0) + 3 * (if xor a1 b1 && xor a2 b2 then 1 else 0)
      have htail :
          acc + ((if a1 && a2 then 1 else 0) + k1) +
          ((if b1 && b2 then 1 else 0) + k2) +
          2 * ((if a2 && b1 then 1 else 0) + k3) +
          3 * ((if xor a1 b1 && xor a2 b2 then 1 else 0) + k4) =
          (acc + dBit) + (k1 + k2 + 2 * k3 + 3 * k4) := by
        dsimp only [dBit]; omega
      cases hb : !b1 && !b2
      · rw [if_neg Bool.false_ne_true]
        cases ha : !a1 && !a2
        · rw [if_neg Bool.false_ne_true]
          have ⟨hx, hz, hph⟩ := ih (ax / 2) (az / 2) (bx / 2) (bz / 2)
            (acc + ((if a1 && a2 then 1 else 0) + (if b1 && b2 then 1 else 0) +
              (if a2 && b1 then 2 else 0) + (if xor a1 b1 && xor a2 b2 then 3 else 0)))
          refine ⟨congrArg (_ :: ·) hx, congrArg (_ :: ·) hz, ?_⟩
          rw [hph, htail]
          have heqD : ((if a1 && a2 then 1 else 0) + (if b1 && b2 then 1 else 0) +
              (if a2 && b1 then 2 else 0) + (if xor a1 b1 && xor a2 b2 then 3 else 0)) = dBit := by
            dsimp only [dBit]; cases a2 && b1 <;> cases xor a1 b1 && xor a2 b2 <;> simp
          rw [heqD]; dsimp only [k1, k2, k3, k4]; simp only [Nat.add_assoc]
        · rw [if_pos rfl]
          have ⟨hx, hz, hph⟩ := ih (ax / 2) (az / 2) (bx / 2) (bz / 2) acc
          refine ⟨?_, ?_, ?_⟩
          · rw [hx]; have : a1 = false := by cases a1 <;> cases a2 <;> simp_all
            simp [this]
          · rw [hz]; have : a2 = false := by cases a1 <;> cases a2 <;> simp_all
            simp [this]
          · rw [hph, htail]
            have h0 := (sp_step_dph_cases a1 a2 b1 b2).2 ha
            have hmod : (acc + dBit + (k1 + k2 + 2 * k3 + 3 * k4)) % 4 =
                        (acc + (k1 + k2 + 2 * k3 + 3 * k4)) % 4 := by
              rw [Nat.add_comm acc dBit, Nat.add_assoc, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
            rw [hmod]; dsimp only [k1, k2, k3, k4]; simp only [Nat.add_assoc]
      · rw [if_pos rfl]
        have ⟨hx, hz, hph⟩ := ih (ax / 2) (az / 2) (bx / 2) (bz / 2) acc
        refine ⟨?_, ?_, ?_⟩
        · rw [hx]; have : b1 = false := by cases b1 <;> cases b2 <;> simp_all
          simp [this]
        · rw [hz]; have : b2 = false := by cases b1 <;> cases b2 <;> simp_all
          simp [this]
        · rw [hph, htail]
          have h0 := (sp_step_dph_cases a1 a2 b1 b2).1 hb
          have hmod : (acc + dBit + (k1 + k2 + 2 * k3 + 3 * k4)) % 4 =
                      (acc + (k1 + k2 + 2 * k3 + 3 * k4)) % 4 := by
            rw [Nat.add_comm acc dBit, Nat.add_assoc, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
          rw [hmod]; dsimp only [k1, k2, k3, k4]; simp only [Nat.add_assoc]

private theorem spMulFast_components (a b : SignedPauli) :
    let res := spMulAuxFast a.x a.z b.x b.z (a.ph.val + b.ph.val)
    spMulFast a b = ⟨max a.nq b.nq, res.1, res.2.1, ⟨res.2.2 % 4, Nat.mod_lt _ (by decide)⟩⟩ := by
  dsimp only [spMulFast]

private theorem phase_mod_four (a b p q r s : Nat) :
    (a % 4 + b % 4 + p + q + 2 * r + 3 * s) % 4 =
    ((a + b + (p + q + 2 * r + 3 * s)) % 4) % 4 := by
  rw [Nat.mod_mod]
  have hab : (a % 4 + b % 4) % 4 = (a + b) % 4 := (Nat.add_mod a b 4).symm
  omega

private theorem spMulFast_unpack (a b : Nat × Nat × Nat)
    (ha1 : a.1 < 1048576) (ha2 : a.2.1 < 1048576) (hb1 : b.1 < 1048576) (_hb2 : b.2.1 < 1048576) :
    spMulFast (unpackSP 20 a) (unpackSP 20 b) = unpackSP 20 (spnMul a b) := by
  have ⟨hx, hz, hph⟩ := spMulAuxFast_natToBools 20 a.1 a.2.1 b.1 b.2.1 (a.2.2 % 4 + b.2.2 % 4)
  have h1 : (a.1 &&& a.2.1) < 1048576 := Nat.lt_of_le_of_lt Nat.and_le_left ha1
  have h2 : (b.1 &&& b.2.1) < 1048576 := Nat.lt_of_le_of_lt Nat.and_le_left hb1
  have h3 : (a.2.1 &&& b.1) < 1048576 := Nat.lt_of_le_of_lt Nat.and_le_left ha2
  have hcx : (a.1 ^^^ b.1) < 1048576 := Nat.xor_lt_two_pow (n := 20) ha1 hb1
  have h4 : ((a.1 ^^^ b.1) &&& (a.2.1 ^^^ b.2.1)) < 1048576 := Nat.lt_of_le_of_lt Nat.and_le_left hcx
  rw [popBoolList_natToBools_20 _ h1, popBoolList_natToBools_20 _ h2,
      popBoolList_natToBools_20 _ h3, popBoolList_natToBools_20 _ h4] at hph
  have hval := hph.trans (phase_mod_four a.2.2 b.2.2 _ _ _ _)
  rw [spMulFast_components]
  dsimp only [unpackSP, spnMul]
  rw [Nat.max_self, hx, hz, nzPop24_eq, nzPop24_eq, nzPop24_eq, nzPop24_eq]
  rw [pop24_lt_2_20 _ h1, pop24_lt_2_20 _ h2, pop24_lt_2_20 _ h3, pop24_lt_2_20 _ h4]
  exact congrArg (SignedPauli.mk 20 (natToBools 20 (a.1 ^^^ b.1)) (natToBools 20 (a.2.1 ^^^ b.2.1)) ·)
    (Fin.ext hval)

private theorem boolAt_natToBools : ∀ (n q x : Nat), q < n →
    boolAt (natToBools n x) q = (((x >>> q) &&& 1) == 1)
  | 0, _, _, hq => False.elim (Nat.not_lt_zero _ hq)
  | n + 1, 0, x, _ => by
      dsimp only [natToBools, boolAt, List.getD]
      rw [bit0_shiftRight_eq x 0]
      exact testBit_zero_eq x
  | n + 1, q + 1, x, hq => by
      dsimp only [natToBools, boolAt, List.getD]
      rw [boolAt_natToBools n q (x / 2) (Nat.lt_of_succ_lt_succ hq)]
      have hs : x >>> (q + 1) = (x / 2) >>> q := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hs]

private theorem spFirstXZ_replicate_false : ∀ (rem q : Nat),
    spFirstXZ q (List.replicate rem false) (List.replicate rem false) = none
  | 0, _ => rfl
  | rem + 1, q => spFirstXZ_replicate_false rem (q + 1)

private theorem spnFirstXZ_go_eq : ∀ (rem q x z : Nat),
    spnFirstXZ.go rem q x z = spFirstXZ q (natToBools rem x) (natToBools rem z)
  | 0, _, _, _ => rfl
  | rem + 1, q, x, z => by
      dsimp only [spnFirstXZ.go, natToBools, spFirstXZ]
      cases hx : (x == 0 && z == 0)
      · rw [if_neg Bool.false_ne_true]
        cases (x % 2 == 1)
        · cases (z % 2 == 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact spnFirstXZ_go_eq rem (q + 1) (x / 2) (z / 2)
          · rfl
        · rfl
      · rw [if_pos rfl]
        have hx0 : x = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx).1
        have hz0 : z = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx).2
        subst hx0; subst hz0
        change none = spFirstXZ q (false :: natToBools rem 0) (false :: natToBools rem 0)
        rw [natToBools_zero]
        exact (spFirstXZ_replicate_false (rem + 1) q).symm

private theorem spnFirstXZ_lt : ∀ (rem q x z : Nat) (r : Nat × Bool),
    spnFirstXZ.go rem q x z = some r → r.1 < q + rem
  | 0, _, _, _, _, h => by cases h
  | rem + 1, q, x, z, r, h => by
      dsimp only [spnFirstXZ.go] at h
      cases h0 : (x == 0 && z == 0)
      · rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hx : (x % 2 == 1)
        · rw [hx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hz : (z % 2 == 1)
          · rw [hz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hs := spnFirstXZ_lt rem (q + 1) (x / 2) (z / 2) r h
            omega
          · rw [hz] at h; simp only [↓reduceIte, Option.some.injEq] at h
            subst h; omega
        · rw [hx] at h; simp only [↓reduceIte, Option.some.injEq] at h
          subst h; omega
      · rw [h0] at h; simp at h

private theorem natToBools_any_true : ∀ (n x : Nat), x < 2 ^ n →
    ((natToBools n x).any (· == true)) = (x != 0)
  | 0, x, hx => by
      have h20 : (2 : Nat) ^ 0 = 1 := rfl
      rw [h20] at hx
      cases x with
      | zero => rfl
      | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hx))
  | n + 1, x, hx => by
      dsimp only [natToBools, List.any_cons]
      have hdiv : x / 2 < 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm] at hx
        exact nat_div2_lt hx
      rw [natToBools_any_true n (x / 2) hdiv]
      cases hm : (x % 2 == 1)
      · have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide : 0 < 2)
        have hm0 : x % 2 = 0 := by
          match hm1 : x % 2 with
          | 0 => rfl
          | 1 => rw [hm1] at hm; cases hm
          | k + 2 => rw [hm1] at hlt2; exact False.elim (Nat.not_le_of_lt hlt2 (Nat.le_add_left 2 k))
        have hfl : ((false == true) = false) := rfl
        rw [hfl, Bool.false_or]
        cases x with
        | zero => rfl
        | succ k =>
            match k with
            | 0 => cases hm0
            | m + 1 =>
                have hkpos : m + 2 ≠ 0 := Nat.succ_ne_zero _
                have hdivpos : (m + 2) / 2 ≠ 0 := by
                  have hge : 1 ≤ (m + 2) / 2 := Nat.div_pos (Nat.le_add_left 2 m) (by decide)
                  exact Nat.ne_of_gt hge
                rw [bne_iff_ne.mpr hdivpos, bne_iff_ne.mpr hkpos]
      · have hxpos : x ≠ 0 := by intro h; subst h; cases hm
        have htr : ((true == true) = true) := rfl
        rw [htr, Bool.true_or, bne_iff_ne.mpr hxpos]

private theorem reduceFold_unpack (bs : List (Nat × Bool × Nat × Nat × Nat)) (hbs : basisBounds20 bs)
    (g : Nat × Nat × Nat) (hg1 : g.1 < 1048576) (hg2 : g.2.1 < 1048576) :
    let resN := bs.foldl (fun acc (q, isZ, bg) => if spnTestXZ q isZ acc then spnMul acc bg else acc) g
    resN.1 < 1048576 ∧ resN.2.1 < 1048576 ∧
    (unpackBasis20 bs).foldl (fun acc (q, isZ, bsp) => if spTestXZ q isZ acc then spMulFast acc bsp else acc)
      (unpackSP 20 g) = unpackSP 20 resN := by
  induction bs generalizing g hg1 hg2 with
  | nil => exact ⟨hg1, hg2, rfl⟩
  | cons p bs ih =>
      rcases p with ⟨q, isZ, bg⟩
      have hp := hbs (q, isZ, bg) List.mem_cons_self
      have hbs' : basisBounds20 bs := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      have htest : spTestXZ q isZ (unpackSP 20 g) = spnTestXZ q isZ g := by
        dsimp only [spTestXZ, unpackSP, spnTestXZ]
        cases isZ <;> exact boolAt_natToBools 20 q _ hp.1
      dsimp only [unpackBasis20]
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [htest]
      cases spnTestXZ q isZ g
      · exact ih hbs' g hg1 hg2
      · have hmul := spMulFast_unpack g bg hg1 hg2 hp.2.1 hp.2.2
        rw [hmul]
        have hx1 : (spnMul g bg).1 < 1048576 := Nat.xor_lt_two_pow (n := 20) hg1 hp.2.1
        have hz1 : (spnMul g bg).2.1 < 1048576 := Nat.xor_lt_two_pow (n := 20) hg2 hp.2.2
        exact ih hbs' (spnMul g bg) hx1 hz1

private theorem spnBuildBasis20_unpack (gs : List (Nat × Nat × Nat))
    (hgs : ∀ g ∈ gs, g.1 < 1048576 ∧ g.2.1 < 1048576) :
    spBuildBasis (gs.map (unpackSP 20)) = unpackBasis20 (spnBuildBasis20 gs) := by
  suffices h : ∀ (acc : List (Nat × Bool × Nat × Nat × Nat)), basisBounds20 acc →
      gs.foldl (fun b g => spInsertBasis b (unpackSP 20 g)) (unpackBasis20 acc) =
      unpackBasis20 (gs.foldl spnInsertBasis20 acc) by
    dsimp only [spBuildBasis, spnBuildBasis20]
    rw [List.foldl_map]
    exact h [] (fun _ h => by cases h)
  intro acc hacc
  induction gs generalizing acc hacc with
  | nil => rfl
  | cons g gs ih =>
      have hg := hgs g List.mem_cons_self
      have hgs' : ∀ x ∈ gs, x.1 < 1048576 ∧ x.2.1 < 1048576 := fun x hx => hgs x (List.mem_cons_of_mem _ hx)
      dsimp only [List.foldl_cons]
      have hstep : spInsertBasis (unpackBasis20 acc) (unpackSP 20 g) =
                   unpackBasis20 (spnInsertBasis20 acc g) := by
        have ⟨hx, hz, hfold⟩ := reduceFold_unpack acc hacc g hg.1 hg.2
        dsimp only [spInsertBasis, spnInsertBasis20]
        rw [hfold]
        dsimp only [unpackSP]
        rw [← spnFirstXZ_go_eq 20 0]
        change (match spnFirstXZ _ _ with
                | none => unpackBasis20 acc
                | some (q, isZ) => unpackBasis20 acc ++ [(q, isZ, unpackSP 20 _)]) = _
        cases hfx : spnFirstXZ _ _ with
        | none => rfl
        | some p =>
            rcases p with ⟨q, isZ⟩
            simp only [unpackBasis20, List.map_append, List.map_singleton]
      have hacc' : basisBounds20 (spnInsertBasis20 acc g) := by
        have ⟨hx, hz, _⟩ := reduceFold_unpack acc hacc g hg.1 hg.2
        dsimp only [spnInsertBasis20]
        cases hfx : spnFirstXZ _ _ with
        | none => exact hacc
        | some p =>
            intro x hxm
            rw [List.mem_append] at hxm
            rcases hxm with ha | hb
            · exact hacc x ha
            · rw [List.mem_singleton] at hb; subst hb
              exact ⟨spnFirstXZ_lt 20 0 _ _ p hfx, hx, hz⟩
      rw [hstep]
      exact ih hgs' (spnInsertBasis20 acc g) hacc'

private theorem spContainsFast_unpack (bs : List (Nat × Bool × Nat × Nat × Nat)) (hbs : basisBounds20 bs)
    (g : Nat × Nat × Nat) (hg1 : g.1 < 1048576) (hg2 : g.2.1 < 1048576) :
    spContainsFast (unpackBasis20 bs) (unpackSP 20 g) =
      (let rem := bs.foldl (fun acc (q, isZ, bg) => if spnTestXZ q isZ acc then spnMul acc bg else acc) g
       rem.1 == 0 && rem.2.1 == 0 && rem.2.2 % 4 == 0) := by
  have ⟨hx, hz, hfold⟩ := reduceFold_unpack bs hbs g hg1 hg2
  dsimp only [spContainsFast]
  rw [hfold]
  dsimp only [unpackSP]
  rw [natToBools_any_true 20 _ hx, natToBools_any_true 20 _ hz]
  have hbnot (a : Nat) : (!(a != 0)) = (a == 0) := by cases a <;> rfl
  rw [hbnot, hbnot]

private theorem canBasisNat20_bounds : basisBounds20 canBasisNat20 := by
  have hall : (canBasisNat20.all fun p => p.1 < 20 && p.2.2.1 < 1048576 && p.2.2.2.1 < 1048576) = true := by decide
  intro p hp
  have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)
  have h2 := Bool.and_eq_true_iff.mp h1.1
  exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2, of_decide_eq_true h1.2⟩

set_option maxRecDepth 2000 in
private theorem spnBuildBasis20_eq_nat : spnBuildBasis20 canGensNat20 = canBasisNat20 := by
  decide

def canonicalBasisFast20 : List (Nat × Bool × SignedPauli) :=
  spBuildBasis canGensLit20

def canBasisLit20 : List (Nat × Bool × SignedPauli) :=
  [ (0, false, ⟨20, [T,F,F,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], [F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (0, true, ⟨20, [F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], [T,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (1, false, ⟨20, [F,T,F,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], [F,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨2, by decide⟩⟩),
    (4, false, ⟨20, [F,F,F,F,T,F,F,T,F,F,F,F,F,F,F,F,F,F,F,F], [F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (4, true, ⟨20, [F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F,F,F,F,F], [F,F,F,F,T,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (5, false, ⟨20, [F,F,F,F,F,T,F,T,F,F,F,F,F,F,F,F,F,F,F,F], [F,F,F,F,F,T,T,T,F,F,F,F,F,F,F,F,F,F,F,F], ⟨2, by decide⟩⟩),
    (8, false, ⟨20, [F,F,F,F,F,F,F,F,T,F,F,T,F,F,F,F,F,F,F,F], [F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (8, true, ⟨20, [F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F,F,F,F,F], [F,F,F,F,F,F,F,F,T,T,T,T,F,F,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (9, false, ⟨20, [F,F,F,F,F,F,F,F,F,T,F,T,F,F,F,F,F,F,F,F], [F,F,F,F,F,F,F,F,F,T,T,T,F,F,F,F,F,F,F,F], ⟨2, by decide⟩⟩),
    (12, false, ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,T,F,F,T,F,F,F,F], [F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (12, true, ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F,F,F,F,F], [F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,T,F,F,F,F], ⟨0, by decide⟩⟩),
    (13, false, ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,T,F,T,F,F,F,F], [F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,F,F,F,F], ⟨2, by decide⟩⟩),
    (16, false, ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,F,F,T], [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F], ⟨0, by decide⟩⟩),
    (16, true, ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,F], [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,T,T], ⟨0, by decide⟩⟩),
    (17, false, ⟨20, [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,F,T], [F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,F,T,T,T], ⟨2, by decide⟩⟩),
    (1, true, ⟨20, [F,F,F,T,F,F,T,T,F,F,T,T,F,F,F,T,F,F,F,F], [F,T,F,F,F,T,T,T,F,T,T,T,F,T,F,F,F,F,F,F], ⟨0, by decide⟩⟩),
    (5, true, ⟨20, [F,F,F,F,F,F,F,T,F,F,T,T,F,F,T,T,F,F,F,T], [F,F,F,F,F,T,F,F,F,T,T,T,F,T,T,T,F,T,F,F], ⟨0, by decide⟩⟩),
    (6, false, ⟨20, [F,F,F,F,F,F,T,F,F,F,F,T,F,F,F,T,F,F,T,F], [F,F,F,F,F,F,T,T,F,T,F,F,F,T,F,F,F,F,T,T], ⟨0, by decide⟩⟩),
    (2, false, ⟨20, [F,F,T,F,F,F,F,F,F,F,T,F,F,F,F,T,F,F,F,T], [F,F,T,T,F,F,F,F,F,F,T,T,F,T,F,F,F,T,F,F], ⟨0, by decide⟩⟩),
    (10, false, ⟨20, [F,F,F,F,F,F,F,F,F,F,T,F,F,F,T,T,F,F,T,F], [F,F,F,F,F,F,F,F,F,F,T,T,F,T,T,T,F,F,T,T], ⟨2, by decide⟩⟩) ]

private theorem unpackBasis20_eq_lit : unpackBasis20 canBasisNat20 = canBasisLit20 := by
  decide

private theorem canGensNat20_matches_lit :
    canGensNat20.map (unpackSP 20) = canGensLit20 := by
  decide

theorem canonicalBasisFast20_eq_lit :
    canonicalBasisFast20 = canBasisLit20 := by
  have hlt : ∀ g ∈ canGensNat20, g.1 < 1048576 ∧ g.2.1 < 1048576 := by
    have hall : (canGensNat20.all fun g => g.1 < 1048576 && g.2.1 < 1048576) = true := by decide
    intro g hg
    have hp := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall g hg)
    exact ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2⟩
  dsimp only [canonicalBasisFast20]
  rw [← canGensNat20_matches_lit, spnBuildBasis20_unpack canGensNat20 hlt, spnBuildBasis20_eq_nat, unpackBasis20_eq_lit]

def sewFullHappyPatchNat (applyYT : Bool) : Option (List (Nat × Nat × Nat)) :=
  let step (st : Option (List (Nat × Nat × Nat) × List Nat)) (k : Nat) :
      Option (List (Nat × Nat × Nat) × List Nat) :=
    match st with
    | none => none
    | some (gens, labels) =>
        let gs1 := spnTensorProd labels.length gens pent5Nat
        let ls1 := labels ++ [100 + k] ++ (List.range 4).map (fun j => 200 + 4 * k + j)
        match ls1.findIdx? (· == k), ls1.findIdx? (· == 100 + k) with
        | some qa, some qb =>
            match spnContractBell applyYT qa qb ls1.length gs1 with
            | none => none
            | some gs2 =>
                let ls2 := ((listEnum ls1).filter (fun (i, _) => i != qa && i != qb)).map Prod.snd
                some (gs2, ls2)
        | _, _ => none
  match (List.range 5).foldl step (some (pent5Nat, List.range 5)) with
  | some (gens, _) => some gens
  | none => none

def sewFullHappyMatchesBool : Bool :=
  match sewFullHappyPatchNat true with
  | none => false
  | some sewn =>
      sewn.length == 20 &&
      sewn.all (fun g => g.2.2 % 2 == 0) &&
      gf2RankNat (sewn.map fun g => g.1 ||| (g.2.1 <<< 20)) == 20 &&
      sewn.all (spnContainsFast canBasisNat20)

theorem zero_contraction_refused_example :
    contractBellFast true 0 1
      [spFromWords [2, 0] ⟨0, by decide⟩, spFromWords [0, 2] ⟨2, by decide⟩] = none := by
  decide

set_option maxRecDepth 2000 in
theorem sew_full_happy_patch_matches_canonical :
    sewFullHappyMatchesBool = true := by
  decide

/-! ### Cut-open Side A and Side B construction & re-sewing with Y^T = -Y -/
inductive WireTag where
  | central (k : Nat)
  | outerInt (k : Nat)
  | outerBdry (q : Nat)
  | cutWire (w : Nat)
  | sideBdry (q : Nat)
  deriving DecidableEq

structure CutSides where
  start : Nat
  len : Nat
  mask : Nat
  cutLen : Nat
  aQubits : List Nat
  bQubits : List Nat
  sideA : List SignedPauli
  sideB : List SignedPauli
  deriving DecidableEq

def sideBit (mask node : Nat) : Bool :=
  (mask / (2 ^ node)) % 2 == 1

def inIntFast (s len q : Nat) : Bool :=
  let e := s + len
  if e ≤ 20 then (s ≤ q) && (q < e)
  else (s ≤ q) || (q < e - 20)

def buildOneSideDirect (applyYT : Bool) (isA : Bool) (start len mask : Nat)
    (cutInt cutBdry sideBdry : List Nat) : Option (List SignedPauli) :=
  let bellPair := [spFromWords [1, 1] ⟨0, by decide⟩, spFromWords [2, 2] ⟨0, by decide⟩]
  let st0 : Option (List SignedPauli × List WireTag) :=
    if sideBit mask 0 == isA then some (pentagonSigned5, (List.range 5).map WireTag.central)
    else some ([], [])
  let st1 := (List.range 5).foldl
    (fun st k =>
      match st with
      | none => none
      | some (gs, ls) =>
          if sideBit mask (k + 1) == isA then
            let gs' := tensorProdGens gs pentagonSigned5
            let ls' := ls ++ [WireTag.outerInt k] ++
              (List.range 4).map (fun j => WireTag.outerBdry (4 * k + j))
            if sideBit mask 0 == isA then
              match ls'.findIdx? (· == WireTag.central k), ls'.findIdx? (· == WireTag.outerInt k) with
              | some qa, some qb =>
                  match contractBellFast applyYT qa qb gs' with
                  | none => none
                  | some gs'' =>
                      let ls'' := ((listEnum ls').filter (fun (i, _) => i != qa && i != qb)).map Prod.snd
                      some (gs'', ls'')
              | _, _ => none
            else some (gs', ls')
          else some (gs, ls))
    st0
  match st1 with
  | none => none
  | some (g1, l1) =>
      let (g2, l2) := (listEnum cutBdry).foldl
        (fun (gs, ls) (bIdx, q) =>
          if (inIntFast start len q == isA) && (sideBit mask (q / 4 + 1) != isA) then
            (tensorProdGens gs bellPair, ls ++ [WireTag.cutWire (cutInt.length + bIdx), WireTag.sideBdry q])
          else (gs, ls))
        (g1, l1)
      let cutIntOrder := cutInt.filterMap fun k =>
        if sideBit mask 0 == isA then l2.findIdx? (· == WireTag.central k)
        else l2.findIdx? (· == WireTag.outerInt k)
      let cutBdryOrder := (listEnum cutBdry).filterMap fun (bIdx, q) =>
        if sideBit mask (q / 4 + 1) == isA then l2.findIdx? (· == WireTag.outerBdry q)
        else l2.findIdx? (· == WireTag.cutWire (cutInt.length + bIdx))
      let sideOrder := sideBdry.filterMap fun q =>
        l2.findIdx? (fun t => t == WireTag.outerBdry q || t == WireTag.sideBdry q)
      let order := cutIntOrder ++ cutBdryOrder ++ sideOrder
      if order.length != l2.length then none
      else some (g2.map (spRemap order))

def buildCutSidesDirect (applyYT : Bool) (start len mask : Nat) : Option CutSides :=
  let aQubits := (List.range 20).filter (inIntFast start len)
  let bQubits := (List.range 20).filter (fun q => !inIntFast start len q)
  let cutInt := (List.range 5).filter (fun k => sideBit mask 0 != sideBit mask (k + 1))
  let cutBdry := (List.range 20).filter (fun q => sideBit mask (q / 4 + 1) != inIntFast start len q)
  match buildOneSideDirect applyYT true start len mask cutInt cutBdry aQubits,
        buildOneSideDirect applyYT false start len mask cutInt cutBdry bQubits with
  | some sA, some sB => some ⟨start, len, mask, cutInt.length + cutBdry.length, aQubits, bQubits, sA, sB⟩
  | _, _ => none

def resewCutSides (applyYT : Bool) (sides : CutSides) : Option (List SignedPauli) :=
  let c := sides.cutLen
  let g0 := tensorProdGens sides.sideA sides.sideB
  let l0 : List WireTag :=
    ((List.range c).map WireTag.cutWire) ++
    (sides.aQubits.map WireTag.sideBdry) ++
    ((List.range c).map WireTag.cutWire) ++
    (sides.bQubits.map WireTag.sideBdry)
  let contracted := (List.range c).foldl
    (fun st w =>
      match st with
      | none => none
      | some (gs, ls) =>
          let idxs := ((listEnum ls).filter (fun (_, t) => t == WireTag.cutWire w)).map Prod.fst
          match idxs with
          | [qa, qb] =>
              match contractBellFast applyYT qa qb gs with
              | none => none
              | some gs' =>
                  let ls' := ((listEnum ls).filter (fun (i, _) => i != qa && i != qb)).map Prod.snd
                  some (gs', ls')
          | _ => none)
    (some (g0, l0))
  match contracted with
  | none => none
  | some (gs, ls) =>
      let order := (List.range (sides.aQubits.length + sides.bQubits.length)).filterMap fun q =>
        ls.findIdx? (· == WireTag.sideBdry q)
      if order.length != ls.length then none
      else some (gs.map (spRemap order))

/-! ### Fast `Nat` bitmask HaPPY cut-side builder (`Nat × Nat × Nat` = `(x, z, ph)`) -/

private def natToWireTag (id : Nat) : WireTag :=
  if id < 100 then WireTag.central id
  else if id < 200 then WireTag.outerInt (id - 100)
  else WireTag.outerBdry (id - 200)

private def findPosFast (k : Nat) (ts : List Nat) : Option Nat :=
  let rec go (i : Nat) : List Nat → Option Nat
    | [] => none
    | x :: xs => if x == k then some i else go (i + 1) xs
  go 0 ts

private def dropTwoIdx (qa qb : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, x :: xs => if i == qa || i == qb then dropTwoIdx qa qb (i + 1) xs else x :: dropTwoIdx qa qb (i + 1) xs

def bulkSideNat (applyYT : Bool) (isA : Bool) (mask : Nat) :
    Option (List (Nat × Nat × Nat) × List WireTag) :=
  let st0 : Option (List (Nat × Nat × Nat) × List Nat) :=
    if sideBit mask 0 == isA then some (pent5Nat, [0, 1, 2, 3, 4])
    else some ([], [])
  let res := (List.range 5).foldl
    (fun st k =>
      match st with
      | none => none
      | some (gs, ls) =>
          if sideBit mask (k + 1) == isA then
            let gs' := spnTensorProd ls.length gs pent5Nat
            let ls' := ls ++ [100 + k, 200 + 4 * k, 201 + 4 * k, 202 + 4 * k, 203 + 4 * k]
            if sideBit mask 0 == isA then
              match findPosFast k ls', findPosFast (100 + k) ls' with
              | some qa, some qb =>
                  match spnContractBell applyYT qa qb ls'.length gs' with
                  | none => none
                  | some gs'' => some (gs'', dropTwoIdx qa qb 0 ls')
              | _, _ => none
            else some (gs', ls')
          else some (gs, ls))
    st0
  res.map fun (gs, ls) => (gs, ls.map natToWireTag)

private def tagMatchNat : WireTag → Nat
  | WireTag.central k => k
  | WireTag.outerInt k => 100 + k
  | WireTag.outerBdry q => 200 + q
  | WireTag.cutWire w => 300 + w
  | WireTag.sideBdry q => 400 + q

def finishSideNat (isA : Bool) (start len mask : Nat)
    (cutInt cutBdry sideBdry : List Nat)
    (st1 : Option (List (Nat × Nat × Nat) × List WireTag)) : Option (List (Nat × Nat × Nat)) :=
  match st1 with
  | none => none
  | some (g1, l1) =>
      let l1Ids := l1.map tagMatchNat
      let n1 := l1Ids.length
      let (bellsRev, lExtraRev, n2) := (listEnum cutBdry).foldl
        (fun (bs, ls, curLen) (bIdx, q) =>
          if (inIntFast start len q == isA) && (sideBit mask (q / 4 + 1) != isA) then
            let cw := 300 + (cutInt.length + bIdx)
            let sb := 400 + q
            ((curLen, curLen + 1) :: bs, sb :: cw :: ls, curLen + 2)
          else (bs, ls, curLen))
        ([], [], n1)
      let l2Ids := l1Ids ++ lExtraRev.reverse
      let cutIntOrder := cutInt.filterMap fun k =>
        findPosFast (if sideBit mask 0 == isA then k else 100 + k) l2Ids
      let cutBdryOrder := (listEnum cutBdry).filterMap fun (bIdx, q) =>
        findPosFast (if sideBit mask (q / 4 + 1) == isA then 200 + q else 300 + cutInt.length + bIdx) l2Ids
      let sideOrder := sideBdry.filterMap fun q =>
        match findPosFast (200 + q) l2Ids with
        | some idx => some idx
        | none => findPosFast (400 + q) l2Ids
      let order := cutIntOrder ++ cutBdryOrder ++ sideOrder
      if order.length != n2 then none
      else
        let rec buildPairs (idx : Nat) : List Nat → List (Nat × Nat)
          | [] => []
          | qOld :: rest =>
              if qOld < n1 then (1 <<< qOld, 1 <<< idx) :: buildPairs (idx + 1) rest
              else buildPairs (idx + 1) rest
        let pairs := buildPairs 0 order
        let remapped := g1.map (spnRemapMasks pairs)
        let rec posOf (target idx : Nat) : List Nat → Nat
          | [] => 0
          | qOld :: rest => if qOld == target then idx else posOf target (idx + 1) rest
        let bellGens := bellsRev.reverse.flatMap
          (fun (qa, qb) =>
            let pA := posOf qa 0 order
            let pB := posOf qb 0 order
            let maskAB := (1 <<< pA) ||| (1 <<< pB)
            [(maskAB, 0, 0), (0, maskAB, 0)])
        some (remapped ++ bellGens)

def buildOneSideNat (applyYT : Bool) (isA : Bool) (start len mask : Nat)
    (cutInt cutBdry sideBdry : List Nat) : Option (List (Nat × Nat × Nat)) :=
  finishSideNat isA start len mask cutInt cutBdry sideBdry (bulkSideNat applyYT isA mask)

def buildCutSidesNat (applyYT : Bool) (start len mask : Nat) :
    Option (Nat × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :=
  let aQubits := (List.range 20).filter (inIntFast start len)
  let bQubits := (List.range 20).filter (fun q => !inIntFast start len q)
  let cutInt := (List.range 5).filter (fun k => sideBit mask 0 != sideBit mask (k + 1))
  let cutBdry := (List.range 20).filter (fun q => sideBit mask (q / 4 + 1) != inIntFast start len q)
  match buildOneSideNat applyYT true start len mask cutInt cutBdry aQubits,
        buildOneSideNat applyYT false start len mask cutInt cutBdry bQubits with
  | some sA, some sB => some (cutInt.length + cutBdry.length, sA, sB)
  | _, _ => none

private def bulkLit_f0 : Option (List (Nat × Nat × Nat) × List WireTag) :=
  some ([(9,6,0),(6,15,0),(5,7,2),(144,96,0),(96,240,0),(80,112,2),(2304,1536,0),(1536,3840,0),(337,2955,2),(1105,3211,0),(17413,13064,2),(36864,24576,0),(9221,49928,2),(20548,32819,2),(68,61491,2),(263253,197512,0),(589824,393216,0),(132181,787336,0),(328768,525104,2),(1088,983856,2)], [WireTag.outerBdry 0, WireTag.outerBdry 1, WireTag.outerBdry 2, WireTag.outerBdry 3, WireTag.outerBdry 4, WireTag.outerBdry 5, WireTag.outerBdry 6, WireTag.outerBdry 7, WireTag.outerBdry 8, WireTag.outerBdry 9, WireTag.outerBdry 10, WireTag.outerBdry 11, WireTag.outerBdry 12, WireTag.outerBdry 13, WireTag.outerBdry 14, WireTag.outerBdry 15, WireTag.outerBdry 16, WireTag.outerBdry 17, WireTag.outerBdry 18, WireTag.outerBdry 19])
private def bulkLit_t0 : Option (List (Nat × Nat × Nat) × List WireTag) := some ([], [])
private def bulkLit_f2 : Option (List (Nat × Nat × Nat) × List WireTag) :=
  some ([(18,12,0),(12,30,0),(10,14,2),(288,192,0),(192,480,0),(43,369,0),(139,401,2),(2176,1633,2),(4608,3072,0),(1152,6241,2),(2569,4102,2),(9,7686,2),(32906,24689,0),(73728,49152,0),(16522,98417,0),(41096,65638,2),(136,122982,2)], [WireTag.central 0, WireTag.outerBdry 4, WireTag.outerBdry 5, WireTag.outerBdry 6, WireTag.outerBdry 7, WireTag.outerBdry 8, WireTag.outerBdry 9, WireTag.outerBdry 10, WireTag.outerBdry 11, WireTag.outerBdry 12, WireTag.outerBdry 13, WireTag.outerBdry 14, WireTag.outerBdry 15, WireTag.outerBdry 16, WireTag.outerBdry 17, WireTag.outerBdry 18, WireTag.outerBdry 19])
private def bulkLit_t2 : Option (List (Nat × Nat × Nat) × List WireTag) :=
  some ([(9,6,0),(18,12,0),(5,24,0),(10,17,0),(0,31,0)], [WireTag.outerInt 0, WireTag.outerBdry 0, WireTag.outerBdry 1, WireTag.outerBdry 2, WireTag.outerBdry 3])
private def bulkLit_f6 : Option (List (Nat × Nat × Nat) × List WireTag) :=
  some ([(36,24,0),(24,60,0),(5,47,0),(17,51,2),(272,205,2),(576,384,0),(144,781,2),(323,512,2),(3,960,2),(4112,3087,0),(9216,6144,0),(2064,12303,0),(5138,8204,2),(18,15372,2)], [WireTag.central 0, WireTag.central 1, WireTag.outerBdry 8, WireTag.outerBdry 9, WireTag.outerBdry 10, WireTag.outerBdry 11, WireTag.outerBdry 12, WireTag.outerBdry 13, WireTag.outerBdry 14, WireTag.outerBdry 15, WireTag.outerBdry 16, WireTag.outerBdry 17, WireTag.outerBdry 18, WireTag.outerBdry 19])
private def bulkLit_t15 : Option (List (Nat × Nat × Nat) × List WireTag) :=
  some ([(36,24,0),(24,60,0),(5,47,0),(17,51,2),(272,205,2),(576,384,0),(144,781,2),(323,512,2),(3,960,2),(4112,3087,0),(9216,6144,0),(2064,12303,0),(5138,8204,2),(18,15372,2)], [WireTag.central 3, WireTag.central 4, WireTag.outerBdry 0, WireTag.outerBdry 1, WireTag.outerBdry 2, WireTag.outerBdry 3, WireTag.outerBdry 4, WireTag.outerBdry 5, WireTag.outerBdry 6, WireTag.outerBdry 7, WireTag.outerBdry 8, WireTag.outerBdry 9, WireTag.outerBdry 10, WireTag.outerBdry 11])

private theorem bulk_f0_ok : bulkSideNat true false 0 = bulkLit_f0 := by decide
private theorem bulk_t0_ok : bulkSideNat true true 0 = bulkLit_t0 := by decide
private theorem bulk_f2_ok : bulkSideNat true false 2 = bulkLit_f2 := by decide
private theorem bulk_t2_ok : bulkSideNat true true 2 = bulkLit_t2 := by decide
private theorem bulk_f6_ok : bulkSideNat true false 6 = bulkLit_f6 := by decide
private theorem bulk_t15_ok : bulkSideNat true true 15 = bulkLit_t15 := by decide

def bulkSideCached (isA : Bool) (mask : Nat) :
    Option (List (Nat × Nat × Nat) × List WireTag) :=
  if isA then
    if mask == 0 then bulkLit_t0
    else if mask == 2 then bulkLit_t2
    else if mask == 15 then bulkLit_t15
    else bulkSideNat true true mask
  else
    if mask == 0 then bulkLit_f0
    else if mask == 2 then bulkLit_f2
    else if mask == 6 then bulkLit_f6
    else bulkSideNat true false mask

private theorem bulkSideCached_eq (isA : Bool) (mask : Nat) :
    bulkSideCached isA mask = bulkSideNat true isA mask := by
  cases isA
  · simp only [bulkSideCached, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : mask == 0
    · rw [if_pos h0, beq_iff_eq.mp h0]; exact bulk_f0_ok.symm
    · rw [if_neg h0]; by_cases h2 : mask == 2
      · rw [if_pos h2, beq_iff_eq.mp h2]; exact bulk_f2_ok.symm
      · rw [if_neg h2]; by_cases h6 : mask == 6
        · rw [if_pos h6, beq_iff_eq.mp h6]; exact bulk_f6_ok.symm
        · rw [if_neg h6]
  · simp only [bulkSideCached, ↓reduceIte]
    by_cases h0 : mask == 0
    · rw [if_pos h0, beq_iff_eq.mp h0]; exact bulk_t0_ok.symm
    · rw [if_neg h0]; by_cases h2 : mask == 2
      · rw [if_pos h2, beq_iff_eq.mp h2]; exact bulk_t2_ok.symm
      · rw [if_neg h2]; by_cases h15 : mask == 15
        · rw [if_pos h15, beq_iff_eq.mp h15]; exact bulk_t15_ok.symm
        · rw [if_neg h15]

def buildCutSidesCached (start len mask : Nat) :
    Option (Nat × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :=
  let aQubits := (List.range 20).filter (inIntFast start len)
  let bQubits := (List.range 20).filter (fun q => !inIntFast start len q)
  let cutInt := (List.range 5).filter (fun k => sideBit mask 0 != sideBit mask (k + 1))
  let cutBdry := (List.range 20).filter (fun q => sideBit mask (q / 4 + 1) != inIntFast start len q)
  match finishSideNat true start len mask cutInt cutBdry aQubits (bulkSideCached true mask),
        finishSideNat false start len mask cutInt cutBdry bQubits (bulkSideCached false mask) with
  | some sA, some sB => some (cutInt.length + cutBdry.length, sA, sB)
  | _, _ => none

private theorem buildCutSidesCached_eq (start len mask : Nat) :
    buildCutSidesCached start len mask = buildCutSidesNat true start len mask := by
  dsimp only [buildCutSidesCached, buildCutSidesNat, buildOneSideNat]
  rw [bulkSideCached_eq true mask, bulkSideCached_eq false mask]

def resewCutSidesNat (applyYT : Bool) (start len mask : Nat) : Option (List (Nat × Nat × Nat)) :=
  let aQ := (List.range 20).filter (inIntFast start len)
  let bQ := (List.range 20).filter (fun q => !inIntFast start len q)
  match buildCutSidesCached start len mask with
  | none => none
  | some (c, sideA, sideB) =>
      let g0 := spnTensorProd (c + aQ.length) sideA sideB
      let l0 : List WireTag :=
        ((List.range c).map WireTag.cutWire) ++
        (aQ.map WireTag.sideBdry) ++
        ((List.range c).map WireTag.cutWire) ++
        (bQ.map WireTag.sideBdry)
      let contracted := (List.range c).foldl
        (fun st w =>
          match st with
          | none => none
          | some (gs, ls) =>
              let idxs := ((listEnum ls).filter (fun (_, t) => t == WireTag.cutWire w)).map Prod.fst
              match idxs with
              | [qa, qb] =>
                  match spnContractBell applyYT qa qb ls.length gs with
                  | none => none
                  | some gs' =>
                      let ls' := ((listEnum ls).filter (fun (i, _) => i != qa && i != qb)).map Prod.snd
                      some (gs', ls')
              | _ => none)
        (some (g0, l0))
      match contracted with
      | none => none
      | some (gs, ls) =>
          let order := (List.range 20).filterMap fun q => ls.findIdx? (· == WireTag.sideBdry q)
          if order.length != ls.length then none
          else
            let pairs := remapPairs order
            some (gs.map (spnRemapMasks pairs))

def resewFromValidSides (applyYT : Bool) (sides : CutSides) : Bool :=
  match resewCutSides applyYT sides with
  | none => false
  | some sewn =>
      sewn.length == 20 &&
      gf2RankB (sewn.map fun g => g.x ++ g.z) == 20 &&
      sewn.all (spContainsFast canBasisLit20)

def resewMatchesCanonical (applyYT : Bool) (start len mask : Nat) : Bool :=
  match resewCutSidesNat applyYT start len mask with
  | none => false
  | some sewn =>
      sewn.length == 20 &&
      gf2RankNat (sewn.map fun g => g.1 ||| (g.2.1 <<< 20)) == 20 &&
      sewn.all (spnContainsFast canBasisNat20)

def yBellPairExample : List SignedPauli :=
  [ spFromWords [3, 1, 0, 0] ⟨0, by decide⟩,
    spFromWords [2, 2, 0, 0] ⟨0, by decide⟩,
    spFromWords [0, 0, 3, 1] ⟨0, by decide⟩,
    spFromWords [0, 0, 2, 2] ⟨0, by decide⟩ ]

def bellYTransposeSignOk (applyYT : Bool) : Bool :=
  match contractBellFast applyYT 0 2 yBellPairExample with
  | none => false
  | some sewn => sewn == [spFromWords [1, 1] ⟨2, by decide⟩, spFromWords [2, 2] ⟨0, by decide⟩]

set_option maxRecDepth 2000 in
theorem resew_canonical_and_y_transpose_required :
    resewMatchesCanonical true 0 4 2 = true ∧
    bellYTransposeSignOk true = true ∧
    bellYTransposeSignOk false = false := by
  decide

private theorem pent5Nat_matches_pentagonSigned5 :
    pent5Nat.map (unpackSP 5) = pentagonSigned5 := by
  decide

/-! ## Section 2 (`DER-15040`): Frozen Partner-Correction `ReportDescent` Bridge & Mandatory Controls -/

def evalRowsB (rows : List (List Bool)) (r : List Bool) : Nat :=
  boolsToNat (rows.map (dotB · r))

theorem evalRowsB_lt (rows : List (List Bool)) (r : List Bool) :
    evalRowsB rows r < 2 ^ rows.length := by
  simpa [evalRowsB, List.length_map] using boolsToNat_lt (rows.map (dotB · r))

def xorComboB (n : Nat) : List (List Bool) → List Bool → List Bool
  | row :: rest, m :: ms =>
      xorB (if m then row else List.replicate n false) (xorComboB n rest ms)
  | _, _ => List.replicate n false

theorem xorComboB_length (n : Nat) : ∀ (rows : List (List Bool)) (mask : List Bool),
    (rows.all (·.length == n)) = true → (xorComboB n rows mask).length = n
  | [], _, _ => List.length_replicate
  | _ :: _, [], _ => List.length_replicate
  | row :: rest, m :: ms, hall => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      have ih := xorComboB_length n rest ms hall.2
      have hl : (if m then row else List.replicate n false).length = n := by
        cases m
        · exact List.length_replicate
        · exact hall.1
      exact xorB_length _ _ n hl ih

def dotBVec : List Bool → List Bool → Bool
  | x :: xs, y :: ys => xor (x && y) (dotBVec xs ys)
  | _, _ => false

theorem dotB_xorComboB (n : Nat) (r : List Bool) :
    ∀ (rows : List (List Bool)) (mask : List Bool),
      (rows.all (·.length == n)) = true →
      r.length = n →
      dotB (xorComboB n rows mask) r = dotBVec (rows.map (dotB · r)) mask
  | [], _, _, _ => by
      simp only [xorComboB, List.map_nil, dotBVec, dotB_rep_false_left]
  | row :: rest, [], _, _ => by
      simp only [xorComboB, List.map_cons, dotBVec, dotB_rep_false_left]
  | row :: rest, m :: ms, hall, hr => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      have hlen1 : (if m then row else List.replicate n false).length = n := by
        cases m
        · exact List.length_replicate
        · exact hall.1
      have hlen2 : (xorComboB n rest ms).length = n := xorComboB_length n rest ms hall.2
      simp only [xorComboB, List.map_cons, dotBVec]
      rw [dotB_xor_left _ _ _ (hlen1.trans hlen2.symm)]
      rw [dotB_xorComboB n r rest ms hall.2 hr]
      cases m
      · dsimp; rw [dotB_rep_false_left, Bool.and_false]
      · dsimp; rw [Bool.and_true]

def reconstructFromCoeffsB (qCs mCs : List (List Bool)) (qB mB : List Bool) : List Bool :=
  match qCs, mCs with
  | qC :: qr, mC :: mr =>
      xor (dotBVec qB qC) (dotBVec mB mC) :: reconstructFromCoeffsB qr mr qB mB
  | _, _ => []

theorem dotB_xor_listZeroB : ∀ (n : Nat) (row : List Bool) (vs : List (List Bool)) (mask : List Bool),
    row.length = n →
    (vs.all (·.length == n)) = true →
    (vs.all fun v => !dotB row v) = true →
    dotB row (xorComboB n vs mask) = false
  | n, row, [], _, hr, _, _ => by simp only [xorComboB, dotB_rep_false_right]
  | n, row, _ :: _, [], hr, _, _ => by simp only [xorComboB, dotB_rep_false_right]
  | n, row, v :: vs, m :: ms, hr, hvlen, hzero => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hvlen hzero
      have h1 : (if m then v else List.replicate n false).length = n := by
        cases m
        · exact List.length_replicate
        · exact hvlen.1
      have h2 : (xorComboB n vs ms).length = n := xorComboB_length n vs ms hvlen.2
      simp only [xorComboB]
      rw [dotB_xor_right row _ _ (h1.trans h2.symm), dotB_xor_listZeroB n row vs ms hr hvlen.2 hzero.2]
      cases m
      · rw [if_neg Bool.false_ne_true, dotB_rep_false_right, Bool.false_xor]
      · rw [if_pos rfl, hzero.1, Bool.false_xor]

def unitDotSpecB (row : List Bool) (targetIdx offset : Nat) : List (List Bool) → Bool
  | [] => true
  | v :: vs =>
      (dotB row v == (offset == targetIdx)) && unitDotSpecB row targetIdx (offset + 1) vs

private theorem nat_beq_self (x : Nat) : (x == x) = true :=
  beq_iff_eq.mpr rfl

theorem dotB_xor_unitB (n : Nat) (row : List Bool) : ∀ (vs : List (List Bool)) (targetIdx offset : Nat)
    (mask : List Bool),
    row.length = n →
    (vs.all (·.length == n)) = true →
    mask.length = vs.length →
    offset ≤ targetIdx →
    targetIdx < offset + vs.length →
    unitDotSpecB row targetIdx offset vs = true →
    dotB row (xorComboB n vs mask) = boolAt mask (targetIdx - offset)
  | [], targetIdx, offset, _, _, _, _, hle, hlt, _ => by
      simp only [List.length_nil, Nat.add_zero] at hlt
      exact False.elim (Nat.not_lt_of_ge hle hlt)
  | _ :: _, _, _, [], _, _, hmlen, _, _, _ => by
      cases hmlen
  | v :: vs, targetIdx, offset, m :: ms, hr, hvlen, hmlen, hle, hlt, hspec => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hvlen
      simp only [unitDotSpecB, Bool.and_eq_true] at hspec
      have hv : dotB row v = (offset == targetIdx) := beq_iff_eq.mp hspec.1
      have hvs := hspec.2
      have h1 : (if m then v else List.replicate n false).length = n := by
        cases m
        · exact List.length_replicate
        · exact hvlen.1
      have h2 : (xorComboB n vs ms).length = n := xorComboB_length n vs ms hvlen.2
      simp only [xorComboB]
      rw [dotB_xor_right row _ _ (h1.trans h2.symm)]
      cases hcmp : (targetIdx == offset) with
      | true =>
        have heq : targetIdx = offset := beq_iff_eq.mp hcmp
        subst heq
        have hzero : (vs.all fun w => !dotB row w) = true := by
          clear hv
          suffices H : ∀ (ws : List (List Bool)) (off : Nat), targetIdx < off →
              unitDotSpecB row targetIdx off ws = true → (ws.all fun w => !dotB row w) = true by
            exact H vs (targetIdx + 1) (Nat.lt_succ_self _) hvs
          intro ws
          induction ws with
          | nil => intros; rfl
          | cons w ws' ihws =>
              intro off hoff hs'
              simp only [unitDotSpecB, Bool.and_eq_true] at hs'
              have hne : (off == targetIdx) = false := by
                cases hb : (off == targetIdx)
                · rfl
                · exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq hoff (beq_iff_eq.mp hb)))
              have hw0 : dotB row w = false := by rw [beq_iff_eq.mp hs'.1, hne]
              simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨hw0, ihws (off + 1) (Nat.lt_succ_of_lt hoff) hs'.2⟩
        rw [dotB_xor_listZeroB n row vs ms hr hvlen.2 hzero, Nat.sub_self]
        cases m
        · rw [if_neg Bool.false_ne_true, dotB_rep_false_right, Bool.false_xor]; rfl
        · rw [if_pos rfl, hv, nat_beq_self targetIdx, Bool.xor_false]; rfl
      | false =>
        have hne_ti : targetIdx ≠ offset := fun h => by
          rw [h, nat_beq_self offset] at hcmp
          cases hcmp
        have hlt_succ : offset + 1 ≤ targetIdx :=
          match Nat.eq_or_lt_of_le hle with
          | Or.inl e => False.elim (hne_ti e.symm)
          | Or.inr h => h
        have hlt' : targetIdx < (offset + 1) + vs.length := by
          rw [List.length_cons, Nat.add_comm vs.length 1, ← Nat.add_assoc] at hlt
          exact hlt
        have ih := dotB_xor_unitB n row vs targetIdx (offset + 1) ms hr hvlen.2
          (Nat.succ.inj hmlen) hlt_succ hlt' hvs
        have hne : (offset == targetIdx) = false := by
          cases hb : (offset == targetIdx)
          · rfl
          · exact False.elim (hne_ti (beq_iff_eq.mp hb).symm)
        have hv0 : dotB row v = false := by rw [hv, hne]
        have hhead : dotB row (if m then v else List.replicate n false) = false := by
          cases m
          · exact dotB_rep_false_right row n
          · exact hv0
        rw [hhead, Bool.false_xor, ih]
        have hsub : targetIdx - offset = (targetIdx - (offset + 1)) + 1 := by
          rw [← Nat.sub_sub]
          exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self offset) hlt_succ))).symm
        rw [hsub]
        rfl

/-- Explicit GF(2) witness over `List Bool` certifying both `Answers Q mem T` (`M_partner` bits)
and `ReportDescent.fibre_memory_bound` (`2^M_partner ≤ K` across `Fin (2 ^ n)`). -/
structure PartnerCert where
  memSel : List Nat
  qCoeffs : List (List Bool)
  mCoeffs : List (List Bool)
  dualVecs : List (List Bool)
  deriving DecidableEq, Repr

def verifyPartnerCert (n : Nat) (qRows tRows : List (List Bool)) (cert : PartnerCert) : Bool :=
  let m := cert.memSel.length
  let memRows := cert.memSel.map (listGetD tRows · [])
  qRows.all (·.length == n) &&
  tRows.all (·.length == n) &&
  cert.memSel.all (· < tRows.length) &&
  cert.dualVecs.length == m &&
  cert.dualVecs.all (·.length == n) &&
  cert.qCoeffs.length == tRows.length &&
  cert.mCoeffs.length == tRows.length &&
  qRows.all (fun q => cert.dualVecs.all fun v => !dotB q v) &&
  (listEnum memRows).all (fun (i, row) => unitDotSpecB row i 0 cert.dualVecs) &&
  ((List.range tRows.length).all fun j =>
    let t := listGetD tRows j []
    let qC := listGetD cert.qCoeffs j []
    let mC := listGetD cert.mCoeffs j []
    t == xorB (xorComboB n qRows qC) (xorComboB n memRows mC))

private theorem list_all_enum_at {α : Type} (p : Nat → α → Bool) :
    ∀ (xs : List α) (off i : Nat) (d : α),
    ((listEnumAux off xs).all fun (idx, x) => p idx x) = true →
    i < xs.length →
    p (off + i) (listGetD xs i d) = true
  | [], _, i, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, off, 0, _, hall, _ => by
      simp only [listEnumAux, List.all_cons, Bool.and_eq_true] at hall
      simpa [Nat.add_zero, listGetD] using hall.1
  | _ :: xs, off, i + 1, d, hall, hi => by
      simp only [listEnumAux, List.all_cons, Bool.and_eq_true] at hall
      have h := list_all_enum_at p xs (off + 1) i d hall.2 (Nat.lt_of_succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i, listGetD] using h

private theorem list_all_range_at (p : Nat → Bool) (len j : Nat)
    (hall : ((List.range len).all p) = true) (hj : j < len) : p j = true :=
  List.all_eq_true.mp hall j (List.mem_range.mpr hj)

private theorem listGetD_mem {α : Type} (d : α) : ∀ (xs : List α) (idx : Nat),
    idx < xs.length → listGetD xs idx d ∈ xs
  | [], _idx, h0 => False.elim (Nat.not_lt_zero _ h0)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs', idx + 1, hidx => List.mem_cons_of_mem _ (listGetD_mem d xs' idx (Nat.lt_of_succ_lt_succ hidx))

private theorem listGetD_map {α β : Type} (da : α) (db : β) (f : α → β) :
    ∀ (xs : List α) (idx : Nat),
    idx < xs.length → listGetD (xs.map f) idx db = f (listGetD xs idx da)
  | [], _idx, h0 => False.elim (Nat.not_lt_zero _ h0)
  | _ :: _, 0, _ => rfl
  | _ :: xs', idx + 1, hidx => listGetD_map da db f xs' idx (Nat.lt_of_succ_lt_succ hidx)

private theorem natToBools_evalRowsB (rows : List (List Bool)) (r : List Bool) :
    natToBools rows.length (evalRowsB rows r) = rows.map (dotB · r) := by
  dsimp [evalRowsB]
  rw [← List.length_map (f := (dotB · r)) (as := rows)]
  exact natToBools_boolsToNat (rows.map (dotB · r))

private theorem natToBools_evalRowsB_map (sel : List Nat) (tRows : List (List Bool)) (r : List Bool) :
    natToBools sel.length (evalRowsB (sel.map (listGetD tRows · [])) r) =
      (sel.map (listGetD tRows · [])).map (dotB · r) := by
  have hlen : (sel.map (listGetD tRows · [])).length = sel.length := by simp only [List.length_map]
  rw [← hlen]
  exact natToBools_evalRowsB (sel.map (listGetD tRows · [])) r

theorem partnerCert_sound_answers (n : Nat) (qRows tRows : List (List Bool)) (tSig : List Bool)
    (cert : PartnerCert) (hcert : verifyPartnerCert n qRows tRows cert = true) :
    let memRows := cert.memSel.map (listGetD tRows · [])
    Answers
      (fun r : Fin (2 ^ n) => evalRowsB qRows (natToBools n r.val))
      (fun r : Fin (2 ^ n) => ⟨evalRowsB memRows (natToBools n r.val), evalRowsB_lt memRows (natToBools n r.val)⟩)
      (fun r : Fin (2 ^ n) => Int.ofNat (boolsToNat (xorB (tRows.map (dotB · (natToBools n r.val))) tSig))) := by
  simp only [verifyPartnerCert, Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hqlenAll, htlenAll⟩, hsel⟩, _⟩, _⟩, hqclen⟩, hmclen⟩, _⟩, _⟩, hrecon⟩
  let memRows := cert.memSel.map (listGetD tRows · [])
  have hmlenAll : (memRows.all (·.length == n)) = true := by
    apply List.all_eq_true.mpr
    intro mr hmr
    rcases List.mem_map.mp hmr with ⟨idx, hidx, rfl⟩
    have hidxLt : idx < tRows.length := decide_eq_true_iff.mp (List.all_eq_true.mp hsel idx hidx)
    exact List.all_eq_true.mp htlenAll _ (listGetD_mem [] tRows idx hidxLt)
  refine ⟨fun qVal mVal =>
    Int.ofNat (boolsToNat (xorB
      (reconstructFromCoeffsB cert.qCoeffs cert.mCoeffs
        (natToBools qRows.length qVal)
        (natToBools memRows.length mVal.val))
      tSig)), ?_⟩
  intro r
  dsimp only
  congr 3
  rw [natToBools_evalRowsB, natToBools_evalRowsB]
  suffices H : ∀ (off : Nat) (ts : List (List Bool)) (qs ms : List (List Bool)),
      ts.length + off = tRows.length →
      qs.length = ts.length →
      ms.length = ts.length →
      (∀ idx, idx < ts.length →
        listGetD ts idx [] = xorB (xorComboB n qRows (listGetD qs idx [])) (xorComboB n memRows (listGetD ms idx []))) →
      ts.map (dotB · (natToBools n r.val)) =
        reconstructFromCoeffsB qs ms (qRows.map (dotB · (natToBools n r.val))) (memRows.map (dotB · (natToBools n r.val))) by
    apply H 0 tRows cert.qCoeffs cert.mCoeffs rfl hqclen hmclen
    intro idx hidx
    exact beq_iff_eq.mp (list_all_range_at _ tRows.length idx hrecon hidx)
  intro off ts qs ms htslen hqlen' hmlen' hrow
  induction ts generalizing qs ms off with
  | nil =>
      cases qs with
      | nil =>
          cases ms with
          | nil => rfl
          | cons _ _ => cases hmlen'
      | cons _ _ => cases hqlen'
  | cons t ts' ihts =>
      cases qs with
      | nil => cases hqlen'
      | cons qC qs' =>
          cases ms with
          | nil => cases hmlen'
          | cons mC ms' =>
              have h0 := hrow 0 (Nat.zero_lt_succ _)
              simp only [listGetD] at h0
              have hq1 : (xorComboB n qRows qC).length = n := xorComboB_length n qRows qC hqlenAll
              have hm1 : (xorComboB n memRows mC).length = n := xorComboB_length n memRows mC hmlenAll
              have hdot : dotB t (natToBools n r.val) =
                  xor (dotBVec (qRows.map (dotB · (natToBools n r.val))) qC)
                      (dotBVec (memRows.map (dotB · (natToBools n r.val))) mC) := by
                rw [h0, dotB_xor_left _ _ _ (hq1.trans hm1.symm),
                  dotB_xorComboB n _ qRows qC hqlenAll (natToBools_length n r.val),
                  dotB_xorComboB n _ memRows mC hmlenAll (natToBools_length n r.val)]
              have hts' : ts'.length + (off + 1) = tRows.length := by
                simp only [List.length_cons] at htslen
                omega
              have hrec := ihts (off + 1) qs' ms' hts'
                (Nat.succ.inj hqlen') (Nat.succ.inj hmlen')
                (fun idx hi => hrow (idx + 1) (Nat.succ_lt_succ hi))
              simp only [List.map_cons, reconstructFromCoeffsB, hdot, hrec]

private theorem boolsToNat_natToBools : ∀ (n m : Nat), m < 2 ^ n → boolsToNat (natToBools n m) = m
  | 0, m, hm => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
      subst hm0; rfl
  | n + 1, m, hm => by
      have hm' : m / 2 < 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm] at hm
        exact nat_div2_lt hm
      have ih := boolsToNat_natToBools n (m / 2) hm'
      simp only [natToBools, boolsToNat, ih]
      have hmod : (if (m % 2 == 1) then 1 else 0) = m % 2 := by
        have hlt2 := Nat.mod_lt m (by decide : 0 < 2)
        cases h0 : m % 2 with
        | zero => rfl
        | succ a =>
            cases a with
            | zero => rfl
            | succ b =>
                exfalso
                exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) (h0 ▸ hlt2)
      rw [hmod]
      have hdiv := Nat.div_add_mod m 2
      rw [Nat.add_comm (m % 2) (2 * (m / 2))]
      exact hdiv

private theorem xorB_cancel_right : ∀ (a1 a2 s : List Bool),
    a1.length = s.length → a2.length = s.length → xorB a1 s = xorB a2 s → a1 = a2
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, [], _, h2, _ => by cases h2
  | _ :: _, [], [], h1, _, _ => by cases h1
  | _ :: _, _, [], h1, _, _ => by cases h1
  | [], _, _ :: _, h1, _, _ => by cases h1
  | _ :: _, [], _ :: _, _, h2, _ => by cases h2
  | a1 :: as1, a2 :: as2, x :: xs, h1, h2, heq => by
      simp only [xorB, List.cons.injEq] at heq
      have ha : a1 = a2 := by
        cases a1 <;> cases a2 <;> cases x <;> first | rfl | exact False.elim (Bool.noConfusion heq.1)
      have has := xorB_cancel_right as1 as2 xs (Nat.succ.inj h1) (Nat.succ.inj h2) heq.2
      rw [ha, has]

private theorem eq_of_boolAt_eq : ∀ (b1 b2 : List Bool),
    b1.length = b2.length → (∀ i, i < b1.length → boolAt b1 i = boolAt b2 i) → b1 = b2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, hall => by
      have h0 : x = y := hall 0 (Nat.zero_lt_succ _)
      have htail := eq_of_boolAt_eq xs ys (Nat.succ.inj h) (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
      rw [h0, htail]

theorem partnerCert_sound_lower_bound (n : Nat) (qRows tRows : List (List Bool)) (tSig : List Bool)
    (hsigLen : tSig.length = tRows.length)
    (cert : PartnerCert) (hcert : verifyPartnerCert n qRows tRows cert = true)
    (K : Nat) (mem' : Fin (2 ^ n) → Fin K)
    (hans : Answers
      (fun r : Fin (2 ^ n) => evalRowsB qRows (natToBools n r.val))
      mem'
      (fun r : Fin (2 ^ n) => Int.ofNat (boolsToNat (xorB (tRows.map (dotB · (natToBools n r.val))) tSig)))) :
    2 ^ cert.memSel.length ≤ K := by
  have hcert' := hcert
  simp only [verifyPartnerCert, Bool.and_eq_true, beq_iff_eq] at hcert'
  rcases hcert' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hqlenAll, htlenAll⟩, hsel⟩, hdlen⟩, hdvlen⟩, _⟩, _⟩, hqz⟩, hunit⟩, _⟩
  let memRows := cert.memSel.map (listGetD tRows · [])
  let e : Fin (2 ^ cert.memSel.length) → Fin (2 ^ n) :=
    fun mask =>
      let vec := xorComboB n cert.dualVecs (natToBools cert.memSel.length mask.val)
      have hlen : vec.length = n := xorComboB_length n cert.dualVecs _ hdvlen
      ⟨boolsToNat vec, hlen ▸ boolsToNat_lt vec⟩
  apply fibre_memory_bound
    (fun r : Fin (2 ^ n) => evalRowsB qRows (natToBools n r.val))
    mem'
    (fun r : Fin (2 ^ n) => Int.ofNat (boolsToNat (xorB (tRows.map (dotB · (natToBools n r.val))) tSig)))
    hans
    0
    e
  · intro mask
    let eVec := xorComboB n cert.dualVecs (natToBools cert.memSel.length mask.val)
    have heVecLen : eVec.length = n := xorComboB_length n cert.dualVecs _ hdvlen
    have hnb : natToBools n (e mask).val = eVec := by
      dsimp [e]
      calc natToBools n (boolsToNat eVec)
        _ = natToBools eVec.length (boolsToNat eVec) := by rw [heVecLen]
        _ = eVec := natToBools_boolsToNat eVec
    suffices H : ∀ (qs : List (List Bool)),
        (qs.all (·.length == n)) = true →
        (qs.all fun q => cert.dualVecs.all fun v => !dotB q v) = true →
        evalRowsB qs eVec = 0 by
      dsimp [evalRowsB]
      rw [hnb]
      exact H qRows hqlenAll hqz
    intro qs hqL hqs
    induction qs with
    | nil => rfl
    | cons q qs' ihq =>
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hqL hqs
        have hd0 := dotB_xor_listZeroB n q cert.dualVecs (natToBools cert.memSel.length mask.val)
          hqL.1 hdvlen hqs.1
        simp only [evalRowsB, List.map_cons, boolsToNat] at hd0 ⊢
        rw [hd0]
        have hih := ihq hqL.2 hqs.2
        dsimp [evalRowsB] at hih
        rw [hih]
        rfl
  · intro m1 m2 ha
    have hnat : boolsToNat (xorB (tRows.map (dotB · (natToBools n (e m1).val))) tSig) =
                boolsToNat (xorB (tRows.map (dotB · (natToBools n (e m2).val))) tSig) :=
      Int.ofNat.inj ha
    have hmapLen1 : (tRows.map (dotB · (natToBools n (e m1).val))).length = tRows.length := by
      simp only [List.length_map]
    have hmapLen2 : (tRows.map (dotB · (natToBools n (e m2).val))).length = tRows.length := by
      simp only [List.length_map]
    have hl1 : (xorB (tRows.map (dotB · (natToBools n (e m1).val))) tSig).length = tRows.length :=
      xorB_length _ _ tRows.length hmapLen1 hsigLen
    have hl2 : (xorB (tRows.map (dotB · (natToBools n (e m2).val))) tSig).length = tRows.length :=
      xorB_length _ _ tRows.length hmapLen2 hsigLen
    have hxorEq := boolsToNat_inj hl1 hl2 hnat
    have hmapEq := xorB_cancel_right _ _ tSig (hmapLen1.trans hsigLen.symm)
      (hmapLen2.trans hsigLen.symm) hxorEq
    apply Fin.ext
    rw [← boolsToNat_natToBools cert.memSel.length m1.val m1.isLt,
        ← boolsToNat_natToBools cert.memSel.length m2.val m2.isLt]
    congr 1
    apply eq_of_boolAt_eq
    · rw [natToBools_length, natToBools_length]
    · intro i hi
      rw [natToBools_length] at hi
      have hi_m : i < memRows.length := by
        simp only [memRows, List.length_map]
        exact hi
      have hsel_i : listGetD cert.memSel i 0 < tRows.length :=
        of_decide_eq_true (List.all_eq_true.mp hsel _ (listGetD_mem 0 cert.memSel i hi))
      have hdot_t :
          dotB (listGetD tRows (listGetD cert.memSel i 0) []) (natToBools n (e m1).val) =
          dotB (listGetD tRows (listGetD cert.memSel i 0) []) (natToBools n (e m2).val) := by
        have hm1 : listGetD (tRows.map (dotB · (natToBools n (e m1).val))) (listGetD cert.memSel i 0) false =
            dotB (listGetD tRows (listGetD cert.memSel i 0) []) (natToBools n (e m1).val) :=
          listGetD_map [] false _ tRows (listGetD cert.memSel i 0) hsel_i
        have hm2 : listGetD (tRows.map (dotB · (natToBools n (e m2).val))) (listGetD cert.memSel i 0) false =
            dotB (listGetD tRows (listGetD cert.memSel i 0) []) (natToBools n (e m2).val) :=
          listGetD_map [] false _ tRows (listGetD cert.memSel i 0) hsel_i
        have hgi' := congrArg (fun xs => listGetD xs (listGetD cert.memSel i 0) false) hmapEq
        rw [hm1, hm2] at hgi'
        exact hgi'
      have hmem_eq : listGetD memRows i [] = listGetD tRows (listGetD cert.memSel i 0) [] :=
        listGetD_map 0 [] (listGetD tRows · []) cert.memSel i hi
      rw [← hmem_eq] at hdot_t
      have hrowLen : (listGetD memRows i []).length = n := by
        rw [hmem_eq]
        exact beq_iff_eq.mp (List.all_eq_true.mp htlenAll _ (listGetD_mem [] tRows (listGetD cert.memSel i 0) hsel_i))
      have hspec_i := list_all_enum_at (fun idx row => unitDotSpecB row idx 0 cert.dualVecs)
        memRows 0 i [] hunit hi_m
      simp only [Nat.zero_add] at hspec_i
      have hlen1 : (xorComboB n cert.dualVecs (natToBools cert.memSel.length m1.val)).length = n :=
        xorComboB_length n cert.dualVecs _ hdvlen
      have hlen2 : (xorComboB n cert.dualVecs (natToBools cert.memSel.length m2.val)).length = n :=
        xorComboB_length n cert.dualVecs _ hdvlen
      have he1 : natToBools n (e m1).val = xorComboB n cert.dualVecs (natToBools cert.memSel.length m1.val) := by
        dsimp [e]
        calc natToBools n (boolsToNat (xorComboB n cert.dualVecs (natToBools cert.memSel.length m1.val)))
          _ = natToBools (xorComboB n cert.dualVecs (natToBools cert.memSel.length m1.val)).length
                (boolsToNat (xorComboB n cert.dualVecs (natToBools cert.memSel.length m1.val))) := by rw [hlen1]
          _ = xorComboB n cert.dualVecs (natToBools cert.memSel.length m1.val) := natToBools_boolsToNat _
      have he2 : natToBools n (e m2).val = xorComboB n cert.dualVecs (natToBools cert.memSel.length m2.val) := by
        dsimp [e]
        calc natToBools n (boolsToNat (xorComboB n cert.dualVecs (natToBools cert.memSel.length m2.val)))
          _ = natToBools (xorComboB n cert.dualVecs (natToBools cert.memSel.length m2.val)).length
                (boolsToNat (xorComboB n cert.dualVecs (natToBools cert.memSel.length m2.val))) := by rw [hlen2]
          _ = xorComboB n cert.dualVecs (natToBools cert.memSel.length m2.val) := natToBools_boolsToNat _
      have hi_dv : i < 0 + cert.dualVecs.length := by
        rw [Nat.zero_add, hdlen]
        exact hi
      have hm1Len : (natToBools cert.memSel.length m1.val).length = cert.dualVecs.length := by
        rw [natToBools_length, hdlen]
      have hm2Len : (natToBools cert.memSel.length m2.val).length = cert.dualVecs.length := by
        rw [natToBools_length, hdlen]
      have hb1 := dotB_xor_unitB n (listGetD memRows i []) cert.dualVecs i 0
        (natToBools cert.memSel.length m1.val) hrowLen hdvlen hm1Len (Nat.zero_le _) hi_dv hspec_i
      have hb2 := dotB_xor_unitB n (listGetD memRows i []) cert.dualVecs i 0
        (natToBools cert.memSel.length m2.val) hrowLen hdvlen hm2Len (Nat.zero_le _) hi_dv hspec_i
      simp only [Nat.sub_zero] at hb1 hb2
      rw [he1, he2] at hdot_t
      rw [← hb1, ← hb2, hdot_t]

/-! ### Exact `GF(2)` Rank Additivity for `PartnerCert` (`gf2RankB (qRows ++ tRows) = gf2RankB qRows + cert.memSel.length`) -/

private theorem reduceNat_cons (pm b : Nat) (bs : List (Nat × Nat)) (x : Nat) :
    reduceNat ((pm, b) :: bs) x = reduceStep pm b (reduceNat bs x) := rfl

private theorem reduceStep_eq (pm b cur : Nat) :
    reduceStep pm b cur = if (cur &&& pm) != 0 then cur ^^^ b else cur := by
  dsimp only [reduceStep]
  cases cur with
  | zero =>
      rw [Nat.zero_and]
      rfl
  | succ _ =>
      rfl

private theorem testBit_two_pow_eq (k i : Nat) :
    (2 ^ k).testBit i = (k == i) := by
  rw [Nat.testBit_two_pow]
  cases h : (k == i) with
  | true =>
      have heq : k = i := beq_iff_eq.mp h
      subst heq
      exact decide_eq_true rfl
  | false =>
      have hne : k ≠ i := fun e => by rw [e, nat_beq_self] at h; cases h
      exact decide_eq_false hne

private theorem land_two_pow_bne_zero (x k : Nat) :
    ((x &&& (2 ^ k)) != 0) = x.testBit k := by
  cases h : x.testBit k with
  | true =>
      have hne : x &&& (2 ^ k) ≠ 0 := by
        intro hz
        have ht := congrArg (fun n => n.testBit k) hz
        rw [Nat.testBit_and, h, testBit_two_pow_eq, nat_beq_self, Nat.zero_testBit] at ht
        cases ht
      exact bne_iff_ne.mpr hne
  | false =>
      have hz : x &&& (2 ^ k) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, testBit_two_pow_eq, Nat.zero_testBit]
        cases hki : (k == i) with
        | false => exact Bool.and_false _
        | true =>
            have heq : k = i := beq_iff_eq.mp hki
            subst heq
            rw [h]; rfl
      rw [hz]; rfl

private theorem land_two_pow_eq_zero_iff (x k : Nat) :
    (x &&& (2 ^ k)) = 0 ↔ x.testBit k = false := by
  have h := land_two_pow_bne_zero x k
  constructor
  · intro hz; rw [hz] at h; simpa using h.symm
  · intro hf
    rw [hf] at h
    cases hz : (x &&& (2 ^ k)) with
    | zero => rfl
    | succ m =>
        have : (Nat.succ m != 0) = true := bne_iff_ne.mpr (Nat.succ_ne_zero m)
        rw [hz, this] at h
        cases h

private theorem xor_land_two_pow_eq_zero {u v k : Nat}
    (hu : u &&& (2 ^ k) = 0) (hv : v &&& (2 ^ k) = 0) :
    (u ^^^ v) &&& (2 ^ k) = 0 := by
  rw [land_two_pow_eq_zero_iff] at hu hv ⊢
  rw [Nat.testBit_xor, hu, hv]
  rfl

private theorem reduceStep_xor_pow2 (k b u v : Nat) :
    reduceStep (2 ^ k) b (u ^^^ v) = reduceStep (2 ^ k) b u ^^^ reduceStep (2 ^ k) b v := by
  rw [reduceStep_eq, reduceStep_eq, reduceStep_eq,
      land_two_pow_bne_zero, land_two_pow_bne_zero, land_two_pow_bne_zero, Nat.testBit_xor]
  cases u.testBit k <;> cases v.testBit k <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
    (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor];
     cases u.testBit i <;> cases v.testBit i <;> cases b.testBit i <;> rfl)

private theorem lowestBit_is_pow2 : ∀ (r : Nat), r ≠ 0 →
    ∃ k, r ^^^ (r &&& (r - 1)) = 2 ^ k ∧ r.testBit k = true := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro hr
      cases hmod : r % 2 with
      | zero =>
          have hm0 : r / 2 ≠ 0 := by omega
          have hlt : r / 2 < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr) (by decide : 1 < 2)
          rcases ih (r / 2) hlt hm0 with ⟨k, hpow, hbit⟩
          refine ⟨k + 1, ?_, ?_⟩
          · apply Nat.eq_of_testBit_eq
            intro i
            cases i with
            | zero =>
                have hr0 : r.testBit 0 = false := by
                  rw [Nat.testBit_zero, hmod]; rfl
                have hpow0 : (2 ^ (k + 1)).testBit 0 = false := by
                  rw [testBit_two_pow_eq]; rfl
                rw [Nat.testBit_xor, Nat.testBit_and, hr0, hpow0]
                rfl
            | succ j =>
                have hsub : (r - 1) / 2 = r / 2 - 1 := by omega
                rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hsub,
                    ← Nat.testBit_and, ← Nat.testBit_xor, hpow, testBit_two_pow_eq, testBit_two_pow_eq]
                cases hkj : (k == j) with
                | true =>
                    have heq : k = j := beq_iff_eq.mp hkj
                    subst heq
                    exact (nat_beq_self (k + 1)).symm
                | false =>
                    have hne_kj : k ≠ j := fun e => by rw [e, nat_beq_self] at hkj; cases hkj
                    have hne : k + 1 ≠ j + 1 := fun h => hne_kj (Nat.succ.inj h)
                    exact (beq_false_of_ne hne).symm
          · rw [Nat.testBit_succ]; exact hbit
      | succ rem =>
          have hrem1 : r % 2 = 1 := by omega
          refine ⟨0, ?_, ?_⟩
          · apply Nat.eq_of_testBit_eq
            intro i
            cases i with
            | zero =>
                have hr0 : r.testBit 0 = true := by
                  rw [Nat.testBit_zero, hrem1]; rfl
                have hr10 : (r - 1).testBit 0 = false := by
                  rw [Nat.testBit_zero]
                  have h0 : (r - 1) % 2 = 0 := by omega
                  rw [h0]; rfl
                rw [Nat.testBit_xor, Nat.testBit_and, hr0, hr10, testBit_two_pow_eq]
                rfl
            | succ j =>
                have hsub : (r - 1) / 2 = r / 2 := by omega
                rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hsub,
                    Bool.and_self, Bool.xor_self, testBit_two_pow_eq]
                rfl
          · rw [Nat.testBit_zero, hrem1]; rfl

private def ValidBasis : List (Nat × Nat) → Prop
  | [] => True
  | (pm, b) :: bs =>
      ValidBasis bs ∧
      (∃ k, pm = 2 ^ k ∧ b.testBit k = true) ∧
      (∀ p ∈ bs, b &&& p.1 = 0)

private theorem reduceNat_zero (basis : List (Nat × Nat)) :
    reduceNat basis 0 = 0 := by
  induction basis with
  | nil => rfl
  | cons p bs ih =>
      simp only [reduceNat, List.foldr_cons] at ih ⊢
      rw [ih]; rfl

private theorem reduceNat_xor : ∀ (basis : List (Nat × Nat)),
    ValidBasis basis → ∀ u v, reduceNat basis (u ^^^ v) = reduceNat basis u ^^^ reduceNat basis v
  | [], _, _, _ => rfl
  | (pm, b) :: bs, ⟨hbs, ⟨k, hpm, _⟩, _⟩, u, v => by
      rw [reduceNat_cons, reduceNat_cons, reduceNat_cons, reduceNat_xor bs hbs u v, hpm]
      exact reduceStep_xor_pow2 k b (reduceNat bs u) (reduceNat bs v)

private theorem reduceNat_clears_pivots : ∀ (basis : List (Nat × Nat)),
    ValidBasis basis → ∀ x, ∀ p ∈ basis, reduceNat basis x &&& p.1 = 0
  | [], _, _, _, hp => nomatch hp
  | (pm, b) :: bs, ⟨hbs, ⟨k, hpm, hbit⟩, hclear⟩, x, p, hp => by
      rw [reduceNat_cons]
      have hprev := reduceNat_clears_pivots bs hbs x
      rw [reduceStep_eq, hpm, land_two_pow_bne_zero]
      rcases List.mem_cons.mp hp with rfl | hp'
      · cases hxb : (reduceNat bs x).testBit k with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hpm]
            exact (land_two_pow_eq_zero_iff _ k).mpr hxb
        | true =>
            simp only [↓reduceIte]
            rw [hpm, land_two_pow_eq_zero_iff, Nat.testBit_xor, hxb, hbit]
            rfl
      · have hpx : reduceNat bs x &&& p.1 = 0 := hprev p hp'
        have hpb : b &&& p.1 = 0 := hclear p hp'
        cases (reduceNat bs x).testBit k with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hpx
        | true =>
            simp only [↓reduceIte]
            apply Nat.eq_of_testBit_eq
            intro i
            have hx0 := congrArg (fun n => n.testBit i) hpx
            have hb0 := congrArg (fun n => n.testBit i) hpb
            rw [Nat.testBit_and, Nat.zero_testBit] at hx0 hb0 ⊢
            rw [Nat.testBit_xor, Bool.and_xor_distrib_right, hx0, hb0]
            rfl

private theorem reduceNat_eq_self_of_clear : ∀ (basis : List (Nat × Nat)) (x : Nat),
    (∀ p ∈ basis, x &&& p.1 = 0) → reduceNat basis x = x
  | [], _, _ => rfl
  | (pm, b) :: bs, x, hclear => by
      rw [reduceNat_cons]
      have htail : reduceNat bs x = x :=
        reduceNat_eq_self_of_clear bs x (fun p hp => hclear p (List.mem_cons_of_mem _ hp))
      rw [htail, reduceStep_eq]
      have h0 : x &&& pm = 0 := hclear (pm, b) List.mem_cons_self
      rw [h0]; rfl

private theorem reduceNat_mem_zero : ∀ (basis : List (Nat × Nat)),
    ValidBasis basis → ∀ p ∈ basis, reduceNat basis p.2 = 0
  | [], _, _, hp => nomatch hp
  | (pm, b) :: bs, ⟨hbs, ⟨k, hpm, hbit⟩, hclear⟩, p, hp => by
      rw [reduceNat_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only
        rw [reduceNat_eq_self_of_clear bs b hclear, reduceStep_eq, hpm, land_two_pow_bne_zero, hbit,
            if_pos rfl, Nat.xor_self]
      · rw [reduceNat_mem_zero bs hbs p hp']
        rfl

private theorem validBasis_insertPivotNat (basis : List (Nat × Nat)) (hb : ValidBasis basis) (r : Nat) :
    ValidBasis (insertPivotNat basis r) := by
  dsimp only [insertPivotNat]
  cases hr : (r == 0) with
  | true => rw [if_pos rfl]; exact hb
  | false =>
      rw [if_neg Bool.false_ne_true]
      cases hred : (reduceNat basis r == 0) with
      | true => rw [if_pos rfl]; exact hb
      | false =>
          rw [if_neg Bool.false_ne_true]
          have hne : reduceNat basis r ≠ 0 := fun h => by rw [h] at hred; cases hred
          exact ⟨hb, lowestBit_is_pow2 _ hne, reduceNat_clears_pivots basis hb r⟩

private theorem reduceNat_insertPivotNat_zero (basis : List (Nat × Nat)) (_hb : ValidBasis basis)
    (r x : Nat) (hx : reduceNat basis x = 0) :
    reduceNat (insertPivotNat basis r) x = 0 := by
  dsimp only [insertPivotNat]
  cases hr : (r == 0) with
  | true => rw [if_pos rfl]; exact hx
  | false =>
      rw [if_neg Bool.false_ne_true]
      cases hred : (reduceNat basis r == 0) with
      | true => rw [if_pos rfl]; exact hx
      | false =>
          rw [if_neg Bool.false_ne_true, reduceNat_cons, hx]; rfl

private theorem reduceNat_insertPivotNat_self (basis : List (Nat × Nat)) (_hb : ValidBasis basis) (r : Nat) :
    reduceNat (insertPivotNat basis r) r = 0 := by
  dsimp only [insertPivotNat]
  cases hr : (r == 0) with
  | true =>
      have h0 : r = 0 := beq_iff_eq.mp hr
      subst h0; rw [if_pos rfl]; exact reduceNat_zero basis
  | false =>
      rw [if_neg Bool.false_ne_true]
      cases hred : (reduceNat basis r == 0) with
      | true =>
          rw [if_pos rfl]
          exact beq_iff_eq.mp hred
      | false =>
          rw [if_neg Bool.false_ne_true, reduceNat_cons]
          have hne : reduceNat basis r ≠ 0 := fun h => by rw [h] at hred; cases hred
          rcases lowestBit_is_pow2 (reduceNat basis r) hne with ⟨k, hpow, hbit⟩
          rw [reduceStep_eq, hpow, land_two_pow_bne_zero, hbit, if_pos rfl, Nat.xor_self]

private inductive InSpanNat (rows : List Nat) : Nat → Prop where
  | zero : InSpanNat rows 0
  | mem {r : Nat} : r ∈ rows → InSpanNat rows r
  | xor {x y : Nat} : InSpanNat rows x → InSpanNat rows y → InSpanNat rows (x ^^^ y)

private theorem inSpanNat_mono {r1 r2 : List Nat} (h : ∀ x ∈ r1, InSpanNat r2 x)
    {v : Nat} (hv : InSpanNat r1 v) : InSpanNat r2 v := by
  induction hv with
  | zero => exact InSpanNat.zero
  | mem hm => exact h _ hm
  | xor _ _ ih1 ih2 => exact InSpanNat.xor ih1 ih2

private theorem reduceNat_xor_inSpan (rows : List Nat) :
    ∀ (basis : List (Nat × Nat)),
      (∀ p ∈ basis, InSpanNat rows p.2) →
      ∀ x, InSpanNat rows (x ^^^ reduceNat basis x)
  | [], _, x => by
      simp only [reduceNat, List.foldr_nil, Nat.xor_self]
      exact InSpanNat.zero
  | (pm, b) :: bs, hmem, x => by
      have ih := reduceNat_xor_inSpan rows bs (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) x
      have hb : InSpanNat rows b := hmem (pm, b) List.mem_cons_self
      rw [reduceNat_cons, reduceStep_eq]
      cases hcond : ((reduceNat bs x &&& pm) != 0) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
      | true =>
          simp only [↓reduceIte]
          have hcomb := InSpanNat.xor ih hb
          simpa [Nat.xor_assoc] using hcomb

private theorem foldl_insertPivotNat_spec (rows : List Nat) :
    ∀ (xs : List Nat) (init : List (Nat × Nat)),
      (∀ r ∈ xs, InSpanNat rows r) →
      ValidBasis init →
      (∀ p ∈ init, InSpanNat rows p.2) →
      let out := xs.foldl insertPivotNat init
      ValidBasis out ∧
      (∀ p ∈ out, InSpanNat rows p.2) ∧
      (∀ x, reduceNat init x = 0 → reduceNat out x = 0) ∧
      (∀ r ∈ xs, reduceNat out r = 0)
  | [], init, _, hvb, hsp =>
      ⟨hvb, hsp, fun _ h => h, fun _ hr => nomatch hr⟩
  | r :: rs, init, hxs, hvb, hsp => by
      have hrSp : InSpanNat rows r := hxs r List.mem_cons_self
      have hrsSp : ∀ y ∈ rs, InSpanNat rows y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hvb1 : ValidBasis (insertPivotNat init r) := validBasis_insertPivotNat init hvb r
      have hsp1 : ∀ p ∈ insertPivotNat init r, InSpanNat rows p.2 := by
        intro p hp
        dsimp only [insertPivotNat] at hp
        cases hr0 : (r == 0) with
        | true =>
            rw [hr0, if_pos rfl] at hp
            exact hsp p hp
        | false =>
            rw [hr0, if_neg Bool.false_ne_true] at hp
            cases hred0 : (reduceNat init r == 0) with
            | true =>
                rw [hred0, if_pos rfl] at hp
                exact hsp p hp
            | false =>
                rw [hred0, if_neg Bool.false_ne_true] at hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · dsimp only
                  have hdiff := reduceNat_xor_inSpan rows init hsp r
                  have hcomb := InSpanNat.xor hrSp hdiff
                  have heq : r ^^^ (r ^^^ reduceNat init r) = reduceNat init r := by
                    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                  rwa [heq] at hcomb
                · exact hsp p hp'
      rcases foldl_insertPivotNat_spec rows rs (insertPivotNat init r) hrsSp hvb1 hsp1 with
        ⟨hvbOut, hspOut, hpresOut, hmemOut⟩
      refine ⟨hvbOut, hspOut, ?_, ?_⟩
      · intro x hx
        exact hpresOut x (reduceNat_insertPivotNat_zero init hvb r x hx)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hpresOut y (reduceNat_insertPivotNat_self init hvb y)
        · exact hmemOut y hy'

private theorem inSpanNat_iff_reduceNat_zero (rows : List Nat) (x : Nat) :
    InSpanNat rows x ↔ reduceNat (rows.foldl insertPivotNat []) x = 0 := by
  have hspec := foldl_insertPivotNat_spec rows rows [] (fun r hr => InSpanNat.mem hr) trivial
    (fun _ hp => nomatch hp)
  rcases hspec with ⟨hvb, hsp, _, hzero⟩
  constructor
  · intro hx
    induction hx with
    | zero => exact reduceNat_zero _
    | mem hr => exact hzero _ hr
    | xor _ _ ih1 ih2 =>
        rw [reduceNat_xor _ hvb, ih1, ih2]; rfl
  · intro hred
    have hdiff := reduceNat_xor_inSpan rows _ hsp x
    rw [hred, Nat.xor_zero] at hdiff
    exact hdiff

private def evalBasis : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (_, b) :: bs, mask => (if mask % 2 == 1 then b else 0) ^^^ evalBasis bs (mask / 2)

private def coordsBasis : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (pm, b) :: bs, x =>
      let bit := if (reduceNat bs x &&& pm) != 0 then 1 else 0
      let x' := if bit == 1 then x ^^^ b else x
      bit + 2 * coordsBasis bs x'

private theorem coordsBasis_lt : ∀ (basis : List (Nat × Nat)) (x : Nat),
    coordsBasis basis x < 2 ^ basis.length
  | [], _ => Nat.zero_lt_one
  | (pm, b) :: bs, x => by
      dsimp only [coordsBasis, List.length_cons]
      rw [Nat.pow_succ, Nat.mul_comm]
      cases ((reduceNat bs x &&& pm) != 0) with
      | false =>
          have h01 : (0 == 1) = false := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, h01]
          have ih := coordsBasis_lt bs x
          omega
      | true =>
          have h11 : (1 == 1) = true := rfl
          simp only [↓reduceIte, h11]
          have ih := coordsBasis_lt bs (x ^^^ b)
          omega

private theorem reduceNat_evalBasis_zero : ∀ (basis : List (Nat × Nat)),
    ValidBasis basis → ∀ mask, reduceNat basis (evalBasis basis mask) = 0
  | [], _, _ => rfl
  | (pm, b) :: bs, hvb, mask => by
      dsimp only [evalBasis]
      rw [reduceNat_xor ((pm, b) :: bs) hvb]
      have h1 : reduceNat ((pm, b) :: bs) (if mask % 2 == 1 then b else 0) = 0 := by
        cases (mask % 2 == 1) with
        | false => exact reduceNat_zero _
        | true => exact reduceNat_mem_zero ((pm, b) :: bs) hvb (pm, b) List.mem_cons_self
      have h2 : reduceNat ((pm, b) :: bs) (evalBasis bs (mask / 2)) = 0 := by
        simp only [reduceNat, List.foldr_cons]
        have iht : reduceNat bs (evalBasis bs (mask / 2)) = 0 :=
          reduceNat_evalBasis_zero bs hvb.1 (mask / 2)
        show reduceStep pm b (reduceNat bs (evalBasis bs (mask / 2))) = 0
        rw [iht]; rfl
      rw [h1, h2]; rfl

private theorem evalBasis_inj : ∀ (basis : List (Nat × Nat)),
    ValidBasis basis → ∀ m1 m2, m1 < 2 ^ basis.length → m2 < 2 ^ basis.length →
      evalBasis basis m1 = evalBasis basis m2 → m1 = m2
  | [], _, m1, m2, hm1, hm2, _ => by
      simp only [List.length_nil, Nat.pow_zero] at hm1 hm2
      omega
  | (pm, b) :: bs, ⟨hbs, ⟨k, hpm, hbit⟩, hclear⟩, m1, m2, hm1, hm2, heq => by
      have hbne : b ≠ 0 := by
        intro hb0; rw [hb0, Nat.zero_testBit] at hbit; cases hbit
      have hred_eval : ∀ m, reduceNat bs (evalBasis ((pm, b) :: bs) m) = if m % 2 == 1 then b else 0 := by
        intro m
        dsimp only [evalBasis]
        rw [reduceNat_xor bs hbs, reduceNat_evalBasis_zero bs hbs (m / 2), Nat.xor_zero]
        cases (m % 2 == 1) with
        | false => exact reduceNat_zero bs
        | true => exact reduceNat_eq_self_of_clear bs b hclear
      have hred_eq : (if m1 % 2 == 1 then b else 0) = (if m2 % 2 == 1 then b else 0) := by
        rw [← hred_eval m1, ← hred_eval m2, heq]
      have hmod : m1 % 2 = m2 % 2 := by
        cases h1 : (m1 % 2 == 1) <;> cases h2 : (m2 % 2 == 1)
        · have h1ne : m1 % 2 ≠ 1 := fun e => by rw [e] at h1; cases h1
          have h2ne : m2 % 2 ≠ 1 := fun e => by rw [e] at h2; cases h2
          omega
        · rw [h1, h2, if_neg Bool.false_ne_true, if_pos rfl] at hred_eq
          exact False.elim (hbne hred_eq.symm)
        · rw [h1, h2, if_pos rfl, if_neg Bool.false_ne_true] at hred_eq
          exact False.elim (hbne hred_eq)
        · have : m1 % 2 = 1 := beq_iff_eq.mp h1
          have : m2 % 2 = 1 := beq_iff_eq.mp h2
          omega
      dsimp only [evalBasis] at heq
      rw [hmod] at heq
      have htail : evalBasis bs (m1 / 2) = evalBasis bs (m2 / 2) := by
        have hx := congrArg (fun z => (if m2 % 2 == 1 then b else 0) ^^^ z) heq
        simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hx
      simp only [List.length_cons, Nat.pow_succ] at hm1 hm2
      have hdiv := evalBasis_inj bs hbs (m1 / 2) (m2 / 2) (by omega) (by omega) htail
      omega

private theorem evalBasis_coordsBasis : ∀ (basis : List (Nat × Nat)),
    ValidBasis basis → ∀ x, reduceNat basis x = 0 → evalBasis basis (coordsBasis basis x) = x
  | [], _, x, hx => by
      dsimp [reduceNat] at hx
      exact hx.symm
  | (pm, b) :: bs, ⟨hbs, ⟨k, hpm, hbit⟩, hclear⟩, x, hx => by
      simp only [reduceNat, List.foldr_cons] at hx
      change reduceStep pm b (reduceNat bs x) = 0 at hx
      rw [reduceStep_eq] at hx
      dsimp only [coordsBasis, evalBasis]
      cases htest : ((reduceNat bs x &&& pm) != 0) with
      | false =>
          have h01 : (0 == 1) = false := rfl
          simp only [htest, Bool.false_eq_true, ↓reduceIte, h01] at hx ⊢
          have hmod0 : ((0 + 2 * coordsBasis bs x) % 2 == 1) = false := by
            have h0 : (0 + 2 * coordsBasis bs x) % 2 = 0 := by omega
            rw [h0]; rfl
          have hdiv0 : (0 + 2 * coordsBasis bs x) / 2 = coordsBasis bs x := by omega
          rw [hmod0, hdiv0]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
          exact evalBasis_coordsBasis bs hbs x hx
      | true =>
          have h11 : (1 == 1) = true := rfl
          simp only [htest, ↓reduceIte, h11] at hx ⊢
          have hmod1 : ((1 + 2 * coordsBasis bs (x ^^^ b)) % 2 == 1) = true := by
            have h1 : (1 + 2 * coordsBasis bs (x ^^^ b)) % 2 = 1 := by omega
            rw [h1]; rfl
          have hdiv1 : (1 + 2 * coordsBasis bs (x ^^^ b)) / 2 = coordsBasis bs (x ^^^ b) := by omega
          have hred_xb : reduceNat bs (x ^^^ b) = 0 := by
            rw [reduceNat_xor bs hbs, reduceNat_eq_self_of_clear bs b hclear]
            exact hx
          rw [hmod1, hdiv1]
          simp only [↓reduceIte]
          rw [evalBasis_coordsBasis bs hbs (x ^^^ b) hred_xb,
              Nat.xor_comm x b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem two_pow_le_imp_le : ∀ {a b : Nat}, 2 ^ a ≤ 2 ^ b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => by
      have : 2 ≤ 2 ^ (a + 1) := by
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        omega
      omega
  | a + 1, b + 1, h => by
      rw [Nat.pow_succ, Nat.pow_succ] at h
      exact Nat.succ_le_succ (two_pow_le_imp_le (by omega))

private theorem validBasis_length_le_of_kernel_imp (b1 b2 : List (Nat × Nat))
    (hb1 : ValidBasis b1) (hb2 : ValidBasis b2)
    (himp : ∀ x, reduceNat b1 x = 0 → reduceNat b2 x = 0) :
    b1.length ≤ b2.length := by
  let f : Fin (2 ^ b1.length) → Fin (2 ^ b2.length) :=
    fun m => ⟨coordsBasis b2 (evalBasis b1 m.val), coordsBasis_lt b2 _⟩
  have hinj : ∀ m1 m2 : Fin (2 ^ b1.length), f m1 = f m2 → m1 = m2 := by
    intro m1 m2 hfm
    have hv : coordsBasis b2 (evalBasis b1 m1.val) = coordsBasis b2 (evalBasis b1 m2.val) :=
      congrArg Fin.val hfm
    have h1 : reduceNat b2 (evalBasis b1 m1.val) = 0 := himp _ (reduceNat_evalBasis_zero b1 hb1 m1.val)
    have h2 : reduceNat b2 (evalBasis b1 m2.val) = 0 := himp _ (reduceNat_evalBasis_zero b1 hb1 m2.val)
    have hev : evalBasis b1 m1.val = evalBasis b1 m2.val := by
      rw [← evalBasis_coordsBasis b2 hb2 _ h1, ← evalBasis_coordsBasis b2 hb2 _ h2, hv]
    exact Fin.ext (evalBasis_inj b1 hb1 m1.val m2.val m1.isLt m2.isLt hev)
  exact two_pow_le_imp_le (fin_injective_le _ _ f hinj)

private theorem gf2RankNat_eq_of_span_eq (r1 r2 : List Nat)
    (heq : ∀ x, InSpanNat r1 x ↔ InSpanNat r2 x) :
    gf2RankNat r1 = gf2RankNat r2 := by
  have hb1 : ValidBasis (r1.foldl insertPivotNat []) :=
    (foldl_insertPivotNat_spec r1 r1 [] (fun r hr => InSpanNat.mem hr) trivial (fun _ h => nomatch h)).1
  have hb2 : ValidBasis (r2.foldl insertPivotNat []) :=
    (foldl_insertPivotNat_spec r2 r2 [] (fun r hr => InSpanNat.mem hr) trivial (fun _ h => nomatch h)).1
  have h12 : (r1.foldl insertPivotNat []).length ≤ (r2.foldl insertPivotNat []).length :=
    validBasis_length_le_of_kernel_imp _ _ hb1 hb2 (fun x hx =>
      (inSpanNat_iff_reduceNat_zero r2 x).mp ((heq x).mp ((inSpanNat_iff_reduceNat_zero r1 x).mpr hx)))
  have h21 : (r2.foldl insertPivotNat []).length ≤ (r1.foldl insertPivotNat []).length :=
    validBasis_length_le_of_kernel_imp _ _ hb2 hb1 (fun x hx =>
      (inSpanNat_iff_reduceNat_zero r1 x).mp ((heq x).mpr ((inSpanNat_iff_reduceNat_zero r2 x).mpr hx)))
  exact Nat.le_antisymm h12 h21

private theorem packBoolRow_eq_boolsToNat : ∀ (bs : List Bool), packBoolRow bs = boolsToNat bs
  | [] => rfl
  | b :: bs => by
      simp only [packBoolRow, boolsToNat, packBoolRow_eq_boolsToNat bs]
      have hshl : boolsToNat bs <<< 1 = 2 * boolsToNat bs := by
        rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
      rw [hshl]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero, Nat.zero_add]
      | true =>
          simp only [↓reduceIte]
          apply Nat.eq_of_testBit_eq
          intro i
          cases i with
          | zero =>
              rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
              have h0 : (2 * boolsToNat bs) % 2 = 0 := by omega
              have h1 : (1 + 2 * boolsToNat bs) % 2 = 1 := by omega
              have h2 : (1 : Nat) % 2 = 1 := rfl
              rw [h0, h1, h2]; rfl
          | succ j =>
              rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
              have h1 : (1 + 2 * boolsToNat bs) / 2 = boolsToNat bs := by omega
              have h2 : (2 * boolsToNat bs) / 2 = boolsToNat bs := by omega
              have h3 : (1 : Nat) / 2 = 0 := by decide
              rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]

private theorem mod_two_beq_one_eq_testBit_zero (z : Nat) :
    (z % 2 == 1) = z.testBit 0 := by
  rw [Nat.testBit_zero]
  have hlt : z % 2 < 2 := Nat.mod_lt z (by decide : 0 < 2)
  cases h : z % 2 with
  | zero => rfl
  | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl

private theorem natToBools_xor_eq : ∀ (n x y : Nat),
    natToBools n (x ^^^ y) = xorB (natToBools n x) (natToBools n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
      simp only [natToBools, xorB]
      have h0 : ((x ^^^ y) % 2 == 1) = xor (x % 2 == 1) (y % 2 == 1) := by
        rw [mod_two_beq_one_eq_testBit_zero, mod_two_beq_one_eq_testBit_zero,
            mod_two_beq_one_eq_testBit_zero, Nat.testBit_xor]
      have hdiv : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_xor]
      rw [h0, hdiv, natToBools_xor_eq n (x / 2) (y / 2)]

private theorem xor_lt_two_pow : ∀ {n x y : Nat}, x < 2 ^ n → y < 2 ^ n → x ^^^ y < 2 ^ n := by
  intro n
  induction n with
  | zero =>
      intro x y hx hy
      simp only [Nat.pow_zero] at hx hy ⊢
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0; decide
  | succ k ih =>
      intro x y hx hy
      rw [Nat.pow_succ] at hx hy ⊢
      have hdiv : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_xor]
      have hrec : (x ^^^ y) / 2 < 2 ^ k := by
        rw [hdiv]
        exact ih (by omega) (by omega)
      omega

private theorem packBoolRow_xorB (a b : List Bool) (h : a.length = b.length) :
    packBoolRow (xorB a b) = packBoolRow a ^^^ packBoolRow b := by
  rw [packBoolRow_eq_boolsToNat, packBoolRow_eq_boolsToNat, packBoolRow_eq_boolsToNat]
  have hlt : boolsToNat a ^^^ boolsToNat b < 2 ^ a.length :=
    xor_lt_two_pow (boolsToNat_lt a) (h ▸ boolsToNat_lt b)
  rw [← boolsToNat_natToBools a.length _ hlt, natToBools_xor_eq,
      natToBools_boolsToNat a, h, natToBools_boolsToNat b]

private theorem packBoolRow_replicate_false : ∀ (n : Nat), packBoolRow (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, packBoolRow, packBoolRow_replicate_false n]
      rfl

private theorem inSpanNat_pack_xorComboB (n : Nat) :
    ∀ (rows : List (List Bool)) (mask : List Bool),
      (rows.all (·.length == n)) = true →
      InSpanNat (rows.map packBoolRow) (packBoolRow (xorComboB n rows mask))
  | [], _, _ => by
      simp only [xorComboB, packBoolRow_replicate_false]
      exact InSpanNat.zero
  | _ :: _, [], _ => by
      simp only [xorComboB, packBoolRow_replicate_false]
      exact InSpanNat.zero
  | row :: rest, m :: ms, hall => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      have h1 : (if m then row else List.replicate n false).length = n := by
        cases m
        · exact List.length_replicate
        · exact hall.1
      have h2 : (xorComboB n rest ms).length = n := xorComboB_length n rest ms hall.2
      simp only [xorComboB]
      rw [packBoolRow_xorB _ _ (h1.trans h2.symm)]
      have ih := inSpanNat_pack_xorComboB n rest ms hall.2
      have iht : InSpanNat ((row :: rest).map packBoolRow) (packBoolRow (xorComboB n rest ms)) :=
        inSpanNat_mono (fun x hx => InSpanNat.mem (List.mem_cons_of_mem _ hx)) ih
      cases m with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, packBoolRow_replicate_false, Nat.zero_xor]
          exact iht
      | true =>
          simp only [↓reduceIte]
          exact InSpanNat.xor (InSpanNat.mem List.mem_cons_self) iht

private theorem dotB_natToBools_inSpan_false (n : Nat) (v : List Bool) (pref : List (List Bool))
    (hlen : (pref.all (·.length == n)) = true)
    (horth : ∀ p ∈ pref, dotB p v = false) :
    ∀ x, InSpanNat (pref.map packBoolRow) x → dotB (natToBools n x) v = false := by
  intro x hx
  induction hx with
  | zero =>
      have hrep : natToBools n 0 = List.replicate n false := by
        clear hlen horth
        induction n with
        | zero => rfl
        | succ k ihk => simp only [natToBools, List.replicate_succ, ihk]; rfl
      rw [hrep]
      exact dotB_rep_false_left n v
  | mem hm =>
      rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      have hpl : p.length = n := beq_iff_eq.mp (List.all_eq_true.mp hlen p hp)
      rw [packBoolRow_eq_boolsToNat, ← hpl, natToBools_boolsToNat]
      exact horth p hp
  | xor _ _ ih1 ih2 =>
      rw [natToBools_xor_eq, dotB_xor_left _ _ _ (by rw [natToBools_length, natToBools_length]), ih1, ih2]
      rfl

private theorem unitDotSpecB_at (row : List Bool) (targetIdx : Nat) :
    ∀ (vs : List (List Bool)) (off j : Nat),
      unitDotSpecB row targetIdx off vs = true →
      j < vs.length →
      dotB row (listGetD vs j []) = ((off + j) == targetIdx)
  | [], _, j, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | v :: vs, off, 0, hspec, _ => by
      simp only [unitDotSpecB, Bool.and_eq_true] at hspec
      simpa [listGetD, Nat.add_zero] using beq_iff_eq.mp hspec.1
  | _ :: vs, off, j + 1, hspec, hj => by
      simp only [unitDotSpecB, Bool.and_eq_true] at hspec
      have h := unitDotSpecB_at row targetIdx vs (off + 1) j hspec.2 (Nat.lt_of_succ_lt_succ hj)
      have hidx : off + 1 + j = off + (j + 1) := by omega
      rw [hidx] at h
      exact h

private theorem foldl_insertPivotNat_append_indep (n : Nat) (dualVecs : List (List Bool)) :
    ∀ (ms pref : List (List Bool)) (off : Nat),
      (pref.all (·.length == n)) = true →
      (ms.all (·.length == n)) = true →
      off + ms.length ≤ dualVecs.length →
      (∀ i, i < ms.length → ∀ p ∈ pref, dotB p (listGetD dualVecs (off + i) []) = false) →
      (∀ j i, j < ms.length → i < ms.length →
        dotB (listGetD ms j []) (listGetD dualVecs (off + i) []) = (i == j)) →
      ((ms.map packBoolRow).foldl insertPivotNat ((pref.map packBoolRow).foldl insertPivotNat [])).length =
        ((pref.map packBoolRow).foldl insertPivotNat []).length + ms.length
  | [], pref, _, _, _, _, _, _ =>
      (Nat.add_zero _).symm
  | mr :: ms', pref, off, hplen, hmlen, hbound, hporth, hmunit => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hmlen
      let basis := (pref.map packBoolRow).foldl insertPivotNat []
      let v0 := listGetD dualVecs (off + 0) []
      have hmr_true : dotB mr v0 = true := by
        have h := hmunit 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        exact h
      have hmr_ne_zero : packBoolRow mr ≠ 0 := by
        intro h0
        have hnat : natToBools n (packBoolRow mr) = mr := by
          rw [packBoolRow_eq_boolsToNat, ← hmlen.1, natToBools_boolsToNat]
        have hrep : natToBools n 0 = List.replicate n false := by
          clear hplen hmlen hbound hporth hmunit hmr_true h0 hnat
          induction n with
          | zero => rfl
          | succ k ihk => simp only [natToBools, List.replicate_succ, ihk]; rfl
        rw [h0, hrep] at hnat
        rw [← hnat, dotB_rep_false_left] at hmr_true
        cases hmr_true
      have hred_ne_zero : reduceNat basis (packBoolRow mr) ≠ 0 := by
        intro hred0
        have hsp := (inSpanNat_iff_reduceNat_zero (pref.map packBoolRow) (packBoolRow mr)).mpr hred0
        have hfalse := dotB_natToBools_inSpan_false n v0 pref hplen
          (hporth 0 (Nat.zero_lt_succ _)) (packBoolRow mr) hsp
        rw [packBoolRow_eq_boolsToNat, ← hmlen.1, natToBools_boolsToNat] at hfalse
        rw [hfalse] at hmr_true
        cases hmr_true
      have hstep_len : (insertPivotNat basis (packBoolRow mr)).length = basis.length + 1 := by
        dsimp only [insertPivotNat]
        have h1 : (packBoolRow mr == 0) = false := by
          cases h : (packBoolRow mr == 0)
          · rfl
          · exact False.elim (hmr_ne_zero (beq_iff_eq.mp h))
        have h2 : (reduceNat basis (packBoolRow mr) == 0) = false := by
          cases h : (reduceNat basis (packBoolRow mr) == 0)
          · rfl
          · exact False.elim (hred_ne_zero (beq_iff_eq.mp h))
        rw [h1, if_neg Bool.false_ne_true, h2, if_neg Bool.false_ne_true]
        rfl
      have hnext_basis :
          insertPivotNat basis (packBoolRow mr) =
          (((pref ++ [mr]).map packBoolRow).foldl insertPivotNat []) := by
        simp only [basis, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
          List.foldl_cons, List.foldl_nil]
      have hplen' : ((pref ++ [mr]).all (·.length == n)) = true := by
        rw [List.all_append, hplen]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, beq_iff_eq]
        exact hmlen.1
      have hbound' : (off + 1) + ms'.length ≤ dualVecs.length := by
        simp only [List.length_cons] at hbound; omega
      have hporth' : ∀ i, i < ms'.length → ∀ p ∈ pref ++ [mr],
          dotB p (listGetD dualVecs ((off + 1) + i) []) = false := by
        intro i hi p hp
        have hidx : (off + 1) + i = off + (i + 1) := by omega
        rw [hidx]
        rcases List.mem_append.mp hp with hp' | hpmr
        · exact hporth (i + 1) (Nat.succ_lt_succ hi) p hp'
        · simp only [List.mem_singleton] at hpmr
          subst hpmr
          have hu := hmunit 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi)
          have hne : ((i + 1) == 0) = false := rfl
          rw [hne] at hu
          exact hu
      have hmunit' : ∀ j i, j < ms'.length → i < ms'.length →
          dotB (listGetD ms' j []) (listGetD dualVecs ((off + 1) + i) []) = (i == j) := by
        intro j i hj hi
        have hidx : (off + 1) + i = off + (i + 1) := by omega
        rw [hidx]
        have hu := hmunit (j + 1) (i + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hi)
        have hbeq : ((i + 1) == (j + 1)) = (i == j) := by
          cases h : (i == j) with
          | true =>
              have heq : i = j := beq_iff_eq.mp h
              subst heq
              exact nat_beq_self (i + 1)
          | false =>
              have hne : i ≠ j := fun e => by rw [e, nat_beq_self] at h; cases h
              exact beq_false_of_ne (fun e => hne (Nat.succ.inj e))
        rw [hbeq] at hu
        exact hu
      have ih := foldl_insertPivotNat_append_indep n dualVecs ms' (pref ++ [mr]) (off + 1)
        hplen' hmlen.2 hbound' hporth' hmunit'
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      rw [show (pref.map packBoolRow).foldl insertPivotNat [] = basis from rfl,
          hnext_basis, ih, ← hnext_basis, hstep_len]
      omega

private theorem mem_exists_listGetD {α : Type} (d : α) : ∀ (xs : List α) (x : α),
    x ∈ xs → ∃ j, j < xs.length ∧ listGetD xs j d = x
  | [], _, hx => nomatch hx
  | a :: as, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · rcases mem_exists_listGetD d as x hx' with ⟨j, hj, hget⟩
        exact ⟨j + 1, Nat.succ_lt_succ hj, hget⟩

/-- Exact constructive `GF(2)` rank additivity theorem for any verified `PartnerCert`:
`gf2RankB (qRows ++ tRows) = gf2RankB qRows + cert.memSel.length`. -/
theorem partnerCert_gf2RankB_additivity (n : Nat) (qRows tRows : List (List Bool))
    (cert : PartnerCert) (hcert : verifyPartnerCert n qRows tRows cert = true) :
    gf2RankB (qRows ++ tRows) = gf2RankB qRows + cert.memSel.length := by
  have hcert' := hcert
  simp only [verifyPartnerCert, Bool.and_eq_true, beq_iff_eq] at hcert'
  rcases hcert' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hqlenAll, htlenAll⟩, hsel⟩, hdlen⟩, _⟩, _⟩, _⟩, hqz⟩, hunit⟩, hrecon⟩
  let memRows := cert.memSel.map (listGetD tRows · [])
  have hmlenAll : (memRows.all (·.length == n)) = true := by
    apply List.all_eq_true.mpr
    intro mr hmr
    rcases List.mem_map.mp hmr with ⟨idx, hidx, rfl⟩
    have hidxLt : idx < tRows.length := decide_eq_true_iff.mp (List.all_eq_true.mp hsel idx hidx)
    exact List.all_eq_true.mp htlenAll _ (listGetD_mem [] tRows idx hidxLt)
  have hspan : ∀ x, InSpanNat ((qRows ++ tRows).map packBoolRow) x ↔
      InSpanNat ((qRows ++ memRows).map packBoolRow) x := by
    intro x
    constructor
    · apply inSpanNat_mono
      intro y hy
      rcases List.mem_map.mp hy with ⟨row, hrow, rfl⟩
      rcases List.mem_append.mp hrow with hq | ht
      · exact InSpanNat.mem (List.mem_map.mpr ⟨row, List.mem_append.mpr (Or.inl hq), rfl⟩)
      · rcases mem_exists_listGetD [] tRows row ht with ⟨j, hj, hget⟩
        have hrec := beq_iff_eq.mp (list_all_range_at
          (fun idx => listGetD tRows idx [] ==
            xorB (xorComboB n qRows (listGetD cert.qCoeffs idx []))
                 (xorComboB n memRows (listGetD cert.mCoeffs idx [])))
          tRows.length j hrecon hj)
        rw [hget] at hrec
        have hqLen : (xorComboB n qRows (listGetD cert.qCoeffs j [])).length = n :=
          xorComboB_length n qRows _ hqlenAll
        have hmLen : (xorComboB n memRows (listGetD cert.mCoeffs j [])).length = n :=
          xorComboB_length n memRows _ hmlenAll
        rw [hrec, packBoolRow_xorB _ _ (hqLen.trans hmLen.symm)]
        have hqSp := inSpanNat_pack_xorComboB n qRows (listGetD cert.qCoeffs j []) hqlenAll
        have hmSp := inSpanNat_pack_xorComboB n memRows (listGetD cert.mCoeffs j []) hmlenAll
        exact InSpanNat.xor
          (inSpanNat_mono (fun z hz => by
            rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
            exact InSpanNat.mem (List.mem_map.mpr ⟨r, List.mem_append.mpr (Or.inl hr), rfl⟩)) hqSp)
          (inSpanNat_mono (fun z hz => by
            rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
            exact InSpanNat.mem (List.mem_map.mpr ⟨r, List.mem_append.mpr (Or.inr hr), rfl⟩)) hmSp)
    · apply inSpanNat_mono
      intro y hy
      rcases List.mem_map.mp hy with ⟨row, hrow, rfl⟩
      rcases List.mem_append.mp hrow with hq | hm
      · exact InSpanNat.mem (List.mem_map.mpr ⟨row, List.mem_append.mpr (Or.inl hq), rfl⟩)
      · rcases List.mem_map.mp hm with ⟨idx, hidx, rfl⟩
        have hidxLt : idx < tRows.length := decide_eq_true_iff.mp (List.all_eq_true.mp hsel idx hidx)
        exact InSpanNat.mem (List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inr (listGetD_mem [] tRows idx hidxLt)), rfl⟩)
  have hrank_eq : gf2RankB (qRows ++ tRows) = gf2RankB (qRows ++ memRows) :=
    gf2RankNat_eq_of_span_eq _ _ hspan
  rw [hrank_eq]
  dsimp [gf2RankB, gf2RankNat]
  rw [List.map_append, List.foldl_append]
  have hbound : 0 + memRows.length ≤ cert.dualVecs.length := by
    simp only [memRows, List.length_map, Nat.zero_add, hdlen]; exact Nat.le_refl _
  have hporth : ∀ i, i < memRows.length → ∀ p ∈ qRows,
      dotB p (listGetD cert.dualVecs (0 + i) []) = false := by
    intro i hi p hp
    have hi' : i < cert.dualVecs.length := by
      simp only [memRows, List.length_map] at hi; omega
    have hallv := List.all_eq_true.mp hqz p hp
    have hv := List.all_eq_true.mp hallv _ (listGetD_mem [] cert.dualVecs i hi')
    rw [Nat.zero_add]
    cases hb : dotB p (listGetD cert.dualVecs i []) with
    | false => rfl
    | true => rw [hb] at hv; cases hv
  have hmunit : ∀ j i, j < memRows.length → i < memRows.length →
      dotB (listGetD memRows j []) (listGetD cert.dualVecs (0 + i) []) = (i == j) := by
    intro j i hj hi
    have hi' : i < cert.dualVecs.length := by
      simp only [memRows, List.length_map] at hi; omega
    have hsp := list_all_enum_at (fun idx row => unitDotSpecB row idx 0 cert.dualVecs)
      memRows 0 j [] hunit hj
    simp only [Nat.zero_add] at hsp ⊢
    have hat := unitDotSpecB_at (listGetD memRows j []) j cert.dualVecs 0 i hsp hi'
    rw [Nat.zero_add] at hat
    exact hat
  have hadd := foldl_insertPivotNat_append_indep n cert.dualVecs memRows qRows 0
    hqlenAll hmlenAll hbound hporth hmunit
  rw [hadd]
  simp only [memRows, List.length_map]

theorem rank_add_memory (n c dimE : Nat) (qRows tRows : List (List Bool))
    (tSig : List Bool) (hsigLen : tSig.length = tRows.length)
    (cert : PartnerCert) (hcert : verifyPartnerCert n qRows tRows cert = true)
    (hleE : cert.memSel.length ≤ dimE) (hleC : dimE ≤ c) :
    let mPartner := cert.memSel.length
    let dimKerF := dimE - mPartner
    let lBDim := gf2RankB qRows
    let jointRank := gf2RankB (qRows ++ tRows)
    let memRows := cert.memSel.map (listGetD tRows · [])
    jointRank = lBDim + mPartner ∧
    jointRank - lBDim = mPartner ∧
    c - mPartner = (c - dimE) + dimKerF ∧
    Answers
      (fun r : Fin (2 ^ n) => evalRowsB qRows (natToBools n r.val))
      (fun r : Fin (2 ^ n) => ⟨evalRowsB memRows (natToBools n r.val), evalRowsB_lt memRows (natToBools n r.val)⟩)
      (fun r : Fin (2 ^ n) => Int.ofNat (boolsToNat (xorB (tRows.map (dotB · (natToBools n r.val))) tSig))) ∧
    (∀ K (mem' : Fin (2 ^ n) → Fin K),
      Answers
        (fun r : Fin (2 ^ n) => evalRowsB qRows (natToBools n r.val))
        mem'
        (fun r : Fin (2 ^ n) => Int.ofNat (boolsToNat (xorB (tRows.map (dotB · (natToBools n r.val))) tSig))) →
      2 ^ mPartner ≤ K) := by
  have hadd := partnerCert_gf2RankB_additivity n qRows tRows cert hcert
  refine ⟨hadd, by omega, by omega,
    partnerCert_sound_answers n qRows tRows tSig cert hcert, ?_⟩
  exact partnerCert_sound_lower_bound n qRows tRows tSig hsigLen cert hcert

def buildPartnerCert (n : Nat) (qRows tRows : List (List Bool)) : PartnerCert :=
  let qBasis := rrefFullB n qRows
  let red (t : List Bool) :=
    qBasis.foldl
      (fun (r, qC) (pc, brow, qm) =>
        if boolAt r pc then (xorB r brow, xorB qC qm) else (r, qC))
      (t, List.replicate qRows.length false)
  let tRed := tRows.map red
  let mStep : (List (Nat × List Bool × List Bool) × List Nat) → (Nat × (List Bool × List Bool)) →
      (List (Nat × List Bool × List Bool) × List Nat)
    | (mBasis, memSel), (j, (res, _)) =>
        let rem := mBasis.foldl
          (fun r (pc, brow, _) => if boolAt r pc then xorB r brow else r)
          res
        match firstTrueIdx 0 rem with
        | none => (mBasis, memSel)
        | some pc => (mBasis ++ [(pc, rem, [])], memSel ++ [j])
  let (_mBasis, memSel) := (listEnum tRed).foldl mStep ([], [])
  let memRows := memSel.map (listGetD tRows · [])
  let mRedRows := memRows.map fun mr => (red mr).1
  let mRref := rrefFullB n mRedRows
  let (qCsFinal, mCsFinal) := (tRed.map fun (res, qC) =>
    let (_, mC) := mRref.foldl
      (fun (r, acc) (pc, brow, bm) =>
        if boolAt r pc then (xorB r brow, xorB acc bm) else (r, acc))
      (res, List.replicate memRows.length false)
    let extraQ := (listEnum memRows).foldl
      (fun acc (mi, mr) => if boolAt mC mi then xorB acc (red mr).2 else acc)
      qC
    (extraQ, mC)).unzip
  let qBasisRows := qBasis.map fun (_, brow, _) => brow
  let rQ := qBasisRows.length
  let allIndep := qBasisRows ++ memRows
  let colRows := (List.range n).map fun bitIdx => allIndep.map (boolAt · bitIdx)
  let colRref := rrefFullB allIndep.length colRows
  let dualVecs := (List.range memRows.length).map fun mi =>
    let targetCol := rQ + mi
    match colRref.find? (fun (pc, _, _) => pc == targetCol) with
    | some (_, _, vMask) => vMask
    | none => List.replicate n false
  ⟨memSel, qCsFinal, mCsFinal, dualVecs⟩

/-! ### Mandatory Control 1 & Control 2 in Section 2 (`DER-15040`) -/

def buildUnfilteredBellCut (c : Nat) : CutSides × List SignedPauli :=
  let totalQ := 2 * c
  let pairs := (List.range c).flatMap fun w =>
    [ spSetPauli (spSetPauli (spIdentity totalQ) w 1) (c + w) 1,
      spSetPauli (spSetPauli (spIdentity totalQ) w 2) (c + w) 2 ]
  let aQs := List.range c
  let bQs := (List.range c).map (· + c)
  (⟨0, c, 0, c, aQs, bQs, pairs, pairs⟩, pairs)

def symplecticLossCut : CutSides × List SignedPauli :=
  let sideA :=
    [ spFromWords [1, 0, 0] ⟨0, by decide⟩,
      spFromWords [0, 1, 1] ⟨0, by decide⟩,
      spFromWords [0, 2, 2] ⟨0, by decide⟩ ]
  let sideB :=
    [ spFromWords [2, 1, 0] ⟨0, by decide⟩,
      spFromWords [2, 0, 2] ⟨0, by decide⟩,
      spFromWords [1, 2, 1] ⟨0, by decide⟩ ]
  let refG :=
    [ spFromWords [2, 1] ⟨0, by decide⟩,
      spFromWords [1, 2] ⟨0, by decide⟩ ]
  (⟨0, 1, 0, 2, [0], [1], sideA, sideB⟩, refG)

/-! ### Core Audit Evaluator over `List Bool` -/

structure PairAudit where
  start : Nat
  len : Nat
  mask : Nat
  cGrav : Nat
  sQm : Nat
  mPartner : Nat
  dimE : Nat
  dimKerF : Nat
  u : Nat
  v : Nat
  h : Nat
  t : Nat
  lBDim : Nat
  jointRankQT : Nat
  mComp : Nat
  m0 : Nat
  r0All : Nat
  d0All : Nat
  r0B : Nat
  d0B : Nat
  r0E : Nat
  d0E : Nat
  zX0Feas : Bool
  eColNonZero : Bool
  eCollisionVerified : Bool
  qRows : List (List Bool)
  tRows : List (List Bool)
  tSig : List Bool
  partnerCert : PartnerCert
  deriving DecidableEq

def packCutFirstB (c : Nat) (sp : SignedPauli) : List Bool :=
  (sp.x.take c) ++ (sp.z.take c) ++ (sp.x.drop c) ++ (sp.z.drop c)

def packBdryFirstB (c : Nat) (sp : SignedPauli) : List Bool :=
  (sp.x.drop c) ++ (sp.z.drop c) ++ (sp.x.take c) ++ (sp.z.take c)

def nullspaceXMaskB (c : Nat) (xCons : List (List Bool)) : List (List Bool) :=
  let basis := rrefFullB c xCons
  let pset := basis.map (·.1)
  (List.range c).filterMap fun w =>
    if pset.contains w then none
    else some ((List.range c).map fun j =>
      if j == w then true
      else match basis.find? (·.1 == j) with
        | some (_, br, _) => boolAt br w
        | none => false)

def analyzeCutSide (c nSide : Nat) (side : List SignedPauli) :
    Nat × List SignedPauli × List (List Bool) × List (List Bool × Bool) × List (List Bool) × List (Nat × List Bool × List Bool) :=
  let twoC := 2 * c
  let twoSide := 2 * nSide
  let bRows := side.map (packBdryFirstB c)
  let bBasis := rrefFwdB bRows
  let kItems := bBasis.filter (fun (pc, _, _) => pc >= twoSide)
  let kOps := kItems.map fun (_, _, mask) => composeSpByBoolsFast side (c + nSide) mask
  let kCutVecs := kOps.map fun op => (op.x.take c) ++ (op.z.take c)
  let kZRows := (kItems.zip kOps).filterMap fun ((pc, row, _), op) =>
    if pc >= twoSide + c then
      let zVec := row.drop (twoSide + c)
      let sig := op.ph.val == 2
      some (zVec, sig)
    else none
  let xCons := kOps.filterMap fun op =>
    let xv := op.x.take c
    if xv.any (· == true) then some xv else none
  let eBasis := nullspaceXMaskB c xCons
  let cRows := side.map (packCutFirstB c)
  let cBasis := rrefFwdB cRows
  let cutBasis := cBasis.filterMap fun (pc, row, mask) =>
    if pc < twoC then some (pc, row.take twoC, mask) else none
  (cutBasis.length, kOps, kCutVecs, kZRows, eBasis, cutBasis)

def evalFLin (wFeas targets : List (List Bool)) : Nat × Nat × Option (List Bool) :=
  let m0 := wFeas.length
  let mat := wFeas.map fun xv => targets.map (dotB · xv)
  let r0 := gf2RankB mat
  let d0 := m0 - r0
  let colVec :=
    if d0 == 0 then none
    else
      let cons := (List.range targets.length).filterMap fun ti =>
        let trow := mat.map (boolAt · ti)
        if trow.any (· == true) then some trow else none
      let tBasis := rrefFullB m0 cons
      let pset := tBasis.map (·.1)
      (List.range m0).findSome? fun wi =>
        if pset.contains wi then none
        else
          let vVec := tBasis.foldl
            (fun acc (pc, pr, _) => if boolAt pr wi then xorB acc (listGetD wFeas pc []) else acc)
            (listGetD wFeas wi [])
          if vVec.any (· == true) then some vVec else none
  (r0, d0, colVec)

structure RefIntervalInfo where
  sQm : Nat
  lBDim : Nat
  mComp : Nat
  qRows : List (List Bool)
  refBasis : List (Nat × List Bool × List Bool)
  aQubits : List Nat
  bQubits : List Nat

def packRefAFirstB (aQubits bQubits : List Nat) (sp : SignedPauli) : List Bool :=
  (aQubits.map (boolAt sp.x)) ++ (aQubits.map (boolAt sp.z)) ++
  (bQubits.map (boolAt sp.x)) ++ (bQubits.map (boolAt sp.z))

def buildRefIntervalInfoWith (refGens : List SignedPauli)
    (refBasis : List (Nat × List Bool × List Bool)) (rankQTComp : Nat)
    (aQubits bQubits : List Nat) : RefIntervalInfo :=
  let na := aQubits.length
  let twoA := 2 * na
  let refAFirst := refGens.map (packRefAFirstB aQubits bQubits)
  let aBasis := rrefFwdB refAFirst
  let rankA := (aBasis.filter (fun (pc, _, _) => pc < twoA)).length
  let sQm := rankA - na
  let qRows := (aBasis.filter (fun (pc, _, _) => pc >= twoA)).map (·.2.2)
  let lBDim := qRows.length
  let qCompRows := refGens.map fun sp =>
    (bQubits.map (boolAt sp.x)) ++ (bQubits.map (boolAt sp.z))
  let rankQComp := gf2RankB qCompRows
  let mComp := rankQTComp - rankQComp
  ⟨sQm, lBDim, mComp, qRows, refBasis, aQubits, bQubits⟩

def buildRefIntervalInfo (refGens : List SignedPauli) (aQubits bQubits : List Nat) : RefIntervalInfo :=
  let inter := refGens.map spEncodeInterleaved
  let refBasis := rrefFwdB inter
  let rankQTComp := gf2RankB inter
  buildRefIntervalInfoWith refGens refBasis rankQTComp aQubits bQubits

def auditPairCore (sides : CutSides) (refGens : List SignedPauli) (info : RefIntervalInfo) :
    Option PairAudit :=
  let c := sides.cutLen
  let na := sides.aQubits.length
  let nb := sides.bQubits.length
  let nBdry := na + nb
  let (_, kAOps, kAVecs, kAZ, eAZ, cutA) := analyzeCutSide c na sides.sideA
  let (_, kBOps, kBVecs, kBZ, eBZ, cutB) := analyzeCutSide c nb sides.sideB
  let u := kAVecs.length
  let v := kBVecs.length
  let unionK := kAVecs ++ kBVecs
  let dimSumK := gf2RankB unionK
  let h := (u + v) - dimSumK
  let pairRows := kAOps.map fun opA =>
    kBOps.map fun opB =>
      !(spCommutesAux (opA.x.take c) (opA.z.take c) (opB.x.take c) (opB.z.take c) true)
  let t := gf2RankB pairRows
  let xAll := unionK.filterMap fun kv =>
    let xv := kv.take c
    if xv.any (· == true) then some xv else none
  let eBasisZ := nullspaceXMaskB c xAll
  let dimE := eBasisZ.length
  let liftAll := eBasisZ.foldl
    (fun (st : Option (List (List Bool) × List Bool)) pz =>
      match st with
      | none => none
      | some (accRows, accSig) =>
          let pCut := (List.replicate c false) ++ pz
          let (remA, maskA) := reduceAgainstBasisB cutA sides.sideA.length pCut
          let (remB, maskB) := reduceAgainstBasisB cutB sides.sideB.length pCut
          if remA.any (· == true) || remB.any (· == true) then none
          else
            let liftA := composeSpByBoolsFast sides.sideA (c + na) maskA
            let liftB := composeSpByBoolsFast sides.sideB (c + nb) maskB
            let gOp0 := spIdentity nBdry
            let gOp1 := (listEnum sides.aQubits).foldl
              (fun op (i, q) => spSetPauli op q (spPauliAt liftA (c + i))) gOp0
            let gOp2 := (listEnum sides.bQubits).foldl
              (fun op (i, q) => spSetPauli op q (spPauliAt liftB (c + i))) gOp1
            let ph := (liftA.ph.val + liftB.ph.val) % 4
            let gOp : SignedPauli := ⟨nBdry, gOp2.x, gOp2.z, ⟨ph, Nat.mod_lt _ (by decide)⟩⟩
            let (remR, maskR) := reduceAgainstBasisB info.refBasis refGens.length (spEncodeInterleaved gOp)
            if remR.any (· == true) then none
            else
              let prod := composeSpByBoolsFast refGens nBdry maskR
              let sigBit := prod.ph != gOp.ph
              some (maskR :: accRows, sigBit :: accSig))
    (some ([], []))
  match liftAll with
  | none => none
  | some (tRowsRev, tSigRev) =>
      let tRows := tRowsRev.reverse
      let tSig := tSigRev.reverse
      let qtRows := info.qRows ++ tRows
      let jointRank := gf2RankB qtRows
      let mPartner := jointRank - info.lBDim
      let dimKerF := dimE - mPartner
      let zCutRows := kAZ ++ kBZ
      let zAugMat := zCutRows.map fun (zr, sig) => zr ++ [sig]
      let zBasis := rrefFullB (c + 1) zAugMat
      let zPivs := zBasis.map (·.1)
      let zX0Feas := !zPivs.contains c
      let x0 := (List.range c).map fun col =>
        match zBasis.find? (·.1 == col) with
        | some (_, row, _) => boolAt row c
        | none => false
      let wFeas := (List.range c).filterMap fun w =>
        if zPivs.contains w then none
        else some ((List.range c).map fun col =>
          if col == w then true
          else match zBasis.find? (·.1 == col) with
            | some (_, row, _) => boolAt row w
            | none => false)
      let m0 := wFeas.length
      let eABZ := eAZ ++ eBZ
      let (r0All, d0All, _) := evalFLin wFeas eABZ
      let (r0B, d0B, _) := evalFLin wFeas eBZ
      let (r0E, d0E, eColOpt) := evalFLin wFeas eBasisZ
      let (eColNonZero, eColOk) := match eColOpt with
        | none => (false, zX0Feas && d0E == 0)
        | some vVec =>
            let x1 := xorB x0 vVec
            let f0 := zCutRows.all fun (zr, sig) => dotB zr x0 == sig
            let f1 := zCutRows.all fun (zr, sig) => dotB zr x1 == sig
            let same := eBasisZ.all fun pz => dotB pz x0 == dotB pz x1
            (vVec.any (· == true), zX0Feas && f0 && f1 && same)
      let pCert := buildPartnerCert refGens.length info.qRows tRows
      some ⟨sides.start, sides.len, sides.mask, c, info.sQm, mPartner, dimE, dimKerF,
            u, v, h, t, info.lBDim, jointRank, info.mComp,
            m0, r0All, d0All, r0B, d0B, r0E, d0E, zX0Feas, eColNonZero, eColOk,
            info.qRows, tRows, tSig, pCert⟩

def emptyPairAudit : PairAudit :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, false, [], [], [], ⟨[], [], [], []⟩⟩

def auditSingleDirect (sides : CutSides) (refGens : List SignedPauli) :
    Option PairAudit :=
  let info := buildRefIntervalInfo refGens sides.aQubits sides.bQubits
  auditPairCore sides refGens info

def checkControl1Bell (c : Nat) : Bool :=
  let (sides, refG) := buildUnfilteredBellCut c
  match resewCutSides true sides, auditSingleDirect sides refG with
  | some sewn, some row =>
      let refBasis := spBuildBasis refG
      sewn.length == 2 * c &&
      gf2RankB (sewn.map fun g => g.x ++ g.z) == 2 * c &&
      sewn.all (spContainsFast refBasis) &&
      row.sQm == c && row.cGrav == c && row.mPartner == c &&
      row.dimE == c && row.dimKerF == 0 &&
      verifyPartnerCert (2 * c) row.qRows row.tRows row.partnerCert
  | _, _ => false

def symplecticLossAuditRow : PairAudit :=
  let (sides, refG) := symplecticLossCut
  (auditSingleDirect sides refG).getD emptyPairAudit

def checkControl2SymplecticLossResew : Bool :=
  let (sides, refG) := symplecticLossCut
  match resewCutSides true sides with
  | some sewn =>
      let sewnBasis := spBuildBasis sewn
      refG.all (spContainsFast sewnBasis) &&
      verifyPartnerCert 2 symplecticLossAuditRow.qRows symplecticLossAuditRow.tRows
        symplecticLossAuditRow.partnerCert
  | none => false

theorem control1_unfiltered_bell_1_to_4 :
    checkControl1Bell 1 = true ∧
    checkControl1Bell 2 = true ∧
    checkControl1Bell 3 = true ∧
    checkControl1Bell 4 = true := by
  decide

theorem control2_symplectic_loss_separates_m_partner_from_s_qm :
    checkControl2SymplecticLossResew = true ∧
    symplecticLossAuditRow.cGrav = 2 ∧
    symplecticLossAuditRow.u = 1 ∧
    symplecticLossAuditRow.v = 1 ∧
    symplecticLossAuditRow.h = 0 ∧
    symplecticLossAuditRow.t = 1 ∧
    symplecticLossAuditRow.sQm = 1 ∧
    symplecticLossAuditRow.dimE = 0 ∧
    symplecticLossAuditRow.dimKerF = 0 ∧
    symplecticLossAuditRow.mPartner = 0 := by
  decide

theorem control2_symplectic_loss_report_descent :
    let row := symplecticLossAuditRow
    let cert := buildPartnerCert 2 row.qRows row.tRows
    let memRows := cert.memSel.map (listGetD row.tRows · [])
    cert.memSel.length = 0 ∧
    Answers
      (fun r : Fin (2 ^ 2) => evalRowsB row.qRows (natToBools 2 r.val))
      (fun r : Fin (2 ^ 2) => ⟨evalRowsB memRows (natToBools 2 r.val), evalRowsB_lt memRows (natToBools 2 r.val)⟩)
      (fun r : Fin (2 ^ 2) => Int.ofNat (boolsToNat (xorB (row.tRows.map (dotB · (natToBools 2 r.val))) row.tSig))) := by
  have h : verifyPartnerCert 2 symplecticLossAuditRow.qRows symplecticLossAuditRow.tRows
      (buildPartnerCert 2 symplecticLossAuditRow.qRows symplecticLossAuditRow.tRows) = true := by
    decide
  have hlen : (buildPartnerCert 2 symplecticLossAuditRow.qRows symplecticLossAuditRow.tRows).memSel.length = 0 := by
    decide
  exact ⟨hlen, partnerCert_sound_answers 2 _ _ _ _ h⟩


/-! ## Section 3 & 4 Combined Fast Audit (DER-15040 Control 3, DER-15041, DER-15042) -/

def allIntervals76 : List (Nat × Nat) :=
  (List.range 4).flatMap fun s =>
    ((List.range 19).map (· + 1)).map fun len => (s, len)

def blockOverlap20 (s len a : Nat) : Nat :=
  let e := s + len
  let p1 := min (min e 20) (a + 4) - max s a
  let p2 := if e > 20 then min (e - 20) (a + 4) - max 0 a else 0
  p1 + p2

def aCountsFast (start len : Nat) : List Nat :=
  [0, 4, 8, 12, 16].map (blockOverlap20 start len)

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

def sortNats : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNats xs)

def insertSortedUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedUnique x ys

def mergeSortedNats (xs ys : List Nat) : List Nat :=
  xs.foldr insertSortedUnique ys

def bestFor5 (a0 a1 a2 a3 a4 : Nat) (bC : Bool) : Nat × List Nat :=
  let step (ak bit : Nat) (st : Nat × List Nat) : Nat × List Nat :=
    let c0 := ak + (if bC then 1 else 0)
    let c1 := (4 - ak) + (if !bC then 1 else 0)
    if c0 < c1 then (st.1 + c0, st.2)
    else if c1 < c0 then (st.1 + c1, st.2.map (· + bit))
    else (st.1 + c0, st.2 ++ st.2.map (· + bit))
  step a4 32 (step a3 16 (step a2 8 (step a1 4 (step a0 2 (0, [if bC then 1 else 0])))))

def minMasksOfCounts : List Nat → Nat × List Nat
  | [a0, a1, a2, a3, a4] =>
      let (cF, msF) := bestFor5 a0 a1 a2 a3 a4 false
      let (cT, msT) := bestFor5 a0 a1 a2 a3 a4 true
      if cF < cT then (cF, msF)
      else if cT < cF then (cT, msT)
      else (cF, mergeSortedNats msF msT)
  | _ => (0, [])

def minMasksNoMod (start len : Nat) : Nat × List Nat :=
  minMasksOfCounts (aCountsFast start len)

def cutStepCost (ak : Nat) (bC bk : Bool) : Nat :=
  (if bk != bC then 1 else 0) + (if bk then 4 - ak else ak)

private def fbUpd (st : Nat × List Nat) (cost m : Nat) : Nat × List Nat :=
  if cost < st.1 then (cost, [m])
  else if cost == st.1 then (st.1, m :: st.2)
  else st

private def fbStep0 (c0F c0T : Nat) (acc : Nat × List Nat) (c m : Nat) : Nat × List Nat :=
  fbUpd (fbUpd acc (c + c0T) (m + 2)) (c + c0F) m

private def fbStep1 (c0F c0T c1F c1T : Nat) (acc : Nat × List Nat) (c m : Nat) : Nat × List Nat :=
  fbStep0 c0F c0T (fbStep0 c0F c0T acc (c + c1T) (m + 4)) (c + c1F) m

private def fbStep2 (c0F c0T c1F c1T c2F c2T : Nat) (acc : Nat × List Nat) (c m : Nat) : Nat × List Nat :=
  fbStep1 c0F c0T c1F c1T (fbStep1 c0F c0T c1F c1T acc (c + c2T) (m + 8)) (c + c2F) m

private def fbStep3 (c0F c0T c1F c1T c2F c2T c3F c3T : Nat) (acc : Nat × List Nat) (c m : Nat) : Nat × List Nat :=
  fbStep2 c0F c0T c1F c1T c2F c2T (fbStep2 c0F c0T c1F c1T c2F c2T acc (c + c3T) (m + 16)) (c + c3F) m

def foldBest32 (a0 a1 a2 a3 a4 : Nat) (bC : Bool) : Nat × List Nat :=
  let baseM := if bC then 1 else 0
  let c0F := cutStepCost a0 bC false; let c0T := cutStepCost a0 bC true
  let c1F := cutStepCost a1 bC false; let c1T := cutStepCost a1 bC true
  let c2F := cutStepCost a2 bC false; let c2T := cutStepCost a2 bC true
  let c3F := cutStepCost a3 bC false; let c3T := cutStepCost a3 bC true
  let c4F := cutStepCost a4 bC false; let c4T := cutStepCost a4 bC true
  fbStep3 c0F c0T c1F c1T c2F c2T c3F c3T
    (fbStep3 c0F c0T c1F c1T c2F c2T c3F c3T (100, []) c4T (baseM + 32)) c4F baseM

private def updList (st : Nat × List Nat) (cost : Nat) (ms : List Nat) : Nat × List Nat :=
  if cost < st.1 then (cost, ms)
  else if cost == st.1 then (st.1, ms ++ st.2)
  else st

private theorem upd_lt {st : Nat × List Nat} {c : Nat} {ms : List Nat} (h : c < st.1) :
    updList st c ms = (c, ms) := by
  dsimp only [updList]; rw [if_pos h]

private theorem upd_eq {st : Nat × List Nat} {c : Nat} {ms : List Nat} (h : c = st.1) :
    updList st c ms = (st.1, ms ++ st.2) := by
  dsimp only [updList]; rw [if_neg (by omega), if_pos (beq_iff_eq.mpr h)]

private theorem upd_gt {st : Nat × List Nat} {c : Nat} {ms : List Nat} (h : st.1 < c) :
    updList st c ms = st := by
  dsimp only [updList]; rw [if_neg (by omega), if_neg (fun hh => by have := beq_iff_eq.mp hh; omega)]

private theorem updList_updList (acc : Nat × List Nat) (c1 c2 : Nat) (ms1 ms2 : List Nat) :
    updList (updList acc c2 ms2) c1 ms1 =
      if c1 < c2 then updList acc c1 ms1
      else if c2 < c1 then updList acc c2 ms2
      else updList acc c1 (ms1 ++ ms2) := by
  by_cases h12 : c1 < c2
  · rw [if_pos h12]
    by_cases ha2 : c2 < acc.1
    · rw [upd_lt ha2, upd_lt h12, upd_lt (by omega : c1 < acc.1)]
    · by_cases he2 : c2 = acc.1
      · rw [upd_eq he2, upd_lt (by omega : c1 < (acc.1, ms2 ++ acc.2).1), upd_lt (by omega : c1 < acc.1)]
      · rw [upd_gt (by omega : acc.1 < c2)]
  · by_cases h21 : c2 < c1
    · rw [if_neg h12, if_pos h21]
      by_cases ha2 : c2 < acc.1
      · rw [upd_lt ha2, upd_gt h21]
      · by_cases he2 : c2 = acc.1
        · rw [upd_eq he2, upd_gt (by omega : (acc.1, ms2 ++ acc.2).1 < c1)]
        · rw [upd_gt (by omega : acc.1 < c2), upd_gt (by omega : acc.1 < c1)]
    · have h1eq2 : c1 = c2 := by omega
      rw [if_neg h12, if_neg h21, h1eq2]
      by_cases ha2 : c2 < acc.1
      · rw [upd_lt ha2, upd_lt ha2, upd_eq rfl]
      · by_cases he2 : c2 = acc.1
        · rw [upd_eq he2, upd_eq (by exact he2 : c2 = (acc.1, ms2 ++ acc.2).1), upd_eq he2]
          dsimp only
          rw [List.append_assoc]
        · rw [upd_gt (by omega : acc.1 < c2), upd_gt (by omega : acc.1 < c2), upd_gt (by omega : acc.1 < c2)]

private def bfStep0 (ak bit : Nat) (bC : Bool) (st : Nat × List Nat) : Nat × List Nat :=
  let cF := cutStepCost ak bC false
  let cT := cutStepCost ak bC true
  if cF < cT then (st.1 + cF, st.2)
  else if cT < cF then (st.1 + cT, st.2.map (· + bit))
  else (st.1 + cF, st.2 ++ st.2.map (· + bit))

private theorem bfStep0_step_eq (ak bit : Nat) (bC : Bool) (st : Nat × List Nat) :
    (if (ak + (if bC then 1 else 0)) < ((4 - ak) + (if !bC then 1 else 0)) then (st.1 + (ak + (if bC then 1 else 0)), st.2)
     else if ((4 - ak) + (if !bC then 1 else 0)) < (ak + (if bC then 1 else 0)) then (st.1 + ((4 - ak) + (if !bC then 1 else 0)), st.2.map (· + bit))
     else (st.1 + (ak + (if bC then 1 else 0)), st.2 ++ st.2.map (· + bit))) = bfStep0 ak bit bC st := by
  cases bC <;> simp [bfStep0, cutStepCost, Nat.add_comm]

private theorem bfStep0_eq_bestFor5 (a0 a1 a2 a3 a4 : Nat) (bC : Bool) :
    bestFor5 a0 a1 a2 a3 a4 bC =
      bfStep0 a4 32 bC (bfStep0 a3 16 bC (bfStep0 a2 8 bC (bfStep0 a1 4 bC (bfStep0 a0 2 bC (0, [if bC then 1 else 0]))))) := by
  dsimp only [bestFor5]
  rw [bfStep0_step_eq a0 2 bC (0, [if bC then 1 else 0]),
      bfStep0_step_eq a1 4 bC, bfStep0_step_eq a2 8 bC,
      bfStep0_step_eq a3 16 bC, bfStep0_step_eq a4 32 bC]

private theorem bfStep0_combine (st : Nat × List Nat) (bit ak : Nat) (bC : Bool)
    (acc : Nat × List Nat) (c m : Nat) :
    let cF := cutStepCost ak bC false
    let cT := cutStepCost ak bC true
    let r := bfStep0 ak bit bC st
    updList (updList acc (c + cT + st.1) (st.2.map (· + (m + bit)))) (c + cF + st.1) (st.2.map (· + m)) =
      updList acc (c + r.1) (r.2.map (· + m)) := by
  dsimp only [bfStep0]
  rw [updList_updList]
  by_cases hlt : cutStepCost ak bC false < cutStepCost ak bC true
  · rw [if_pos (by omega), if_pos hlt]
    have heq : c + cutStepCost ak bC false + st.1 = c + (st.1 + cutStepCost ak bC false) := by omega
    rw [heq]
  · by_cases hgt : cutStepCost ak bC true < cutStepCost ak bC false
    · rw [if_neg (by omega), if_pos (by omega), if_neg hlt, if_pos hgt]
      have heq : c + cutStepCost ak bC true + st.1 = c + (st.1 + cutStepCost ak bC true) := by omega
      have hmap : (st.2.map (· + bit)).map (· + m) = st.2.map (· + (m + bit)) := by
        rw [List.map_map]; congr 1; funext x; dsimp only [Function.comp]; omega
      rw [heq, hmap]
    · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hgt]
      have heq : c + cutStepCost ak bC false + st.1 = c + (st.1 + cutStepCost ak bC false) := by omega
      have hmap : (st.2 ++ st.2.map (· + bit)).map (· + m) = st.2.map (· + m) ++ st.2.map (· + (m + bit)) := by
        rw [List.map_append, List.map_map]; congr 1; congr 1; funext x; dsimp only [Function.comp]; omega
      rw [heq, hmap]

private theorem bfStep0_shift (ak bit baseM : Nat) (bC : Bool) (st : Nat × List Nat) :
    bfStep0 ak bit bC (st.1, st.2.map (· + baseM)) =
      ((bfStep0 ak bit bC st).1, (bfStep0 ak bit bC st).2.map (· + baseM)) := by
  dsimp only [bfStep0]
  by_cases h1 : cutStepCost ak bC false < cutStepCost ak bC true
  · simp only [if_pos h1]
  · by_cases h2 : cutStepCost ak bC true < cutStepCost ak bC false
    · simp only [if_neg h1, if_pos h2, List.map_map]
      congr 1; congr 1; funext x; dsimp only [Function.comp]; omega
    · simp only [if_neg h1, if_neg h2, List.map_append, List.map_map]
      congr 1; congr 1; congr 1; funext x; dsimp only [Function.comp]; omega

private theorem bfStep0_cost_le (ak bit : Nat) (bC : Bool) (hak : ak ≤ 4) (st : Nat × List Nat) :
    (bfStep0 ak bit bC st).1 ≤ st.1 + 5 := by
  rw [← bfStep0_step_eq ak bit bC st]
  cases bC <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
  · by_cases h1 : ak + 0 < 4 - ak + 1
    · rw [if_pos h1]; dsimp only; omega
    · by_cases h2 : 4 - ak + 1 < ak + 0
      · rw [if_neg h1, if_pos h2]; dsimp only; omega
      · rw [if_neg h1, if_neg h2]; dsimp only; omega
  · by_cases h1 : ak + 1 < 4 - ak + 0
    · rw [if_pos h1]; dsimp only; omega
    · by_cases h2 : 4 - ak + 0 < ak + 1
      · rw [if_neg h1, if_pos h2]; dsimp only; omega
      · rw [if_neg h1, if_neg h2]; dsimp only; omega

private theorem fbStep0_eq (a0 : Nat) (bC : Bool) (acc : Nat × List Nat) (c m : Nat) :
    let st1 := bfStep0 a0 2 bC (0, [0])
    fbStep0 (cutStepCost a0 bC false) (cutStepCost a0 bC true) acc c m =
      updList acc (c + st1.1) (st1.2.map (· + m)) := by
  have h := bfStep0_combine (0, [0]) 2 a0 bC acc c m
  simp only [Nat.add_zero, List.map_cons, List.map_nil, Nat.zero_add] at h
  dsimp only [fbStep0, fbUpd]
  change updList (updList acc (c + cutStepCost a0 bC true) [m + 2]) (c + cutStepCost a0 bC false) [m] = _
  exact h

private theorem fbStep1_eq (a0 a1 : Nat) (bC : Bool) (acc : Nat × List Nat) (c m : Nat) :
    let st1 := bfStep0 a0 2 bC (0, [0])
    let st2 := bfStep0 a1 4 bC st1
    fbStep1 (cutStepCost a0 bC false) (cutStepCost a0 bC true) (cutStepCost a1 bC false) (cutStepCost a1 bC true) acc c m =
      updList acc (c + st2.1) (st2.2.map (· + m)) := by
  dsimp only [fbStep1]; rw [fbStep0_eq, fbStep0_eq]; exact bfStep0_combine _ 4 a1 bC acc c m

private theorem fbStep2_eq (a0 a1 a2 : Nat) (bC : Bool) (acc : Nat × List Nat) (c m : Nat) :
    let st1 := bfStep0 a0 2 bC (0, [0])
    let st2 := bfStep0 a1 4 bC st1
    let st3 := bfStep0 a2 8 bC st2
    fbStep2 (cutStepCost a0 bC false) (cutStepCost a0 bC true) (cutStepCost a1 bC false) (cutStepCost a1 bC true)
      (cutStepCost a2 bC false) (cutStepCost a2 bC true) acc c m =
      updList acc (c + st3.1) (st3.2.map (· + m)) := by
  dsimp only [fbStep2]; rw [fbStep1_eq, fbStep1_eq]; exact bfStep0_combine _ 8 a2 bC acc c m

private theorem fbStep3_eq (a0 a1 a2 a3 : Nat) (bC : Bool) (acc : Nat × List Nat) (c m : Nat) :
    let st1 := bfStep0 a0 2 bC (0, [0])
    let st2 := bfStep0 a1 4 bC st1
    let st3 := bfStep0 a2 8 bC st2
    let st4 := bfStep0 a3 16 bC st3
    fbStep3 (cutStepCost a0 bC false) (cutStepCost a0 bC true) (cutStepCost a1 bC false) (cutStepCost a1 bC true)
      (cutStepCost a2 bC false) (cutStepCost a2 bC true) (cutStepCost a3 bC false) (cutStepCost a3 bC true) acc c m =
      updList acc (c + st4.1) (st4.2.map (· + m)) := by
  dsimp only [fbStep3]; rw [fbStep2_eq, fbStep2_eq]; exact bfStep0_combine _ 16 a3 bC acc c m

private theorem foldBest32_eq_bestFor5 (a0 a1 a2 a3 a4 : Nat) (bC : Bool)
    (h0 : a0 ≤ 4) (h1 : a1 ≤ 4) (h2 : a2 ≤ 4) (h3 : a3 ≤ 4) (h4 : a4 ≤ 4) :
    foldBest32 a0 a1 a2 a3 a4 bC = bestFor5 a0 a1 a2 a3 a4 bC := by
  dsimp only [foldBest32]
  rw [fbStep3_eq, fbStep3_eq]
  have hc1 := bfStep0_cost_le a0 2 bC h0 (0, [0])
  have hc2 := bfStep0_cost_le a1 4 bC h1 (bfStep0 a0 2 bC (0, [0]))
  have hc3 := bfStep0_cost_le a2 8 bC h2 (bfStep0 a1 4 bC (bfStep0 a0 2 bC (0, [0])))
  have hc4 := bfStep0_cost_le a3 16 bC h3 (bfStep0 a2 8 bC (bfStep0 a1 4 bC (bfStep0 a0 2 bC (0, [0]))))
  have hc5 := bfStep0_cost_le a4 32 bC h4 (bfStep0 a3 16 bC (bfStep0 a2 8 bC (bfStep0 a1 4 bC (bfStep0 a0 2 bC (0, [0])))))
  have hcomb := bfStep0_combine (bfStep0 a3 16 bC (bfStep0 a2 8 bC (bfStep0 a1 4 bC (bfStep0 a0 2 bC (0, [0])))))
    32 a4 bC (100, []) 0 (if bC then 1 else 0)
  simp only [Nat.zero_add] at hcomb
  rw [hcomb]
  have hlt100 : (bfStep0 a4 32 bC (bfStep0 a3 16 bC (bfStep0 a2 8 bC (bfStep0 a1 4 bC (bfStep0 a0 2 bC (0, [0])))))).1 < 100 := by
    omega
  dsimp only [updList]
  rw [if_pos hlt100, bfStep0_eq_bestFor5]
  have h0' : (0, [if bC then 1 else 0]) = ((0, [0]).1, [0].map (· + if bC then 1 else 0)) := by simp
  rw [h0', bfStep0_shift, bfStep0_shift, bfStep0_shift, bfStep0_shift, bfStep0_shift]

def allMinMasks64OfCounts : List Nat → Nat × List Nat
  | [a0, a1, a2, a3, a4] =>
      let (cF, msF) := foldBest32 a0 a1 a2 a3 a4 false
      let (cT, msT) := foldBest32 a0 a1 a2 a3 a4 true
      if cF < cT then (cF, msF)
      else if cT < cF then (cT, msT)
      else (cF, mergeSortedNats msF msT)
  | _ => (0, [])

def allMinimizingMasksFast (start len : Nat) : Nat × List Nat :=
  allMinMasks64OfCounts (aCountsFast start len)

private theorem allMinMasks64OfCounts_eq_minMasksOfCounts (ac : List Nat)
    (hlen : ac.length = 5) (hle : ∀ x ∈ ac, x ≤ 4) :
    allMinMasks64OfCounts ac = minMasksOfCounts ac := by
  rcases ac with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | rest⟩⟩⟩⟩⟩ <;> simp at hlen
  have h0 : a0 ≤ 4 := hle a0 (by simp)
  have h1 : a1 ≤ 4 := hle a1 (by simp)
  have h2 : a2 ≤ 4 := hle a2 (by simp)
  have h3 : a3 ≤ 4 := hle a3 (by simp)
  have h4 : a4 ≤ 4 := hle a4 (by simp)
  dsimp only [allMinMasks64OfCounts, minMasksOfCounts]
  rw [foldBest32_eq_bestFor5 a0 a1 a2 a3 a4 false h0 h1 h2 h3 h4,
      foldBest32_eq_bestFor5 a0 a1 a2 a3 a4 true h0 h1 h2 h3 h4]

def allMinimizingMasks (start len : Nat) : Nat × List Nat :=
  minMasksNoMod start len

private theorem bool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (h.mpr rfl))
  · exact False.elim (Bool.noConfusion (h.mp rfl))
  · rfl

private theorem sub_lt_iff_of_le {a b c : Nat} (h : b ≤ a) : a - b < c ↔ a < b + c :=
  ⟨fun hlt => (Nat.add_sub_of_le h) ▸ Nat.add_lt_add_left hlt b,
   fun hlt => Nat.sub_lt_left_of_lt_add h (Nat.add_comm b c ▸ hlt)⟩

theorem inIntFast_eq_inContiguousInterval (s len q : Nat)
    (hs : s < 20) (_hl : len ≤ 20) (hq : q < 20) :
    inIntFast s len q = inContiguousInterval s len q := by
  unfold inIntFast inContiguousInterval
  cases hsum_b : decide (s + len ≤ 20) <;> cases hsq_b : decide (s ≤ q)
  · have hnsum : ¬ (s + len ≤ 20) := of_decide_eq_false hsum_b
    have hnsq : ¬ (s ≤ q) := of_decide_eq_false hsq_b
    have hlt_sq : q < s := Nat.lt_of_not_ge hnsq
    have hmod : (q + 20 - s) % 20 = q + 20 - s :=
      Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt hs) (Nat.le_add_left 20 q))
        (Nat.add_lt_add_right hlt_sq 20))
    rw [if_neg hnsum, Bool.false_or, hmod]
    apply bool_eq_of_iff
    simp only [decide_eq_true_eq]
    have hle2 : s ≤ q + 20 := Nat.le_trans (Nat.le_of_lt hs) (Nat.le_add_left 20 q)
    exact (Nat.lt_sub_iff_add_lt).trans (sub_lt_iff_of_le hle2).symm
  · have hnsum : ¬ (s + len ≤ 20) := of_decide_eq_false hsum_b
    have hsq : s ≤ q := of_decide_eq_true hsq_b
    have hmod : (q + 20 - s) % 20 = q - s := by
      have h1 : q + 20 - s = (q - s) + 20 := Nat.sub_add_comm hsq |>.symm ▸ rfl
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le q s) hq)]
    rw [if_neg hnsum, Bool.true_or, hmod]
    have hlt20 : 20 < s + len := Nat.lt_of_not_ge hnsum
    have hlt_len : q - s < len := (sub_lt_iff_of_le hsq).mpr (Nat.lt_trans hq hlt20)
    exact (decide_eq_true hlt_len).symm
  · have hsum : s + len ≤ 20 := of_decide_eq_true hsum_b
    have hnsq : ¬ (s ≤ q) := of_decide_eq_false hsq_b
    have hlt_sq : q < s := Nat.lt_of_not_ge hnsq
    have hle2 : s ≤ q + 20 := Nat.le_trans (Nat.le_of_lt hs) (Nat.le_add_left 20 q)
    have hmod : (q + 20 - s) % 20 = q + 20 - s :=
      Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hle2 (Nat.add_lt_add_right hlt_sq 20))
    rw [if_pos hsum, Bool.false_and, hmod]
    have hge : len ≤ q + 20 - s := by
      have hle_s20 : len ≤ 20 - s := Nat.le_sub_of_add_le' (Nat.add_comm len s ▸ hsum)
      exact Nat.le_trans hle_s20 (Nat.sub_le_sub_right (Nat.le_add_left 20 q) s)
    exact (decide_eq_false (Nat.not_lt_of_ge hge)).symm
  · have hsum : s + len ≤ 20 := of_decide_eq_true hsum_b
    have hsq : s ≤ q := of_decide_eq_true hsq_b
    have hmod : (q + 20 - s) % 20 = q - s := by
      have h1 : q + 20 - s = (q - s) + 20 := Nat.sub_add_comm hsq |>.symm ▸ rfl
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le q s) hq)]
    rw [if_pos hsum, Bool.true_and, hmod]
    apply bool_eq_of_iff
    simp only [decide_eq_true_eq]
    exact (sub_lt_iff_of_le hsq).symm

private theorem mod20_ge (n : Nat) (h1 : 20 ≤ n) (h2 : n < 40) : n % 20 = n - 20 := by
  calc n % 20 = ((n - 20) + 20) % 20 := by congr 1; omega
    _ = (n - 20) % 20 := Nat.add_mod_right _ 20
    _ = n - 20 := Nat.mod_eq_of_lt (by omega)

theorem inContiguousInterval_shift4 (s len q : Nat) (hs : s < 20) (hq : q < 20) :
    inContiguousInterval ((s + 4) % 20) len ((q + 4) % 20) = inContiguousInterval s len q := by
  unfold inContiguousInterval
  by_cases hs16 : s < 16 <;> by_cases hq16 : q < 16
  · have h1 : (s + 4) % 20 = s + 4 := Nat.mod_eq_of_lt (by omega)
    have h2 : (q + 4) % 20 = q + 4 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    have h3 : q + 4 + 20 - (s + 4) = q + 20 - s := by omega
    rw [h3]
  · have h1 : (s + 4) % 20 = s + 4 := Nat.mod_eq_of_lt (by omega)
    have h2 : (q + 4) % 20 = q + 4 - 20 := mod20_ge (q + 4) (by omega) (by omega)
    rw [h1, h2]
    have hm1 : (q + 4 - 20 + 20 - (s + 4)) % 20 = q - s := by
      have hd : q + 4 - 20 + 20 - (s + 4) = q - s := by omega
      rw [hd, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (q + 20 - s) % 20 = q - s := by
      rw [mod20_ge (q + 20 - s) (by omega) (by omega)]; omega
    rw [hm1, hm2]
  · have h1 : (s + 4) % 20 = s + 4 - 20 := mod20_ge (s + 4) (by omega) (by omega)
    have h2 : (q + 4) % 20 = q + 4 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    have hm1 : (q + 4 + 20 - (s + 4 - 20)) % 20 = q + 20 - s := by
      rw [mod20_ge (q + 4 + 20 - (s + 4 - 20)) (by omega) (by omega)]; omega
    have hm2 : (q + 20 - s) % 20 = q + 20 - s := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]
  · have h1 : (s + 4) % 20 = s + 4 - 20 := mod20_ge (s + 4) (by omega) (by omega)
    have h2 : (q + 4) % 20 = q + 4 - 20 := mod20_ge (q + 4) (by omega) (by omega)
    rw [h1, h2]
    have h3 : q + 4 - 20 + 20 - (s + 4 - 20) = q + 20 - s := by omega
    rw [h3]

def d5MapQubit (k : Nat) (refl : Bool) (q : Nat) : Nat :=
  let base := if refl then (19 - q) % 20 else q
  (base + 4 * k) % 20

def d5InvMapQubit (k : Nat) (refl : Bool) (q : Nat) : Nat :=
  if refl then (19 - ((q + 20 - 4 * k) % 20)) % 20 else (q + 20 - 4 * k) % 20

def d5MapOuterNode (k : Nat) (refl : Bool) (outIdx : Nat) : Nat :=
  let base := if refl then (4 - outIdx) % 5 else outIdx
  (base + k) % 5

def d5MapInterval (k : Nat) (refl : Bool) (s len : Nat) : Nat × Nat :=
  let s1 := if refl then (19 - s + 20 - len + 1) % 20 else s
  ((s1 + 4 * k) % 20, len)

def d5MapMask (k : Nat) (refl : Bool) (mask : Nat) : Nat :=
  let central := if mask % 2 == 1 then 1 else 0
  (List.range 5).foldl
    (fun acc outIdx =>
      if sideBit mask (outIdx + 1) then
        acc + (2 ^ (d5MapOuterNode k refl outIdx + 1))
      else acc)
    central

def spPermuteQubits (perm : Nat → Nat) (sp : SignedPauli) : SignedPauli :=
  (List.range sp.nq).foldl
    (fun acc q => spSetPauli acc (perm q) (spPauliAt sp q))
    ⟨sp.nq, List.replicate sp.nq false, List.replicate sp.nq false, sp.ph⟩

def d5Elems : List (Nat × Bool) :=
  [(0, false), (0, true), (1, false), (1, true), (2, false),
   (2, true), (3, false), (3, true), (4, false), (4, true)]

def d5Orbit (s l : Nat) : List (Nat × Nat) :=
  let raw := d5Elems.map fun (k, refl) => d5MapInterval k refl s l
  raw.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

def deficitOrbitReps5 : List (Nat × Nat) :=
  [(0, 10), (1, 9), (2, 8), (2, 11), (2, 12)]

def equalityRepIntervals6 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 8)]

def witnessDeficitPairs8 : List (Nat × Nat × Nat) :=
  [(0, 10, 6), (0, 10, 15), (1, 9, 6), (1, 9, 15), (2, 8, 4), (2, 11, 12), (2, 11, 15), (2, 12, 31)]

def witnessEqualityPairs6 : List (Nat × Nat × Nat) :=
  [(0, 1, 0), (0, 2, 0), (0, 4, 2), (0, 5, 2), (0, 6, 2), (0, 8, 6)]

def witnessD5ImagePairs2 : List (Nat × Nat × Nat) :=
  let (s', l') := d5MapInterval 4 true 0 10
  [(s', l', d5MapMask 4 true 6), (s', l', d5MapMask 4 true 15)]

def witnessPairSpecs16 : List (Nat × Nat × Nat) :=
  witnessDeficitPairs8 ++ witnessEqualityPairs6 ++ witnessD5ImagePairs2

def boundaryGens20Lit : List Nat :=
  [ 105, 190, 59, 26880, 48640, 15104, 6881280, 12451840, 3866624,
    1761607680, 3187671040, 989855744, 450971566080, 816043786240, 253403070464,
    445747482, 114111355392, 625204658202, 623206472337, 625212494225 ]

private theorem boundaryGens20Lit_eq_can :
    boundaryGens20Lit = canGensLit20.map (fun sp => xzBoolsToNat40 sp.x sp.z) := by
  decide

private theorem boundaryGens20Lit_eq_boundaryGens20 :
    boundaryGens20Lit = boundaryGens20 := by
  rw [boundaryGens20Lit_eq_can, canonicalSignedGens20_matches_boundaryGens20]

def xorComboNat (rows : List Nat) (mask : Nat) : Nat :=
  let rec go : Nat → List Nat → Nat → Nat
    | 0, _, acc => acc
    | _, [], acc => acc
    | m, r :: rs, acc => go (m / 2) rs (if m % 2 == 1 && r != 0 then acc ^^^ r else acc)
  go mask rows 0

def mergeByBools : List Bool → List Bool → List Bool → List Bool
  | true :: ms, a :: as, bs => a :: mergeByBools ms as bs
  | false :: ms, as, b :: bs => b :: mergeByBools ms as bs
  | _, _, _ => []

def cutAnti (cg : Nat) (oa ob : SignedPauli) : Bool :=
  !spCommutesAux (oa.x.take cg) (oa.z.take cg) (ob.x.take cg) (ob.z.take cg) true

def verifyDualOnly (ncols : Nat) (rows dual : List (List Bool)) : Bool :=
  let ed := listEnum dual
  rows.length == dual.length &&
  rows.all (·.length == ncols) &&
  dual.all (·.length == ncols) &&
  (listEnum rows).all fun (i, r) =>
    ed.all fun (j, d) => dotB r d == (i == j)

def projSubspaceXZ (qs : List Nat) (sp : SignedPauli) : List Bool :=
  (qs.map (boolAt sp.x)) ++ (qs.map (boolAt sp.z))

def projCutXZ (c : Nat) (sp : SignedPauli) : List Bool :=
  (sp.x.take c) ++ (sp.z.take c)

def projBdryXZ (c : Nat) (sp : SignedPauli) : List Bool :=
  (sp.x.drop c) ++ (sp.z.drop c)

structure CompactWitnessCert where
  start : Nat
  len : Nat
  mask : Nat
  cGrav : Nat
  sQm : Nat
  mPartner : Nat
  dimE : Nat
  dimKerF : Nat
  u : Nat
  v : Nat
  h : Nat
  t : Nat
  lBDim : Nat
  jointRankQT : Nat
  mComp : Nat
  m0 : Nat
  r0All : Nat
  d0All : Nat
  r0B : Nat
  d0B : Nat
  r0E : Nat
  d0E : Nat
  sideA : List (Nat × Nat × Nat)
  sideB : List (Nat × Nat × Nat)
  qRows : List Nat
  qDual : List Nat
  kaFromSa : List Nat
  kbFromSb : List Nat
  eBasisZ : List Nat
  eDual : List Nat
  tRows : List Nat
  tSig : List Bool
  liftACoeffs : List Nat
  liftBCoeffs : List Nat
  memSel : List Nat
  qCoeffs : List Nat
  mCoeffs : List Nat
  pDuals : List Nat
  kazFromKa : List Nat
  kbzFromKb : List Nat
  wFeas : List Nat
  wDual : List Nat
  x0 : Nat
  eColFromW : List Bool
  eAZ : List Nat
  eaDual : List Nat
  eBZ : List Nat
  ebDual : List Nat

def compactPartnerCert (c : CompactWitnessCert) : PartnerCert :=
  ⟨c.memSel, c.qCoeffs.map (natToBools c.qRows.length),
   c.mCoeffs.map (natToBools c.memSel.length), c.pDuals.map (natToBools 20)⟩

def spnCompose (gens : List (Nat × Nat × Nat)) (mask : Nat) : Nat × Nat × Nat :=
  let rec go : Nat → List (Nat × Nat × Nat) → (Nat × Nat × Nat) → (Nat × Nat × Nat)
    | 0, _, acc => acc
    | _, [], acc => acc
    | m, g :: gs, acc =>
        go (m / 2) gs
          (if m % 2 == 1 then
             if acc.1 == 0 && acc.2.1 == 0 then (g.1, g.2.1, (acc.2.2 + g.2.2) % 4)
             else spnMul20 acc g
           else acc)
  go mask gens (0, 0, 0)

def verifyDualNat (n : Nat) (rows dual : List Nat) : Bool :=
  let bound := 1 <<< n
  let ed := listEnum dual
  rows.length == dual.length &&
  rows.all (· < bound) &&
  dual.all (· < bound) &&
  (listEnum rows).all fun (i, r) =>
    ed.all fun (j, d) => (pop24 (r &&& d) % 2 == 1) == (i == j)

def scatterAB : List Bool → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, acc => acc
  | true :: ms, a, b, bit, acc =>
      scatterAB ms (a / 2) b (bit * 2) (if a % 2 == 1 then acc ||| bit else acc)
  | false :: ms, a, b, bit, acc =>
      scatterAB ms a (b / 2) (bit * 2) (if b % 2 == 1 then acc ||| bit else acc)

def matEvalNat (rows cols : List Nat) : List Nat :=
  rows.map fun r =>
    (listEnum cols).foldl (fun acc (j, col) =>
      let w := r &&& col
      if w != 0 && (if w < 32 then (((0x96696996 >>> w) &&& 1) == 1) else pop24 w % 2 == 1) then
        acc ||| (1 <<< j)
      else acc) 0

def verifyDual5 (n : Nat) (rows dual : List Nat) : Bool :=
  let bound := 1 <<< n
  let ed := listEnum dual
  rows.length == dual.length &&
  rows.all (· < bound) &&
  dual.all (· < bound) &&
  (listEnum rows).all fun (i, r) =>
    ed.all fun (j, d) =>
      let w := r &&& d
      (if w == 0 then false else (((0x96696996 >>> (w &&& 31)) &&& 1) == 1)) == (i == j)

def verifyDual20 (n : Nat) (rows dual : List Nat) : Bool :=
  let bound := 1 <<< n
  let ed := listEnum dual
  rows.length == dual.length &&
  rows.all (· < bound) &&
  dual.all (· < bound) &&
  (listEnum rows).all fun (i, r) =>
    ed.all fun (j, d) =>
      let w := r &&& d
      (if w == 0 then false
       else if w < 32 then (((0x96696996 >>> w) &&& 1) == 1)
       else
         let y := w ^^^ (w >>> 10)
         let z := y ^^^ (y >>> 5)
         (((0x96696996 >>> (z &&& 31)) &&& 1) == 1)) == (i == j)

def verifyPartnerCertNat (n : Nat) (qRows tRows memSel qCoeffs mCoeffs dualVecs : List Nat) : Bool :=
  let bound := 1 <<< n
  let qBound := 1 <<< qRows.length
  let mBound := 1 <<< memSel.length
  let memRows := memSel.map (listGetD tRows · 0)
  qRows.all (· < bound) &&
  tRows.all (· < bound) &&
  memSel.all (· < tRows.length) &&
  dualVecs.length == memSel.length &&
  dualVecs.all (· < bound) &&
  qCoeffs.length == tRows.length &&
  qCoeffs.all (· < qBound) &&
  mCoeffs.length == tRows.length &&
  mCoeffs.all (· < mBound) &&
  qRows.all (fun q => dualVecs.all fun v => nzPop20 (q &&& v) % 2 == 0) &&
  (listEnum memRows).all (fun (i, row) =>
    (listEnum dualVecs).all fun (j, v) => (nzPop20 (row &&& v) % 2 == 1) == (j == i)) &&
  ((List.range tRows.length).all fun j =>
    let t := listGetD tRows j 0
    let qC := listGetD qCoeffs j 0
    let mC := listGetD mCoeffs j 0
    t == (xorComboNat qRows qC ^^^ xorComboNat memRows mC))

private theorem xorComboNat_go_nil (m acc : Nat) :
    xorComboNat.go m [] acc = acc := by
  cases m <;> rfl

private theorem xorComboNat_go_acc : ∀ (rs : List Nat) (m acc : Nat),
    xorComboNat.go m rs acc = acc ^^^ xorComboNat.go m rs 0
  | [], m, acc => by rw [xorComboNat_go_nil, xorComboNat_go_nil, Nat.xor_zero]
  | _ :: _, 0, acc => (Nat.xor_zero acc).symm
  | r :: rs, Nat.succ m, acc => by
      change xorComboNat.go ((m + 1) / 2) rs (if (m + 1) % 2 == 1 && r != 0 then acc ^^^ r else acc) =
             acc ^^^ xorComboNat.go ((m + 1) / 2) rs (if (m + 1) % 2 == 1 && r != 0 then 0 ^^^ r else 0)
      rw [xorComboNat_go_acc rs ((m + 1) / 2) (if (m + 1) % 2 == 1 && r != 0 then acc ^^^ r else acc)]
      rw [xorComboNat_go_acc rs ((m + 1) / 2) (if (m + 1) % 2 == 1 && r != 0 then 0 ^^^ r else 0)]
      cases h1 : ((m + 1) % 2 == 1) <;> cases h2 : (r != 0)
      · simp
      · simp
      · simp
      · simp [Nat.xor_assoc]

private theorem xorB_rep_false_left (n : Nat) : ∀ (bs : List Bool),
    bs.length = n → xorB (List.replicate n false) bs = bs
  | [], h => by cases h; rfl
  | b :: bs, h => by
      cases n
      · cases h
      · simp only [List.replicate, xorB, Bool.false_xor]
        exact congrArg (b :: ·) (xorB_rep_false_left _ bs (Nat.succ.inj h))

private theorem xorComboB_eq_natToBools (n : Nat) :
    ∀ (rows : List Nat) (mask : Nat),
    xorComboB n (rows.map (natToBools n)) (natToBools rows.length mask) =
      natToBools n (xorComboNat rows mask)
  | [], mask => by
      dsimp only [List.map, List.length, natToBools, xorComboB, xorComboNat]
      rw [xorComboNat_go_nil]; exact (natToBools_zero n).symm
  | r :: rs, 0 => by
      dsimp only [List.map, List.length, natToBools, xorComboB]
      have h0 : ((0 : Nat) % 2 == 1) = false := rfl
      have hz0 : xorComboNat (r :: rs) 0 = 0 := rfl
      rw [h0, if_neg Bool.false_ne_true, Nat.zero_div, hz0, natToBools_zero]
      have hz := xorComboB_eq_natToBools n rs 0
      have hz1 : xorComboNat rs 0 = 0 := by cases rs <;> rfl
      rw [hz1, natToBools_zero] at hz
      rw [hz]
      exact xorB_rep_false_left n _ (natToBools_length n 0)
  | r :: rs, Nat.succ m => by
      dsimp only [List.map, List.length, natToBools, xorComboB]
      rw [xorComboB_eq_natToBools n rs ((m + 1) / 2)]
      have hg : xorComboNat (r :: rs) (m + 1) =
          (if (m + 1) % 2 == 1 then r else 0) ^^^ xorComboNat rs ((m + 1) / 2) := by
        change xorComboNat.go ((m + 1) / 2) rs (if (m + 1) % 2 == 1 && r != 0 then 0 ^^^ r else 0) = _
        rw [xorComboNat_go_acc]
        cases h1 : ((m + 1) % 2 == 1)
        · simp [Nat.zero_xor]; rfl
        · cases h2 : (r != 0)
          · have hr0 : r = 0 := by cases r <;> simp_all
            simp [hr0, Nat.zero_xor]; rfl
          · simp [Nat.zero_xor]; rfl
      rw [hg, natToBools_xor]
      cases h1 : ((m + 1) % 2 == 1)
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, natToBools_zero]
      · rw [if_pos rfl, if_pos rfl]

private theorem listGetD_map_nat {α β : Type} (da : α) (db : β) (f : α → β) :
    ∀ (xs : List α) (i : Nat), i < xs.length →
    listGetD (xs.map f) i db = f (listGetD xs i da)
  | [], _, h => by cases h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => listGetD_map_nat da db f xs i (Nat.lt_of_succ_lt_succ h)

private theorem dotB_append : ∀ (a1 a2 b1 b2 : List Bool),
    a1.length = b1.length →
    dotB (a1 ++ a2) (b1 ++ b2) = xor (dotB a1 b1) (dotB a2 b2)
  | [], a2, [], b2, _ => by simp [dotB]
  | _ :: _, _, [], _, h => by cases h
  | [], _, _ :: _, _, h => by cases h
  | x :: a1, a2, y :: b1, b2, h => by
      simp only [List.cons_append, dotB, dotB_append a1 a2 b1 b2 (Nat.succ.inj h)]
      cases x && y <;> cases dotB a1 b1 <;> cases dotB a2 b2 <;> rfl

private theorem dotB_4_mod16 :
    ((List.range 16).all fun x => (List.range 16).all fun y =>
      dotB (natToBools 4 x) (natToBools 4 y) == (pop4 (x &&& y) % 2 == 1)) = true := by
  decide

private theorem dotB_4_mod16_eq (x y : Nat) :
    dotB (natToBools 4 (x % 16)) (natToBools 4 (y % 16)) = (pop4 ((x &&& y) &&& 15) % 2 == 1) := by
  have hm := List.all_eq_true.mp dotB_4_mod16 (x % 16) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
  have hm2 := beq_iff_eq.mp (List.all_eq_true.mp hm (y % 16) (List.mem_range.mpr (Nat.mod_lt y (by decide))))
  rw [hm2, mod16_eq_and15, and_mod_two_pow 4 x y]

private theorem dotB_natToBools_20 (a b : Nat) :
    dotB (natToBools 20 a) (natToBools 20 b) = (pop20 (a &&& b) % 2 == 1) := by
  have len4 : ∀ z, (natToBools 4 z).length = 4 := fun z => natToBools_length 4 z
  rw [natToBools_4_split 16 a, natToBools_4_split 12 (a / 16), natToBools_4_split 8 (a / 16 / 16),
      natToBools_4_split 4 (a / 16 / 16 / 16),
      natToBools_4_split 16 b, natToBools_4_split 12 (b / 16), natToBools_4_split 8 (b / 16 / 16),
      natToBools_4_split 4 (b / 16 / 16 / 16)]
  rw [dotB_append _ _ _ _ ((len4 _).trans (len4 _).symm),
      dotB_append _ _ _ _ ((len4 _).trans (len4 _).symm),
      dotB_append _ _ _ _ ((len4 _).trans (len4 _).symm),
      dotB_append _ _ _ _ ((len4 _).trans (len4 _).symm)]
  have d4 (z : Nat) : z / 16 = z >>> 4 := (Nat.shiftRight_eq_div_pow z 4).symm
  have d8 (z : Nat) : z / 16 / 16 = z >>> 8 := by rw [Nat.div_div_eq_div_mul]; exact (Nat.shiftRight_eq_div_pow z 8).symm
  have d12 (z : Nat) : z / 16 / 16 / 16 = z >>> 12 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact (Nat.shiftRight_eq_div_pow z 12).symm
  have d16 (z : Nat) : z / 16 / 16 / 16 / 16 = z >>> 16 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact (Nat.shiftRight_eq_div_pow z 16).symm
  have s4 : (a &&& b) >>> 4 = (a >>> 4) &&& (b >>> 4) := by simp only [Nat.shiftRight_eq_div_pow, and_div_two_pow]
  have s8 : (a &&& b) >>> 8 = (a >>> 8) &&& (b >>> 8) := by simp only [Nat.shiftRight_eq_div_pow, and_div_two_pow]
  have s12 : (a &&& b) >>> 12 = (a >>> 12) &&& (b >>> 12) := by simp only [Nat.shiftRight_eq_div_pow, and_div_two_pow]
  have s16 : (a &&& b) >>> 16 = (a >>> 16) &&& (b >>> 16) := by simp only [Nat.shiftRight_eq_div_pow, and_div_two_pow]
  have h_top : ∀ x y, dotB (natToBools 4 x) (natToBools 4 y) = (pop4 ((x &&& y) &&& 15) % 2 == 1) := fun x y => by
    have ha : natToBools 4 x = natToBools 4 (x % 16) := by
      have a0 : (x % 16) % 2 = x % 2 := by omega
      have a1 : (x % 16) / 2 % 2 = x / 2 % 2 := by omega
      have a2 : (x % 16) / 2 / 2 % 2 = x / 2 / 2 % 2 := by omega
      have a3 : (x % 16) / 2 / 2 / 2 % 2 = x / 2 / 2 / 2 % 2 := by omega
      dsimp only [natToBools]; rw [a0, a1, a2, a3]
    have hb : natToBools 4 y = natToBools 4 (y % 16) := by
      have a0 : (y % 16) % 2 = y % 2 := by omega
      have a1 : (y % 16) / 2 % 2 = y / 2 % 2 := by omega
      have a2 : (y % 16) / 2 / 2 % 2 = y / 2 / 2 % 2 := by omega
      have a3 : (y % 16) / 2 / 2 / 2 % 2 = y / 2 / 2 / 2 % 2 := by omega
      dsimp only [natToBools]; rw [a0, a1, a2, a3]
    rw [ha, hb, dotB_4_mod16_eq]
  rw [d16 a, d12 a, d8 a, d4 a, d16 b, d12 b, d8 b, d4 b]
  rw [dotB_4_mod16_eq a b, dotB_4_mod16_eq (a >>> 4) (b >>> 4),
      dotB_4_mod16_eq (a >>> 8) (b >>> 8), dotB_4_mod16_eq (a >>> 12) (b >>> 12),
      h_top (a >>> 16) (b >>> 16)]
  rw [← s4, ← s8, ← s12, ← s16]
  simp only [xor_mod2_eq_add_mod2, pop20, Nat.add_assoc]

private theorem unitDotSpecB_eq_enum :
    ∀ (vs : List (List Bool)) (row : List Bool) (ti off : Nat),
    unitDotSpecB row ti off vs =
      (listEnumAux off vs).all (fun (j, v) => dotB row v == (j == ti))
  | [], _, _, _ => rfl
  | _ :: vs, row, ti, off => by
      dsimp only [unitDotSpecB, listEnumAux, List.all_cons]
      rw [unitDotSpecB_eq_enum vs row ti (off + 1)]

private theorem listEnumAux_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (off : Nat),
    listEnumAux off (xs.map f) = (listEnumAux off xs).map (fun (i, x) => (i, f x))
  | [], _ => rfl
  | _ :: xs, off => by dsimp only [List.map, listEnumAux]; rw [listEnumAux_map f xs (off + 1)]

private theorem verifyPartnerCertNat_sound (qRows tRows memSel qCoeffs mCoeffs dualVecs : List Nat)
    (h : verifyPartnerCertNat 20 qRows tRows memSel qCoeffs mCoeffs dualVecs = true) :
    verifyPartnerCert 20 (qRows.map (natToBools 20)) (tRows.map (natToBools 20))
      ⟨memSel, qCoeffs.map (natToBools qRows.length),
       mCoeffs.map (natToBools memSel.length), dualVecs.map (natToBools 20)⟩ = true := by
  dsimp only [verifyPartnerCertNat] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hmem⟩, hdlen⟩, _⟩, hqlen⟩, _⟩, hmlen⟩, _⟩, horth⟩, hdual⟩, hrecon⟩
  dsimp only [verifyPartnerCert]
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hmem⟩, hdlen⟩, ?_⟩, hqlen⟩, hmlen⟩, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; exact beq_iff_eq.mpr (natToBools_length 20 y)
  · apply List.all_eq_true.mpr; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; exact beq_iff_eq.mpr (natToBools_length 20 y)
  · apply List.all_eq_true.mpr; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; exact beq_iff_eq.mpr (natToBools_length 20 y)
  · apply List.all_eq_true.mpr; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
    apply List.all_eq_true.mpr; intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨w, hw, rfl⟩
    have ho := List.all_eq_true.mp (List.all_eq_true.mp horth y hy) w hw
    rw [nzPop20_eq] at ho
    rw [dotB_natToBools_20]
    cases hp : (pop20 (y &&& w) % 2)
    · rfl
    · simp_all
  · have hmemMap : memSel.map (listGetD (tRows.map (natToBools 20)) · []) =
        (memSel.map (listGetD tRows · 0)).map (natToBools 20) := by
      rw [List.map_map]; apply List.map_congr_left; intro idx hi
      have hlt := of_decide_eq_true (List.all_eq_true.mp hmem idx hi)
      exact listGetD_map_nat 0 [] (natToBools 20) tRows idx hlt
    rw [hmemMap]
    dsimp only [listEnum]
    rw [listEnumAux_map, List.all_map]
    apply List.all_eq_true.mpr; intro p hp
    rcases p with ⟨i, row⟩
    dsimp only [Function.comp]
    rw [unitDotSpecB_eq_enum, listEnumAux_map, List.all_map]
    apply List.all_eq_true.mpr; intro q hq
    rcases q with ⟨j, dv⟩
    dsimp only [Function.comp]
    have hd := List.all_eq_true.mp (List.all_eq_true.mp hdual (i, row) hp) (j, dv) hq
    dsimp only at hd
    rw [nzPop20_eq] at hd
    rw [dotB_natToBools_20]
    exact hd
  · have hmemMap : memSel.map (listGetD (tRows.map (natToBools 20)) · []) =
        (memSel.map (listGetD tRows · 0)).map (natToBools 20) := by
      rw [List.map_map]; apply List.map_congr_left; intro idx hi
      have hlt := of_decide_eq_true (List.all_eq_true.mp hmem idx hi)
      exact listGetD_map_nat 0 [] (natToBools 20) tRows idx hlt
    rw [hmemMap]
    apply List.all_eq_true.mpr; intro j hj
    have hjlt := List.mem_range.mp hj
    have hr := List.all_eq_true.mp hrecon j hj
    rw [listGetD_map_nat 0 [] (natToBools 20) tRows j hjlt,
        listGetD_map_nat 0 [] (natToBools qRows.length) qCoeffs j (by omega),
        listGetD_map_nat 0 [] (natToBools memSel.length) mCoeffs j (by omega),
        xorComboB_eq_natToBools,
        ← List.length_map (f := (listGetD tRows · 0)),
        xorComboB_eq_natToBools,
        ← natToBools_xor,
        beq_iff_eq.mp hr]
    exact beq_self_eq_true _

def colMask (rs : List Nat) (j : Nat) : Nat :=
  match rs with
  | [] => 0
  | r :: rest => (if r.testBit j then 1 else 0) ||| ((colMask rest j) <<< 1)

def bdryColMasks40Lit : List Nat :=
  [786437, 163846, 2, 163847, 950278, 7, 1, 786434, 557096, 327728, 16, 327736, 884784, 56, 8, 557072, 622912, 131456,
   128, 131520, 754048, 448, 64, 622720, 723456, 297984, 1024, 298496, 1018880, 3584, 512, 721920, 937984, 90112, 8192,
   94208, 1007616, 28672, 4096, 925696]

private theorem bdryColMasks40Lit_eq :
    bdryColMasks40Lit = (List.range 40).map (colMask boundaryGens20Lit) := by
  decide

private theorem and_xor_distrib_nat (a b m : Nat) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl

private theorem xorComboNat_go_map_and (rs : List Nat) (m mask acc : Nat) :
    xorComboNat.go mask (rs.map (· &&& m)) (acc &&& m) = xorComboNat.go mask rs acc &&& m := by
  induction rs generalizing mask acc with
  | nil => simp [xorComboNat_go_nil]
  | cons r rs ih =>
      cases mask with
      | zero => rfl
      | succ k =>
          have hacc : (if (k + 1) % 2 == 1 && (r &&& m) != 0 then (acc &&& m) ^^^ (r &&& m) else acc &&& m) =
              (if (k + 1) % 2 == 1 && r != 0 then acc ^^^ r else acc) &&& m := by
            cases (k + 1) % 2 == 1
            · simp
            · by_cases hrm : (r &&& m) = 0
              · have h1 : ((r &&& m) != 0) = false := by simp [hrm]
                rw [h1]; simp only [Bool.true_and]
                cases (r != 0)
                · simp
                · simp [and_xor_distrib_nat, hrm]
              · have hr : r ≠ 0 := fun h => hrm (by simp [h])
                have h1 : ((r &&& m) != 0) = true := bne_iff_ne.mpr hrm
                have h2 : (r != 0) = true := bne_iff_ne.mpr hr
                rw [h1, h2]; simp [and_xor_distrib_nat]
          change xorComboNat.go ((k + 1) / 2) (rs.map (· &&& m))
              (if (k + 1) % 2 == 1 && (r &&& m) != 0 then (acc &&& m) ^^^ (r &&& m) else acc &&& m) =
            xorComboNat.go ((k + 1) / 2) rs (if (k + 1) % 2 == 1 && r != 0 then acc ^^^ r else acc) &&& m
          rw [hacc, ih]

private theorem xorComboNat_map_and (rs : List Nat) (m qm : Nat) :
    xorComboNat (rs.map (· &&& m)) qm = xorComboNat rs qm &&& m := by
  dsimp only [xorComboNat]
  have h := xorComboNat_go_map_and rs m qm 0
  rwa [Nat.zero_and] at h

private theorem xorComboNat_step (r : Nat) (rs : List Nat) (qm : Nat) :
    xorComboNat (r :: rs) qm = (if qm % 2 == 1 then r else 0) ^^^ xorComboNat rs (qm / 2) := by
  cases qm with
  | zero =>
      have hz : xorComboNat rs 0 = 0 := by cases rs <;> rfl
      have hl : xorComboNat (r :: rs) 0 = 0 := rfl
      have hm : ((0 : Nat) % 2 == 1) = false := rfl
      rw [hl, hz, hm]; simp
  | succ k =>
      change xorComboNat.go ((k + 1) / 2) rs (if (k + 1) % 2 == 1 && r != 0 then 0 ^^^ r else 0) = _
      rw [xorComboNat_go_acc]
      cases h1 : (k + 1) % 2 == 1
      · simp [Nat.zero_xor]; rfl
      · cases h2 : r != 0
        · have hr0 : r = 0 := by cases r <;> simp_all
          simp [hr0, Nat.zero_xor]; rfl
        · simp [Nat.zero_xor]; rfl

private theorem testBit_colMask_step (r : Nat) (rs : List Nat) (j : Nat) (n : Nat) :
    natToBools (n + 1) (colMask (r :: rs) j) = r.testBit j :: natToBools n (colMask rs j) := by
  dsimp only [colMask, natToBools]
  have hshift : (colMask rs j) <<< 1 = 2 * colMask rs j := by
    rw [Nat.shiftLeft_eq]; simp [Nat.mul_comm]
  rw [hshift]
  cases r.testBit j
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or]
    have hm0 : ((2 * colMask rs j) % 2 == 1) = false := by
      have : (2 * colMask rs j) % 2 = 0 := Nat.mul_mod_right 2 _
      rw [this]; rfl
    have hd0 : (2 * colMask rs j) / 2 = colMask rs j := by omega
    rw [hm0, hd0]
  · have htrue : (if (true = true) then 1 else 0) = 1 := rfl
    rw [htrue]
    have hor : 1 ||| 2 * colMask rs j = 1 + 2 * colMask rs j := by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have h1 : (1 + 2 * colMask rs j) % 2 = 1 := by omega
          have h2 : (2 * colMask rs j) % 2 = 0 := by omega
          rw [h1, h2]; rfl
      | succ i =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have h0 : (1 : Nat) / 2 = 0 := rfl
          have hd : (1 + 2 * colMask rs j) / 2 = colMask rs j := by omega
          have hd2 : (2 * colMask rs j) / 2 = colMask rs j := by omega
          rw [h0, hd, hd2, Nat.zero_testBit, Bool.false_or]
    rw [hor]
    have hm1 : ((1 + 2 * colMask rs j) % 2 == 1) = true := by
      have : (1 + 2 * colMask rs j) % 2 = 1 := by omega
      rw [this]; rfl
    have hd1 : (1 + 2 * colMask rs j) / 2 = colMask rs j := by omega
    rw [hm1, hd1]

private theorem xorComboNat_testBit_eq_dotB :
    ∀ (rs : List Nat) (qm j : Nat),
    (xorComboNat rs qm).testBit j = dotB (natToBools rs.length (colMask rs j)) (natToBools rs.length qm)
  | [], qm, j => by rw [xorComboNat, xorComboNat_go_nil]; exact Nat.zero_testBit j
  | r :: rs, qm, j => by
      rw [xorComboNat_step, Nat.testBit_xor, xorComboNat_testBit_eq_dotB rs (qm / 2) j]
      dsimp only [List.length]
      rw [testBit_colMask_step]
      have hqm : natToBools (rs.length + 1) qm = (qm % 2 == 1) :: natToBools rs.length (qm / 2) := rfl
      rw [hqm, dotB]
      cases (qm % 2 == 1) <;> simp

private theorem xorComboNat_bdry_testBit (qm j : Nat) :
    (xorComboNat boundaryGens20Lit qm).testBit j = (pop20 (colMask boundaryGens20Lit j &&& qm) % 2 == 1) := by
  rw [xorComboNat_testBit_eq_dotB boundaryGens20Lit qm j]
  have hlen : boundaryGens20Lit.length = 20 := by decide
  rw [hlen, dotB_natToBools_20]

private theorem xorComboNat_go_lt_pow2 (k : Nat) : ∀ (rs : List Nat) (mask acc : Nat),
    acc < 2 ^ k → (∀ r ∈ rs, r < 2 ^ k) → xorComboNat.go mask rs acc < 2 ^ k
  | [], _, acc, ha, _ => by rw [xorComboNat_go_nil]; exact ha
  | _ :: _, 0, acc, ha, _ => ha
  | r :: rs, m + 1, acc, ha, hrs => by
      have hr : r < 2 ^ k := hrs r List.mem_cons_self
      have hrs' : ∀ r' ∈ rs, r' < 2 ^ k := fun r' h' => hrs r' (List.mem_cons_of_mem _ h')
      have hacc : (if (m + 1) % 2 == 1 && r != 0 then acc ^^^ r else acc) < 2 ^ k := by
        cases ((m + 1) % 2 == 1 && r != 0)
        · exact ha
        · exact Nat.xor_lt_two_pow ha hr
      exact xorComboNat_go_lt_pow2 k rs ((m + 1) / 2) _ hacc hrs'

private theorem xorComboNat_lt_pow2 (rs : List Nat) (k qm : Nat)
    (hrs : ∀ r ∈ rs, r < 2 ^ k) : xorComboNat rs qm < 2 ^ k :=
  xorComboNat_go_lt_pow2 k rs qm 0 (Nat.two_pow_pos k) hrs

private theorem bdry_lt_2_40 : ∀ r ∈ boundaryGens20Lit, r < 2 ^ 40 := by
  have hall : boundaryGens20Lit.all (· < 1099511627776) = true := by decide
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem listEnumAux_append {α : Type} (xs ys : List α) (off : Nat) :
    listEnumAux off (xs ++ ys) = listEnumAux off xs ++ listEnumAux (off + xs.length) ys := by
  induction xs generalizing off with
  | nil => simp [listEnumAux]
  | cons x xs ih =>
      simp only [List.cons_append, listEnumAux, List.length_cons]
      rw [ih (off + 1), Nat.add_assoc, Nat.add_comm 1 xs.length]

private theorem listEnum_range_map {α : Type} (f : Nat → α) (n : Nat) :
    listEnum ((List.range n).map f) = (List.range n).map (fun j => (j, f j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, listEnum, listEnumAux_append, ← listEnum, ih]
      simp [List.length_map, List.length_range, listEnumAux]

private theorem active_cols_iff_rowsA_zero (mask40A qm : Nat) :
    (xorComboNat (boundaryGens20Lit.map (· &&& mask40A)) qm == 0) =
      ((listEnum bdryColMasks40Lit).all fun (j, cm) =>
        if ((mask40A >>> j) &&& 1) == 1 then pop20 (cm &&& qm) % 2 == 0 else true) := by
  have hlt : xorComboNat boundaryGens20Lit qm < 2 ^ 40 :=
    xorComboNat_lt_pow2 boundaryGens20Lit 40 qm bdry_lt_2_40
  rw [xorComboNat_map_and]
  have hlhs : ((xorComboNat boundaryGens20Lit qm &&& mask40A) == 0) =
      ((List.range 40).all fun j =>
        if ((mask40A >>> j) &&& 1) == 1 then pop20 (colMask boundaryGens20Lit j &&& qm) % 2 == 0 else true) := by
    have heqBool (b1 b2 : Bool) (h12 : b1 = true → b2 = true) (h21 : b2 = true → b1 = true) : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · exact h21 rfl
      · exact (h12 rfl).symm
      · rfl
    apply heqBool
    · intro h0
      have hz := beq_iff_eq.mp h0
      apply List.all_eq_true.mpr; intro j hj
      rw [bit0_shiftRight_eq]
      cases hmj : mask40A.testBit j
      · rfl
      · have htb : (xorComboNat boundaryGens20Lit qm &&& mask40A).testBit j = false := by rw [hz]; exact Nat.zero_testBit j
        rw [Nat.testBit_and, hmj, Bool.and_true, xorComboNat_bdry_testBit] at htb
        have hlt2 : pop20 (colMask boundaryGens20Lit j &&& qm) % 2 < 2 := Nat.mod_lt _ (by decide)
        match hp : pop20 (colMask boundaryGens20Lit j &&& qm) % 2 with
        | 0 => rfl
        | 1 => rw [hp] at htb; exact False.elim (Bool.false_ne_true (htb.symm.trans rfl))
        | k + 2 =>
            rw [hp] at hlt2
            exact False.elim (Nat.not_le_of_lt hlt2 (Nat.le_add_left 2 k))
    · intro hall
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit, Nat.testBit_and]
      by_cases hj : j < 40
      · have hja := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
        rw [bit0_shiftRight_eq] at hja
        cases hmj : mask40A.testBit j
        · rw [Bool.and_false]
        · rw [if_pos hmj] at hja
          rw [xorComboNat_bdry_testBit]
          have hpa : pop20 (colMask boundaryGens20Lit j &&& qm) % 2 = 0 := beq_iff_eq.mp hja
          rw [hpa]; rfl
      · have hge : 40 ≤ j := Nat.le_of_not_lt hj
        have h40 : 2 ^ 40 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
        have hltj : xorComboNat boundaryGens20Lit qm < 2 ^ j := Nat.lt_of_lt_of_le hlt h40
        rw [Nat.testBit_lt_two_pow hltj]; rfl
  rw [hlhs, bdryColMasks40Lit_eq, listEnum_range_map, List.all_map]
  rfl

def canProjRankNat (qBits : Nat) (nq : Nat) : Nat :=
  let rows := canGensNat20.map fun (gx, gz, _) =>
    (gx &&& qBits) ||| ((gz &&& qBits) <<< nq)
  gf2RankNat rows

def verifyCompactCert (c : CompactWitnessCert) : Bool :=
  let cg := c.cGrav
  let na := c.len
  let nb := 20 - c.len
  let maskC := (1 <<< cg) - 1
  let partnerOk :=
    c.tSig.length == c.tRows.length &&
    c.memSel.length == c.mPartner &&
    verifyPartnerCertNat 20 c.qRows c.tRows c.memSel c.qCoeffs c.mCoeffs c.pDuals
  let kaOps :=
    if c.kaFromSa.isEmpty then []
    else c.kaFromSa.map (spnCompose c.sideA)
  let kbOps :=
    if c.kbFromSb.isEmpty then []
    else c.kbFromSb.map (spnCompose c.sideB)
  let kaCutX := kaOps.map (fun g => g.1 &&& maskC)
  let kbCutX := kbOps.map (fun g => g.1 &&& maskC)
  let kaCutXZ := kaOps.map (fun g => (g.1 &&& maskC) ||| ((g.2.1 &&& maskC) <<< cg))
  let kbCutXZ := kbOps.map (fun g => (g.1 &&& maskC) ||| ((g.2.1 &&& maskC) <<< cg))
  let kXRank := gf2RankNat (kaCutX ++ kbCutX)
  let kaXRank := gf2RankNat kaCutX
  let kbXRank := gf2RankNat kbCutX
  let sABdryXZ := c.sideA.map (fun g => (g.1 >>> cg) ||| ((g.2.1 >>> cg) <<< na))
  let sBBdryXZ := c.sideB.map (fun g => (g.1 >>> cg) ||| ((g.2.1 >>> cg) <<< nb))
  let pairRows := kaOps.map fun oa =>
    (listEnum kbOps).foldl (fun acc (j, ob) =>
      if pop5 (((oa.1 &&& ob.2.1) ^^^ (oa.2.1 &&& ob.1)) &&& maskC) % 2 == 1 then
        acc ||| (1 <<< j)
      else acc) 0
  let kazOps :=
    if c.kazFromKa.isEmpty then []
    else c.kazFromKa.map (spnCompose kaOps)
  let kbzOps :=
    if c.kbzFromKb.isEmpty then []
    else c.kbzFromKb.map (spnCompose kbOps)
  let kzVecs := (kazOps ++ kbzOps).map (fun g => g.2.1 &&& maskC)
  let kazVecs := kazOps.map (fun g => g.2.1 &&& maskC)
  let kbzVecs := kbzOps.map (fun g => g.2.1 &&& maskC)
  let kzSigs := (kazOps ++ kbzOps).map (fun g => (g.2.1 &&& maskC, g.2.2 == 2))
  let kAuditOk :=
    cg ≤ 5 &&
    c.sideA.length == cg + na && c.sideB.length == cg + nb &&
    kaOps.length == c.u && kbOps.length == c.v &&
    c.kaFromSa.all (· < (1 <<< c.sideA.length)) &&
    c.kbFromSb.all (· < (1 <<< c.sideB.length)) &&
    c.kazFromKa.all (· < (1 <<< c.u)) &&
    c.kbzFromKb.all (· < (1 <<< c.v)) &&
    kaOps.all (fun g => (g.1 >>> cg) == 0 && (g.2.1 >>> cg) == 0) &&
    kbOps.all (fun g => (g.1 >>> cg) == 0 && (g.2.1 >>> cg) == 0) &&
    gf2RankNat kaCutXZ == c.u && gf2RankNat kbCutXZ == c.v &&
    gf2RankNat sABdryXZ + c.u == c.sideA.length &&
    gf2RankNat sBBdryXZ + c.v == c.sideB.length &&
    c.h == c.u + c.v - gf2RankNat (kaCutXZ ++ kbCutXZ) &&
    c.t == gf2RankNat pairRows &&
    c.dimE + kXRank == cg &&
    c.eBasisZ.all (fun pz => (kaCutX ++ kbCutX).all fun xr => pop5 (pz &&& xr) % 2 == 0) &&
    gf2RankNat kazVecs == kazOps.length && kazOps.length + kaXRank == c.u &&
    gf2RankNat kbzVecs == kbzOps.length && kbzOps.length + kbXRank == c.v
  let eColOk :=
    if c.sQm < cg then
      c.eColFromW.length == c.m0 &&
      let colMask := boolsToNat c.eColFromW
      let vVec := xorComboNat c.wFeas colMask
      vVec != 0 && c.eBasisZ.all fun pz => pop5 (pz &&& vVec) % 2 == 0
    else c.d0E == 0
  let fAbMat := matEvalNat c.wFeas (c.eAZ ++ c.eBZ)
  let fBMat := matEvalNat c.wFeas c.eBZ
  let fEMat := matEvalNat c.wFeas c.eBasisZ
  let bodyOk :=
    c.start < 20 && 1 ≤ c.len && c.len < 20 &&
    c.qRows.length == c.lBDim &&
    c.dimE ≤ cg && c.mPartner ≤ c.dimE && c.dimKerF == c.dimE - c.mPartner &&
    c.lBDim == nb - c.sQm && c.jointRankQT == c.lBDim + c.mPartner &&
    cg - c.mPartner == (cg - c.dimE) + c.dimKerF &&
    cg - c.sQm == c.u + c.v - c.h - c.t &&
    c.mComp == na - c.sQm &&
    c.tRows.length == c.dimE &&
    c.eBasisZ.length == c.dimE && verifyDual5 cg c.eBasisZ c.eDual &&
    kazOps.all (fun g => (g.1 &&& maskC) == 0 && (g.2.2 == 0 || g.2.2 == 2)) &&
    kbzOps.all (fun g => (g.1 &&& maskC) == 0 && (g.2.2 == 0 || g.2.2 == 2)) &&
    cg - gf2RankNat kzVecs == c.m0 &&
    kzSigs.all (fun (zv, sig) => (pop5 (zv &&& c.x0) % 2 == 1) == sig) &&
    c.wFeas.length == c.m0 && verifyDual5 cg c.wFeas c.wDual &&
    c.wFeas.all (fun w => kzVecs.all fun zv => pop5 (zv &&& w) % 2 == 0) &&
    c.eAZ.length + kaXRank == cg && verifyDual5 cg c.eAZ c.eaDual &&
    c.eAZ.all (fun pz => kaCutX.all fun xr => pop5 (pz &&& xr) % 2 == 0) &&
    c.eBZ.length + kbXRank == cg && verifyDual5 cg c.eBZ c.ebDual &&
    c.eBZ.all (fun pz => kbCutX.all fun xr => pop5 (pz &&& xr) % 2 == 0) &&
    gf2RankNat fAbMat == c.r0All && c.d0All == c.m0 - c.r0All &&
    gf2RankNat fBMat == c.r0B && c.d0B == c.m0 - c.r0B &&
    gf2RankNat fEMat == c.r0E && c.d0E == c.m0 - c.r0E &&
    eColOk
  partnerOk && kAuditOk && bodyOk

def verifyCompactRepFull (c : CompactWitnessCert) : Bool :=
  let cg := c.cGrav
  let na := c.len
  let maskC := (1 <<< cg) - 1
  let inA := (List.range 20).map (inIntFast c.start na)
  let maskA := inA.foldr (fun b acc => (acc <<< 1) ||| (if b then 1 else 0)) 0
  let maskB := 1048575 ^^^ maskA
  let mask40A := intervalBitmask40 c.start na
  let rankCanA := canProjRankNat maskA 20
  let rankCanB := canProjRankNat maskB 20
  let mm := minMasksNoMod c.start na
  let sideBindOk :=
    mm.1 == cg && mm.2.contains c.mask &&
    match buildCutSidesCached c.start na c.mask with
    | none => false
    | some (cl, sideAN, sideBN) =>
        cl == cg && sideAN == c.sideA && sideBN == c.sideB
  sideBindOk &&
  verifyDual20 20 c.qRows c.qDual &&
  c.qRows.all (fun qm => qm < 1048576 && (xorComboNat boundaryGens20Lit qm &&& mask40A) == 0) &&
  c.qRows.length == c.lBDim &&
  rankCanA == na + c.sQm &&
  c.qRows.length + rankCanA == 20 &&
  rankCanB == 20 - c.mComp &&
  c.tRows.length == c.dimE && c.liftACoeffs.length == c.dimE && c.liftBCoeffs.length == c.dimE &&
  (c.eBasisZ.zip (c.tRows.zip (c.tSig.zip (c.liftACoeffs.zip c.liftBCoeffs)))).all
    (fun (pz, tRow, tS, la, lb) =>
      tRow < 1048576 && la < (1 <<< c.sideA.length) && lb < (1 <<< c.sideB.length) &&
      let liftA := spnCompose c.sideA la
      let liftB := spnCompose c.sideB lb
      (liftA.1 &&& maskC) == 0 && (liftA.2.1 &&& maskC) == pz &&
      (liftB.1 &&& maskC) == 0 && (liftB.2.1 &&& maskC) == pz &&
      let gX := scatterAB inA (liftA.1 >>> cg) (liftB.1 >>> cg) 1 0
      let gZ := scatterAB inA (liftA.2.1 >>> cg) (liftB.2.1 >>> cg) 1 0
      let gPhVal := (liftA.2.2 + liftB.2.2) % 4
      let prod := spnCompose canGensNat20 tRow
      (gPhVal == 0 || gPhVal == 2) && (prod.2.2 == 0 || prod.2.2 == 2) &&
      prod.1 == gX && prod.2.1 == gZ && (prod.2.2 != gPhVal) == tS)

def verifyFullWitnessCert (c : CompactWitnessCert) : Bool :=
  verifyCompactCert c && verifyCompactRepFull c

def witnessCert01 : CompactWitnessCert :=
  ⟨0, 10, 6, 4, 3, 3, 3, 0, 0, 1, 0, 0, 7, 10, 7, 4, 4, 0, 3, 1, 3, 1, [(65,48,0),(144,96,0),(33,192,0),(80,129,0),(0,241,0),(1026,768,0),(2304,1536,0),(514,3072,0),(1280,2050,0),(0,3842,0),(4100,0,0),(0,4100,0),(8200,0,0),(0,8200,0)], [(36,24,0),(24,60,0),(5,47,0),(17,51,2),(272,205,2),(576,384,0),(144,781,2),(323,512,2),(3,960,2),(4112,3087,0),(9216,6144,0),(2064,12303,0),(5138,8204,2),(18,15372,2)], [512,1024,2048,4096,8192,16384,1016064], [512,1024,2048,4096,8192,16384,256], [], [10], [2,4,9], [2,4,1], [851968,320,688448], [F,F,F], [256,2048,8200], [528,13,29], [0,1,2], [0,0,0], [1,2,4], [65856,33024,33088], [], [], [1,2,4,8], [1,2,4,8], 0, [T,F,F,T], [1,2,4,8], [1,2,4,8], [2,4,9], [2,4,1]⟩

def witnessCert02 : CompactWitnessCert :=
  ⟨0, 10, 15, 4, 3, 3, 3, 0, 1, 0, 0, 0, 7, 10, 7, 4, 4, 0, 4, 0, 3, 1, [(144,96,0),(96,240,0),(17,179,0),(65,195,2),(1088,817,2),(2304,1536,0),(576,3121,2),(1283,2048,2),(3,3840,2),(68,12339,0),(4104,8196,0),(8256,63,0),(4166,56,2),(66,12348,2)], [(257,192,0),(576,384,0),(129,768,0),(320,513,0),(0,961,0),(4098,3072,0),(9216,6144,0),(2050,12288,0),(5120,8194,0),(0,15362,0),(20,0,0),(0,20,0),(40,0,0),(0,40,0)], [512,1024,2048,4096,8192,16384,1016064], [512,1024,2048,4096,8192,16384,256], [8704], [], [1,6,8], [1,2,8], [819200,295040,655360], [F,F,F], [16,6804,4740], [8,2304,8192], [0,1,2], [0,0,0], [1,2,4], [33152,128,131328], [], [], [1,2,4,8], [1,2,4,8], 0, [F,T,T,F], [1,6,8], [1,2,8], [1,2,4,8], [1,2,4,8]⟩

def witnessCert03 : CompactWitnessCert :=
  ⟨1, 9, 6, 5, 4, 4, 4, 0, 0, 1, 0, 0, 7, 11, 5, 5, 5, 0, 4, 1, 4, 1, [(65,36,0),(132,96,0),(33,192,0),(68,129,0),(0,229,0),(1026,768,0),(2304,1536,0),(514,3072,0),(1280,2050,0),(0,3842,0),(4104,0,0),(0,4104,0),(8208,0,0),(0,8208,0)], [(136,80,0),(80,216,0),(9,155,0),(65,195,2),(1088,793,2),(2304,1536,0),(576,3097,2),(1283,2048,2),(3,3840,2),(16448,12315,0),(36864,24576,0),(8256,49179,0),(20546,32792,2),(66,61464,2),(36,0,0),(0,36,0)], [512,1024,2048,4096,8192,16384,1016064], [512,1024,2048,4096,8192,16384,256], [], [10], [2,4,8,17], [2,4,8,1], [851968,2,320,688449], [F,F,F,F], [256,5,2048,8202], [528,32768,13,29], [0,1,2,3], [0,0,0,0], [1,2,4,8], [65856,2,65,1], [], [], [1,2,4,8,16], [1,2,4,8,16], 0, [T,F,F,F,T], [1,2,4,8,16], [1,2,4,8,16], [2,4,8,17], [2,4,8,1]⟩

def witnessCert04 : CompactWitnessCert :=
  ⟨1, 9, 15, 5, 4, 4, 4, 0, 1, 0, 0, 0, 7, 11, 5, 5, 5, 0, 5, 0, 4, 1, [(132,96,0),(96,228,0),(5,167,0),(65,195,2),(1088,805,2),(2304,1536,0),(576,3109,2),(1283,2048,2),(3,3840,2),(72,12327,0),(4112,8200,0),(8256,63,0),(4170,52,2),(66,12348,2)], [(1025,768,0),(2304,1536,0),(513,3072,0),(1280,2049,0),(0,3841,0),(16386,12288,0),(36864,24576,0),(8194,49152,0),(20480,32770,0),(0,61442,0),(36,0,0),(0,36,0),(72,0,0),(0,72,0),(144,0,0),(0,144,0)], [512,1024,2048,4096,8192,16384,1016064], [512,1024,2048,4096,8192,16384,256], [8704], [], [1,4,10,16], [1,4,2,16], [819202,2,295043,655363], [F,F,F,F], [18,2,6807,4743], [8,2048,8448,32768], [0,1,2,3], [0,0,0,0], [1,2,4,8], [33152,33155,128,129], [], [], [1,2,4,8,16], [1,2,4,8,16], 0, [F,T,F,T,F], [1,4,10,16], [1,4,2,16], [1,2,4,8,16], [1,2,4,8,16]⟩

def witnessCert05 : CompactWitnessCert :=
  ⟨2, 8, 4, 5, 4, 4, 4, 0, 0, 1, 0, 0, 8, 12, 4, 5, 5, 0, 4, 1, 4, 1, [(513,384,0),(1152,768,0),(257,1536,0),(640,1025,0),(0,1921,0),(34,0,0),(0,34,0),(68,0,0),(0,68,0),(2056,0,0),(0,2056,0),(4112,0,0),(0,4112,0)], [(36,66,0),(66,102,0),(34,98,2),(264,144,0),(144,408,0),(40,381,2),(160,485,0),(2210,1564,2),(4608,3072,0),(1186,6172,2),(2563,4192,2),(3,7776,2),(32930,24605,0),(73728,49152,0),(16546,98333,0),(41089,65560,2),(129,122904,2)], [512,1024,2048,4096,8192,16384,459014,557062], [512,1024,2048,4096,8192,16384,256,258], [], [84], [1,4,8,18], [1,4,8,2], [655622,6,320,688450], [F,F,F,F], [8,256,1024,4160], [70,6,104,234], [0,1,2,3], [0,0,0,0], [1,2,4,8], [65856,33090,70,6], [], [], [1,2,4,8,16], [1,2,4,8,16], 0, [F,T,F,F,T], [1,2,4,8,16], [1,2,4,8,16], [1,4,8,18], [1,4,8,2]⟩

def witnessCert06 : CompactWitnessCert :=
  ⟨2, 11, 12, 5, 4, 4, 4, 0, 0, 1, 0, 0, 5, 9, 7, 5, 5, 0, 4, 1, 4, 1, [(513,384,0),(1152,768,0),(257,1536,0),(640,1025,0),(0,1921,0),(8194,6144,0),(18432,12288,0),(4098,24576,0),(10240,16386,0),(0,30722,0),(36,0,0),(0,36,0),(72,0,0),(0,72,0),(32784,0,0),(0,32784,0)], [(40,68,0),(68,108,0),(34,107,0),(6,15,2),(260,243,0),(528,384,0),(132,867,0),(277,608,2),(5,1008,2),(4100,3170,2),(9216,6144,0),(2052,12386,2),(5123,8192,2),(3,15360,2)], [3584,4096,8192,16384,558598], [514,4096,8192,16384,2], [], [8], [1,6,8,16], [1,2,8,16], [852992,884740,6,1024], [F,F,F,F], [8,2304,8192,32768], [576,524,14,80], [0,1,2,3], [0,0,0,0], [1,2,4,8], [65542,6,2562,67078], [], [], [1,2,4,8,16], [1,2,4,8,16], 0, [F,T,T,F,F], [1,2,4,8,16], [1,2,4,8,16], [1,6,8,16], [1,2,8,16]⟩

def witnessCert07 : CompactWitnessCert :=
  ⟨2, 11, 15, 5, 4, 4, 4, 0, 1, 0, 0, 0, 5, 9, 7, 5, 5, 0, 5, 0, 4, 1, [(68,40,0),(40,108,0),(5,79,0),(33,99,2),(544,397,2),(1152,768,0),(288,1549,2),(643,1024,2),(3,1920,2),(8224,6159,0),(18432,12288,0),(4128,24591,0),(10274,16396,2),(34,30732,2),(32784,0,0),(0,32784,0)], [(257,144,0),(528,384,0),(129,768,0),(272,513,0),(0,913,0),(4098,3072,0),(9216,6144,0),(2050,12288,0),(5120,8194,0),(0,15362,0),(36,0,0),(0,36,0),(72,0,0),(0,72,0)], [3584,4096,8192,16384,558598], [514,4096,8192,16384,2], [10], [], [2,4,9,16], [2,4,1,16], [950272,5,819717,1024], [F,F,F,F], [528,13,29,32768], [256,2048,8202,5], [0,1,2,3], [0,0,0,0], [1,2,4,8], [35328,2563,2562,3074], [], [], [1,2,4,8,16], [1,2,4,8,16], 0, [T,F,F,T,F], [2,4,9,16], [2,4,1,16], [1,2,4,8,16], [1,2,4,8,16]⟩

def witnessCert08 : CompactWitnessCert :=
  ⟨2, 12, 31, 5, 4, 4, 4, 0, 1, 0, 0, 0, 4, 8, 8, 5, 5, 0, 5, 0, 4, 1, [(66,36,0),(36,102,0),(34,38,2),(1152,768,0),(768,1920,0),(163,1473,0),(547,1601,2),(8704,6529,2),(18432,12288,0),(4608,24961,2),(10273,16390,2),(33,30726,2),(554,98753,0),(32784,65544,0),(66082,473,0),(33320,406,2),(544,98718,2)], [(2049,1536,0),(4608,3072,0),(1025,6144,0),(2560,4097,0),(0,7681,0),(34,0,0),(0,34,0),(68,0,0),(0,68,0),(136,0,0),(0,136,0),(272,0,0),(0,272,0)], [4096,8192,16384,559110], [4096,8192,16384,2], [69638], [], [1,2,12,16], [1,2,4,16], [950272,5,820229,393220], [F,F,F,F], [128,5,53253,36996], [8,64,1280,4096], [0,1,2,3], [0,0,0,0], [1,2,4,8], [33794,1025,1024,7], [], [], [1,2,4,8,16], [1,2,4,8,16], 0, [F,F,T,T,F], [1,2,12,16], [1,2,4,16], [1,2,4,8,16], [1,2,4,8,16]⟩

def witnessCert09 : CompactWitnessCert :=
  ⟨0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 18, 19, 0, 1, 1, 0, 1, 0, 1, 0, [(3,0,0),(0,3,0)], [(9,6,0),(6,15,0),(5,7,2),(144,96,0),(96,240,0),(80,112,2),(2304,1536,0),(1536,3840,0),(337,2955,2),(1105,3211,0),(17413,13064,2),(36864,24576,0),(9221,49928,2),(20548,32819,2),(68,61491,2),(263253,197512,0),(589824,393216,0),(132181,787336,0),(328768,525104,2),(1088,983856,2)], [7,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32770,65536,131074,262145,524289], [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,32774,262144,262149], [], [], [1], [1], [2], [F], [2], [2], [0], [0], [1], [163846], [], [], [1], [1], 0, [], [1], [1], [1], [1]⟩

def witnessCert10 : CompactWitnessCert :=
  ⟨0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 16, 18, 0, 2, 2, 0, 2, 0, 2, 0, [(5,0,0),(0,5,0),(10,0,0),(0,10,0)], [(9,6,0),(6,15,0),(5,7,2),(144,96,0),(96,240,0),(80,112,2),(2304,1536,0),(1536,3840,0),(337,2955,2),(1105,3211,0),(17413,13064,2),(36864,24576,0),(9221,49928,2),(20548,32819,2),(68,61491,2),(263253,197512,0),(589824,393216,0),(132181,787336,0),(328768,525104,2),(1088,983856,2)], [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,65536,163840,294916,557060], [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,65536,32772,262144,262148], [], [], [1,2], [1,2], [5,688129], [F,F], [2,8], [5,1025], [0,1], [0,0], [1,2], [163844,163845], [], [], [1,2], [1,2], 0, [], [1,2], [1,2], [1,2], [1,2]⟩

def witnessCert11 : CompactWitnessCert :=
  ⟨0, 4, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 15, 16, 3, 1, 1, 0, 1, 0, 1, 0, [(9,6,0),(18,12,0),(5,24,0),(10,17,0),(0,31,0)], [(18,12,0),(12,30,0),(10,14,2),(288,192,0),(192,480,0),(43,369,0),(139,401,2),(2176,1633,2),(4608,3072,0),(1152,6241,2),(2569,4102,2),(9,7686,2),(32906,24689,0),(73728,49152,0),(16522,98417,0),(41096,65638,2),(136,122982,2)], [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,65536,163840,786432], [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,65536,32768,262144], [], [], [1], [1], [688128], [F], [8], [128], [0], [0], [1], [786432], [], [], [1], [1], 0, [], [1], [1], [1], [1]⟩

def witnessCert12 : CompactWitnessCert :=
  ⟨0, 5, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 13, 15, 3, 2, 2, 0, 2, 0, 2, 0, [(17,12,0),(36,24,0),(9,48,0),(20,33,0),(0,61,0),(66,0,0),(0,66,0)], [(18,12,0),(12,30,0),(10,14,2),(288,192,0),(192,480,0),(43,369,0),(139,401,2),(2176,1633,2),(4608,3072,0),(1152,6241,2),(2569,4102,2),(9,7686,2),(32906,24689,0),(73728,49152,0),(16522,98417,0),(41096,65638,2),(136,122982,2)], [56,64,128,256,512,1024,2048,4096,8192,16384,65552,163848,786456], [32,64,128,256,512,1024,2048,4096,8192,16384,32792,32768,32808], [], [], [1,2], [1,2], [688128,16], [F,F], [8,64], [128,2], [0,1], [0,0], [1,2], [294952,327728], [], [], [1,2], [1,2], 0, [], [1,2], [1,2], [1,2], [1,2]⟩

def witnessCert13 : CompactWitnessCert :=
  ⟨0, 6, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 11, 14, 3, 3, 3, 0, 3, 0, 3, 0, [(33,24,0),(72,48,0),(17,96,0),(40,65,0),(0,121,0),(130,0,0),(0,130,0),(260,0,0),(0,260,0)], [(18,12,0),(12,30,0),(10,14,2),(288,192,0),(192,480,0),(43,369,0),(139,401,2),(2176,1633,2),(4608,3072,0),(1152,6241,2),(2569,4102,2),(9,7686,2),(32906,24689,0),(73728,49152,0),(16522,98417,0),(41096,65638,2),(136,122982,2)], [64,128,256,512,1024,2048,4096,8192,16384,229408,786464], [64,128,256,512,1024,2048,4096,8192,16384,32768,32800], [], [], [1,2,4], [1,2,4], [688128,40,851976], [F,F,F], [8,64,256], [128,5,4225], [0,1,2], [0,0,0], [1,2,4], [294952,327712,327720], [], [], [1,2,4], [1,2,4], 0, [], [1,2,4], [1,2,4], [1,2,4], [1,2,4]⟩

def witnessCert14 : CompactWitnessCert :=
  ⟨0, 8, 6, 2, 2, 2, 2, 0, 0, 0, 0, 0, 10, 12, 6, 2, 2, 0, 2, 0, 2, 0, [(17,12,0),(36,24,0),(9,48,0),(20,33,0),(0,61,0),(258,192,0),(576,384,0),(130,768,0),(320,514,0),(0,962,0)], [(36,24,0),(24,60,0),(5,47,0),(17,51,2),(272,205,2),(576,384,0),(144,781,2),(323,512,2),(3,960,2),(4112,3087,0),(9216,6144,0),(2064,12303,0),(5138,8204,2),(18,15372,2)], [64,128,256,512,1024,2048,4096,8192,16384,1015808], [64,128,256,512,1024,2048,4096,8192,16384,32768], [], [], [1,2], [1,2], [688128,851968], [F,F], [8,256], [16,528], [0,1], [0,0], [1,2], [589824,557056], [], [], [1,2], [1,2], 0, [], [1,2], [1,2], [1,2], [1,2]⟩

def witnessCert15 : CompactWitnessCert :=
  ⟨6, 10, 24, 4, 3, 3, 3, 0, 0, 1, 0, 0, 7, 10, 7, 4, 4, 0, 3, 1, 3, 1, [(257,192,0),(576,384,0),(129,768,0),(320,513,0),(0,961,0),(4098,3072,0),(9216,6144,0),(2050,12288,0),(5120,8194,0),(0,15362,0),(20,0,0),(0,20,0),(40,0,0),(0,40,0)], [(144,96,0),(96,240,0),(83,128,2),(3,240,2),(68,818,2),(264,516,0),(576,62,2),(326,57,0),(66,829,0),(4160,3121,2),(9216,6144,0),(2112,12337,2),(5185,8242,0),(65,15410,0)], [1,2,4,4096,8192,16384,589872], [1,2,4,4096,8192,16384,16], [], [272], [1,6,8], [1,2,8], [884736,819232,48], [F,F,F], [8,2304,8192], [512,400,464], [0,1,2], [0,0,0], [1,2,4], [32816,48,98336], [], [], [1,2,4,8], [1,2,4,8], 0, [F,T,T,F], [1,2,4,8], [1,2,4,8], [1,6,8], [1,2,8]⟩

def witnessCert16 : CompactWitnessCert :=
  ⟨6, 10, 29, 4, 3, 3, 3, 0, 1, 0, 0, 0, 7, 10, 7, 4, 4, 0, 4, 0, 3, 1, [(36,24,0),(24,60,0),(6,47,0),(18,51,2),(272,206,2),(576,384,0),(144,782,2),(323,512,2),(3,960,2),(4112,3087,0),(9216,6144,0),(2064,12303,0),(5137,8204,2),(17,15372,2)], [(65,48,0),(144,96,0),(33,192,0),(80,129,0),(0,241,0),(4098,3072,0),(9216,6144,0),(2050,12288,0),(5120,8194,0),(0,15362,0),(260,0,0),(0,260,0),(520,0,0),(0,520,0)], [1,2,4,4096,8192,16384,589872], [1,2,4,4096,8192,16384,16], [10], [], [1,4,10], [1,4,2], [688128,40,950312], [F,F,F], [528,13,29], [8,2048,8448], [0,1,2], [0,0,0], [1,2,4], [294912,262152,262144], [], [], [1,2,4,8], [1,2,4,8], 0, [F,T,F,T], [1,4,10], [1,4,2], [1,2,4,8], [1,2,4,8]⟩

def witnessCerts16 : List CompactWitnessCert :=
  [ witnessCert01, witnessCert02, witnessCert03, witnessCert04,
    witnessCert05, witnessCert06, witnessCert07, witnessCert08,
    witnessCert09, witnessCert10, witnessCert11, witnessCert12,
    witnessCert13, witnessCert14, witnessCert15, witnessCert16 ]

def certToPairAudit (c : CompactWitnessCert) : PairAudit :=
  ⟨c.start, c.len, c.mask, c.cGrav, c.sQm, c.mPartner, c.dimE, c.dimKerF,
   c.u, c.v, c.h, c.t, c.lBDim, c.jointRankQT, c.mComp,
   c.m0, c.r0All, c.d0All, c.r0B, c.d0B, c.r0E, c.d0E,
   true, c.eColFromW.any (· == true), (c.sQm < c.cGrav),
   c.qRows.map (natToBools 20), c.tRows.map (natToBools 20), c.tSig, compactPartnerCert c⟩

def computeWitnessAudits16 : Option (List PairAudit) :=
  if (witnessCerts16.map (fun c => (c.start, c.len, c.mask)) == witnessPairSpecs16) &&
     witnessCerts16.all verifyFullWitnessCert then
    some (witnessCerts16.map certToPairAudit)
  else none

structure BaselineMincutPart where
  numIntervals : Nat
  allMincutMatch : Bool
  totalPairs : Nat
  tiedIntervals : Nat
  cutHist : List Nat
  oddIntervals : Nat
  repMasksExact : Bool
  deriving DecidableEq

structure BaselineOrbitsPart where
  d5BijectionsOk : Bool
  d5AllOrbitSizesOk : Bool
  d5DeficitOrbitSizes : List Nat
  d5DeficitUnionCount : Nat
  oddOutsideDeficitUnion : Nat
  d5DeficitUnionPairs : Nat
  defsByLen : List Nat
  firstDefSL : Option (Nat × Nat)
  firstDefLS : Option (Nat × Nat)
  deriving DecidableEq

structure HappyBaselineSummary where
  numIntervals : Nat
  allMincutMatch : Bool
  totalPairs : Nat
  tiedIntervals : Nat
  cutHist : List Nat
  oddIntervals : Nat
  oddOutsideDeficitUnion : Nat
  d5BijectionsOk : Bool
  d5GroupPreserved : Bool
  d5AllOrbitSizesOk : Bool
  d5DeficitOrbitSizes : List Nat
  d5DeficitUnionCount : Nat
  d5DeficitUnionPairs : Nat
  defsByLen : List Nat
  firstDefSL : Option (Nat × Nat)
  firstDefLS : Option (Nat × Nat)
  repMasksExact : Bool
  repEntropyOk : Bool
  deriving DecidableEq

def rotRightOnce : List Nat → List Nat
  | [a0, a1, a2, a3, a4] => [a4, a0, a1, a2, a3]
  | xs => xs

def rotRightN : Nat → List Nat → List Nat
  | 0, xs => xs
  | r + 1, xs => rotRightN r (rotRightOnce xs)

def allIntervals38 : List (Nat × Nat) :=
  (List.range 2).flatMap fun s =>
    ((List.range 19).map (· + 1)).map fun len => (s, len)

def allIntervals38b : List (Nat × Nat) :=
  (List.range 2).flatMap fun s =>
    ((List.range 19).map (· + 1)).map fun len => (s + 2, len)

private theorem mincut76_masks_s_of (s : Nat)
    (hle : (((List.range 19).map (· + 1)).all fun l => (aCountsFast s l).all (· ≤ 4)) = true) :
    ((List.range 19).map (· + 1)).all (fun l =>
      let ac := aCountsFast s l
      allMinMasks64OfCounts ac == minMasksOfCounts ac) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hl4 : (aCountsFast s l).all (· ≤ 4) = true := List.all_eq_true.mp hle l hl
  have hlLe : ∀ x ∈ aCountsFast s l, x ≤ 4 := fun x hx => of_decide_eq_true (List.all_eq_true.mp hl4 x hx)
  have hlen : (aCountsFast s l).length = 5 := by dsimp only [aCountsFast]; rfl
  dsimp only
  rw [allMinMasks64OfCounts_eq_minMasksOfCounts (aCountsFast s l) hlen hlLe]
  exact beq_iff_eq.mpr rfl

theorem mincut76_masks_s0_ok :
    ((List.range 19).map (· + 1)).all (fun l =>
      let ac := aCountsFast 0 l
      allMinMasks64OfCounts ac == minMasksOfCounts ac) = true :=
  mincut76_masks_s_of 0 (by decide)

theorem mincut76_masks_s1_ok :
    ((List.range 19).map (· + 1)).all (fun l =>
      let ac := aCountsFast 1 l
      allMinMasks64OfCounts ac == minMasksOfCounts ac) = true :=
  mincut76_masks_s_of 1 (by decide)

theorem mincut76_masks_s2_ok :
    ((List.range 19).map (· + 1)).all (fun l =>
      let ac := aCountsFast 2 l
      allMinMasks64OfCounts ac == minMasksOfCounts ac) = true :=
  mincut76_masks_s_of 2 (by decide)

theorem mincut76_masks_s3_ok :
    ((List.range 19).map (· + 1)).all (fun l =>
      let ac := aCountsFast 3 l
      allMinMasks64OfCounts ac == minMasksOfCounts ac) = true :=
  mincut76_masks_s_of 3 (by decide)

def allIntervalsChunk (b : Nat) : List (Nat × Nat) :=
  ((List.range 4).map (· + 4 * b)).flatMap fun s =>
    ((List.range 19).map (· + 1)).map fun len => (s, len)

private theorem range20_eq_chunks :
    List.range 20 = ([0, 1, 2, 3, 4].flatMap fun b => (List.range 4).map (· + 4 * b)) := by
  decide

private theorem allIntervals380_eq_chunks :
    allIntervals380 = ([0, 1, 2, 3, 4].flatMap allIntervalsChunk) := by
  dsimp only [allIntervals380]
  rw [range20_eq_chunks, List.flatMap_assoc]
  rfl

def happyCounts (start len : Nat) : List Nat :=
  (List.range 5).map fun k =>
    ((List.range 4).filter fun j => inContiguousInterval start len (4 * k + j)).length

private theorem bestStep_fst (ak bit : Nat) (bC : Bool) (st : Nat × List Nat) :
    (let c0 := ak + (if bC then 1 else 0)
     let c1 := (4 - ak) + (if !bC then 1 else 0)
     if c0 < c1 then (st.1 + c0, st.2)
     else if c1 < c0 then (st.1 + c1, st.2.map (· + bit))
     else (st.1 + c0, st.2 ++ st.2.map (· + bit))).1 =
    st.1 + min (ak + (if bC then 1 else 0)) ((4 - ak) + (if !bC then 1 else 0)) := by
  dsimp only
  by_cases h1 : ak + (if bC then 1 else 0) < (4 - ak) + (if !bC then 1 else 0)
  · rw [if_pos h1]; exact congrArg (st.1 + ·) (Nat.min_eq_left (Nat.le_of_lt h1)).symm
  · rw [if_neg h1]
    by_cases h2 : (4 - ak) + (if !bC then 1 else 0) < ak + (if bC then 1 else 0)
    · rw [if_pos h2]; exact congrArg (st.1 + ·) (Nat.min_eq_right (Nat.le_of_lt h2)).symm
    · rw [if_neg h2]; exact congrArg (st.1 + ·) (Nat.min_eq_left (Nat.le_of_not_lt h2)).symm

private theorem bestStep_base (ak bit : Nat) (bC : Bool) (n : Nat) (xs : List Nat) :
    (let c0 := ak + (if bC then 1 else 0)
     let c1 := (4 - ak) + (if !bC then 1 else 0)
     if c0 < c1 then (n + c0, xs)
     else if c1 < c0 then (n + c1, xs.map (· + bit))
     else (n + c0, xs ++ xs.map (· + bit))).1 =
    n + min (ak + (if bC then 1 else 0)) ((4 - ak) + (if !bC then 1 else 0)) :=
  bestStep_fst ak bit bC (n, xs)

private theorem minMasksOfCounts_fst_eq (a0 a1 a2 a3 a4 : Nat) :
    (minMasksOfCounts [a0, a1, a2, a3, a4]).1 =
      min
        (min a0 (4 - a0 + 1) + min a1 (4 - a1 + 1) + min a2 (4 - a2 + 1) +
          min a3 (4 - a3 + 1) + min a4 (4 - a4 + 1))
        (min (a0 + 1) (4 - a0) + min (a1 + 1) (4 - a1) + min (a2 + 1) (4 - a2) +
          min (a3 + 1) (4 - a3) + min (a4 + 1) (4 - a4)) := by
  have hF : (bestFor5 a0 a1 a2 a3 a4 false).1 =
      min a0 (4 - a0 + 1) + min a1 (4 - a1 + 1) + min a2 (4 - a2 + 1) +
      min a3 (4 - a3 + 1) + min a4 (4 - a4 + 1) := by
    dsimp only [bestFor5]
    rw [bestStep_fst, bestStep_fst, bestStep_fst, bestStep_fst, bestStep_base]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.add_zero, Nat.zero_add]
  have hT : (bestFor5 a0 a1 a2 a3 a4 true).1 =
      min (a0 + 1) (4 - a0) + min (a1 + 1) (4 - a1) + min (a2 + 1) (4 - a2) +
      min (a3 + 1) (4 - a3) + min (a4 + 1) (4 - a4) := by
    dsimp only [bestFor5]
    rw [bestStep_fst, bestStep_fst, bestStep_fst, bestStep_fst, bestStep_base]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Nat.add_zero, Nat.zero_add]
  dsimp only [minMasksOfCounts]
  split
  · rename_i h; rw [← hF, ← hT]; exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
  · split
    · rename_i _ h2; rw [← hF, ← hT]; exact (Nat.min_eq_right (Nat.le_of_lt h2)).symm
    · rename_i _ h2; rw [← hF, ← hT]; exact (Nat.min_eq_left (Nat.le_of_not_lt h2)).symm

private theorem intervalMincut_of_counts_eq (s l : Nat) (hc : happyCounts s l = aCountsFast s l) :
    intervalMincut s l = (minMasksNoMod s l).1 := by
  dsimp only [intervalMincut, minMasksNoMod]
  have hc' : ((List.range 5).map fun k =>
      ((List.range 4).filter fun j => inContiguousInterval s l (4 * k + j)).length) =
      aCountsFast s l := hc
  rw [hc']
  dsimp only [aCountsFast, List.map]
  rw [minMasksOfCounts_fst_eq]
  simp only [List.range, List.range.loop, List.foldl, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, bne_iff_ne, ne_eq, Nat.zero_ne_one,
    not_false_eq_true, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add]
  rfl

def mincutChunk (b : Nat) : Nat × Bool × Nat × Nat × List Nat × Nat :=
  let ms := (allIntervalsChunk b).map fun (s, l) => (s, l, minMasksNoMod s l)
  ( ms.length,
    ms.all (fun (s, l, cMin, _) => intervalMincut s l == cMin),
    ms.foldl (fun acc (_, _, _, xs) => acc + xs.length) 0,
    (ms.filter fun (_, _, _, xs) => xs.length > 1).length,
    [1, 2, 3, 4, 5].map fun tc => (ms.filter fun (_, _, cMin, _) => cMin == tc).length,
    (ms.filter fun (_, l, _) => l % 2 == 1).length )

def mincutChunkFast (b : Nat) : Nat × Bool × Nat × Nat × List Nat × Nat :=
  let ms := (allIntervalsChunk b).map fun (s, l) => (s, l, minMasksNoMod s l)
  ( ms.length,
    true,
    ms.foldl (fun acc (_, _, _, xs) => acc + xs.length) 0,
    (ms.filter fun (_, _, _, xs) => xs.length > 1).length,
    [1, 2, 3, 4, 5].map fun tc => (ms.filter fun (_, _, cMin, _) => cMin == tc).length,
    (ms.filter fun (_, l, _) => l % 2 == 1).length )

private theorem mincutChunk_eq_fast (b : Nat)
    (hc : ((allIntervalsChunk b).all fun (s, l) => happyCounts s l == aCountsFast s l) = true) :
    mincutChunk b = mincutChunkFast b := by
  have hall : ((allIntervalsChunk b).map fun (s, l) => (s, l, minMasksNoMod s l)).all
      (fun (s, l, cMin, _) => intervalMincut s l == cMin) = true := by
    rw [List.all_map]
    apply List.all_eq_true.mpr
    intro ⟨s, l⟩ hsl
    have hEq := beq_iff_eq.mp (List.all_eq_true.mp hc (s, l) hsl)
    exact beq_iff_eq.mpr (intervalMincut_of_counts_eq s l hEq)
  dsimp only [mincutChunk, mincutChunkFast]
  rw [hall]

def d5OrbitStarts (s l : Nat) : List Nat :=
  let s1 := (19 - s + 20 - l + 1) % 20
  let raw := [s, s1, (s + 4) % 20, (s1 + 4) % 20, (s + 8) % 20, (s1 + 8) % 20,
              (s + 12) % 20, (s1 + 12) % 20, (s + 16) % 20, (s1 + 16) % 20]
  raw.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

private theorem pair_beq_same_snd (x y l : Nat) : ((x, l) == (y, l)) = (x == y) := by
  change ((x == y) && (l == l)) = (x == y)
  have hl : (l == l) = true := beq_iff_eq.mpr rfl
  rw [hl, Bool.and_true]

private theorem foldl_map_pair_len (l : Nat) (xs acc : List Nat) :
    (xs.foldl (fun a x => if a.contains x then a else x :: a) acc).length =
    ((xs.map fun x => (x, l)).foldl (fun a x => if a.contains x then a else x :: a) (acc.map fun x => (x, l))).length := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.length_map]
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons]
      have hmem : (acc.map fun y => (y, l)).contains (x, l) = acc.contains x := by
        induction acc with
        | nil => rfl
        | cons y ys ihy =>
            simp only [List.map_cons, List.contains_cons, ihy]
            rw [pair_beq_same_snd x y l]
      rw [hmem]
      cases acc.contains x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (x :: acc)
      · exact ih acc

private theorem d5Orbit_len_eq (s l : Nat) (hs : s < 20) :
    (d5Orbit s l).length = (d5OrbitStarts s l).length := by
  have hs1 : (19 - s + 20 - l + 1) % 20 % 20 = (19 - s + 20 - l + 1) % 20 := Nat.mod_mod _ 20
  have hmap : d5Elems.map (fun (k, refl) => d5MapInterval k refl s l) =
      ([s, (19 - s + 20 - l + 1) % 20, (s + 4) % 20, ((19 - s + 20 - l + 1) % 20 + 4) % 20,
        (s + 8) % 20, ((19 - s + 20 - l + 1) % 20 + 8) % 20,
        (s + 12) % 20, ((19 - s + 20 - l + 1) % 20 + 12) % 20,
        (s + 16) % 20, ((19 - s + 20 - l + 1) % 20 + 16) % 20]).map (fun x => (x, l)) := by
    dsimp only [d5Elems, d5MapInterval, List.map]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    rw [Nat.mod_eq_of_lt hs, hs1]
  dsimp only [d5Orbit, d5OrbitStarts]
  rw [hmap]
  exact (foldl_map_pair_len l _ []).symm

def d5SizesChunkFast (b : Nat) : Bool :=
  (allIntervalsChunk b).all fun (s, l) =>
    let sz := (d5OrbitStarts s l).length
    sz == 5 || sz == 10

private theorem d5SizesChunk_of_fast (b : Nat)
    (hs20 : (allIntervalsChunk b).all (fun (s, _) => decide (s < 20)) = true)
    (hfast : d5SizesChunkFast b = true) :
    (allIntervalsChunk b).all (fun (s, l) =>
      let sz := (d5Orbit s l).length
      sz == 5 || sz == 10) = true := by
  apply List.all_eq_true.mpr
  intro ⟨s, l⟩ hsl
  have hs := of_decide_eq_true (List.all_eq_true.mp hs20 (s, l) hsl)
  have hf := List.all_eq_true.mp hfast (s, l) hsl
  dsimp only at hf ⊢
  rw [d5Orbit_len_eq s l hs]
  exact hf

def mergeHist5 : List Nat → List Nat → List Nat
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4] =>
      [a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4]
  | xs, _ => xs

def computeBaselineMincutPart : BaselineMincutPart :=
  let chunks := [0, 1, 2, 3, 4].map mincutChunk
  let numInt := chunks.foldl (fun acc c => acc + c.1) 0
  let allMatch := chunks.all (·.2.1)
  let totalPairs := chunks.foldl (fun acc c => acc + c.2.2.1) 0
  let tiedIntervals := chunks.foldl (fun acc c => acc + c.2.2.2.1) 0
  let cutHist := chunks.foldl (fun acc c => mergeHist5 acc c.2.2.2.2.1) [0, 0, 0, 0, 0]
  let oddIntervals := chunks.foldl (fun acc c => acc + c.2.2.2.2.2) 0
  let repMasksExact :=
    ((minMasksNoMod 0 10).2 == [6, 15]) &&
    ((minMasksNoMod 1 9).2 == [6, 15]) &&
    ((minMasksNoMod 2 8).2 == [4]) &&
    ((minMasksNoMod 2 11).2 == [12, 15]) &&
    ((minMasksNoMod 2 12).2 == [31])
  ⟨numInt, allMatch, totalPairs, tiedIntervals, cutHist, oddIntervals, repMasksExact⟩

def d5SizesChunk (b : Nat) : Bool :=
  (allIntervalsChunk b).all fun (s, l) =>
    let sz := (d5Orbit s l).length
    sz == 5 || sz == 10

def oddCountChunk (b : Nat) : Nat :=
  ((allIntervalsChunk b).filter fun (_, l) => l % 2 == 1).length

def range20 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

def computeBaselineOrbitsPart : BaselineOrbitsPart :=
  let d5Bij := d5Elems.all fun (k, refl) =>
    range20.all fun q =>
      let q1 := d5MapQubit k refl q
      let q2 := d5InvMapQubit k refl q
      q1 < 20 && q2 < 20 && d5InvMapQubit k refl q1 == q && d5MapQubit k refl q2 == q
  let d5SizesOk := [0, 1, 2, 3, 4].all d5SizesChunk
  let d5DefSizes := deficitOrbitReps5.map fun (s, l) => (d5Orbit s l).length
  let d5Union := (deficitOrbitReps5.flatMap fun (s, l) => d5Orbit s l).foldl
    (fun acc x => if acc.contains x then acc else x :: acc) []
  let oddInUnion := (d5Union.filter fun (_, l) => l % 2 == 1).length
  let oddAll380 := [0, 1, 2, 3, 4].foldl (fun acc b => acc + oddCountChunk b) 0
  let oddOutside := oddAll380 - oddInUnion
  let d5UnionPairs := d5Union.foldl
    (fun acc (s, l) => acc + (minMasksNoMod s l).2.length) 0
  let defsByLen := [8, 9, 10, 11, 12].map fun targetL =>
    (d5Union.filter fun (_, l) => l == targetL).length
  let firstSL := d5Union.foldl
    (fun acc (s, l) =>
      match acc with
      | none => some (s, l)
      | some (bs, bl) => if s < bs || (s == bs && l < bl) then some (s, l) else some (bs, bl))
    none
  let firstLS := d5Union.foldl
    (fun acc (s, l) =>
      match acc with
      | none => some (s, l)
      | some (bs, bl) => if l < bl || (l == bl && s < bs) then some (s, l) else some (bs, bl))
    none
  ⟨d5Bij, d5SizesOk, d5DefSizes, d5Union.length, oddOutside, d5UnionPairs, defsByLen, firstSL, firstLS⟩

def d5GroupGenMapOk : Bool :=
  let rotOrd := range20.map (d5InvMapQubit 1 false)
  let reflOrd := range20.map (d5InvMapQubit 0 true)
  (rotOrd == (range20.drop 16 ++ range20.take 16)) &&
  (reflOrd == range20.reverse) &&
  d5Elems.all fun (k, refl) =>
    range20.all fun q =>
      if refl then d5MapQubit k true q == d5MapQubit k false (d5MapQubit 0 true q)
      else match k with
        | 0 => d5MapQubit 0 false q == q
        | _ => d5MapQubit k false q == d5MapQubit 1 false (d5MapQubit (k - 1) false q)

def d5GroupStabRotOk : Bool :=
  let refBasis := canBasisLit20
  canGensLit20.all fun g =>
    spContainsFast refBasis ⟨20, g.x.drop 16 ++ g.x.take 16, g.z.drop 16 ++ g.z.take 16, g.ph⟩

def d5GroupStabReflOk : Bool :=
  let refBasis := canBasisLit20
  canGensLit20.all fun g =>
    spContainsFast refBasis ⟨20, g.x.reverse, g.z.reverse, g.ph⟩

def computeBaselineD5GroupOk : Bool :=
  d5GroupGenMapOk && d5GroupStabRotOk && d5GroupStabReflOk

def subsetEntropyFastLit (sub : List Nat) : Nat :=
  let rows := canGensLit20.map fun sp =>
    (sub.map (boolAt sp.x)) ++ (sub.map (boolAt sp.z))
  gf2RankB rows - sub.length

def intervalSliceRows (s l : Nat) : List (List Bool) :=
  canGensLit20.map fun sp =>
    (sp.x.drop s).take l ++ (sp.z.drop s).take l

def repDef5Ok : Bool :=
  deficitOrbitReps5.all fun (s, l) =>
    s + l ≤ 20 &&
    gf2RankB (intervalSliceRows s l) - l + 1 == (minMasksNoMod s l).1

def repEq6Ok : Bool :=
  equalityRepIntervals6.all fun (s, l) =>
    s + l ≤ 20 &&
    gf2RankB (intervalSliceRows s l) - l == (minMasksNoMod s l).1

def computeBaselineRepEntropyOk : Bool :=
  repDef5Ok && repEq6Ok

def computeHappyBaselineSummary : HappyBaselineSummary :=
  let p1 := computeBaselineMincutPart
  let p2 := computeBaselineOrbitsPart
  ⟨p1.numIntervals, p1.allMincutMatch, p1.totalPairs, p1.tiedIntervals, p1.cutHist,
   p1.oddIntervals, p2.oddOutsideDeficitUnion, p2.d5BijectionsOk, computeBaselineD5GroupOk,
   p2.d5AllOrbitSizesOk, p2.d5DeficitOrbitSizes, p2.d5DeficitUnionCount, p2.d5DeficitUnionPairs,
   p2.defsByLen, p2.firstDefSL, p2.firstDefLS, p1.repMasksExact, computeBaselineRepEntropyOk⟩

def expectedHappyBaselineSummary : HappyBaselineSummary :=
  ⟨380, true, 410, 30, [50, 90, 110, 100, 30], 200, 180,
   true, true, true, [10, 10, 5, 10, 5], 40, 70, [5, 10, 10, 10, 5],
   some (0, 10), some (2, 8), true, true⟩

private theorem filter_range4_ext {p q : Nat → Bool}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) :
    ((List.range 4).filter p).length = ((List.range 4).filter q).length := by
  change ([0, 1, 2, 3].filter p).length = ([0, 1, 2, 3].filter q).length
  simp only [List.filter_cons, List.filter_nil, h0, h1, h2, h3]

private theorem min_sub_max_add4 (x y z w : Nat) :
    min (x + 4) (y + 4) - max (z + 4) (w + 4) = min x y - max z w := by
  by_cases h1 : x ≤ y <;> by_cases h2 : z ≤ w
  · rw [Nat.min_eq_left h1, Nat.min_eq_left (by omega), Nat.max_eq_right h2, Nat.max_eq_right (by omega)]; omega
  · rw [Nat.min_eq_left h1, Nat.min_eq_left (by omega), Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.max_eq_right h2, Nat.max_eq_right (by omega)]; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]; omega

private theorem max_add4 (x y : Nat) : max (x + 4) (y + 4) = max x y + 4 := by
  by_cases h : x ≤ y
  · rw [Nat.max_eq_right h, Nat.max_eq_right (by omega)]
  · rw [Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]

private theorem blockOverlap20_lt16_fast (s l a : Nat) (_hs : s < 16) (_hl : l ≤ 20) (ha : a ≤ 12) :
    blockOverlap20 (s + 4) l (a + 4) = blockOverlap20 s l a := by
  dsimp only [blockOverlap20]
  by_cases h16 : s + l ≤ 16
  · rw [if_neg (by omega : ¬ (s + l > 20)), if_neg (by omega : ¬ (s + 4 + l > 20))]
    simp only [Nat.add_zero]
    rw [Nat.min_eq_left (by omega : s + l ≤ 20), Nat.min_eq_left (by omega : s + 4 + l ≤ 20)]
    rw [show s + 4 + l = (s + l) + 4 by omega, min_sub_max_add4]
  · by_cases h20 : s + l ≤ 20
    · rw [if_neg (by omega : ¬ (s + l > 20)), if_pos (by omega : s + 4 + l > 20), Nat.add_zero]
      rw [Nat.min_eq_left h20, Nat.min_eq_right (by omega : 20 ≤ s + 4 + l)]
      rw [Nat.min_eq_right (by omega : a + 4 ≤ s + l), Nat.min_eq_right (by omega : a + 4 + 4 ≤ 20)]
      rw [Nat.min_eq_left (by omega : s + 4 + l - 20 ≤ a + 4 + 4), Nat.max_eq_right (by omega : 0 ≤ a + 4)]
      have hz : s + 4 + l - 20 - (a + 4) = 0 := by omega
      rw [hz, Nat.add_zero, max_add4 s a]
      by_cases hsa : s ≤ a
      · rw [Nat.max_eq_right hsa]; omega
      · rw [Nat.max_eq_left (by omega)]; omega
    · rw [if_pos (by omega : s + l > 20), if_pos (by omega : s + 4 + l > 20)]
      rw [Nat.min_eq_right (by omega : 20 ≤ s + l), Nat.min_eq_right (by omega : 20 ≤ s + 4 + l)]
      rw [Nat.min_eq_right (by omega : a + 4 ≤ 20), Nat.min_eq_right (by omega : a + 4 + 4 ≤ 20)]
      rw [Nat.max_eq_right (by omega : 0 ≤ a), Nat.max_eq_right (by omega : 0 ≤ a + 4), max_add4 s a]
      have hp1 : a + 4 + 4 - (max s a + 4) = a + 4 - max s a := by omega
      rw [hp1]
      by_cases hc1 : s + l - 20 ≤ a + 4
      · have hle : s + 4 + l - 20 ≤ a + 4 + 4 := by omega
        rw [Nat.min_eq_left hc1, Nat.min_eq_left hle]; omega
      · by_cases hc2 : s + 4 + l - 20 ≤ a + 4 + 4
        · rw [Nat.min_eq_right (by omega : a + 4 ≤ s + l - 20), Nat.min_eq_left hc2]; omega
        · rw [Nat.min_eq_right (by omega : a + 4 ≤ s + l - 20), Nat.min_eq_right (by omega : a + 4 + 4 ≤ s + 4 + l - 20)]; omega

private theorem blockOverlap20_16_fast (s l : Nat) (hs : s < 16) (hl : l ≤ 20) :
    blockOverlap20 (s + 4) l 0 = blockOverlap20 s l 16 := by
  dsimp only [blockOverlap20]
  by_cases h16 : s + l ≤ 16
  · rw [if_neg (by omega : ¬ (s + l > 20)), if_neg (by omega : ¬ (s + 4 + l > 20))]
    simp only [Nat.add_zero]
    rw [Nat.min_eq_left (by omega : s + l ≤ 20), Nat.min_eq_left (by omega : s + 4 + l ≤ 20)]
    have hL : min (s + 4 + l) (0 + 4) - max (s + 4) 0 = 0 := by
      rw [Nat.min_eq_right (by omega : 0 + 4 ≤ s + 4 + l), Nat.max_eq_left (by omega : 0 ≤ s + 4)]; omega
    have hR : min (s + l) (16 + 4) - max s 16 = 0 := by
      rw [Nat.min_eq_left (by omega : s + l ≤ 16 + 4), Nat.max_eq_right (by omega : s ≤ 16)]; omega
    rw [hL, hR]
  · by_cases h20 : s + l ≤ 20
    · rw [if_neg (by omega : ¬ (s + l > 20)), if_pos (by omega : s + 4 + l > 20), Nat.add_zero]
      rw [Nat.min_eq_left h20, Nat.min_eq_right (by omega : 20 ≤ s + 4 + l)]
      rw [Nat.min_eq_left (by omega : s + l ≤ 16 + 4), Nat.max_eq_right (by omega : s ≤ 16)]
      rw [Nat.min_eq_right (by omega : 0 + 4 ≤ 20), Nat.max_eq_left (by omega : 0 ≤ s + 4)]
      rw [Nat.min_eq_left (by omega : s + 4 + l - 20 ≤ 0 + 4), Nat.max_eq_left (by omega : 0 ≤ 0)]
      omega
    · rw [if_pos (by omega : s + l > 20), if_pos (by omega : s + 4 + l > 20)]
      rw [Nat.min_eq_right (by omega : 20 ≤ s + l), Nat.min_eq_right (by omega : 20 ≤ s + 4 + l)]
      rw [Nat.min_eq_right (by omega : 16 + 4 ≤ 20), Nat.max_eq_right (by omega : s ≤ 16)]
      rw [Nat.min_eq_right (by omega : 0 + 4 ≤ 20), Nat.max_eq_left (by omega : 0 ≤ s + 4)]
      rw [Nat.max_eq_left (by omega : 0 ≤ 0), Nat.max_eq_right (by omega : 0 ≤ 16)]
      rw [Nat.min_eq_left (by omega : s + l - 20 ≤ 16 + 4)]
      have h04 : 0 + 4 - (s + 4) = 0 := by omega
      rw [h04, Nat.zero_add]
      rw [Nat.min_eq_right (by omega : 4 ≤ s + 4 + l - 20)]; omega

private theorem aCountsFast_shift4 (s l : Nat) (hs : s < 16) (hl : l ≤ 20) :
    aCountsFast (s + 4) l = rotRightOnce (aCountsFast s l) := by
  dsimp only [aCountsFast, List.map, rotRightOnce]
  rw [blockOverlap20_16_fast s l hs hl,
      blockOverlap20_lt16_fast s l 0 hs hl (by omega),
      blockOverlap20_lt16_fast s l 4 hs hl (by omega),
      blockOverlap20_lt16_fast s l 8 hs hl (by omega),
      blockOverlap20_lt16_fast s l 12 hs hl (by omega)]

private theorem happyCounts_shift4 (s l : Nat) (hs : s < 16) :
    happyCounts (s + 4) l = rotRightOnce (happyCounts s l) := by
  have hs20 : s < 20 := by omega
  have hsMod : (s + 4) % 20 = s + 4 := Nat.mod_eq_of_lt (by omega)
  have hStep : ∀ k j, k < 4 → j < 4 →
      inContiguousInterval (s + 4) l (4 * (k + 1) + j) = inContiguousInterval s l (4 * k + j) := by
    intro k j hk hj
    have hq : 4 * k + j < 20 := by omega
    have hMod : (4 * k + j + 4) % 20 = 4 * (k + 1) + j := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hEq := inContiguousInterval_shift4 s l (4 * k + j) hs20 hq
    rw [hsMod, hMod] at hEq
    exact hEq
  have hWrap : ∀ j, j < 4 →
      inContiguousInterval (s + 4) l j = inContiguousInterval s l (4 * 4 + j) := by
    intro j hj
    have hq : 4 * 4 + j < 20 := by omega
    have hMod : (4 * 4 + j + 4) % 20 = j := by
      rw [show 4 * 4 + j + 4 = j + 20 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hEq := inContiguousInterval_shift4 s l (4 * 4 + j) hs20 hq
    rw [hsMod, hMod] at hEq
    exact hEq
  dsimp only [happyCounts, List.range, List.range.loop, List.map, rotRightOnce]
  simp only [List.cons.injEq, and_true]
  refine ⟨
    filter_range4_ext (hWrap 0 (by omega)) (hWrap 1 (by omega)) (hWrap 2 (by omega)) (hWrap 3 (by omega)),
    filter_range4_ext (hStep 0 0 (by omega) (by omega)) (hStep 0 1 (by omega) (by omega)) (hStep 0 2 (by omega) (by omega)) (hStep 0 3 (by omega) (by omega)),
    filter_range4_ext (hStep 1 0 (by omega) (by omega)) (hStep 1 1 (by omega) (by omega)) (hStep 1 2 (by omega) (by omega)) (hStep 1 3 (by omega) (by omega)),
    filter_range4_ext (hStep 2 0 (by omega) (by omega)) (hStep 2 1 (by omega) (by omega)) (hStep 2 2 (by omega) (by omega)) (hStep 2 3 (by omega) (by omega)),
    filter_range4_ext (hStep 3 0 (by omega) (by omega)) (hStep 3 1 (by omega) (by omega)) (hStep 3 2 (by omega) (by omega)) (hStep 3 3 (by omega) (by omega))⟩

private theorem happyCounts_chunk_step (b : Nat) (hb : b < 4)
    (hc : ((allIntervalsChunk b).all fun (s, l) => happyCounts s l == aCountsFast s l) = true) :
    ((allIntervalsChunk (b + 1)).all fun (s, l) => happyCounts s l == aCountsFast s l) = true := by
  dsimp only [allIntervalsChunk]
  rw [List.all_flatMap]
  apply List.all_eq_true.mpr
  intro s hsMem
  rw [List.mem_map] at hsMem
  rcases hsMem with ⟨r, hrMem, rfl⟩
  rw [List.mem_range] at hrMem
  rw [List.all_map]
  apply List.all_eq_true.mpr
  intro len hlenMem
  rw [List.mem_map] at hlenMem
  rcases hlenMem with ⟨k, hkMem, rfl⟩
  rw [List.mem_range] at hkMem
  have hBase : (r + 4 * b, k + 1) ∈ allIntervalsChunk b := by
    dsimp only [allIntervalsChunk]
    rw [List.mem_flatMap]
    refine ⟨r + 4 * b, List.mem_map.mpr ⟨r, List.mem_range.mpr hrMem, rfl⟩,
            List.mem_map.mpr ⟨k + 1, List.mem_map.mpr ⟨k, List.mem_range.mpr hkMem, rfl⟩, rfl⟩⟩
  have hEq := beq_iff_eq.mp (List.all_eq_true.mp hc (r + 4 * b, k + 1) hBase)
  have hsLt : r + 4 * b < 16 := by omega
  have hlLe : k + 1 ≤ 20 := by omega
  have hsEq : r + 4 * (b + 1) = (r + 4 * b) + 4 := by omega
  dsimp only [Function.comp]
  rw [hsEq, happyCounts_shift4 _ _ hsLt, aCountsFast_shift4 _ _ hsLt hlLe, hEq]
  exact beq_iff_eq.mpr rfl

private def happyCountsFast (s l : Nat) : List Nat :=
  [0, 1, 2, 3, 4].map fun k =>
    ([0, 1, 2, 3].filter fun j => inIntFast s l (4 * k + j)).length

private theorem happyCounts_eq_fast (s l : Nat) (hs : s < 20) (hl : l ≤ 20) :
    happyCounts s l = happyCountsFast s l := by
  have hStep : ∀ k j, k < 5 → j < 4 →
      inContiguousInterval s l (4 * k + j) = inIntFast s l (4 * k + j) := fun k j hk hj =>
    (inIntFast_eq_inContiguousInterval s l (4 * k + j) hs hl (by omega)).symm
  dsimp only [happyCounts, happyCountsFast, List.range, List.range.loop, List.map]
  simp only [List.cons.injEq, and_true]
  exact ⟨
    filter_range4_ext (hStep 0 0 (by omega) (by omega)) (hStep 0 1 (by omega) (by omega)) (hStep 0 2 (by omega) (by omega)) (hStep 0 3 (by omega) (by omega)),
    filter_range4_ext (hStep 1 0 (by omega) (by omega)) (hStep 1 1 (by omega) (by omega)) (hStep 1 2 (by omega) (by omega)) (hStep 1 3 (by omega) (by omega)),
    filter_range4_ext (hStep 2 0 (by omega) (by omega)) (hStep 2 1 (by omega) (by omega)) (hStep 2 2 (by omega) (by omega)) (hStep 2 3 (by omega) (by omega)),
    filter_range4_ext (hStep 3 0 (by omega) (by omega)) (hStep 3 1 (by omega) (by omega)) (hStep 3 2 (by omega) (by omega)) (hStep 3 3 (by omega) (by omega)),
    filter_range4_ext (hStep 4 0 (by omega) (by omega)) (hStep 4 1 (by omega) (by omega)) (hStep 4 2 (by omega) (by omega)) (hStep 4 3 (by omega) (by omega))⟩

private theorem happyCountsFast_c0_ok :
    ((allIntervalsChunk 0).all fun (s, l) => happyCountsFast s l == aCountsFast s l) = true := by
  decide

private theorem happyCounts_c0_ok : ((allIntervalsChunk 0).all fun (s, l) => happyCounts s l == aCountsFast s l) = true := by
  apply List.all_eq_true.mpr; intro ⟨s, l⟩ hsl
  have hb := List.all_eq_true.mp happyCountsFast_c0_ok (s, l) hsl
  dsimp only [allIntervalsChunk] at hsl
  rw [List.mem_flatMap] at hsl
  rcases hsl with ⟨a, ha, hl⟩
  rw [List.mem_map] at ha; rcases ha with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
  rw [List.mem_map] at hl; rcases hl with ⟨k, hk, hpair⟩
  rw [List.mem_map] at hk; rcases hk with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
  have hs0 : s = r + 4 * 0 := (Prod.mk.inj hpair).1.symm
  have hl0 : l = m + 1 := (Prod.mk.inj hpair).2.symm
  dsimp only at hb ⊢
  rw [happyCounts_eq_fast s l (by omega) (by omega)]
  exact hb
private theorem happyCounts_c1_ok : ((allIntervalsChunk 1).all fun (s, l) => happyCounts s l == aCountsFast s l) = true :=
  happyCounts_chunk_step 0 (by decide) happyCounts_c0_ok
private theorem happyCounts_c2_ok : ((allIntervalsChunk 2).all fun (s, l) => happyCounts s l == aCountsFast s l) = true :=
  happyCounts_chunk_step 1 (by decide) happyCounts_c1_ok
private theorem happyCounts_c3_ok : ((allIntervalsChunk 3).all fun (s, l) => happyCounts s l == aCountsFast s l) = true :=
  happyCounts_chunk_step 2 (by decide) happyCounts_c2_ok
private theorem happyCounts_c4_ok : ((allIntervalsChunk 4).all fun (s, l) => happyCounts s l == aCountsFast s l) = true :=
  happyCounts_chunk_step 3 (by decide) happyCounts_c3_ok

private def bfStepCost (ak : Nat) (bC : Bool) : Nat :=
  min (ak + if bC then 1 else 0) ((4 - ak) + if !bC then 1 else 0)

private def bfStepCnt (ak : Nat) (bC : Bool) : Nat :=
  if (ak + if bC then 1 else 0) == ((4 - ak) + if !bC then 1 else 0) then 2 else 1

private def bestFor5Step (ak bit : Nat) (bC : Bool) (st : Nat × List Nat) : Nat × List Nat :=
  let c0 := ak + (if bC then 1 else 0)
  let c1 := (4 - ak) + (if !bC then 1 else 0)
  if c0 < c1 then (st.1 + c0, st.2)
  else if c1 < c0 then (st.1 + c1, st.2.map (· + bit))
  else (st.1 + c0, st.2 ++ st.2.map (· + bit))

private theorem bestFor5Step_props (ak bit : Nat) (bC : Bool) (p : Nat) (hp : p < 2) (hbit : bit % 2 = 0)
    (st : Nat × List Nat)
    (hnd : st.2.Nodup) (hmod : ∀ m ∈ st.2, m % 2 = p) (hlt : ∀ m ∈ st.2, m < bit) :
    (bestFor5Step ak bit bC st).1 = st.1 + bfStepCost ak bC ∧
    (bestFor5Step ak bit bC st).2.length = st.2.length * bfStepCnt ak bC ∧
    (bestFor5Step ak bit bC st).2.Nodup ∧
    (∀ m ∈ (bestFor5Step ak bit bC st).2, m % 2 = p) ∧
    (∀ m ∈ (bestFor5Step ak bit bC st).2, m < 2 * bit) := by
  have hdisj : ∀ x ∈ st.2, ∀ y ∈ st.2.map (· + bit), x ≠ y := by
    intro x hx y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨z, _, rfl⟩
    have := hlt x hx
    omega
  have hndMap : (st.2.map (· + bit)).Nodup :=
    List.Pairwise.map (· + bit) (fun _ _ h h' => h (by omega)) hnd
  cases bC <;> simp only [bestFor5Step, bfStepCost, bfStepCnt, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
  · by_cases h1 : ak + 0 < 4 - ak + 1
    · rw [if_pos h1]; refine ⟨?_, ?_, hnd, hmod, fun m hm => Nat.lt_of_lt_of_le (hlt m hm) (by omega)⟩
      · simp; omega
      · have hne : ak ≠ 4 - ak + 1 := by omega
        simp [hne]
    · by_cases h2 : 4 - ak + 1 < ak + 0
      · rw [if_neg h1, if_pos h2]; refine ⟨?_, ?_, hndMap, ?_, ?_⟩
        · simp; omega
        · have hne : ak ≠ 4 - ak + 1 := by omega
          simp [hne, List.length_map]
        · intro m hm; rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩
          have := hmod z hz; omega
        · intro m hm; rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩
          have := hlt z hz; omega
      · rw [if_neg h1, if_neg h2]
        refine ⟨?_, ?_, List.nodup_append.mpr ⟨hnd, hndMap, hdisj⟩, ?_, ?_⟩
        · simp; omega
        · have heq : ak = 4 - ak + 1 := by omega
          simp only [List.length_append, List.length_map]; omega
        · intro m hm; rw [List.mem_append] at hm
          rcases hm with hm | hm
          · exact hmod m hm
          · rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩; have := hmod z hz; omega
        · intro m hm; rw [List.mem_append] at hm
          rcases hm with hm | hm
          · exact Nat.lt_of_lt_of_le (hlt m hm) (by omega)
          · rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩; have := hlt z hz; omega
  · by_cases h1 : ak + 1 < 4 - ak + 0
    · rw [if_pos h1]; refine ⟨?_, ?_, hnd, hmod, fun m hm => Nat.lt_of_lt_of_le (hlt m hm) (by omega)⟩
      · simp; omega
      · have hne : ak + 1 ≠ 4 - ak := by omega
        simp [hne]
    · by_cases h2 : 4 - ak + 0 < ak + 1
      · rw [if_neg h1, if_pos h2]; refine ⟨?_, ?_, hndMap, ?_, ?_⟩
        · simp; omega
        · have hne : ak + 1 ≠ 4 - ak := by omega
          simp [hne, List.length_map]
        · intro m hm; rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩
          have := hmod z hz; omega
        · intro m hm; rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩
          have := hlt z hz; omega
      · rw [if_neg h1, if_neg h2]
        refine ⟨?_, ?_, List.nodup_append.mpr ⟨hnd, hndMap, hdisj⟩, ?_, ?_⟩
        · simp; omega
        · have heq : ak + 1 = 4 - ak := by omega
          simp only [List.length_append, List.length_map]; omega
        · intro m hm; rw [List.mem_append] at hm
          rcases hm with hm | hm
          · exact hmod m hm
          · rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩; have := hmod z hz; omega
        · intro m hm; rw [List.mem_append] at hm
          rcases hm with hm | hm
          · exact Nat.lt_of_lt_of_le (hlt m hm) (by omega)
          · rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩; have := hlt z hz; omega

private theorem bestFor5_eq_steps (a0 a1 a2 a3 a4 : Nat) (bC : Bool) :
    bestFor5 a0 a1 a2 a3 a4 bC =
      bestFor5Step a4 32 bC (bestFor5Step a3 16 bC (bestFor5Step a2 8 bC (bestFor5Step a1 4 bC (bestFor5Step a0 2 bC (0, [if bC then 1 else 0]))))) := rfl

private theorem bestFor5_summary (a0 a1 a2 a3 a4 : Nat) (bC : Bool) :
    (bestFor5 a0 a1 a2 a3 a4 bC).1 =
      bfStepCost a0 bC + bfStepCost a1 bC + bfStepCost a2 bC + bfStepCost a3 bC + bfStepCost a4 bC ∧
    (bestFor5 a0 a1 a2 a3 a4 bC).2.length =
      bfStepCnt a0 bC * bfStepCnt a1 bC * bfStepCnt a2 bC * bfStepCnt a3 bC * bfStepCnt a4 bC ∧
    (bestFor5 a0 a1 a2 a3 a4 bC).2.Nodup ∧
    (∀ m ∈ (bestFor5 a0 a1 a2 a3 a4 bC).2, m % 2 = if bC then 1 else 0) := by
  have hb0 : [if bC then 1 else 0].Nodup := by simp
  have hm0 : ∀ m ∈ [if bC then 1 else 0], m % 2 = if bC then 1 else 0 := by
    intro m hm; simp at hm; subst hm; cases bC <;> rfl
  have hl0 : ∀ m ∈ [if bC then 1 else 0], m < 2 := by
    intro m hm; simp at hm; subst hm; cases bC <;> decide
  have hp : (if bC then 1 else 0) < 2 := by cases bC <;> decide
  have s0 := bestFor5Step_props a0 2 bC (if bC then 1 else 0) hp (by decide) (0, [if bC then 1 else 0]) hb0 hm0 hl0
  have s1 := bestFor5Step_props a1 4 bC (if bC then 1 else 0) hp (by decide) _ s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2
  have s2 := bestFor5Step_props a2 8 bC (if bC then 1 else 0) hp (by decide) _ s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2
  have s3 := bestFor5Step_props a3 16 bC (if bC then 1 else 0) hp (by decide) _ s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2
  have s4 := bestFor5Step_props a4 32 bC (if bC then 1 else 0) hp (by decide) _ s3.2.2.1 s3.2.2.2.1 s3.2.2.2.2
  rw [bestFor5_eq_steps]
  refine ⟨?_, ?_, s4.2.2.1, s4.2.2.2.1⟩
  · rw [s4.1, s3.1, s2.1, s1.1, s0.1]; simp
  · rw [s4.2.1, s3.2.1, s2.2.1, s1.2.1, s0.2.1]; simp

private theorem insertSortedUnique_mem (x y : Nat) (l : List Nat) :
    y ∈ insertSortedUnique x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSortedUnique]
  | cons z zs ih =>
      dsimp only [insertSortedUnique]
      by_cases h1 : x < z
      · rw [if_pos h1]; simp
      · by_cases h2 : x == z
        · rw [if_neg h1, if_pos h2]
          have hxz : x = z := beq_iff_eq.mp h2
          simp [hxz]
        · rw [if_neg h1, if_neg h2]; simp [ih, or_left_comm]

private theorem insertSortedUnique_len_of_not_mem (x : Nat) (l : List Nat) (hx : x ∉ l) :
    (insertSortedUnique x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
      have hne : x ≠ z := fun h => hx (by simp [h])
      have hnz : x ∉ zs := fun h => hx (by simp [h])
      dsimp only [insertSortedUnique]
      by_cases h1 : x < z
      · rw [if_pos h1]; rfl
      · rw [if_neg h1]
        have h2 : (x == z) = false := beq_false_of_ne hne
        simp [h2, ih hnz]

private theorem mergeSortedNats_mem (xs ys : List Nat) (u : Nat) :
    u ∈ mergeSortedNats xs ys → u ∈ xs ∨ u ∈ ys := by
  induction xs generalizing u with
  | nil => intro hu; exact Or.inr hu
  | cons r rs ih =>
      intro hu
      dsimp only [mergeSortedNats] at hu
      rw [List.foldr_cons, insertSortedUnique_mem] at hu
      rcases hu with rfl | hu'
      · exact Or.inl (by simp)
      · rcases ih u hu' with h1 | h2
        · exact Or.inl (by simp [h1])
        · exact Or.inr h2

private theorem mergeSortedNats_len_disj (xs ys : List Nat)
    (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (mergeSortedNats xs ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp [mergeSortedNats]
  | cons x rest ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hdisj' : ∀ z ∈ rest, z ∉ ys := fun z hz => hdisj z (by simp [hz])
      have hnotMerge : x ∉ mergeSortedNats rest ys := by
        intro hx
        rcases mergeSortedNats_mem rest ys x hx with h1 | h2
        · exact hnd'.1 h1
        · exact hdisj x (by simp) h2
      change (insertSortedUnique x (mergeSortedNats rest ys)).length = (x :: rest).length + ys.length
      rw [insertSortedUnique_len_of_not_mem x _ hnotMerge, ih hnd'.2 hdisj']
      simp; omega

private def minCost5 (a0 a1 a2 a3 a4 : Nat) : Nat :=
  min (bfStepCost a0 false + bfStepCost a1 false + bfStepCost a2 false + bfStepCost a3 false + bfStepCost a4 false)
      (bfStepCost a0 true + bfStepCost a1 true + bfStepCost a2 true + bfStepCost a3 true + bfStepCost a4 true)

private def minCount5 (a0 a1 a2 a3 a4 : Nat) : Nat :=
  let cF := bfStepCost a0 false + bfStepCost a1 false + bfStepCost a2 false + bfStepCost a3 false + bfStepCost a4 false
  let cT := bfStepCost a0 true + bfStepCost a1 true + bfStepCost a2 true + bfStepCost a3 true + bfStepCost a4 true
  let nF := bfStepCnt a0 false * bfStepCnt a1 false * bfStepCnt a2 false * bfStepCnt a3 false * bfStepCnt a4 false
  let nT := bfStepCnt a0 true * bfStepCnt a1 true * bfStepCnt a2 true * bfStepCnt a3 true * bfStepCnt a4 true
  if cF < cT then nF else if cT < cF then nT else nF + nT

private theorem minMasksOfCounts_summary (a0 a1 a2 a3 a4 : Nat) :
    (minMasksOfCounts [a0, a1, a2, a3, a4]).1 = minCost5 a0 a1 a2 a3 a4 ∧
    (minMasksOfCounts [a0, a1, a2, a3, a4]).2.length = minCount5 a0 a1 a2 a3 a4 := by
  have hF := bestFor5_summary a0 a1 a2 a3 a4 false
  have hT := bestFor5_summary a0 a1 a2 a3 a4 true
  dsimp only [minMasksOfCounts, minCost5, minCount5]
  rw [hF.1, hT.1]
  by_cases h1 : bfStepCost a0 false + bfStepCost a1 false + bfStepCost a2 false + bfStepCost a3 false + bfStepCost a4 false <
      bfStepCost a0 true + bfStepCost a1 true + bfStepCost a2 true + bfStepCost a3 true + bfStepCost a4 true
  · rw [if_pos h1, if_pos h1]; refine ⟨by omega, hF.2.1⟩
  · by_cases h2 : bfStepCost a0 true + bfStepCost a1 true + bfStepCost a2 true + bfStepCost a3 true + bfStepCost a4 true <
        bfStepCost a0 false + bfStepCost a1 false + bfStepCost a2 false + bfStepCost a3 false + bfStepCost a4 false
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; refine ⟨by omega, hT.2.1⟩
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      have hdisj : ∀ x ∈ (bestFor5 a0 a1 a2 a3 a4 false).2, x ∉ (bestFor5 a0 a1 a2 a3 a4 true).2 := by
        intro x hx hxt
        have hx0 := hF.2.2.2 x hx
        have hx1 := hT.2.2.2 x hxt
        simp at hx0 hx1
        omega
      refine ⟨by omega, ?_⟩
      rw [mergeSortedNats_len_disj _ _ hF.2.2.1 hdisj, hF.2.1, hT.2.1]

private theorem minMasksOfCounts_rot (ac : List Nat) (hlen : ac.length = 5) :
    (minMasksOfCounts (rotRightOnce ac)).1 = (minMasksOfCounts ac).1 ∧
    (minMasksOfCounts (rotRightOnce ac)).2.length = (minMasksOfCounts ac).2.length := by
  rcases ac with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | rest⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [rotRightOnce]
  have s1 := minMasksOfCounts_summary a0 a1 a2 a3 a4
  have s2 := minMasksOfCounts_summary a4 a0 a1 a2 a3
  rw [s1.1, s2.1, s1.2, s2.2]
  dsimp only [minCost5, minCount5]
  have hf1 : bfStepCost a4 false + bfStepCost a0 false + bfStepCost a1 false + bfStepCost a2 false + bfStepCost a3 false =
      bfStepCost a0 false + bfStepCost a1 false + bfStepCost a2 false + bfStepCost a3 false + bfStepCost a4 false := by omega
  have ht1 : bfStepCost a4 true + bfStepCost a0 true + bfStepCost a1 true + bfStepCost a2 true + bfStepCost a3 true =
      bfStepCost a0 true + bfStepCost a1 true + bfStepCost a2 true + bfStepCost a3 true + bfStepCost a4 true := by omega
  have nf1 : bfStepCnt a4 false * bfStepCnt a0 false * bfStepCnt a1 false * bfStepCnt a2 false * bfStepCnt a3 false =
      bfStepCnt a0 false * bfStepCnt a1 false * bfStepCnt a2 false * bfStepCnt a3 false * bfStepCnt a4 false := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have nt1 : bfStepCnt a4 true * bfStepCnt a0 true * bfStepCnt a1 true * bfStepCnt a2 true * bfStepCnt a3 true =
      bfStepCnt a0 true * bfStepCnt a1 true * bfStepCnt a2 true * bfStepCnt a3 true * bfStepCnt a4 true := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [hf1, ht1, nf1, nt1]
  exact ⟨rfl, rfl⟩

private theorem list_foldl_ext_map {α β γ : Type} (l : List α) (f1 : α → β) (f2 : α → γ)
    (acc : Nat) (g1 : Nat → β → Nat) (g2 : Nat → γ → Nat)
    (hstep : ∀ acc x, x ∈ l → g1 acc (f1 x) = g2 acc (f2 x)) :
    (l.map f1).foldl g1 acc = (l.map f2).foldl g2 acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [hstep acc a (by simp)]
      exact ih _ (fun b x hx => hstep b x (by simp [hx]))

private theorem list_filter_len_ext_map {α β γ : Type} (l : List α) (f1 : α → β) (f2 : α → γ)
    (p1 : β → Bool) (p2 : γ → Bool)
    (hstep : ∀ x ∈ l, p1 (f1 x) = p2 (f2 x)) :
    ((l.map f1).filter p1).length = ((l.map f2).filter p2).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.filter_cons]
      rw [hstep a (by simp)]
      cases p2 (f2 a)
      · exact ih (fun x hx => hstep x (by simp [hx]))
      · simp [ih (fun x hx => hstep x (by simp [hx]))]

private theorem mincutChunkFast_of_shift (xs : List (Nat × Nat))
    (hInv : ∀ p ∈ xs,
      (minMasksNoMod (p.1 + 4) p.2).1 = (minMasksNoMod p.1 p.2).1 ∧
      (minMasksNoMod (p.1 + 4) p.2).2.length = (minMasksNoMod p.1 p.2).2.length) :
    let ms1 := xs.map fun (s, l) => (s, l, minMasksNoMod s l)
    let ms2 := (xs.map fun (s, l) => (s + 4, l)).map fun (s, l) => (s, l, minMasksNoMod s l)
    (ms2.length, true, ms2.foldl (fun acc (_, _, _, ys) => acc + ys.length) 0,
     (ms2.filter fun (_, _, _, ys) => ys.length > 1).length,
     [1, 2, 3, 4, 5].map fun tc => (ms2.filter fun (_, _, cMin, _) => cMin == tc).length,
     (ms2.filter fun (_, l, _) => l % 2 == 1).length) =
    (ms1.length, true, ms1.foldl (fun acc (_, _, _, ys) => acc + ys.length) 0,
     (ms1.filter fun (_, _, _, ys) => ys.length > 1).length,
     [1, 2, 3, 4, 5].map fun tc => (ms1.filter fun (_, _, cMin, _) => cMin == tc).length,
     (ms1.filter fun (_, l, _) => l % 2 == 1).length) := by
  rw [List.map_map]
  simp only [Function.comp_def, List.length_map, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact list_foldl_ext_map xs (fun p => (p.1 + 4, p.2, minMasksNoMod (p.1 + 4) p.2))
      (fun p => (p.1, p.2, minMasksNoMod p.1 p.2)) 0 _ _ fun acc x hx => by
      dsimp only; rw [(hInv x hx).2]
  · exact list_filter_len_ext_map xs (fun p => (p.1 + 4, p.2, minMasksNoMod (p.1 + 4) p.2))
      (fun p => (p.1, p.2, minMasksNoMod p.1 p.2)) _ _ fun x hx => by
      dsimp only; rw [(hInv x hx).2]
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨
      list_filter_len_ext_map xs _ _ _ _ (fun x hx => by dsimp only; rw [(hInv x hx).1]),
      list_filter_len_ext_map xs _ _ _ _ (fun x hx => by dsimp only; rw [(hInv x hx).1]),
      list_filter_len_ext_map xs _ _ _ _ (fun x hx => by dsimp only; rw [(hInv x hx).1]),
      list_filter_len_ext_map xs _ _ _ _ (fun x hx => by dsimp only; rw [(hInv x hx).1]),
      list_filter_len_ext_map xs _ _ _ _ (fun x hx => by dsimp only; rw [(hInv x hx).1])⟩
  · exact list_filter_len_ext_map xs (fun p => (p.1 + 4, p.2, minMasksNoMod (p.1 + 4) p.2))
      (fun p => (p.1, p.2, minMasksNoMod p.1 p.2)) _ _ fun _ _ => rfl

private theorem allIntervalsChunk_shift (b : Nat) :
    allIntervalsChunk (b + 1) = (allIntervalsChunk b).map (fun (s, l) => (s + 4, l)) := by
  dsimp only [allIntervalsChunk]
  simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, Nat.mul_add, Nat.add_assoc]

private theorem mincutChunkFast_step (b : Nat) (hb : b < 4) :
    mincutChunkFast (b + 1) = mincutChunkFast b := by
  dsimp only [mincutChunkFast]
  rw [allIntervalsChunk_shift b]
  refine mincutChunkFast_of_shift (allIntervalsChunk b) fun ⟨s, l⟩ hsl => ?_
  dsimp only [allIntervalsChunk] at hsl
  rw [List.mem_flatMap] at hsl
  rcases hsl with ⟨sa, hsa, hsl2⟩
  rw [List.mem_map] at hsa; rcases hsa with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
  rw [List.mem_map] at hsl2; rcases hsl2 with ⟨l', hl', hEq⟩
  rw [List.mem_map] at hl'; rcases hl' with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
  cases hEq
  have hsLt : r + 4 * b < 16 := by omega
  have hlLe : k + 1 ≤ 20 := by omega
  dsimp only [minMasksNoMod]
  rw [aCountsFast_shift4 _ _ hsLt hlLe]
  exact minMasksOfCounts_rot _ (by dsimp only [aCountsFast]; rfl)

private theorem mincutFast_c0_ok : mincutChunkFast 0 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by decide
private theorem mincutFast_c1_ok : mincutChunkFast 1 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunkFast_step 0 (by decide), mincutFast_c0_ok]
private theorem mincutFast_c2_ok : mincutChunkFast 2 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunkFast_step 1 (by decide), mincutFast_c1_ok]
private theorem mincutFast_c3_ok : mincutChunkFast 3 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunkFast_step 2 (by decide), mincutFast_c2_ok]
private theorem mincutFast_c4_ok : mincutChunkFast 4 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunkFast_step 3 (by decide), mincutFast_c3_ok]

private theorem mincut_c0_ok : mincutChunk 0 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunk_eq_fast 0 happyCounts_c0_ok, mincutFast_c0_ok]
private theorem mincut_c1_ok : mincutChunk 1 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunk_eq_fast 1 happyCounts_c1_ok, mincutFast_c1_ok]
private theorem mincut_c2_ok : mincutChunk 2 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunk_eq_fast 2 happyCounts_c2_ok, mincutFast_c2_ok]
private theorem mincut_c3_ok : mincutChunk 3 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunk_eq_fast 3 happyCounts_c3_ok, mincutFast_c3_ok]
private theorem mincut_c4_ok : mincutChunk 4 = (76, true, 82, 6, [10, 18, 22, 20, 6], 40) := by
  rw [mincutChunk_eq_fast 4 happyCounts_c4_ok, mincutFast_c4_ok]

private theorem baseline_part1_ok :
    computeBaselineMincutPart = ⟨380, true, 410, 30, [50, 90, 110, 100, 30], 200, true⟩ := by
  dsimp only [computeBaselineMincutPart, List.map]
  rw [mincut_c0_ok, mincut_c1_ok, mincut_c2_ok, mincut_c3_ok, mincut_c4_ok]
  decide

private theorem allIntervalsChunk_s_lt_20 (b : Nat) (hb : b < 5) :
    (allIntervalsChunk b).all (fun (s, _) => decide (s < 20)) = true := by
  apply List.all_eq_true.mpr
  intro ⟨s, l⟩ hsl
  dsimp only [allIntervalsChunk] at hsl
  rw [List.mem_flatMap] at hsl
  rcases hsl with ⟨a, ha, hl⟩
  rw [List.mem_map] at ha
  rcases ha with ⟨k, hk, rfl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨m, _, hpair⟩
  have hsk : s = k + 4 * b := (Prod.mk.inj hpair).1.symm
  have hk4 : k < 4 := List.mem_range.mp hk
  exact decide_eq_true (by omega)

def d5RawLen (s s1 : Nat) : Nat :=
  ([s, s1, (s + 4) % 20, (s1 + 4) % 20, (s + 8) % 20, (s1 + 8) % 20,
    (s + 12) % 20, (s1 + 12) % 20, (s + 16) % 20, (s1 + 16) % 20].foldl
    (fun acc x => if acc.contains x then acc else x :: acc) []).length

private theorem mem_of_contains_true : ∀ (l : List Nat) (x : Nat),
    l.contains x = true → x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_of_contains_true ys x h)

private theorem foldl_dedup_nodup_len : ∀ (xs acc : List Nat),
    xs.Nodup → (∀ x ∈ xs, x ∉ acc) →
    (xs.foldl (fun a x => if a.contains x then a else x :: a) acc).length = acc.length + xs.length
  | [], acc, _, _ => by simp
  | x :: xs, acc, hnd, hdisj => by
      have hxNot : x ∉ acc := hdisj x List.mem_cons_self
      have hcon : acc.contains x = false := by
        cases hc : acc.contains x
        · rfl
        · exact False.elim (hxNot (mem_of_contains_true acc x hc))
      dsimp only [List.foldl_cons]
      rw [hcon]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnd' := List.nodup_cons.mp hnd
      have hdisj' : ∀ y ∈ xs, y ∉ (x :: acc) := fun y hy hmem => by
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hnd'.1 hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hmem
      rw [foldl_dedup_nodup_len xs (x :: acc) hnd'.2 hdisj']
      simp only [List.length_cons]
      omega

private theorem orb10_elt_inj (s s1 : Nat) (hne : s % 4 ≠ s1 % 4)
    (i j : Nat) (hi : i < 10) (hj : j < 10)
    (heq : ((if (i % 2 == 0) then s else s1) + 4 * (i / 2)) % 20 =
           ((if (j % 2 == 0) then s else s1) + 4 * (j / 2)) % 20) : i = j := by
  cases hpi : (i % 2 == 0) <;> cases hpj : (j % 2 == 0) <;>
    simp only [hpi, hpj, Bool.false_eq_true, ↓reduceIte] at heq
  · have hm1 : i % 2 ≠ 0 := fun h => by rw [h] at hpi; cases hpi
    have hm2 : j % 2 ≠ 0 := fun h => by rw [h] at hpj; cases hpj
    omega
  · have hm1 : i % 2 ≠ 0 := fun h => by rw [h] at hpi; cases hpi
    have hm2 : j % 2 = 0 := beq_iff_eq.mp hpj
    omega
  · have hm1 : i % 2 = 0 := beq_iff_eq.mp hpi
    have hm2 : j % 2 ≠ 0 := fun h => by rw [h] at hpj; cases hpj
    omega
  · have hm1 : i % 2 = 0 := beq_iff_eq.mp hpi
    have hm2 : j % 2 = 0 := beq_iff_eq.mp hpj
    omega

private theorem list_nodup_map_on {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      have hnd' := List.nodup_cons.mp hnd
      apply List.nodup_cons.mpr
      refine ⟨?_, list_nodup_map_on f xs hnd'.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, heq⟩
      have hxy := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
      rw [hxy] at hy
      exact hnd'.1 hy

private theorem d5RawLen_ne_mod4 (s s1 : Nat) (hs : s < 20) (hs1 : s1 < 20) (hne : s % 4 ≠ s1 % 4) :
    d5RawLen s s1 = 10 := by
  let f := fun i : Nat => ((if (i % 2 == 0) then s else s1) + 4 * (i / 2)) % 20
  have hlist :
      ([s, s1, (s + 4) % 20, (s1 + 4) % 20, (s + 8) % 20, (s1 + 8) % 20,
        (s + 12) % 20, (s1 + 12) % 20, (s + 16) % 20, (s1 + 16) % 20]) =
      (List.range 10).map f := by
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    dsimp only [List.map]
    have h0 : s = f 0 := (Nat.mod_eq_of_lt hs).symm
    have h1 : s1 = f 1 := (Nat.mod_eq_of_lt hs1).symm
    rw [← h0, ← h1]
    rfl
  have hnd10 : (List.range 10).Nodup := by
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    decide
  have hnd : ((List.range 10).map f).Nodup :=
    list_nodup_map_on f (List.range 10) hnd10 fun i hi j hj heq =>
      orb10_elt_inj s s1 hne i j (List.mem_range.mp hi) (List.mem_range.mp hj) heq
  dsimp only [d5RawLen]
  rw [hlist, foldl_dedup_nodup_len _ [] hnd (fun _ _ h => nomatch h)]
  rfl

private theorem d5RawLen_eq_mod4_ok :
    ((List.range 20).all fun s => ([0, 1, 2, 3, 4].all fun k =>
      d5RawLen s (s % 4 + 4 * k) == 5)) = true := by
  decide

private theorem d5RawLen_all_5_or_10 :
    ((List.range 20).all fun s => (List.range 20).all fun s1 =>
      let sz := d5RawLen s s1; sz == 5 || sz == 10) = true := by
  apply List.all_eq_true.mpr; intro s hs
  apply List.all_eq_true.mpr; intro s1 hs1
  have hsLt : s < 20 := List.mem_range.mp hs
  have hs1Lt : s1 < 20 := List.mem_range.mp hs1
  by_cases h4 : s % 4 = s1 % 4
  · have hmem : s1 / 4 ∈ [0, 1, 2, 3, 4] := by
      match hq : s1 / 4 with
      | 0 | 1 | 2 | 3 | 4 => simp
      | k + 5 => exfalso; omega
    have h5 := List.all_eq_true.mp (List.all_eq_true.mp d5RawLen_eq_mod4_ok s hs) (s1 / 4) hmem
    have hs1eq : s % 4 + 4 * (s1 / 4) = s1 := by omega
    rw [hs1eq] at h5
    dsimp only
    rw [beq_iff_eq.mp h5]
    rfl
  · dsimp only
    rw [d5RawLen_ne_mod4 s s1 hsLt hs1Lt h4]
    rfl

private theorem d5SizesChunk_of_raw (b : Nat)
    (hs20 : (allIntervalsChunk b).all (fun (s, _) => decide (s < 20)) = true) :
    d5SizesChunk b = true := by
  dsimp only [d5SizesChunk]
  apply List.all_eq_true.mpr
  intro ⟨s, l⟩ hsl
  have hs := of_decide_eq_true (List.all_eq_true.mp hs20 (s, l) hsl)
  dsimp only
  rw [d5Orbit_len_eq s l hs]
  have hs1lt : (19 - s + 20 - l + 1) % 20 < 20 := Nat.mod_lt _ (by decide)
  have h1 := List.all_eq_true.mp d5RawLen_all_5_or_10 s (List.mem_range.mpr hs)
  have h2 := List.all_eq_true.mp h1 ((19 - s + 20 - l + 1) % 20) (List.mem_range.mpr hs1lt)
  exact h2

private theorem d5_c0_ok : d5SizesChunk 0 = true := d5SizesChunk_of_raw 0 (allIntervalsChunk_s_lt_20 0 (by omega))
private theorem d5_c1_ok : d5SizesChunk 1 = true := d5SizesChunk_of_raw 1 (allIntervalsChunk_s_lt_20 1 (by omega))
private theorem d5_c2_ok : d5SizesChunk 2 = true := d5SizesChunk_of_raw 2 (allIntervalsChunk_s_lt_20 2 (by omega))
private theorem d5_c3_ok : d5SizesChunk 3 = true := d5SizesChunk_of_raw 3 (allIntervalsChunk_s_lt_20 3 (by omega))
private theorem d5_c4_ok : d5SizesChunk 4 = true := d5SizesChunk_of_raw 4 (allIntervalsChunk_s_lt_20 4 (by omega))

private theorem baseline_part2_ok :
    computeBaselineOrbitsPart =
      ⟨true, true, [10, 10, 5, 10, 5], 40, 180, 70, [5, 10, 10, 10, 5], some (0, 10), some (2, 8)⟩ := by
  dsimp only [computeBaselineOrbitsPart, List.all]
  rw [d5_c0_ok, d5_c1_ok, d5_c2_ok, d5_c3_ok, d5_c4_ok]
  decide

private def rev4Nat (n : Nat) : Nat :=
  (0xF7B3D591E6A2C480 >>> ((n &&& 15) <<< 2)) &&& 15

def rev20Nat (x : Nat) : Nat :=
  (rev4Nat (x &&& 15) <<< 16) |||
  (rev4Nat ((x >>> 4) &&& 15) <<< 12) |||
  (rev4Nat ((x >>> 8) &&& 15) <<< 8) |||
  (rev4Nat ((x >>> 12) &&& 15) <<< 4) |||
  rev4Nat ((x >>> 16) &&& 15)

def rot20Nat (x : Nat) : Nat :=
  ((x &&& 65535) <<< 4) ||| (x >>> 16)

private theorem d5GroupGenMap_ok : d5GroupGenMapOk = true := by decide

private theorem d5GroupStabRotMap_eq :
    (canGensNat20.map fun (gx, gz, gp) => unpackSP 20 (rot20Nat gx, rot20Nat gz, gp)) =
      (canGensLit20.map fun g => ⟨20, g.x.drop 16 ++ g.x.take 16, g.z.drop 16 ++ g.z.take 16, g.ph⟩) := by
  decide

private theorem d5GroupStabReflMap_eq :
    (canGensNat20.map fun (gx, gz, gp) => unpackSP 20 (rev20Nat gx, rev20Nat gz, gp)) =
      (canGensLit20.map fun g => ⟨20, g.x.reverse, g.z.reverse, g.ph⟩) := by
  decide

private theorem d5GroupStabNat_bounds :
    (canGensNat20.all fun (gx, gz, _) =>
      rot20Nat gx < 1048576 && rot20Nat gz < 1048576 &&
      rev20Nat gx < 1048576 && rev20Nat gz < 1048576) = true := by
  decide

set_option maxRecDepth 2000 in
private theorem d5GroupStabRotNat_ok :
    (canGensNat20.all fun (gx, gz, gp) =>
      spnContainsFast canBasisNat20 (rot20Nat gx, rot20Nat gz, gp)) = true := by
  decide

set_option maxRecDepth 2000 in
private theorem d5GroupStabReflNat_ok :
    (canGensNat20.all fun (gx, gz, gp) =>
      spnContainsFast canBasisNat20 (rev20Nat gx, rev20Nat gz, gp)) = true := by
  decide

private theorem list_all_comp_fun {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.all fun x => p (f x)) = (l.map f).all p :=
  (List.all_map).symm

private theorem d5GroupStabRot_ok : d5GroupStabRotOk = true := by
  dsimp only [d5GroupStabRotOk]
  rw [← unpackBasis20_eq_lit]
  rw [list_all_comp_fun canGensLit20
    (fun g : SignedPauli => (⟨20, g.x.drop 16 ++ g.x.take 16, g.z.drop 16 ++ g.z.take 16, g.ph⟩ : SignedPauli))
    (spContainsFast (unpackBasis20 canBasisNat20))]
  rw [← d5GroupStabRotMap_eq, List.all_map]
  apply List.all_eq_true.mpr; intro t ht
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp d5GroupStabNat_bounds t ht)
  have hb1 := Bool.and_eq_true_iff.mp hb.1
  have hb2 := Bool.and_eq_true_iff.mp hb1.1
  dsimp only [Function.comp]
  rw [spContainsFast_unpack canBasisNat20 canBasisNat20_bounds _ (of_decide_eq_true hb2.1) (of_decide_eq_true hb2.2)]
  exact List.all_eq_true.mp d5GroupStabRotNat_ok t ht

private theorem d5GroupStabRefl_ok : d5GroupStabReflOk = true := by
  dsimp only [d5GroupStabReflOk]
  rw [← unpackBasis20_eq_lit]
  rw [list_all_comp_fun canGensLit20
    (fun g : SignedPauli => (⟨20, g.x.reverse, g.z.reverse, g.ph⟩ : SignedPauli))
    (spContainsFast (unpackBasis20 canBasisNat20))]
  rw [← d5GroupStabReflMap_eq, List.all_map]
  apply List.all_eq_true.mpr; intro t ht
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp d5GroupStabNat_bounds t ht)
  have hb1 := Bool.and_eq_true_iff.mp hb.1
  dsimp only [Function.comp]
  rw [spContainsFast_unpack canBasisNat20 canBasisNat20_bounds _ (of_decide_eq_true hb1.2) (of_decide_eq_true hb.2)]
  exact List.all_eq_true.mp d5GroupStabReflNat_ok t ht

private theorem baseline_part3_ok :
    computeBaselineD5GroupOk = true := by
  dsimp only [computeBaselineD5GroupOk]
  rw [d5GroupGenMap_ok, d5GroupStabRot_ok, d5GroupStabRefl_ok]
  rfl

private theorem repDef5_ok : repDef5Ok = true := by decide
private theorem repEq6_ok : repEq6Ok = true := by decide

private theorem baseline_part4_ok :
    computeBaselineRepEntropyOk = true := by
  dsimp only [computeBaselineRepEntropyOk]
  rw [repDef5_ok, repEq6_ok]
  rfl

theorem happy_baseline_380_410_and_d5_orbits_exact :
    computeHappyBaselineSummary = expectedHappyBaselineSummary := by
  dsimp [computeHappyBaselineSummary]
  rw [baseline_part1_ok, baseline_part2_ok, baseline_part3_ok, baseline_part4_ok]
  rfl

theorem complement_report_parity_obstruction (l s : Nat) (hodd : l % 2 = 1) :
    l - s ≠ s := by
  omega

structure HappyWitnessSummary where
  pairCount : Nat
  allIdentitiesOk : Bool
  allPartnerCertsOk : Bool
  allTSigLenOk : Bool
  defPairsCount : Nat
  missDomainCount : Nat
  kerFPos : Nat
  sympPos : Nat
  d0ECount : Nat
  d0All0Count : Nat
  eCollisionsOk : Bool
  eqPairsCount : Nat
  eqAllMatch : Bool
  tieMPartnerDiff : Bool
  tieDimEDiff : Bool
  pair0106D0B : Nat
  pair01015D0B : Nat
  d5CovExact : Bool
  mCompDisagreeReps : Bool
  deriving DecidableEq

def sameOrbitInvariants (a b : PairAudit) : Bool :=
  a.cGrav == b.cGrav && a.sQm == b.sQm && a.mPartner == b.mPartner &&
  a.dimE == b.dimE && a.dimKerF == b.dimKerF &&
  a.u == b.u && a.v == b.v && a.h == b.h && a.t == b.t &&
  a.r0B == b.r0B && a.d0B == b.d0B && a.d0E == b.d0E && a.d0All == b.d0All

def allWitnessPartnerCerts (rows : List PairAudit) : Bool :=
  rows.all fun r =>
    r.tSig.length == r.tRows.length &&
    r.partnerCert.memSel.length == r.mPartner &&
    verifyPartnerCert 20 r.qRows r.tRows r.partnerCert

def rowIdOk (r : PairAudit) : Bool :=
  r.mPartner == r.sQm && r.dimKerF == 0 && r.h == 0 && r.t == 0 &&
  r.cGrav - r.mPartner == (r.cGrav - r.dimE) + r.dimKerF &&
  r.cGrav - r.sQm == r.u + r.v - r.h - r.t &&
  r.jointRankQT == r.lBDim + r.mPartner &&
  r.mComp == r.len - r.sQm &&
  r.zX0Feas && r.d0All == 0 && r.d0E == r.m0 - r.r0E

def rowDefMechOk (r : PairAudit) : Bool :=
  r.sQm + 1 == r.cGrav && r.cGrav - r.dimE == 1 &&
  r.dimKerF == 0 && r.t == 0 && r.h == 0 &&
  r.d0E == 1 && r.d0All == 0 && r.eColNonZero && r.eCollisionVerified

def rowEqMechOk (r : PairAudit) : Bool :=
  r.sQm == r.cGrav && r.mPartner == r.cGrav && r.dimE == r.cGrav &&
  r.dimKerF == 0 && r.u == 0 && r.v == 0 && r.h == 0 && r.t == 0 &&
  r.d0E == 0 && r.d0B == 0 && r.d0All == 0

def summarizeWitnessAuditsCore (allCerts : Bool) (rows : List PairAudit) : HappyWitnessSummary :=
  let allId := rows.all rowIdOk
  let allSigLen := rows.all fun r => r.tSig.length == r.tRows.length
  let defRows := rows.take 8
  let eqRows := (rows.drop 8).take 6
  let imgRows := rows.drop 14
  let missDom := (defRows.filter fun r => r.sQm + 1 == r.cGrav && r.cGrav - r.dimE == 1).length
  let kerFP := (defRows.filter fun r => r.dimKerF > 0).length
  let sympP := (defRows.filter fun r => r.t > 0 || r.h > 0).length
  let d0E1 := (defRows.filter fun r => r.d0E == 1).length
  let d0A0 := (defRows.filter fun r => r.d0All == 0).length
  let eCols := defRows.all fun r => r.eColNonZero && r.eCollisionVerified
  let eqOk := eqRows.all rowEqMechOk
  let p0 := listGetD defRows 0 emptyPairAudit
  let p1 := listGetD defRows 1 emptyPairAudit
  let q0 := listGetD imgRows 0 emptyPairAudit
  let q1 := listGetD imgRows 1 emptyPairAudit
  let d5Cov := imgRows.length == 2 && sameOrbitInvariants p0 q0 && sameOrbitInvariants p1 q1
  let e01 := listGetD eqRows 0 emptyPairAudit
  let e02 := listGetD eqRows 1 emptyPairAudit
  let e04 := listGetD eqRows 2 emptyPairAudit
  let e05 := listGetD eqRows 3 emptyPairAudit
  let d19 := listGetD defRows 2 emptyPairAudit
  let mCompReps :=
    (e01.mComp == 0 && e01.sQm == 1 && e01.mComp != e01.sQm) &&
    (e02.mComp == 0 && e02.sQm == 2 && e02.mComp != e02.sQm) &&
    (e04.mComp == 3 && e04.sQm == 1 && e04.mComp != e04.sQm) &&
    (e05.mComp == 3 && e05.sQm == 2 && e05.mComp != e05.sQm) &&
    (d19.mComp == 5 && d19.sQm == 4 && d19.mComp != d19.sQm)
  ⟨rows.length, allId, allCerts, allSigLen, defRows.length, missDom, kerFP, sympP,
   d0E1, d0A0, eCols, eqRows.length, eqOk,
   p0.mPartner != p1.mPartner, p0.dimE != p1.dimE, p0.d0B, p1.d0B, d5Cov, mCompReps⟩

def summarizeWitnessAudits (rows : List PairAudit) : HappyWitnessSummary :=
  summarizeWitnessAuditsCore (allWitnessPartnerCerts rows) rows

def expectedHappyWitnessSummary : HappyWitnessSummary :=
  ⟨16, true, true, true, 8, 8, 0, 0, 8, 8, true, 6, true, false, false, 1, 0, true, true⟩

set_option maxRecDepth 8000 in
private theorem witnessCert01_ok : verifyFullWitnessCert witnessCert01 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert02_ok : verifyFullWitnessCert witnessCert02 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert03_ok : verifyFullWitnessCert witnessCert03 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert04_ok : verifyFullWitnessCert witnessCert04 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert05_ok : verifyFullWitnessCert witnessCert05 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert06_ok : verifyFullWitnessCert witnessCert06 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert07_ok : verifyFullWitnessCert witnessCert07 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert08_ok : verifyFullWitnessCert witnessCert08 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert09_ok : verifyFullWitnessCert witnessCert09 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert10_ok : verifyFullWitnessCert witnessCert10 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert11_ok : verifyFullWitnessCert witnessCert11 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert12_ok : verifyFullWitnessCert witnessCert12 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert13_ok : verifyFullWitnessCert witnessCert13 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert14_ok : verifyFullWitnessCert witnessCert14 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert15_ok : verifyFullWitnessCert witnessCert15 = true := by decide
set_option maxRecDepth 8000 in
private theorem witnessCert16_ok : verifyFullWitnessCert witnessCert16 = true := by decide

private theorem witnessCerts16_specs_ok :
    ((witnessCerts16.map fun c => (c.start, c.len, c.mask)) == witnessPairSpecs16) = true := by
  decide

private theorem witnessCerts16_all_valid :
    witnessCerts16.all verifyFullWitnessCert = true := by
  dsimp only [witnessCerts16]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    witnessCert01_ok, witnessCert02_ok, witnessCert03_ok, witnessCert04_ok,
    witnessCert05_ok, witnessCert06_ok, witnessCert07_ok, witnessCert08_ok,
    witnessCert09_ok, witnessCert10_ok, witnessCert11_ok, witnessCert12_ok,
    witnessCert13_ok, witnessCert14_ok, witnessCert15_ok, witnessCert16_ok]

theorem witnessCerts16_full_happy_binding_and_specs_ok :
    (witnessCerts16.map fun c => (c.start, c.len, c.mask)) = witnessPairSpecs16 ∧
    witnessCerts16.all verifyFullWitnessCert = true :=
  ⟨beq_iff_eq.mp witnessCerts16_specs_ok, witnessCerts16_all_valid⟩

private theorem partnerCert_of_compact (c : CompactWitnessCert)
    (h : verifyFullWitnessCert c = true) :
    (let r := certToPairAudit c
     r.tSig.length == r.tRows.length &&
     r.partnerCert.memSel.length == r.mPartner &&
     verifyPartnerCert 20 r.qRows r.tRows r.partnerCert) = true := by
  unfold verifyFullWitnessCert at h
  rw [Bool.and_eq_true] at h
  have h1 := h.1
  unfold verifyCompactCert at h1
  dsimp only at h1
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
  dsimp only [certToPairAudit, compactPartnerCert]
  simp only [Bool.and_eq_true, List.length_map]
  exact ⟨⟨h1.1.1.1.1, h1.1.1.1.2⟩, verifyPartnerCertNat_sound _ _ _ _ _ _ h1.1.1.2⟩

private theorem witnessCerts16_all_partner_ok :
    allWitnessPartnerCerts (witnessCerts16.map certToPairAudit) = true := by
  unfold allWitnessPartnerCerts
  rw [List.all_map]
  apply List.all_eq_true.mpr
  intro c hc
  exact partnerCert_of_compact c (List.all_eq_true.mp witnessCerts16_all_valid c hc)

private theorem list_take_map {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).take n = (xs.take n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_take_map f n xs)

private theorem list_drop_map {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).drop n = (xs.drop n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => list_drop_map f n xs

private def certToPairAuditLite (c : CompactWitnessCert) : PairAudit :=
  ⟨c.start, c.len, c.mask, c.cGrav, c.sQm, c.mPartner, c.dimE, c.dimKerF,
   c.u, c.v, c.h, c.t, c.lBDim, c.jointRankQT, c.mComp,
   c.m0, c.r0All, c.d0All, c.r0B, c.d0B, c.r0E, c.d0E,
   true, c.eColFromW.any (· == true), (c.sQm < c.cGrav),
   [], [], c.tSig, ⟨[], [], [], []⟩⟩

private def summarizeWitnessCertsMeta (allCerts : Bool) (cs : List CompactWitnessCert) : HappyWitnessSummary :=
  let allId := cs.all fun c => rowIdOk (certToPairAuditLite c)
  let allSigLen := cs.all fun c => c.tSig.length == c.tRows.length
  let defCs := cs.take 8
  let eqCs := (cs.drop 8).take 6
  let imgCs := cs.drop 14
  let missDom := (defCs.filter fun c => c.sQm + 1 == c.cGrav && c.cGrav - c.dimE == 1).length
  let kerFP := (defCs.filter fun c => c.dimKerF > 0).length
  let sympP := (defCs.filter fun c => c.t > 0 || c.h > 0).length
  let d0E1 := (defCs.filter fun c => c.d0E == 1).length
  let d0A0 := (defCs.filter fun c => c.d0All == 0).length
  let eCols := defCs.all fun c =>
    let r := certToPairAuditLite c
    r.eColNonZero && r.eCollisionVerified
  let eqOk := eqCs.all fun c => rowEqMechOk (certToPairAuditLite c)
  let p0 := listGetD defCs 0 witnessCert01
  let p1 := listGetD defCs 1 witnessCert01
  let q0 := listGetD imgCs 0 witnessCert01
  let q1 := listGetD imgCs 1 witnessCert01
  let d5Cov := imgCs.length == 2 &&
    sameOrbitInvariants (certToPairAuditLite p0) (certToPairAuditLite q0) &&
    sameOrbitInvariants (certToPairAuditLite p1) (certToPairAuditLite q1)
  let e01 := listGetD eqCs 0 witnessCert01
  let e02 := listGetD eqCs 1 witnessCert01
  let e04 := listGetD eqCs 2 witnessCert01
  let e05 := listGetD eqCs 3 witnessCert01
  let d19 := listGetD defCs 2 witnessCert01
  let mCompReps :=
    (e01.mComp == 0 && e01.sQm == 1 && e01.mComp != e01.sQm) &&
    (e02.mComp == 0 && e02.sQm == 2 && e02.mComp != e02.sQm) &&
    (e04.mComp == 3 && e04.sQm == 1 && e04.mComp != e04.sQm) &&
    (e05.mComp == 3 && e05.sQm == 2 && e05.mComp != e05.sQm) &&
    (d19.mComp == 5 && d19.sQm == 4 && d19.mComp != d19.sQm)
  ⟨cs.length, allId, allCerts, allSigLen, defCs.length, missDom, kerFP, sympP,
   d0E1, d0A0, eCols, eqCs.length, eqOk,
   p0.mPartner != p1.mPartner, p0.dimE != p1.dimE, p0.d0B, p1.d0B, d5Cov, mCompReps⟩

private theorem summarizeWitnessAuditsCore_meta (b : Bool) (cs : List CompactWitnessCert)
    (hcs : cs.length = 16) :
    summarizeWitnessAuditsCore b (cs.map certToPairAudit) = summarizeWitnessCertsMeta b cs := by
  have hdlen : (cs.take 8).length = 8 := by simp [List.length_take, hcs]
  have helen : ((cs.drop 8).take 6).length = 6 := by simp [List.length_take, List.length_drop, hcs]
  have hilen : (cs.drop 14).length = 2 := by simp [List.length_drop, hcs]
  have hallSig : ((cs.map certToPairAudit).all fun r => r.tSig.length == r.tRows.length) =
      (cs.all fun c => c.tSig.length == c.tRows.length) := by
    rw [List.all_map]; congr 1; funext c; dsimp only [Function.comp, certToPairAudit]
    rw [List.length_map]
  dsimp only [summarizeWitnessAuditsCore, summarizeWitnessCertsMeta]
  rw [hallSig]
  rw [list_take_map, list_drop_map, list_drop_map, list_take_map]
  rw [List.all_map, List.all_map, List.all_map,
      List.filter_map, List.filter_map, List.filter_map, List.filter_map, List.filter_map,
      List.length_map, List.length_map, List.length_map, List.length_map,
      List.length_map, List.length_map, List.length_map, List.length_map, List.length_map]
  rw [listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit (cs.take 8) 0 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit (cs.take 8) 1 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit (cs.take 8) 2 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit (cs.drop 14) 0 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit (cs.drop 14) 1 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit ((cs.drop 8).take 6) 0 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit ((cs.drop 8).take 6) 1 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit ((cs.drop 8).take 6) 2 (by omega),
      listGetD_map_nat witnessCert01 emptyPairAudit certToPairAudit ((cs.drop 8).take 6) 3 (by omega)]
  dsimp only [Function.comp, rowIdOk, rowEqMechOk, sameOrbitInvariants, certToPairAudit, certToPairAuditLite]
  rfl

private theorem witnessCerts16_summary_core_ok :
    summarizeWitnessAuditsCore true (witnessCerts16.map certToPairAudit) = expectedHappyWitnessSummary := by
  rw [summarizeWitnessAuditsCore_meta true witnessCerts16 rfl]
  decide

theorem happy_witness_summary_eq :
    computeWitnessAudits16.map summarizeWitnessAudits = some expectedHappyWitnessSummary := by
  unfold computeWitnessAudits16
  rw [witnessCerts16_specs_ok, witnessCerts16_all_valid]
  dsimp [Option.map, summarizeWitnessAudits]
  rw [witnessCerts16_all_partner_ok, witnessCerts16_summary_core_ok]

theorem happy_witness_audit_exact :
    ∃ rows, computeWitnessAudits16 = some rows ∧ summarizeWitnessAudits rows = expectedHappyWitnessSummary := by
  have hs := happy_witness_summary_eq
  cases h : computeWitnessAudits16 with
  | none => rw [h] at hs; simp at hs
  | some rows =>
      rw [h] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      exact ⟨rows, rfl, hs⟩

theorem control3_complement_report_disagrees_200_odd_intervals :
    expectedHappyBaselineSummary.oddIntervals = 200 ∧
    expectedHappyBaselineSummary.oddOutsideDeficitUnion = 180 ∧
    expectedHappyWitnessSummary.mCompDisagreeReps = true ∧
    computeHappyBaselineSummary.oddIntervals = 200 ∧
    computeWitnessAudits16.map (fun rs => (summarizeWitnessAudits rs).mCompDisagreeReps) = some true ∧
    (∀ l s : Nat, l % 2 = 1 → l - s ≠ s) := by
  have h1 := congrArg HappyBaselineSummary.oddIntervals happy_baseline_380_410_and_d5_orbits_exact
  have h2 := congrArg (Option.map HappyWitnessSummary.mCompDisagreeReps) happy_witness_summary_eq
  refine ⟨rfl, rfl, rfl, h1, ?_, complement_report_parity_obstruction⟩
  simpa [expectedHappyWitnessSummary] using h2

theorem happy_baseline_380_410_exact :
    expectedHappyBaselineSummary.numIntervals = 380 ∧
    expectedHappyBaselineSummary.totalPairs = 410 ∧
    expectedHappyBaselineSummary.tiedIntervals = 30 ∧
    expectedHappyBaselineSummary.cutHist = [50, 90, 110, 100, 30] ∧
    expectedHappyBaselineSummary.d5DeficitUnionCount = 40 ∧
    expectedHappyBaselineSummary.d5DeficitUnionPairs = 70 ∧
    expectedHappyBaselineSummary.defsByLen = [5, 10, 10, 10, 5] ∧
    expectedHappyBaselineSummary.firstDefSL = some (0, 10) ∧
    expectedHappyBaselineSummary.firstDefLS = some (2, 8) ∧
    computeHappyBaselineSummary.totalPairs = 410 := by
  have htp := congrArg HappyBaselineSummary.totalPairs happy_baseline_380_410_and_d5_orbits_exact
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htp⟩

theorem happy_allIntervals380_mincut_matches_minMasksNoMod :
    allIntervals380.length = 380 ∧
    allIntervals380.all (fun (s, l) => intervalMincut s l == (minMasksNoMod s l).1) = true := by
  have hchk : ∀ (b : Nat),
      ((allIntervalsChunk b).all fun (s, l) => happyCounts s l == aCountsFast s l) = true →
      ((allIntervalsChunk b).all fun (s, l) => intervalMincut s l == (minMasksNoMod s l).1) = true := by
    intro b hc
    apply List.all_eq_true.mpr; intro ⟨s, l⟩ hsl
    exact beq_iff_eq.mpr (intervalMincut_of_counts_eq s l (beq_iff_eq.mp (List.all_eq_true.mp hc (s, l) hsl)))
  have hall : allIntervals380.all (fun (s, l) => intervalMincut s l == (minMasksNoMod s l).1) = true := by
    rw [allIntervals380_eq_chunks, List.all_flatMap]
    simp only [List.all_cons, List.all_nil, Bool.and_true,
      hchk 0 happyCounts_c0_ok, hchk 1 happyCounts_c1_ok, hchk 2 happyCounts_c2_ok,
      hchk 3 happyCounts_c3_ok, hchk 4 happyCounts_c4_ok]
  exact ⟨happy_patch_380_intervals_entropy_vs_mincut.1, hall⟩

theorem happy_d5_orbits_and_covariance_reps :
    expectedHappyBaselineSummary.d5BijectionsOk = true ∧
    expectedHappyBaselineSummary.d5GroupPreserved = true ∧
    expectedHappyBaselineSummary.d5AllOrbitSizesOk = true ∧
    expectedHappyBaselineSummary.d5DeficitOrbitSizes = [10, 10, 5, 10, 5] ∧
    computeHappyBaselineSummary.d5DeficitOrbitSizes = [10, 10, 5, 10, 5] ∧
    computeWitnessAudits16.map (fun rs => (summarizeWitnessAudits rs).d5CovExact) = some true := by
  have ho := congrArg HappyBaselineSummary.d5DeficitOrbitSizes happy_baseline_380_410_and_d5_orbits_exact
  have hc := congrArg (Option.map HappyWitnessSummary.d5CovExact) happy_witness_summary_eq
  refine ⟨rfl, rfl, rfl, rfl, ho, ?_⟩
  simpa [expectedHappyWitnessSummary] using hc

theorem happy_witness_identities_ties_and_mechanisms :
    computeWitnessAudits16.map (fun rs =>
      let s := summarizeWitnessAudits rs
      (s.pairCount, s.allIdentitiesOk, s.allPartnerCertsOk,
       s.defPairsCount, s.missDomainCount, s.kerFPos, s.sympPos,
       s.d0ECount, s.d0All0Count, s.eCollisionsOk,
       s.eqPairsCount, s.eqAllMatch,
       s.tieMPartnerDiff, s.tieDimEDiff, s.pair0106D0B, s.pair01015D0B)) =
      some (16, true, true, 8, 8, 0, 0, 8, 8, true, 6, true, false, false, 1, 0) := by
  have h := congrArg (Option.map fun s =>
    (s.pairCount, s.allIdentitiesOk, s.allPartnerCertsOk,
     s.defPairsCount, s.missDomainCount, s.kerFPos, s.sympPos,
     s.d0ECount, s.d0All0Count, s.eCollisionsOk,
     s.eqPairsCount, s.eqAllMatch,
     s.tieMPartnerDiff, s.tieDimEDiff, s.pair0106D0B, s.pair01015D0B)) happy_witness_summary_eq
  simpa [expectedHappyWitnessSummary] using h

/-- All 16 kernel-audited HaPPY witness pairs (the 8 strict-deficit D_5 orbit-representative
pairs, 6 equality-representative pairs, and 2 D_5-mapped (0, 10) images) inherit exact
`gf2RankB` additivity (`gf2RankB (qRows ++ tRows) = gf2RankB qRows + M_partner`),
`Answers`, and `ReportDescent.fibre_memory_bound` (`2^M_partner ≤ K`) on `Fin (2 ^ 20)`
via their verified `PartnerCert` certificates. -/
theorem happy_witness_pairs_report_descent_bounds :
    match computeWitnessAudits16 with
    | none => False
    | some rows =>
        ∀ r ∈ rows,
          let cert := r.partnerCert
          let memRows := cert.memSel.map (listGetD r.tRows · [])
          cert.memSel.length = r.mPartner ∧
          gf2RankB (r.qRows ++ r.tRows) = gf2RankB r.qRows + r.mPartner ∧
          Answers
            (fun x : Fin (2 ^ 20) => evalRowsB r.qRows (natToBools 20 x.val))
            (fun x : Fin (2 ^ 20) => ⟨evalRowsB memRows (natToBools 20 x.val), evalRowsB_lt memRows (natToBools 20 x.val)⟩)
            (fun x : Fin (2 ^ 20) => Int.ofNat (boolsToNat (xorB (r.tRows.map (dotB · (natToBools 20 x.val))) r.tSig))) ∧
          (∀ K (mem' : Fin (2 ^ 20) → Fin K),
            Answers
              (fun x : Fin (2 ^ 20) => evalRowsB r.qRows (natToBools 20 x.val))
              mem'
              (fun x : Fin (2 ^ 20) => Int.ofNat (boolsToNat (xorB (r.tRows.map (dotB · (natToBools 20 x.val))) r.tSig))) →
            2 ^ r.mPartner ≤ K) := by
  have hfull := happy_witness_summary_eq
  cases hrows : computeWitnessAudits16 with
  | none =>
      rw [hrows] at hfull
      simp at hfull
  | some rows =>
      rw [hrows] at hfull
      simp only [Option.map_some, Option.some.injEq] at hfull
      have hcerts : allWitnessPartnerCerts rows = true := by
        simpa [summarizeWitnessAudits, summarizeWitnessAuditsCore, expectedHappyWitnessSummary] using
          congrArg HappyWitnessSummary.allPartnerCertsOk hfull
      intro r hr
      unfold allWitnessPartnerCerts at hcerts
      have hrOk := List.all_eq_true.mp hcerts r hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hrOk
      rcases hrOk with ⟨⟨hsig, hlen⟩, hver⟩
      have hrank := partnerCert_gf2RankB_additivity 20 r.qRows r.tRows _ hver
      rw [hlen] at hrank
      refine ⟨hlen, hrank, partnerCert_sound_answers 20 r.qRows r.tRows r.tSig _ hver, ?_⟩
      intro K mem' hans
      rw [← hlen]
      exact partnerCert_sound_lower_bound 20 r.qRows r.tRows r.tSig hsig _ hver K mem' hans
/-! ### Strict Cohomology Gate (`d_1 d_0 = 0`, `d_1 z = 0`, `w d_0 = 0`, `w . z = 1`) -/

structure CochainComplexF2 where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  d0 : List (List Bool)
  d1 : List (List Bool)
  deriving DecidableEq

def applyF2Mat (mat : List (List Bool)) (x : List Bool) : List Bool :=
  mat.map (dotB · x)

def checkComplexShapes (sys : CochainComplexF2) : Bool :=
  sys.d0.length == sys.n1 &&
  sys.d0.all (·.length == sys.n0) &&
  sys.d1.length == sys.n2 &&
  sys.d1.all (·.length == sys.n1)

def checkCohomologyWitness (sys : CochainComplexF2) (z w : List Bool) : Bool :=
  let shapesOk := checkComplexShapes sys
  let d1d0Zero := (List.range sys.n0).all fun b =>
    !(applyF2Mat sys.d1 (applyF2Mat sys.d0 (unitBoolVec sys.n0 b))).any (· == true)
  let d1zZero := !(applyF2Mat sys.d1 z).any (· == true)
  let wd0Zero := (List.range sys.n0).all fun b =>
    !dotB w (applyF2Mat sys.d0 (unitBoolVec sys.n0 b))
  let wzOne := dotB w z
  shapesOk && z.length == sys.n1 && w.length == sys.n1 && d1d0Zero && d1zZero && wd0Zero && wzOne

theorem checkCohomologyWitness_shapes_sound (sys : CochainComplexF2) (z w : List Bool)
    (h : checkCohomologyWitness sys z w = true) :
    sys.d0.length = sys.n1 ∧
    (∀ row ∈ sys.d0, row.length = sys.n0) ∧
    sys.d1.length = sys.n2 ∧
    (∀ row ∈ sys.d1, row.length = sys.n1) ∧
    z.length = sys.n1 ∧ w.length = sys.n1 := by
  dsimp only [checkCohomologyWitness, checkComplexShapes] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0l, hd0r⟩, hd1l⟩, hd1r⟩, hzl⟩, hwl⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hd0l,
    fun row hrow => beq_iff_eq.mp (List.all_eq_true.mp hd0r row hrow),
    hd1l,
    fun row hrow => beq_iff_eq.mp (List.all_eq_true.mp hd1r row hrow),
    hzl, hwl⟩

def malformedCohomologyComplex : CochainComplexF2 :=
  ⟨1, 2, 1,
   [ [true], [false], [true] ],
   [ [true, false, true] ]⟩

theorem malformed_cohomology_dim_rejected :
    checkComplexShapes malformedCohomologyComplex = false ∧
    checkCohomologyWitness malformedCohomologyComplex [false, true] [false, true] = false := by
  decide

def star6Complex : CochainComplexF2 :=
  ⟨6, 5, 0,
   [ [true,  true,  false, false, false, false],
     [true,  false, true,  false, false, false],
     [true,  false, false, true,  false, false],
     [true,  false, false, false, true,  false],
     [true,  false, false, false, false, true] ],
   []⟩

def c3Complex : CochainComplexF2 :=
  ⟨3, 3, 0,
   [ [true, true, false],
     [false, true, true],
     [true, false, true] ],
   []⟩

def twoLoopOneFace : CochainComplexF2 :=
  ⟨4, 5, 1,
   [ [true,  true,  false, false],
     [false, true,  true,  false],
     [true,  false, true,  false],
     [false, false, true,  true],
     [true,  false, false, true] ],
   [ [true, true, true, false, false] ]⟩

private theorem allBoolVecs_length : ∀ (n : Nat) (v : List Bool), v ∈ allBoolVecs n → v.length = n
  | 0, _, h => by simp [allBoolVecs] at h; rw [h]; rfl
  | n + 1, _, h => by
      dsimp only [allBoolVecs] at h
      rw [List.mem_append] at h
      rcases h with h | h <;> (rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩; simp [allBoolVecs_length n u hu])

private theorem dotB_false5 : ∀ (z : List Bool), dotB [false, false, false, false, false] z = false
  | [] => rfl
  | _ :: [] => rfl
  | _ :: _ :: [] => rfl
  | _ :: _ :: _ :: [] => rfl
  | _ :: _ :: _ :: _ :: [] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem star6_d0_section (z : List Bool) (hz : z.length = 5) :
    applyF2Mat star6Complex.d0 (false :: z) = z := by
  rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | ⟨z4, _ | rest⟩⟩⟩⟩⟩ <;> simp at hz
  cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;> rfl

private theorem star6_no_witness (z w : List Bool)
    (_hz : z ∈ allBoolVecs 5) (hw : w ∈ allBoolVecs 5) :
    (!checkCohomologyWitness star6Complex z w) = true := by
  have hwl : w.length = 5 := allBoolVecs_length 5 w hw
  cases hchk : checkCohomologyWitness star6Complex z w
  · rfl
  · exfalso
    dsimp only [checkCohomologyWitness] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hwd : (List.range 6).all (fun b => !dotB w (applyF2Mat star6Complex.d0 (unitBoolVec 6 b))) = true := hchk.1.2
    have hwz : dotB w z = true := hchk.2
    have h1 := List.all_eq_true.mp hwd 1 (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp hwd 2 (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp hwd 3 (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp hwd 4 (List.mem_range.mpr (by omega))
    have h5 := List.all_eq_true.mp hwd 5 (List.mem_range.mpr (by omega))
    rcases w with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;> simp at hwl
    have hv1 : applyF2Mat star6Complex.d0 (unitBoolVec 6 1) = [true, false, false, false, false] := rfl
    have hv2 : applyF2Mat star6Complex.d0 (unitBoolVec 6 2) = [false, true, false, false, false] := rfl
    have hv3 : applyF2Mat star6Complex.d0 (unitBoolVec 6 3) = [false, false, true, false, false] := rfl
    have hv4 : applyF2Mat star6Complex.d0 (unitBoolVec 6 4) = [false, false, false, true, false] := rfl
    have hv5 : applyF2Mat star6Complex.d0 (unitBoolVec 6 5) = [false, false, false, false, true] := rfl
    rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3; rw [hv4] at h4; rw [hv5] at h5
    simp only [dotB, Bool.and_false, Bool.xor_false, Bool.false_xor] at h1 h2 h3 h4 h5
    have hw0 : w0 = false := by cases w0 <;> first | rfl | cases h1
    have hw1 : w1 = false := by cases w1 <;> first | rfl | cases h2
    have hw2 : w2 = false := by cases w2 <;> first | rfl | cases h3
    have hw3 : w3 = false := by cases w3 <;> first | rfl | cases h4
    have hw4 : w4 = false := by cases w4 <;> first | rfl | cases h5
    rw [hw0, hw1, hw2, hw3, hw4, dotB_false5] at hwz
    cases hwz

theorem cohomology_gate_star6_trivial_vs_c3_witness :
    ((allBoolVecs 5).all fun z => (allBoolVecs 6).any fun x => applyF2Mat star6Complex.d0 x == z) = true ∧
    ((allBoolVecs 5).all fun z => (allBoolVecs 5).all fun w => !checkCohomologyWitness star6Complex z w) = true ∧
    checkCohomologyWitness c3Complex [true, false, false] [true, true, true] = true ∧
    checkCohomologyWitness twoLoopOneFace [false, false, false, true, false] [false, false, true, true, true] = true := by
  have hsurj : ((allBoolVecs 5).all fun z => (allBoolVecs 6).any fun x => applyF2Mat star6Complex.d0 x == z) = true := by
    apply List.all_eq_true.mpr; intro z hz
    apply List.any_eq_true.mpr
    refine ⟨false :: z, ?_, beq_iff_eq.mpr (star6_d0_section z (allBoolVecs_length 5 z hz))⟩
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨z, hz, rfl⟩))
  have htriv : ((allBoolVecs 5).all fun z => (allBoolVecs 5).all fun w => !checkCohomologyWitness star6Complex z w) = true := by
    apply List.all_eq_true.mpr; intro z hz
    apply List.all_eq_true.mpr; intro w hw
    exact star6_no_witness z w hz hw
  exact ⟨hsurj, htriv, by decide, by decide⟩

def badReflOffByOne (s len : Nat) : Nat × Nat :=
  ((19 - s) % 20, len)

theorem bad_reflection_off_by_one_breaks_deficit :
    let (sGood, lGood) := d5MapInterval 0 true 2 8
    let (sBad, lBad) := badReflOffByOne 2 8
    (sGood, lGood) = (10, 8) ∧
    (sBad, lBad) = (17, 8) ∧
    intervalEntropy 2 8 + 1 = intervalMincut 2 8 ∧
    intervalEntropy sGood lGood + 1 = intervalMincut sGood lGood ∧
    intervalEntropy sBad lBad = intervalMincut sBad lBad := by
  decide

/-! ### Core Port of `TFQM@8938928218:lean4/AdsHappyToyNotDualityGap.lean` & Gate 0 Link (`Q`) -/

def tfqmStabilizerRenyi (_n : Q) : Q :=
  (1 : Q)

def tfqmCftRenyi (n : Q) : Q :=
  ((1 : Q) + (1 : Q) / n) / (2 : Q)

def tfqmRenyiDefect (n S1 : Q) : Q :=
  tfqmStabilizerRenyi n * S1 - tfqmCftRenyi n * S1

private theorem q_lit_lt (a b : Nat) (h : RawRat.lt (RawRat.ofInt (Int.ofNat a)) (RawRat.ofInt (Int.ofNat b))) :
    (OfNat.ofNat a : Q) < (OfNat.ofNat b : Q) := by
  simp only [Q.mk_ofNat]
  exact (Q.mk_lt _ _).mpr h

theorem tfqm_renyi_defect_formula (n S1 : Q) (hn : n ≠ 0) :
    tfqmRenyiDefect n S1 = ((n - 1) / ((2 : Q) * n)) * S1 := by
  dsimp [tfqmRenyiDefect, tfqmStabilizerRenyi, tfqmCftRenyi]
  have h2pos : (0 : Q) < (2 : Q) := q_lit_lt 0 2 (by decide)
  have h2 : (2 : Q) ≠ 0 := Q.ne_of_gt h2pos
  calc
    (1 : Q) * S1 - ((1 : Q) + (1 : Q) / n) / (2 : Q) * S1
        = ((1 : Q) - ((1 : Q) + (1 : Q) / n) / (2 : Q)) * S1 := by rat_ring
    _ = ((n - 1) / ((2 : Q) * n)) * S1 := by
        congr 1
        rw [Q.div_def, Q.div_def, Q.div_def, Q.inv_mul_rev]
        have hc : n * n⁻¹ = 1 := Q.mul_inv_cancel n hn
        have hc2 : (2 : Q) * (2 : Q)⁻¹ = 1 := Q.mul_inv_cancel 2 h2
        have hstep :
            (1 : Q) - (1 + 1 * n⁻¹) * (2 : Q)⁻¹ =
              (1 : Q) * (n * n⁻¹) * ((2 : Q) * (2 : Q)⁻¹) -
                (1 * (n * n⁻¹) + 1 * n⁻¹) * (2 : Q)⁻¹ := by
          rw [hc, hc2]
          rat_ring
        rw [hstep]
        rat_ring

private theorem q_sub_pos {a b : Q} (h : a < b) : (0 : Q) < b - a := by
  induction a using Quotient.ind with
  | _ ra =>
    induction b using Quotient.ind with
    | _ rb =>
      simp only [Q.mk_sub, Q.mk_ofNat, Q.mk_lt] at h ⊢
      dsimp [RawRat.lt, RawRat.sub, RawRat.ofInt] at h ⊢
      simp only [Int.zero_mul, Int.mul_one]
      exact Int.sub_pos.mpr h

private theorem q_pos_of_gt_one {n : Q} (hn : (1 : Q) < n) : (0 : Q) < n := by
  induction n using Quotient.ind with
  | _ rn =>
    simp only [Q.mk_ofNat, Q.mk_lt] at hn ⊢
    dsimp [RawRat.lt, RawRat.ofInt] at hn ⊢
    simp only [Int.one_mul, Int.mul_one, Int.zero_mul] at hn ⊢
    exact Int.lt_trans rn.den_pos hn

theorem tfqm_renyi_defect_pos_of_gt_one (n S1 : Q) (hn : (1 : Q) < n) (hS : (0 : Q) < S1) :
    (0 : Q) < tfqmRenyiDefect n S1 := by
  have h0n : (0 : Q) < n := q_pos_of_gt_one hn
  have hne : n ≠ 0 := Q.ne_of_gt h0n
  rw [tfqm_renyi_defect_formula n S1 hne]
  have hnum : (0 : Q) < n - 1 := q_sub_pos hn
  have h2pos : (0 : Q) < (2 : Q) := q_lit_lt 0 2 (by decide)
  have hden : (0 : Q) < (2 : Q) * n := Q.mul_pos h2pos h0n
  have hdiv : (0 : Q) < (n - 1) / ((2 : Q) * n) := by
    rw [Q.div_def]
    exact Q.mul_pos hnum ((Q.inv_pos).mpr hden)
  exact Q.mul_pos hdiv hS

theorem tfqm_exact_renyi_defects_one_fourth_one_third_three_eighths :
    tfqmRenyiDefect (2 : Q) (1 : Q) = (1 : Q) / 4 ∧
    tfqmRenyiDefect (3 : Q) (1 : Q) = (1 : Q) / 3 ∧
    tfqmRenyiDefect (4 : Q) (1 : Q) = (3 : Q) / 8 ∧
    (0 : Q) < tfqmRenyiDefect (2 : Q) (1 : Q) ∧
    (0 : Q) < tfqmRenyiDefect (3 : Q) (2 : Q) := by
  have h1 : tfqmRenyiDefect (2 : Q) (1 : Q) = (1 : Q) / 4 := by decide
  have h2 : tfqmRenyiDefect (3 : Q) (1 : Q) = (1 : Q) / 3 := by decide
  have h3 : tfqmRenyiDefect (4 : Q) (1 : Q) = (3 : Q) / 8 := by decide
  have p1 : (0 : Q) < tfqmRenyiDefect (2 : Q) (1 : Q) :=
    tfqm_renyi_defect_pos_of_gt_one 2 1 (q_lit_lt 1 2 (by decide)) (q_lit_lt 0 1 (by decide))
  have p2 : (0 : Q) < tfqmRenyiDefect (3 : Q) (2 : Q) :=
    tfqm_renyi_defect_pos_of_gt_one 3 2 (q_lit_lt 1 3 (by decide)) (q_lit_lt 0 2 (by decide))
  exact ⟨h1, h2, h3, p1, p2⟩

def codeOrthogonalCodim (nBulk nBdry : Nat) : Nat :=
  2 ^ nBdry - 2 ^ nBulk

theorem tfqm_code_orthogonal_codimensions :
    codeOrthogonalCodim 1 5 = 30 ∧
    codeOrthogonalCodim 6 20 = 1048512 ∧
    codeOrthogonalCodim 11 25 = 33552384 := by
  decide

/-- Disconnected two-interval mutual information witnesses using `canonicalSignedGens20`. -/
def subsetEntropyFast (sub : List Nat) : Nat :=
  let k := sub.length
  let rows := canGensNat20.map fun (gx, gz, _) =>
    let (rx, rz) := sub.foldl (fun (ax, az) q =>
      ((ax <<< 1) ||| ((gx >>> q) &&& 1), (az <<< 1) ||| ((gz >>> q) &&& 1))) (0, 0)
    (rx <<< k) ||| rz
  gf2RankNat rows - k

theorem happy_disconnected_mutual_information_witnesses :
    let sA1 := subsetEntropyFast [0, 1]
    let sA2 := subsetEntropyFast [2, 3]
    let sU12 := subsetEntropyFast [0, 1, 2, 3]
    let sB2 := subsetEntropyFast [8, 9]
    let sUB2 := subsetEntropyFast [0, 1, 8, 9]
    sA1 = 2 ∧ sA2 = 2 ∧ sU12 = 1 ∧ sA1 + sA2 - sU12 = 3 ∧
    sB2 = 2 ∧ sUB2 = 4 ∧ sA1 + sB2 - sUB2 = 0 := by
  decide

/-- Gate 0 (`DER-15009`) Regge-to-cut correspondence link over `Q`: `heron16BySq` on flat
equilateral `(1, 1, 1)` vs curved `(1, 1, 2)` hex-star sectors (squared link lengths). -/
def heron16BySq (s1 s2 s3 : Q) : Q :=
  2 * (s1 * s2 + s2 * s3 + s3 * s1) - (s1 * s1 + s2 * s2 + s3 * s3)

def flatHexStarReggeSq : Q :=
  (heron16BySq 1 1 1 / 16) * 6

def curvedRightHexStarReggeSq : Q :=
  (heron16BySq 1 1 2 / 16) * 6

theorem gate0_regge_to_cut_scope_separation :
    flatHexStarReggeSq = (9 : Q) / 8 ∧
    curvedRightHexStarReggeSq = (3 : Q) / 2 ∧
    (0 : Q) < curvedRightHexStarReggeSq - flatHexStarReggeSq := by
  have hf : flatHexStarReggeSq = (9 : Q) / 8 := by decide
  have hc : curvedRightHexStarReggeSq = (3 : Q) / 2 := by decide
  have hlt : (0 : Q) < curvedRightHexStarReggeSq - flatHexStarReggeSq := by
    rw [hf, hc]
    decide
  exact ⟨hf, hc, hlt⟩

end BlackHoles.HappyThreeReadings
