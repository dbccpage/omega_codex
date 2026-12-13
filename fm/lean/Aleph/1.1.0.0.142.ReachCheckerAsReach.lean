import Computation.Rewriting
import Computation.ReachCertificate

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ReachCheckerAsReach.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# ReachCheckerAsReach: Finite Codex Rewrite System Checking Reach Certificates as Reach (DER-14901)

First derived slice toward `IMG-10` on `R7` (`holds_on: ["S0_lean_core_host"]`).

Constructs an explicit finite rewrite rule system `checkerRules : List (List Mark × List Mark)`
over a finite alphabet `Mark`, together with a tape encoding `encodeCheckerWord RL s t c` and
distinct irreducible terminal marks `acceptMark` and `refuseMark`, such that checking any
`DER-702`/`DER-703` reachability certificate `ReachCertificate.check RL s t c` IS ITSELF a
`Reach (inRules checkerRules)` judgement:
1. **Single-active-mark determinism (`step_deterministic_of_active_le_one`, `reach_unique_nf`):**
   Every rule LHS in `checkerRules` has length `2` with one active mark (strictly right-looking
   or strictly left-looking, never both) and one passive mark, distinct LHS patterns, and at most
   one active mark on the RHS (`0` only at terminal acceptance/refusal). Both `[acceptMark]` and
   `[refuseMark]` are irreducible, yielding unique normal forms for `activeCount w ≤ 1`.
2. **Unary prefix-free `encodeNat` and concatenative prefix-decomposition for `encodeWord`:**
   `encodeNat n := replicate n .u ++ [.wSep]` is prefix-free; `encodeWord (a ++ b) = encodeWord a ++ encodeWord b`
   satisfies `encodeWord w = encodeWord l ++ rest ↔ ∃ v, w = l ++ v ∧ rest = encodeWord v`.
3. **Bidirectional completeness and soundness (`checker_accept_of_check_true`,
   `checker_refuse_of_check_false`, `reach_accept_implies_check_true`, `reachChecker_iff_check`,
   `exists_reachChecker_iff_reach`):**
   - `Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [acceptMark] ↔ ReachCertificate.check RL s t c = true`
   - `(∃ c, Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [acceptMark]) ↔ Reach (inRules RL) s t`
4. **Executable fixtures (`stage10_reach_checker_fixtures`):**
   Kernel-decided `detRun` replays establishing `swapRules` `[1, 2, 2] → [2, 2, 1]` with
   `[(0, 0), (0, 1)]` reaches `[acceptMark]` (and not `[refuseMark]`), while isolated wrong rule
   index `(1, 0)`, isolated wrong offset `(0, 1)` on `[1, 2, 2] → [1, 2, 2]`, wrong target
   `[2, 1, 2]`, truncated mid-rule-index, and truncated mid-move reach `[refuseMark]` (and not
   `[acceptMark]`), plus empty-LHS offset clamping `k ≥ w.length`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ReachCheckerAsReach

open OmegaCodex.Computation.Rewriting
open OmegaCodex.Computation.ReachCertificate

/-! ## 1. Finite Mark Alphabet and Polarity Classification -/

/-- Finite mark alphabet for the single-active-head reach-certificate checker. -/
inductive Mark where
  -- Passive data, rule, cursor, boundary, and terminal marks
  | u
  | wSep
  | uMark
  | wSepMark
  | rMid
  | rEnd
  | curW
  | curR
  | bL
  | bTW
  | bWR
  | bRC
  | bR
  | acceptMark
  | refuseMark
  -- Right-looking active head states (`[a, x]`)
  | hStep
  | hIdx
  | hStepRule
  | hBackToStep
  | hCheckR
  | hBackToK
  | hReadK
  | hStepW
  | hMatchReadL
  | hChkWU
  | hChkWS
  | hToRMatch
  | hCopyReadR
  | hToRCopy
  | hSkipToMid
  | hToStep
  | hCmpBack
  | wipeAccR
  | wipeRefR
  -- Left-looking active head states (`[x, a]`)
  | hAdvR
  | hSeekR
  | hAdvW
  | hStartMatch
  | hMatchCarryU
  | hMatchCarryS
  | hCopyCarryU
  | hCopyCarryS
  | hUnmarkR
  | hResetR
  | hResetW
  | hPullW
  | hDone
  | hEraseRules
  | hFindCurW
  | hCmpEndU
  | hCmpCheckTU
  | hCmpEndS
  | hCmpCheckTS
  | hCmpEmpty
  | hCheckTEmpty
  | wipeAccL
  | wipeRefL
  deriving DecidableEq, Repr

/-- Strictly right-looking active marks. -/
def isRightActive : Mark → Bool
  | .hStep | .hIdx | .hStepRule | .hBackToStep | .hCheckR | .hBackToK | .hReadK | .hStepW
  | .hMatchReadL | .hChkWU | .hChkWS | .hToRMatch | .hCopyReadR | .hToRCopy
  | .hSkipToMid | .hToStep | .hCmpBack | .wipeAccR | .wipeRefR => true
  | _ => false

/-- Strictly left-looking active marks. -/
def isLeftActive : Mark → Bool
  | .hAdvR | .hSeekR | .hAdvW | .hStartMatch | .hMatchCarryU | .hMatchCarryS
  | .hCopyCarryU | .hCopyCarryS | .hUnmarkR | .hResetR | .hResetW | .hPullW
  | .hDone | .hEraseRules | .hFindCurW | .hCmpEndU | .hCmpCheckTU
  | .hCmpEndS | .hCmpCheckTS | .hCmpEmpty | .hCheckTEmpty | .wipeAccL | .wipeRefL => true
  | _ => false

/-- Active head predicate (disjoint union of right-active and left-active marks). -/
def isActive (m : Mark) : Bool :=
  isRightActive m || isLeftActive m

/-- Number of active marks occurring in a word. -/
def activeCount (w : List Mark) : Nat :=
  (w.filter isActive).length

/-- All passive marks of the finite alphabet. -/
def allPassiveMarks : List Mark :=
  [ .u, .wSep, .uMark, .wSepMark, .rMid, .rEnd
  , .curW, .curR, .bL, .bTW, .bWR, .bRC, .bR
  , .acceptMark, .refuseMark ]

/-- All active marks (19 right-active + 23 left-active). -/
def allActiveMarks : List Mark :=
  [ .hStep, .hIdx, .hStepRule, .hBackToStep, .hCheckR, .hBackToK, .hReadK, .hStepW
  , .hMatchReadL, .hChkWU, .hChkWS, .hToRMatch, .hCopyReadR, .hToRCopy
  , .hSkipToMid, .hToStep, .hCmpBack, .wipeAccR, .wipeRefR
  , .hAdvR, .hSeekR, .hAdvW, .hStartMatch, .hMatchCarryU, .hMatchCarryS
  , .hCopyCarryU, .hCopyCarryS, .hUnmarkR, .hResetR, .hResetW, .hPullW
  , .hDone, .hEraseRules, .hFindCurW, .hCmpEndU, .hCmpCheckTU
  , .hCmpEndS, .hCmpCheckTS, .hCmpEmpty, .hCheckTEmpty, .wipeAccL, .wipeRefL ]

/-- Passive marks that may sit strictly between `bL` and `bR`. -/
def isInnerPassive : Mark → Bool
  | .u | .wSep | .uMark | .wSepMark | .rMid | .rEnd
  | .curW | .curR | .bTW | .bWR | .bRC => true
  | _ => false

/-- Passive unary data marks `{.u, .wSep}`. -/
def isDataMark : Mark → Bool
  | .u | .wSep => true
  | _ => false

/-- Marked data marks `{.uMark, .wSepMark}`. -/
def isMarkedData : Mark → Bool
  | .uMark | .wSepMark => true
  | _ => false

/-- Passive marks appearing inside encoded rule tapes. -/
def isRuleMark : Mark → Bool
  | .u | .wSep | .rMid | .rEnd => true
  | _ => false

/-- Mark a data symbol during prefix matching or replacement copying. -/
def markData : Mark → Mark
  | .u => .uMark
  | .wSep => .wSepMark
  | m => m

/-- Unmark a temporary marked data symbol back to `{.u, .wSep}`. -/
def unmarkData : Mark → Mark
  | .uMark => .u
  | .wSepMark => .wSep
  | m => m

/-! ## 2. Tape Encoding for `(RL, s, t, c)` -/

/-- Prefix-free unary encoding of a natural number over `{.u, .wSep}`. -/
def encodeNat (n : Nat) : List Mark :=
  List.replicate n .u ++ [.wSep]

/-- Concatenative unary encoding of a `Word := List Nat`. -/
def encodeWord (w : Word) : List Mark :=
  w.flatMap encodeNat

/-- Encoding of one rewrite rule `(l, r)` delimited by `.rMid` and `.rEnd`. -/
def encodeRule (p : Word × Word) : List Mark :=
  encodeWord p.1 ++ [.rMid] ++ encodeWord p.2 ++ [.rEnd]

/-- Encoding of a rule list `RL`. -/
def encodeRules (RL : Rules) : List Mark :=
  RL.flatMap encodeRule

/-- Encoding of one certificate move `(i, k)`. -/
def encodeMove (m : Move) : List Mark :=
  encodeNat m.1 ++ encodeNat m.2

/-- Encoding of a certificate move list `c`. -/
def encodeCert (c : List Move) : List Mark :=
  c.flatMap encodeMove

/-- Full initial tape encoding `(RL, s, t, c)` with single active mark `.hStep`. -/
def encodeCheckerWord (RL : Rules) (s t : Word) (c : List Move) : List Mark :=
  [.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord s ++
    [.bWR, .curR] ++ encodeRules RL ++ [.bRC, .hStep] ++ encodeCert c ++ [.bR]

/-! ## 3. Explicit Finite Rewrite Rule Table `checkerRules` (Grouped by Active Head) -/

def passPairs (a : Mark) (xs : List Mark) : List (Mark × List Mark) :=
  xs.map (fun x => (x, [x, a]))

def passLeftPairs (a : Mark) (xs : List Mark) : List (Mark × List Mark) :=
  xs.map (fun x => (x, [a, x]))

def refuseExceptPairs (allowed : List Mark) : List (Mark × List Mark) :=
  (allPassiveMarks.filter (fun x => !allowed.contains x)).map (fun x => (x, [x, .wipeRefR]))

def wipeRightPairs (a nextL : Mark) : List (Mark × List Mark) :=
  allPassiveMarks.map (fun x => if x == .bR then (x, [nextL]) else (x, [a]))

def wipeLeftPairs (a term : Mark) : List (Mark × List Mark) :=
  allPassiveMarks.map (fun x => if x == .bL then (x, [term]) else (x, [a]))

/-- Partner-and-RHS transitions indexed by each active head `a`. -/
def rulesFor : Mark → List (Mark × List Mark)
  -- Phase 0
  | .hStep =>
      [(.u, [.hAdvR]), (.wSep, [.hSeekR]), (.bR, [.hDone, .bR])] ++
        refuseExceptPairs [.u, .wSep, .bR]
  | .hIdx =>
      [(.u, [.hAdvR]), (.wSep, [.hSeekR]), (.bR, [.wipeRefL])] ++
        refuseExceptPairs [.u, .wSep, .bR]
  | .hAdvR => passLeftPairs .hAdvR [.u, .wSep, .rMid, .rEnd, .bRC] ++ [(.curR, [.hStepRule])]
  | .hStepRule =>
      passPairs .hStepRule [.u, .wSep, .rMid] ++
        [(.rEnd, [.rEnd, .curR, .hBackToStep]), (.bRC, [.bRC, .wipeRefR])]
  | .hBackToStep =>
      passPairs .hBackToStep [.u, .wSep, .rMid, .rEnd] ++ [(.bRC, [.bRC, .hIdx])]
  | .hSeekR =>
      passLeftPairs .hSeekR [.u, .wSep, .rMid, .rEnd, .bRC] ++ [(.curR, [.curR, .hCheckR])]
  | .hCheckR =>
      [ (.u, [.u, .hBackToK]), (.wSep, [.wSep, .hBackToK]), (.rMid, [.rMid, .hBackToK])
      , (.rEnd, [.rEnd, .wipeRefR]), (.bRC, [.bRC, .wipeRefR]) ]
  | .hBackToK =>
      passPairs .hBackToK [.u, .wSep, .bWR, .curR, .rMid, .rEnd] ++ [(.bRC, [.bRC, .hReadK])]
  -- Phase 1
  | .hReadK =>
      [(.u, [.hAdvW]), (.wSep, [.hStartMatch]), (.bR, [.wipeRefL])] ++
        refuseExceptPairs [.u, .wSep, .bR]
  | .hAdvW =>
      passLeftPairs .hAdvW [.u, .wSep, .rMid, .rEnd, .curR, .bWR, .bRC] ++ [(.curW, [.hStepW])]
  | .hStepW =>
      passPairs .hStepW [.u] ++
        [(.wSep, [.wSep, .curW, .hBackToK]), (.bWR, [.curW, .bWR, .hBackToK])]
  -- Phase 2
  | .hStartMatch =>
      passLeftPairs .hStartMatch [.u, .wSep, .rMid, .rEnd, .bRC] ++ [(.curR, [.curR, .hMatchReadL])]
  | .hMatchReadL =>
      passPairs .hMatchReadL [.uMark, .wSepMark] ++
        [(.u, [.hMatchCarryU, .uMark]), (.wSep, [.hMatchCarryS, .wSepMark]), (.rMid, [.rMid, .hCopyReadR])]
  | .hMatchCarryU =>
      passLeftPairs .hMatchCarryU [.uMark, .wSepMark, .curR, .u, .wSep, .rMid, .rEnd, .bWR] ++
        [(.curW, [.curW, .hChkWU])]
  | .hMatchCarryS =>
      passLeftPairs .hMatchCarryS [.uMark, .wSepMark, .curR, .u, .wSep, .rMid, .rEnd, .bWR] ++
        [(.curW, [.curW, .hChkWS])]
  | .hChkWU => [(.u, [.hToRMatch]), (.wSep, [.wSep, .wipeRefR]), (.bWR, [.bWR, .wipeRefR])]
  | .hChkWS => [(.wSep, [.hToRMatch]), (.u, [.u, .wipeRefR]), (.bWR, [.bWR, .wipeRefR])]
  | .hToRMatch =>
      passPairs .hToRMatch [.u, .wSep, .bWR, .rMid, .rEnd] ++ [(.curR, [.curR, .hMatchReadL])]
  | .hCopyReadR =>
      passPairs .hCopyReadR [.uMark, .wSepMark] ++
        [(.u, [.hCopyCarryU, .uMark]), (.wSep, [.hCopyCarryS, .wSepMark]), (.rEnd, [.hUnmarkR, .rEnd])]
  | .hCopyCarryU =>
      passLeftPairs .hCopyCarryU [.uMark, .wSepMark, .rMid, .curR, .u, .wSep, .rEnd, .bWR] ++
        [(.curW, [.u, .curW, .hToRCopy])]
  | .hCopyCarryS =>
      passLeftPairs .hCopyCarryS [.uMark, .wSepMark, .rMid, .curR, .u, .wSep, .rEnd, .bWR] ++
        [(.curW, [.wSep, .curW, .hToRCopy])]
  | .hToRCopy =>
      passPairs .hToRCopy [.u, .wSep, .bWR, .rMid, .rEnd] ++ [(.curR, [.curR, .hSkipToMid])]
  | .hSkipToMid =>
      passPairs .hSkipToMid [.uMark, .wSepMark] ++ [(.rMid, [.rMid, .hCopyReadR])]
  | .hUnmarkR =>
      [ (.uMark, [.hUnmarkR, .u]), (.wSepMark, [.hUnmarkR, .wSep])
      , (.rMid, [.hUnmarkR, .rMid]), (.curR, [.hResetR]) ]
  | .hResetR =>
      passLeftPairs .hResetR [.u, .wSep, .rMid, .rEnd] ++ [(.bWR, [.hResetW, .bWR, .curR])]
  | .hResetW => passLeftPairs .hResetW [.u, .wSep] ++ [(.curW, [.hPullW])]
  | .hPullW => passLeftPairs .hPullW [.u, .wSep] ++ [(.bTW, [.bTW, .curW, .hToStep])]
  | .hToStep =>
      passPairs .hToStep [.u, .wSep, .bWR, .curR, .rMid, .rEnd] ++ [(.bRC, [.bRC, .hStep])]
  -- Phase 3
  | .hDone => [(.bRC, [.hEraseRules])]
  | .hEraseRules =>
      [ (.u, [.hEraseRules]), (.wSep, [.hEraseRules]), (.rMid, [.hEraseRules])
      , (.rEnd, [.hEraseRules]), (.curR, [.hEraseRules]), (.bWR, [.hFindCurW]) ]
  | .hFindCurW => [(.u, [.hCmpEndU]), (.wSep, [.hCmpEndS]), (.curW, [.hCmpEmpty])]
  | .hCmpEndU => passLeftPairs .hCmpEndU [.u, .wSep, .curW] ++ [(.bTW, [.hCmpCheckTU, .bTW])]
  | .hCmpCheckTU => [(.u, [.hCmpBack]), (.wSep, [.wSep, .wipeRefR]), (.bL, [.bL, .wipeRefR])]
  | .hCmpEndS => passLeftPairs .hCmpEndS [.u, .wSep, .curW] ++ [(.bTW, [.hCmpCheckTS, .bTW])]
  | .hCmpCheckTS => [(.wSep, [.hCmpBack]), (.u, [.u, .wipeRefR]), (.bL, [.bL, .wipeRefR])]
  | .hCmpEmpty => [(.bTW, [.hCheckTEmpty])]
  | .hCheckTEmpty => [(.bL, [.bL, .wipeAccR]), (.u, [.u, .wipeRefR]), (.wSep, [.wSep, .wipeRefR])]
  | .hCmpBack => passPairs .hCmpBack [.bTW, .curW, .u, .wSep] ++ [(.bR, [.hFindCurW, .bR])]
  -- Phase 4
  | .wipeAccR => wipeRightPairs .wipeAccR .wipeAccL
  | .wipeAccL => wipeLeftPairs .wipeAccL .acceptMark
  | .wipeRefR => wipeRightPairs .wipeRefR .wipeRefL
  | .wipeRefL => wipeLeftPairs .wipeRefL .refuseMark
  | _ => []

/-- Expand `rulesFor a` into explicit `(lhs, rhs)` pairs. -/
def rulesExpandedFor (a : Mark) : List (List Mark × List Mark) :=
  if isRightActive a then
    (rulesFor a).map (fun p => ([a, p.1], p.2))
  else if isLeftActive a then
    (rulesFor a).map (fun p => ([p.1, a], p.2))
  else
    []

/-- Explicit finite rewrite rule system simulating `ReachCertificate.check`. -/
def checkerRules : List (List Mark × List Mark) :=
  allActiveMarks.flatMap rulesExpandedFor

/-! ## 4. Fast Factored Hygiene Check, Determinism, and Unique Normal Forms -/

/-- Decidable check that every rule LHS is a two-mark oriented active/passive pair and RHS has ≤ 1 active mark. -/
def ruleShapeOk (p : List Mark × List Mark) : Bool :=
  match p.1 with
  | [a, b] =>
      ((isRightActive a && !isActive b) || (!isActive a && isLeftActive b)) &&
      decide (activeCount p.2 ≤ 1)
  | _ => false

/-- Decidable Boolean check that a list has no duplicate elements. -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Fast per-head hygiene check (`|rulesFor a| ≤ 15`). -/
def markRulesOk (a : Mark) : Bool :=
  (isRightActive a != isLeftActive a) &&
  allDistinct ((rulesFor a).map Prod.fst) &&
  (rulesFor a).all (fun p => !isActive p.1 && decide (activeCount p.2 ≤ 1))

/-- Factored rule-table check over the 42 active marks. -/
def allMarksOk : Bool :=
  allDistinct allActiveMarks && allActiveMarks.all markRulesOk

theorem allMarks_ok : allMarksOk = true := by
  decide

theorem right_not_left_active (m : Mark) :
    ¬ (isRightActive m = true ∧ isLeftActive m = true) := by
  cases m <;> decide

theorem mem_allActiveMarks_iff (a : Mark) : a ∈ allActiveMarks ↔ isActive a = true := by
  cases a <;> decide

theorem activeCount_append (xs ys : List Mark) :
    activeCount (xs ++ ys) = activeCount xs + activeCount ys := by
  simp [activeCount, List.filter_append, List.length_append]

theorem activeCount_zero_of_all_passive {xs : List Mark}
    (hp : ∀ x ∈ xs, isActive x = false) : activeCount xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [activeCount, List.filter_cons]
      have hx := hp x (List.Mem.head _)
      rw [hx]
      exact ih (fun y hy => hp y (List.Mem.tail _ hy))

theorem passive_of_activeCount_zero {xs : List Mark} (hz : activeCount xs = 0) :
    ∀ x ∈ xs, isActive x = false := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
      intro y hy
      simp only [activeCount, List.filter_cons] at hz
      cases hx : isActive x with
      | true =>
          rw [hx, if_pos rfl, List.length_cons] at hz
          cases hz
      | false =>
          rw [hx, if_neg Bool.false_ne_true] at hz
          cases hy with
          | head => exact hx
          | tail _ hy' => exact ih hz y hy'

theorem unique_snd_of_allDistinct_fst :
    ∀ (rs : List (Mark × List Mark)) {x : Mark} {r1 r2 : List Mark},
      allDistinct (rs.map Prod.fst) = true →
      (x, r1) ∈ rs → (x, r2) ∈ rs → r1 = r2
  | [], _, _, _, _, h1, _ => by cases h1
  | (x0, r0) :: rs, x, r1, r2, hnodup, h1, h2 => by
      simp only [List.map_cons, allDistinct, (Bool.and_eq_true _ _), (Bool.not_eq_true' _)] at hnodup
      cases h1 with
      | head =>
          cases h2 with
          | head => rfl
          | tail _ h2t =>
              have hmem : x0 ∈ rs.map Prod.fst := List.mem_map.mpr ⟨(x0, r2), h2t, rfl⟩
              have hc : (rs.map Prod.fst).contains x0 = true := List.contains_iff_mem.mpr hmem
              rw [hc] at hnodup
              cases hnodup.1
      | tail _ h1t =>
          cases h2 with
          | head =>
              have hmem : x0 ∈ rs.map Prod.fst := List.mem_map.mpr ⟨(x0, r1), h1t, rfl⟩
              have hc : (rs.map Prod.fst).contains x0 = true := List.contains_iff_mem.mpr hmem
              rw [hc] at hnodup
              cases hnodup.1
          | tail _ h2t =>
              exact unique_snd_of_allDistinct_fst rs hnodup.2 h1t h2t

theorem checkerRules_mem_decomp {l r : List Mark} (hm : (l, r) ∈ checkerRules) :
    ∃ a ∈ allActiveMarks, (l, r) ∈ rulesExpandedFor a := by
  unfold checkerRules at hm
  rw [List.mem_flatMap] at hm
  exact hm

theorem mem_checkerRules_right {a x : Mark} {rhs : List Mark}
    (ha : a ∈ allActiveMarks) (hr : isRightActive a = true)
    (hmem : (x, rhs) ∈ rulesFor a) :
    ([a, x], rhs) ∈ checkerRules := by
  unfold checkerRules
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  unfold rulesExpandedFor
  rw [if_pos hr]
  exact List.mem_map.mpr ⟨(x, rhs), hmem, rfl⟩

theorem mem_checkerRules_left {a x : Mark} {rhs : List Mark}
    (ha : a ∈ allActiveMarks) (hnr : isRightActive a = false) (hl : isLeftActive a = true)
    (hmem : (x, rhs) ∈ rulesFor a) :
    ([x, a], rhs) ∈ checkerRules := by
  unfold checkerRules
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  unfold rulesExpandedFor
  rw [if_neg (by rw [hnr]; decide), if_pos hl]
  exact List.mem_map.mpr ⟨(x, rhs), hmem, rfl⟩

theorem markRulesOk_of_mem {a : Mark} (ha : a ∈ allActiveMarks) : markRulesOk a = true := by
  have hall := (Bool.and_eq_true _ _).mp allMarks_ok
  exact (List.all_eq_true.mp hall.2) a ha

theorem checkerRules_shape_of_mem {l r : List Mark} (hm : (l, r) ∈ checkerRules) :
    ruleShapeOk (l, r) = true := by
  obtain ⟨a, ha, hex⟩ := checkerRules_mem_decomp hm
  have hok := markRulesOk_of_mem ha
  unfold markRulesOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hpol, _⟩, hrules⟩ := hok
  unfold rulesExpandedFor at hex
  by_cases hra : isRightActive a = true
  · rw [if_pos hra] at hex
    obtain ⟨⟨x, rhs⟩, hmem, heq⟩ := List.mem_map.mp hex
    cases heq
    have hpx := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hrules (x, rhs) hmem)
    unfold ruleShapeOk
    simp [hra, hpx.1, hpx.2]
  · rw [if_neg hra] at hex
    by_cases hla : isLeftActive a = true
    · rw [if_pos hla] at hex
      obtain ⟨⟨x, rhs⟩, hmem, heq⟩ := List.mem_map.mp hex
      cases heq
      have hpx := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hrules (x, rhs) hmem)
      unfold ruleShapeOk
      simp [hla, hpx.1, hpx.2]
    · rw [if_neg hla] at hex
      cases hex

theorem checkerRules_unique_rhs {l r1 r2 : List Mark}
    (h1 : (l, r1) ∈ checkerRules) (h2 : (l, r2) ∈ checkerRules) : r1 = r2 := by
  obtain ⟨a1, ha1, hex1⟩ := checkerRules_mem_decomp h1
  obtain ⟨a2, ha2, hex2⟩ := checkerRules_mem_decomp h2
  have hok1 := markRulesOk_of_mem ha1
  have hok2 := markRulesOk_of_mem ha2
  unfold markRulesOk at hok1 hok2
  simp only [Bool.and_eq_true] at hok1 hok2
  unfold rulesExpandedFor at hex1 hex2
  by_cases hra1 : isRightActive a1 = true
  · rw [if_pos hra1] at hex1
    obtain ⟨⟨x1, rhs1⟩, hm1, heq1⟩ := List.mem_map.mp hex1
    cases heq1
    have hact1 : isActive a1 = true := by simp [isActive, hra1]
    by_cases hra2 : isRightActive a2 = true
    · rw [if_pos hra2] at hex2
      obtain ⟨⟨x2, rhs2⟩, hm2, heq2⟩ := List.mem_map.mp hex2
      injection heq2 with hl_eq hr_eq
      subst hr_eq
      have hhd : a1 = a2 := by cases hl_eq; rfl
      have htl : x1 = x2 := by cases hl_eq; rfl
      subst hhd; subst htl
      have hd := hok1.1.2
      exact unique_snd_of_allDistinct_fst (rulesFor a1) hd hm1 hm2
    · rw [if_neg hra2] at hex2
      by_cases hla2 : isLeftActive a2 = true
      · rw [if_pos hla2] at hex2
        obtain ⟨⟨x2, rhs2⟩, hm2, heq2⟩ := List.mem_map.mp hex2
        injection heq2 with hl_eq _
        have hx2_passive : isActive x2 = false := by
          have hp := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok2.2 (x2, rhs2) hm2)
          exact Bool.not_eq_true' _ |>.mp hp.1
        have ha1_eq_x2 : a1 = x2 := by cases hl_eq; rfl
        rw [← ha1_eq_x2, hact1] at hx2_passive
        cases hx2_passive
      · rw [if_neg hla2] at hex2; cases hex2
  · rw [if_neg hra1] at hex1
    by_cases hla1 : isLeftActive a1 = true
    · rw [if_pos hla1] at hex1
      obtain ⟨⟨x1, rhs1⟩, hm1, heq1⟩ := List.mem_map.mp hex1
      cases heq1
      have hact1 : isActive a1 = true := by simp [isActive, hla1]
      by_cases hra2 : isRightActive a2 = true
      · rw [if_pos hra2] at hex2
        obtain ⟨⟨x2, rhs2⟩, hm2, heq2⟩ := List.mem_map.mp hex2
        injection heq2 with hl_eq _
        have hx1_passive : isActive x1 = false := by
          have hp := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok1.2 (x1, rhs1) hm1)
          exact Bool.not_eq_true' _ |>.mp hp.1
        have hx1_eq_a2 : x1 = a2 := by cases hl_eq; rfl
        have hact2 : isActive a2 = true := by simp [isActive, hra2]
        rw [← hx1_eq_a2, hx1_passive] at hact2
        cases hact2
      · rw [if_neg hra2] at hex2
        by_cases hla2 : isLeftActive a2 = true
        · rw [if_pos hla2] at hex2
          obtain ⟨⟨x2, rhs2⟩, hm2, heq2⟩ := List.mem_map.mp hex2
          injection heq2 with hl_eq hr_eq
          subst hr_eq
          have h1' : x1 = x2 := by cases hl_eq; rfl
          have h2' : a1 = a2 := by cases hl_eq; rfl
          subst h1'; subst h2'
          have hd := hok1.1.2
          exact unique_snd_of_allDistinct_fst (rulesFor a1) hd hm1 hm2
        · rw [if_neg hla2] at hex2; cases hex2
    · rw [if_neg hla1] at hex1; cases hex1

theorem ruleShape_active_counts {l r : List Mark} (hs : ruleShapeOk (l, r) = true) :
    activeCount l = 1 ∧ activeCount r ≤ 1 := by
  unfold ruleShapeOk at hs
  cases l with
  | nil => cases hs
  | cons a tl =>
      cases tl with
      | nil => cases hs
      | cons b tl2 =>
          cases tl2 with
          | cons _ _ => cases hs
          | nil =>
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
              refine ⟨?_, hs.2⟩
              rcases hs.1 with ⟨hra, hnb⟩ | ⟨hna, hlb⟩
              · have ha : isActive a = true := by simp [isActive, hra]
                simp [activeCount, ha, hnb]
              · have hb : isActive b = true := by simp [isActive, hlb]
                simp [activeCount, hna, hb]

theorem step_preserves_active_le_one {w w' : List Mark}
    (hw : activeCount w ≤ 1) (hs : Step (inRules checkerRules) w w') :
    activeCount w' ≤ 1 := by
  obtain ⟨u, v, l, r, hmem, rfl, rfl⟩ := hs
  obtain ⟨hl1, hr1⟩ := ruleShape_active_counts (checkerRules_shape_of_mem hmem)
  rw [activeCount_append, activeCount_append, hl1] at hw
  have hu : activeCount u = 0 := by omega
  have hv : activeCount v = 0 := by omega
  rw [activeCount_append, activeCount_append, hu, hv]
  omega

theorem list_eq_split_len {α : Type} :
    ∀ {u1 l1 v1 u2 l2 v2 : List α},
      u1 ++ l1 ++ v1 = u2 ++ l2 ++ v2 →
      u1.length = u2.length → l1.length = l2.length →
      u1 = u2 ∧ l1 = l2 ∧ v1 = v2 := by
  intro u1 l1 v1 u2 l2 v2 heq hu hl
  have h1 : u1 ++ (l1 ++ v1) = u2 ++ (l2 ++ v2) := by simpa [List.append_assoc] using heq
  have hu' : u1 = u2 := by
    have ht := congrArg (List.take u1.length) h1
    simpa [hu] using ht
  subst hu'
  have hrest : l1 ++ v1 = l2 ++ v2 := List.append_cancel_left h1
  have hl' : l1 = l2 := by
    have ht := congrArg (List.take l1.length) hrest
    simpa [hl] using ht
  subst hl'
  have hv' : v1 = v2 := List.append_cancel_left hrest
  exact ⟨rfl, rfl, hv'⟩

theorem getElem?_append_eq_none_of_passive {xs : List Mark} (hp : activeCount xs = 0)
    (i : Nat) {m : Mark} (hget : xs[i]? = some m) : isActive m = false :=
  passive_of_activeCount_zero hp m (List.mem_of_getElem? hget)

theorem step_deterministic_of_active_le_one {w w1 w2 : List Mark}
    (hw : activeCount w ≤ 1)
    (h1 : Step (inRules checkerRules) w w1)
    (h2 : Step (inRules checkerRules) w w2) : w1 = w2 := by
  obtain ⟨u1, v1, l1, r1, hm1, hw1, rfl⟩ := h1
  obtain ⟨u2, v2, l2, r2, hm2, hw2, rfl⟩ := h2
  have hs1 := checkerRules_shape_of_mem hm1
  have hs2 := checkerRules_shape_of_mem hm2
  obtain ⟨hl1, _⟩ := ruleShape_active_counts hs1
  obtain ⟨hl2, _⟩ := ruleShape_active_counts hs2
  have hw' := hw
  rw [hw1, activeCount_append, activeCount_append, hl1] at hw
  have hu1 : activeCount u1 = 0 := by omega
  have hv1 : activeCount v1 = 0 := by omega
  have hlen12 : u1 ++ l1 ++ v1 = u2 ++ l2 ++ v2 := hw1.symm.trans hw2
  have hu2v2 : activeCount u2 + activeCount l2 + activeCount v2 ≤ 1 := by
    rw [← activeCount_append, ← activeCount_append, ← hw2]
    exact hw'
  rw [hl2] at hu2v2
  have hu2 : activeCount u2 = 0 := by omega
  have hv2 : activeCount v2 = 0 := by omega
  unfold ruleShapeOk at hs1 hs2
  rcases l1 with _ | ⟨a1, _ | ⟨b1, _ | _⟩⟩ <;> try cases hs1
  rcases l2 with _ | ⟨a2, _ | ⟨b2, _ | _⟩⟩ <;> try cases hs2
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs1 hs2
  have ha1_or : (isRightActive a1 = true ∧ isActive b1 = false) ∨
      (isActive a1 = false ∧ isLeftActive b1 = true) := hs1.1
  have ha2_or : (isRightActive a2 = true ∧ isActive b2 = false) ∨
      (isActive a2 = false ∧ isLeftActive b2 = true) := hs2.1
  have get_at : ∀ (k : Nat) (x : Mark),
      (u1 ++ [a1, b1] ++ v1)[k]? = some x → (u2 ++ [a2, b2] ++ v2)[k]? = some x := by
    intro k x hk; rw [← hlen12]; exact hk
  have u_len_eq : u1.length = u2.length := by
    by_cases hlt1 : u1.length + 1 < u2.length
    · rcases ha1_or with ⟨hra1, _⟩ | ⟨_, hlb1⟩
      · have hg : (u2 ++ [a2, b2] ++ v2)[u1.length]? = some a1 :=
          get_at u1.length a1 (by simp [List.append_assoc])
        have hg2 : u2[u1.length]? = some a1 := by
          rw [List.append_assoc, List.getElem?_append_left (by omega)] at hg; exact hg
        have hp := getElem?_append_eq_none_of_passive hu2 u1.length hg2
        have ha : isActive a1 = true := by simp [isActive, hra1]
        rw [hp] at ha; cases ha
      · have hg : (u2 ++ [a2, b2] ++ v2)[u1.length + 1]? = some b1 :=
          get_at (u1.length + 1) b1 (by simp [List.append_assoc])
        have hg2 : u2[u1.length + 1]? = some b1 := by
          rw [List.append_assoc, List.getElem?_append_left hlt1] at hg; exact hg
        have hp := getElem?_append_eq_none_of_passive hu2 (u1.length + 1) hg2
        have hb : isActive b1 = true := by simp [isActive, hlb1]
        rw [hp] at hb; cases hb
    · by_cases hlt2 : u2.length + 1 < u1.length
      · rcases ha2_or with ⟨hra2, _⟩ | ⟨_, hlb2⟩
        · have hg : (u1 ++ [a1, b1] ++ v1)[u2.length]? = some a2 := by
            rw [hlen12]; simp [List.append_assoc]
          have hg1 : u1[u2.length]? = some a2 := by
            rw [List.append_assoc, List.getElem?_append_left (by omega)] at hg; exact hg
          have hp := getElem?_append_eq_none_of_passive hu1 u2.length hg1
          have ha : isActive a2 = true := by simp [isActive, hra2]
          rw [hp] at ha; cases ha
        · have hg : (u1 ++ [a1, b1] ++ v1)[u2.length + 1]? = some b2 := by
            rw [hlen12]; simp [List.append_assoc]
          have hg1 : u1[u2.length + 1]? = some b2 := by
            rw [List.append_assoc, List.getElem?_append_left hlt2] at hg; exact hg
          have hp := getElem?_append_eq_none_of_passive hu1 (u2.length + 1) hg1
          have hb : isActive b2 = true := by simp [isActive, hlb2]
          rw [hp] at hb; cases hb
      · by_cases heq1 : u2.length = u1.length + 1
        · have hget_a1 : u2[u1.length]? = some a1 := by
            have hg := get_at u1.length a1 (by simp [List.append_assoc])
            rw [List.append_assoc, List.getElem?_append_left (by omega)] at hg; exact hg
          have hpa1 := getElem?_append_eq_none_of_passive hu2 u1.length hget_a1
          have hlb1 : isLeftActive b1 = true := by
            rcases ha1_or with ⟨hra1, _⟩ | ⟨_, hlb1⟩
            · have ha : isActive a1 = true := by simp [isActive, hra1]
              rw [hpa1] at ha; cases ha
            · exact hlb1
          have hget_b2 : v1[0]? = some b2 := by
            have hg : (u1 ++ [a1, b1] ++ v1)[u1.length + 2]? = some b2 := by
              rw [hlen12, List.append_assoc, List.getElem?_append_right (by omega)]
              simp [heq1]
            rw [List.append_assoc, List.getElem?_append_right (by omega)] at hg
            simpa [show u1.length + 2 - u1.length = 2 from by omega] using hg
          have hpb2 := getElem?_append_eq_none_of_passive hv1 0 hget_b2
          have hra2 : isRightActive a2 = true := by
            rcases ha2_or with ⟨hra2, _⟩ | ⟨_, hlb2⟩
            · exact hra2
            · have hb : isActive b2 = true := by simp [isActive, hlb2]
              rw [hpb2] at hb; cases hb
          have hb1_eq_a2 : b1 = a2 := by
            have g1 : (u1 ++ [a1, b1] ++ v1)[u1.length + 1]? = some b1 := by simp [List.append_assoc]
            have g2 : (u2 ++ [a2, b2] ++ v2)[u1.length + 1]? = some a2 := by
              rw [List.append_assoc, List.getElem?_append_right (by omega)]
              simp [heq1]
            have hg : (u1 ++ [a1, b1] ++ v1)[u1.length + 1]? = (u2 ++ [a2, b2] ++ v2)[u1.length + 1]? :=
              congrArg (fun l => l[u1.length + 1]?) hlen12
            rw [g1, g2] at hg
            cases hg; rfl
          rw [hb1_eq_a2] at hlb1
          exact absurd ⟨hra2, hlb1⟩ (right_not_left_active a2)
        · by_cases heq2 : u1.length = u2.length + 1
          · have hget_a2 : u1[u2.length]? = some a2 := by
              have hg : (u1 ++ [a1, b1] ++ v1)[u2.length]? = some a2 := by
                rw [hlen12]; simp [List.append_assoc]
              rw [List.append_assoc, List.getElem?_append_left (by omega)] at hg; exact hg
            have hpa2 := getElem?_append_eq_none_of_passive hu1 u2.length hget_a2
            have hlb2 : isLeftActive b2 = true := by
              rcases ha2_or with ⟨hra2, _⟩ | ⟨_, hlb2⟩
              · have ha : isActive a2 = true := by simp [isActive, hra2]
                rw [hpa2] at ha; cases ha
              · exact hlb2
            have hget_b1 : v2[0]? = some b1 := by
              have hg : (u2 ++ [a2, b2] ++ v2)[u2.length + 2]? = some b1 := by
                rw [← hlen12, List.append_assoc, List.getElem?_append_right (by omega)]
                simp [heq2]
              rw [List.append_assoc, List.getElem?_append_right (by omega)] at hg
              simpa [show u2.length + 2 - u2.length = 2 from by omega] using hg
            have hpb1 := getElem?_append_eq_none_of_passive hv2 0 hget_b1
            have hra1 : isRightActive a1 = true := by
              rcases ha1_or with ⟨hra1, _⟩ | ⟨_, hlb1⟩
              · exact hra1
              · have hb : isActive b1 = true := by simp [isActive, hlb1]
                rw [hpb1] at hb; cases hb
            have hb2_eq_a1 : b2 = a1 := by
              have g1 : (u1 ++ [a1, b1] ++ v1)[u2.length + 1]? = some a1 := by
                rw [List.append_assoc, List.getElem?_append_right (by omega)]
                simp [heq2]
              have g2 : (u2 ++ [a2, b2] ++ v2)[u2.length + 1]? = some b2 := by simp [List.append_assoc]
              have hg : (u1 ++ [a1, b1] ++ v1)[u2.length + 1]? = (u2 ++ [a2, b2] ++ v2)[u2.length + 1]? :=
                congrArg (fun l => l[u2.length + 1]?) hlen12
              rw [g1, g2] at hg
              cases hg; rfl
            rw [hb2_eq_a1] at hlb2
            exact absurd ⟨hra1, hlb2⟩ (right_not_left_active a1)
          · omega
  obtain ⟨rfl, hl_eq, rfl⟩ := list_eq_split_len hlen12 u_len_eq rfl
  cases hl_eq
  have hr_eq : r1 = r2 := checkerRules_unique_rhs hm1 hm2
  subst hr_eq
  rfl

theorem singleton_irreducible (m : Mark) : Irreducible (inRules checkerRules) [m] := by
  intro w' hs
  obtain ⟨u, v, l, r, hm, heq, _⟩ := hs
  have hs_ok := checkerRules_shape_of_mem hm
  have hlen : l.length = 2 := by
    unfold ruleShapeOk at hs_ok
    rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try cases hs_ok
    rfl
  have hl := congrArg List.length heq
  simp only [List.length_singleton, List.length_append, hlen] at hl
  omega

theorem acceptMark_irreducible : Irreducible (inRules checkerRules) [.acceptMark] :=
  singleton_irreducible .acceptMark

theorem refuseMark_irreducible : Irreducible (inRules checkerRules) [.refuseMark] :=
  singleton_irreducible .refuseMark

/-- Step-counted forward closure of `Step` used for unique-normal-form induction. -/
inductive ReachN (R : List Mark → List Mark → Prop) : Nat → List Mark → List Mark → Prop where
  | zero (w : List Mark) : ReachN R 0 w w
  | succ {n : Nat} {a b c : List Mark} : Step R a b → ReachN R n b c → ReachN R (n + 1) a c

theorem reachN_tail {R : List Mark → List Mark → Prop} {n : Nat} {a b c : List Mark}
    (h : ReachN R n a b) (hs : Step R b c) : ReachN R (n + 1) a c := by
  induction h with
  | zero _ => exact ReachN.succ hs (ReachN.zero c)
  | succ hab _ ih => exact ReachN.succ hab (ih hs)

theorem reach_to_reachN {R : List Mark → List Mark → Prop} {a b : List Mark} (h : Reach R a b) :
    ∃ n, ReachN R n a b := by
  induction h with
  | refl => exact ⟨0, ReachN.zero _⟩
  | tail _ hs ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, reachN_tail hn hs⟩

theorem reach_cases_head {R : List Mark → List Mark → Prop} {a b : List Mark} (h : Reach R a b) :
    a = b ∨ ∃ x, Step R a x ∧ Reach R x b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
      rcases ih with rfl | ⟨x, hx, hxr⟩
      · exact Or.inr ⟨_, hs, Reach.refl _⟩
      · exact Or.inr ⟨x, hx, Reach.tail hxr hs⟩

theorem reachN_unique_nf :
    ∀ (n : Nat) {a b c : List Mark},
      activeCount a ≤ 1 →
      ReachN (inRules checkerRules) n a b → Irreducible (inRules checkerRules) b →
      Reach (inRules checkerRules) a c → Irreducible (inRules checkerRules) c →
      b = c
  | 0, a, b, c, _, hab, hbi, hac, _ => by
      cases hab
      rcases reach_cases_head hac with rfl | ⟨x, hstep, _⟩
      · rfl
      · exact absurd hstep (hbi x)
  | n + 1, a, b, c, ha, hab, hbi, hac, hci => by
      cases hab with
      | succ hax hxb =>
          rcases reach_cases_head hac with rfl | ⟨y, hay, hyc⟩
          · exact absurd hax (hci _)
          · have hxy : _ = y := step_deterministic_of_active_le_one ha hax hay
            subst hxy
            exact reachN_unique_nf n (step_preserves_active_le_one ha hax) hxb hbi hyc hci

/-- Any two irreducible normal forms reachable from an `activeCount ≤ 1` word coincide. -/
theorem reach_unique_nf {a b c : List Mark}
    (ha : activeCount a ≤ 1)
    (hab : Reach (inRules checkerRules) a b) (hbi : Irreducible (inRules checkerRules) b)
    (hac : Reach (inRules checkerRules) a c) (hci : Irreducible (inRules checkerRules) c) :
    b = c := by
  obtain ⟨n, hn⟩ := reach_to_reachN hab
  exact reachN_unique_nf n ha hn hbi hac hci

/-- Find a matching rule partner `(x, rhs)` inside `rulesFor a`. -/
def lookupPartner (x : Mark) : List (Mark × List Mark) → Option (List Mark)
  | [] => none
  | (p, rhs) :: rest => if p == x then some rhs else lookupPartner x rest

theorem lookupPartner_mem {x : Mark} {rs : List (Mark × List Mark)} {rhs : List Mark}
    (hlook : lookupPartner x rs = some rhs) : (x, rhs) ∈ rs := by
  induction rs with
  | nil => cases hlook
  | cons q rs ih =>
      rcases q with ⟨p, r0⟩
      unfold lookupPartner at hlook
      by_cases heq : (p == x) = true
      · rw [if_pos heq] at hlook
        cases hlook
        rw [beq_iff_eq.mp heq]
        exact List.Mem.head _
      · rw [if_neg heq] at hlook
        exact List.Mem.tail _ (ih hlook)

/-- Indexed O(1)-head lookup returning `some rhs` iff `([a, b], rhs) ∈ checkerRules`. -/
def lookupRule2 (a b : Mark) : Option (List Mark) :=
  if isRightActive a then lookupPartner b (rulesFor a)
  else if isLeftActive b then lookupPartner a (rulesFor b)
  else none

theorem lookupRule2_mem {a b : Mark} {r : List Mark} (hlook : lookupRule2 a b = some r) :
    ([a, b], r) ∈ checkerRules := by
  unfold lookupRule2 at hlook
  by_cases hra : isRightActive a = true
  · rw [if_pos hra] at hlook
    have ha : a ∈ allActiveMarks := (mem_allActiveMarks_iff a).mpr (by simp [isActive, hra])
    exact mem_checkerRules_right ha hra (lookupPartner_mem hlook)
  · rw [if_neg hra] at hlook
    by_cases hlb : isLeftActive b = true
    · rw [if_pos hlb] at hlook
      have hb : b ∈ allActiveMarks := (mem_allActiveMarks_iff b).mpr (by simp [isActive, hlb])
      have hnrb : isRightActive b = false := by
        cases hrb : isRightActive b with
        | false => rfl
        | true => exact absurd ⟨hrb, hlb⟩ (right_not_left_active b)
      exact mem_checkerRules_left hb hnrb hlb (lookupPartner_mem hlook)
    · rw [if_neg hlb] at hlook
      cases hlook

private theorem rmem (a b : Mark) (r : List Mark) (h : lookupRule2 a b = some r := by rfl) :
    ([a, b], r) ∈ checkerRules :=
  lookupRule2_mem h

private theorem eq_u_or_wSep_of_isData {x : Mark} (h : isDataMark x = true) :
    x = .u ∨ x = .wSep := by
  cases x <;> simp_all [isDataMark]

private theorem eq_ruleMark_of_isRule {x : Mark} (h : isRuleMark x = true) :
    x = .u ∨ x = .wSep ∨ x = .rMid ∨ x = .rEnd := by
  cases x <;> simp_all [isRuleMark]

private theorem eq_markedData_of_isMarked {x : Mark} (h : isMarkedData x = true) :
    x = .uMark ∨ x = .wSepMark := by
  cases x <;> simp_all [isMarkedData]

/-! ## 5. Context-Normalized Scanning, Wipe, and Encoding Lemmas -/

theorem reach_step_mem {l r : List Mark} (hm : (l, r) ∈ checkerRules) (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ l ++ suf) (pre ++ r ++ suf) :=
  Reach.single ⟨pre, suf, l, r, hm, rfl, rfl⟩

theorem reach_step_ctx {l r : List Mark} (hm : (l, r) ∈ checkerRules)
    {a b pre suf : List Mark} (ha : a = pre ++ l ++ suf) (hb : b = pre ++ r ++ suf) :
    Reach (inRules checkerRules) a b := by
  subst ha; subst hb; exact reach_step_mem hm pre suf

theorem reach_passRight (a : Mark) :
    ∀ (xs pre suf : List Mark),
      (∀ x ∈ xs, ([a, x], [x, a]) ∈ checkerRules) →
      Reach (inRules checkerRules) (pre ++ [a] ++ xs ++ suf) (pre ++ xs ++ [a] ++ suf)
  | [], _, _, _ => by simp; exact Reach.refl _
  | x :: xs, pre, suf, hmem => by
      have hstep := reach_step_ctx (hmem x (List.Mem.head _)) (pre := pre) (suf := xs ++ suf)
        (a := pre ++ [a] ++ (x :: xs) ++ suf) (b := (pre ++ [x]) ++ [a] ++ xs ++ suf)
        (by simp [List.append_assoc]) (by simp [List.append_assoc])
      have ih := reach_passRight a xs (pre ++ [x]) suf (fun y hy => hmem y (List.Mem.tail _ hy))
      exact Reach.trans hstep (by simpa [List.append_assoc] using ih)

theorem reach_passRight_ctx (a : Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([a, x], [x, a]) ∈ checkerRules)
    {src dst : List Mark}
    (hs : src = pre ++ [a] ++ xs ++ suf) (hd : dst = pre ++ xs ++ [a] ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hs; subst hd; exact reach_passRight a xs pre suf hmem

theorem reach_passLeft_rev (a : Mark) :
    ∀ (xs pre suf : List Mark),
      (∀ x ∈ xs, ([x, a], [a, x]) ∈ checkerRules) →
      Reach (inRules checkerRules) (pre ++ xs.reverse ++ [a] ++ suf) (pre ++ [a] ++ xs.reverse ++ suf)
  | [], _, _, _ => by simp; exact Reach.refl _
  | x :: xs, pre, suf, hmem => by
      have hstep := reach_step_ctx (hmem x (List.Mem.head _))
        (pre := pre ++ xs.reverse) (suf := suf)
        (a := pre ++ (x :: xs).reverse ++ [a] ++ suf)
        (b := pre ++ xs.reverse ++ [a] ++ ([x] ++ suf))
        (by simp [List.reverse_cons, List.append_assoc]) (by simp [List.append_assoc])
      have ih := reach_passLeft_rev a xs pre ([x] ++ suf) (fun y hy => hmem y (List.Mem.tail _ hy))
      exact Reach.trans hstep (by simpa [List.reverse_cons, List.append_assoc] using ih)

theorem reach_passLeft (a : Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([x, a], [a, x]) ∈ checkerRules) :
    Reach (inRules checkerRules) (pre ++ xs ++ [a] ++ suf) (pre ++ [a] ++ xs ++ suf) := by
  have hrev := reach_passLeft_rev a xs.reverse pre suf (fun y hy => hmem y (List.mem_reverse.mp hy))
  simpa using hrev

theorem reach_passLeft_ctx (a : Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([x, a], [a, x]) ∈ checkerRules)
    {src dst : List Mark}
    (hs : src = pre ++ xs ++ [a] ++ suf) (hd : dst = pre ++ [a] ++ xs ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hs; subst hd; exact reach_passLeft a xs pre suf hmem

theorem reach_eraseLeft_rev (a : Mark) :
    ∀ (xs pre suf : List Mark),
      (∀ x ∈ xs, ([x, a], [a]) ∈ checkerRules) →
      Reach (inRules checkerRules) (pre ++ xs.reverse ++ [a] ++ suf) (pre ++ [a] ++ suf)
  | [], _, _, _ => by simp; exact Reach.refl _
  | x :: xs, pre, suf, hmem => by
      have hstep := reach_step_ctx (hmem x (List.Mem.head _))
        (pre := pre ++ xs.reverse) (suf := suf)
        (a := pre ++ (x :: xs).reverse ++ [a] ++ suf)
        (b := pre ++ xs.reverse ++ [a] ++ suf)
        (by simp [List.reverse_cons, List.append_assoc]) (by simp [List.append_assoc])
      have ih := reach_eraseLeft_rev a xs pre suf (fun y hy => hmem y (List.Mem.tail _ hy))
      exact Reach.trans hstep ih

theorem reach_eraseLeft (a : Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([x, a], [a]) ∈ checkerRules) :
    Reach (inRules checkerRules) (pre ++ xs ++ [a] ++ suf) (pre ++ [a] ++ suf) := by
  have hrev := reach_eraseLeft_rev a xs.reverse pre suf (fun y hy => hmem y (List.mem_reverse.mp hy))
  simpa using hrev

theorem reach_eraseLeft_ctx (a : Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([x, a], [a]) ∈ checkerRules)
    {src dst : List Mark}
    (hs : src = pre ++ xs ++ [a] ++ suf) (hd : dst = pre ++ [a] ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hs; subst hd; exact reach_eraseLeft a xs pre suf hmem

theorem reach_eraseRight (a : Mark) :
    ∀ (xs pre suf : List Mark),
      (∀ x ∈ xs, ([a, x], [a]) ∈ checkerRules) →
      Reach (inRules checkerRules) (pre ++ [a] ++ xs ++ suf) (pre ++ [a] ++ suf)
  | [], _, _, _ => by simp; exact Reach.refl _
  | x :: xs, pre, suf, hmem => by
      have hstep := reach_step_ctx (hmem x (List.Mem.head _)) (pre := pre) (suf := xs ++ suf)
        (a := pre ++ [a] ++ (x :: xs) ++ suf) (b := pre ++ [a] ++ xs ++ suf)
        (by simp [List.append_assoc]) (by simp [List.append_assoc])
      have ih := reach_eraseRight a xs pre suf (fun y hy => hmem y (List.Mem.tail _ hy))
      exact Reach.trans hstep ih

theorem reach_mapLeft_rev (a : Mark) (f : Mark → Mark) :
    ∀ (xs pre suf : List Mark),
      (∀ x ∈ xs, ([x, a], [a, f x]) ∈ checkerRules) →
      Reach (inRules checkerRules) (pre ++ xs.reverse ++ [a] ++ suf)
        (pre ++ [a] ++ (xs.reverse).map f ++ suf)
  | [], _, _, _ => by simp; exact Reach.refl _
  | x :: xs, pre, suf, hmem => by
      have hstep := reach_step_ctx (hmem x (List.Mem.head _))
        (pre := pre ++ xs.reverse) (suf := suf)
        (a := pre ++ (x :: xs).reverse ++ [a] ++ suf)
        (b := pre ++ xs.reverse ++ [a] ++ (f x :: suf))
        (by simp [List.reverse_cons, List.append_assoc]) (by simp [List.append_assoc])
      have ih := reach_mapLeft_rev a f xs pre (f x :: suf) (fun y hy => hmem y (List.Mem.tail _ hy))
      exact Reach.trans hstep (by simpa [List.reverse_cons, List.map_append, List.append_assoc] using ih)

theorem reach_mapLeft (a : Mark) (f : Mark → Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([x, a], [a, f x]) ∈ checkerRules) :
    Reach (inRules checkerRules) (pre ++ xs ++ [a] ++ suf) (pre ++ [a] ++ xs.map f ++ suf) := by
  have hrev := reach_mapLeft_rev a f xs.reverse pre suf (fun y hy => hmem y (List.mem_reverse.mp hy))
  simpa using hrev

theorem reach_mapLeft_ctx (a : Mark) (f : Mark → Mark) (xs pre suf : List Mark)
    (hmem : ∀ x ∈ xs, ([x, a], [a, f x]) ∈ checkerRules)
    {src dst : List Mark}
    (hs : src = pre ++ xs ++ [a] ++ suf) (hd : dst = pre ++ [a] ++ xs.map f ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hs; subst hd; exact reach_mapLeft a f xs pre suf hmem

theorem innerPassive_in_allPassive {x : Mark} (hx : isInnerPassive x = true) :
    x ∈ allPassiveMarks ∧ x ≠ .bL ∧ x ≠ .bR := by
  cases x <;> simp_all [isInnerPassive, allPassiveMarks]

theorem reach_wipeRefL (pre : List Mark) (hp : ∀ x ∈ pre, isInnerPassive x = true) :
    Reach (inRules checkerRules) ([.bL] ++ pre ++ [.wipeRefL]) [.refuseMark] := by
  have h1 := reach_eraseLeft_ctx .wipeRefL pre [.bL] []
    (fun x hx => by
      obtain ⟨hm, hneL, _⟩ := innerPassive_in_allPassive (hp x hx)
      have hr : (if x == .bL then (x, [.refuseMark]) else (x, [.wipeRefL])) ∈ rulesFor .wipeRefL :=
        List.mem_map.mpr ⟨x, hm, rfl⟩
      have hnb : (x == Mark.bL) = false := beq_false_of_ne hneL
      rw [if_neg (by rw [hnb]; decide)] at hr
      exact mem_checkerRules_left (by decide) (by decide) (by decide) hr)
    (src := [.bL] ++ pre ++ [.wipeRefL]) (dst := [.bL, .wipeRefL])
    (by simp) (by simp)
  have h2 : Reach (inRules checkerRules) [.bL, .wipeRefL] [.refuseMark] := by
    have hr : (Mark.bL, [Mark.refuseMark]) ∈ rulesFor .wipeRefL := by decide
    exact reach_step_ctx (mem_checkerRules_left (by decide) (by decide) (by decide) hr)
      (pre := []) (suf := []) rfl rfl
  exact Reach.trans h1 h2

theorem reach_wipeRefR (pre suf : List Mark)
    (hp : ∀ x ∈ pre, isInnerPassive x = true)
    (hs : ∀ x ∈ suf, isInnerPassive x = true) :
    Reach (inRules checkerRules) ([.bL] ++ pre ++ [.wipeRefR] ++ suf ++ [.bR]) [.refuseMark] := by
  have h1 : Reach (inRules checkerRules)
      (([.bL] ++ pre) ++ [.wipeRefR] ++ suf ++ [.bR])
      (([.bL] ++ pre) ++ [.wipeRefR] ++ [.bR]) :=
    reach_eraseRight .wipeRefR suf ([.bL] ++ pre) [.bR] (fun x hx => by
      obtain ⟨hm, _, hneR⟩ := innerPassive_in_allPassive (hs x hx)
      have hr : (if x == .bR then (x, [.wipeRefL]) else (x, [.wipeRefR])) ∈ rulesFor .wipeRefR :=
        List.mem_map.mpr ⟨x, hm, rfl⟩
      have hnb : (x == Mark.bR) = false := beq_false_of_ne hneR
      rw [if_neg (by rw [hnb]; decide)] at hr
      exact mem_checkerRules_right (by decide) (by decide) hr)
  have h2 : Reach (inRules checkerRules) (([.bL] ++ pre) ++ [.wipeRefR] ++ [.bR]) ([.bL] ++ pre ++ [.wipeRefL]) := by
    have hr : (Mark.bR, [Mark.wipeRefL]) ∈ rulesFor .wipeRefR := by decide
    exact reach_step_ctx (mem_checkerRules_right (by decide) (by decide) hr)
      (pre := [.bL] ++ pre) (suf := []) (by simp) (by simp)
  exact Reach.trans (by simpa [List.append_assoc] using h1)
    (Reach.trans h2 (reach_wipeRefL pre hp))

theorem reach_wipeRefR_ctx (pre suf : List Mark)
    (hp : ∀ x ∈ pre, isInnerPassive x = true)
    (hs : ∀ x ∈ suf, isInnerPassive x = true)
    {src : List Mark} (hsrc : src = [.bL] ++ pre ++ [.wipeRefR] ++ suf ++ [.bR]) :
    Reach (inRules checkerRules) src [.refuseMark] := by
  subst hsrc; exact reach_wipeRefR pre suf hp hs

theorem reach_wipeAccL (pre : List Mark) (hp : ∀ x ∈ pre, isInnerPassive x = true) :
    Reach (inRules checkerRules) ([.bL] ++ pre ++ [.wipeAccL]) [.acceptMark] := by
  have h1 := reach_eraseLeft_ctx .wipeAccL pre [.bL] []
    (fun x hx => by
      obtain ⟨hm, hneL, _⟩ := innerPassive_in_allPassive (hp x hx)
      have hr : (if x == .bL then (x, [.acceptMark]) else (x, [.wipeAccL])) ∈ rulesFor .wipeAccL :=
        List.mem_map.mpr ⟨x, hm, rfl⟩
      have hnb : (x == Mark.bL) = false := beq_false_of_ne hneL
      rw [if_neg (by rw [hnb]; decide)] at hr
      exact mem_checkerRules_left (by decide) (by decide) (by decide) hr)
    (src := [.bL] ++ pre ++ [.wipeAccL]) (dst := [.bL, .wipeAccL])
    (by simp) (by simp)
  have h2 : Reach (inRules checkerRules) [.bL, .wipeAccL] [.acceptMark] := by
    have hr : (Mark.bL, [Mark.acceptMark]) ∈ rulesFor .wipeAccL := by decide
    exact reach_step_ctx (mem_checkerRules_left (by decide) (by decide) (by decide) hr)
      (pre := []) (suf := []) rfl rfl
  exact Reach.trans h1 h2

theorem reach_wipeAccR (pre suf : List Mark)
    (hp : ∀ x ∈ pre, isInnerPassive x = true)
    (hs : ∀ x ∈ suf, isInnerPassive x = true) :
    Reach (inRules checkerRules) ([.bL] ++ pre ++ [.wipeAccR] ++ suf ++ [.bR]) [.acceptMark] := by
  have h1 : Reach (inRules checkerRules)
      (([.bL] ++ pre) ++ [.wipeAccR] ++ suf ++ [.bR])
      (([.bL] ++ pre) ++ [.wipeAccR] ++ [.bR]) :=
    reach_eraseRight .wipeAccR suf ([.bL] ++ pre) [.bR] (fun x hx => by
      obtain ⟨hm, _, hneR⟩ := innerPassive_in_allPassive (hs x hx)
      have hr : (if x == .bR then (x, [.wipeAccL]) else (x, [.wipeAccR])) ∈ rulesFor .wipeAccR :=
        List.mem_map.mpr ⟨x, hm, rfl⟩
      have hnb : (x == Mark.bR) = false := beq_false_of_ne hneR
      rw [if_neg (by rw [hnb]; decide)] at hr
      exact mem_checkerRules_right (by decide) (by decide) hr)
  have h2 : Reach (inRules checkerRules) (([.bL] ++ pre) ++ [.wipeAccR] ++ [.bR]) ([.bL] ++ pre ++ [.wipeAccL]) := by
    have hr : (Mark.bR, [Mark.wipeAccL]) ∈ rulesFor .wipeAccR := by decide
    exact reach_step_ctx (mem_checkerRules_right (by decide) (by decide) hr)
      (pre := [.bL] ++ pre) (suf := []) (by simp) (by simp)
  exact Reach.trans (by simpa [List.append_assoc] using h1)
    (Reach.trans h2 (reach_wipeAccL pre hp))

/-! ### Encoding properties & unary prefix-decomposition -/

theorem encodeWord_append (a b : Word) :
    encodeWord (a ++ b) = encodeWord a ++ encodeWord b := by
  simp [encodeWord, List.flatMap_append]

theorem encodeRules_append (a b : Rules) :
    encodeRules (a ++ b) = encodeRules a ++ encodeRules b := by
  simp [encodeRules, List.flatMap_append]

theorem encodeNat_isData (n : Nat) : ∀ m ∈ encodeNat n, isDataMark m = true := by
  intro m hm
  unfold encodeNat at hm
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hm
  rcases hm with ⟨_, rfl⟩ | rfl <;> rfl

theorem encodeWord_isData (w : Word) : ∀ m ∈ encodeWord w, isDataMark m = true := by
  intro m hm
  unfold encodeWord at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨n, _, hn⟩ := hm
  exact encodeNat_isData n m hn

theorem data_isRuleMark {m : Mark} (h : isDataMark m = true) : isRuleMark m = true := by
  cases m <;> simp_all [isDataMark, isRuleMark]

theorem encodeRules_isRuleMark (RL : Rules) : ∀ m ∈ encodeRules RL, isRuleMark m = true := by
  intro m hm
  unfold encodeRules at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨⟨l, r⟩, _, hmr⟩ := hm
  unfold encodeRule at hmr
  simp only [List.mem_append, List.mem_singleton] at hmr
  rcases hmr with ((hm1 | rfl) | hm2) | rfl
  · exact data_isRuleMark (encodeWord_isData l m hm1)
  · rfl
  · exact data_isRuleMark (encodeWord_isData r m hm2)
  · rfl

theorem encodeRule_isRuleMark (lr : Word × Word) : ∀ m ∈ encodeRule lr, isRuleMark m = true := by
  intro m hm
  exact encodeRules_isRuleMark [lr] m (by simp [encodeRules, hm])

theorem encodeCert_isData (c : List Move) : ∀ m ∈ encodeCert c, isDataMark m = true := by
  intro m hm
  unfold encodeCert at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨⟨i, k⟩, _, hmk⟩ := hm
  unfold encodeMove at hmk
  rcases List.mem_append.mp hmk with hi | hk
  · exact encodeNat_isData i m hi
  · exact encodeNat_isData k m hk

theorem data_isInnerPassive {m : Mark} (h : isDataMark m = true) : isInnerPassive m = true := by
  cases m <;> simp_all [isDataMark, isInnerPassive]

theorem rule_isInnerPassive {m : Mark} (h : isRuleMark m = true) : isInnerPassive m = true := by
  cases m <;> simp_all [isRuleMark, isInnerPassive]

theorem markedData_isInnerPassive {m : Mark} (h : isMarkedData m = true) : isInnerPassive m = true := by
  cases m <;> simp_all [isMarkedData, isInnerPassive]

theorem data_isActive_false {m : Mark} (h : isDataMark m = true) : isActive m = false := by
  cases m <;> simp_all [isDataMark, isActive, isRightActive, isLeftActive]

theorem rule_isActive_false {m : Mark} (h : isRuleMark m = true) : isActive m = false := by
  cases m <;> simp_all [isRuleMark, isActive, isRightActive, isLeftActive]

theorem innerPassive_append {xs ys : List Mark}
    (hx : ∀ x ∈ xs, isInnerPassive x = true) (hy : ∀ y ∈ ys, isInnerPassive y = true) :
    ∀ z ∈ xs ++ ys, isInnerPassive z = true := by
  intro z hz
  rcases List.mem_append.mp hz with h1 | h2
  · exact hx z h1
  · exact hy z h2

theorem encodeCheckerWord_activeCount (RL : Rules) (s t : Word) (c : List Move) :
    activeCount (encodeCheckerWord RL s t c) = 1 := by
  unfold encodeCheckerWord
  have hz1 : activeCount ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord s ++
      [.bWR, .curR] ++ encodeRules RL ++ [.bRC]) = 0 := by
    apply activeCount_zero_of_all_passive
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((((((rfl | ht) | (rfl | rfl)) | hs) | (rfl | rfl)) | hrl) | rfl)
    · rfl
    · exact data_isActive_false (encodeWord_isData t x ht)
    · rfl
    · rfl
    · exact data_isActive_false (encodeWord_isData s x hs)
    · rfl
    · rfl
    · exact rule_isActive_false (encodeRules_isRuleMark RL x hrl)
    · rfl
  have hz2 : activeCount (encodeCert c ++ [.bR]) = 0 := by
    apply activeCount_zero_of_all_passive
    intro x hx
    rcases List.mem_append.mp hx with hc | hr
    · exact data_isActive_false (encodeCert_isData c x hc)
    · simp only [List.mem_singleton] at hr; subst hr; rfl
  have hs : activeCount [.hStep] = 1 := rfl
  have heq : ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord s ++
      [.bWR, .curR] ++ encodeRules RL ++ [.bRC, .hStep] ++ encodeCert c ++ [.bR]) =
      ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord s ++
      [.bWR, .curR] ++ encodeRules RL ++ [.bRC]) ++ [.hStep] ++ (encodeCert c ++ [.bR]) := by
    simp [List.append_assoc]
  rw [heq, activeCount_append, activeCount_append, hz1, hz2, hs]

theorem encodeNat_prefix_eq : ∀ (a b : Nat) (xs ys : List Mark),
    encodeNat a ++ xs = encodeNat b ++ ys → a = b ∧ xs = ys
  | 0, 0, xs, ys, h => by simp [encodeNat] at h; exact ⟨rfl, h⟩
  | 0, _ + 1, xs, ys, h => by simp [encodeNat, List.replicate_succ] at h
  | _ + 1, 0, xs, ys, h => by simp [encodeNat, List.replicate_succ] at h
  | a + 1, b + 1, xs, ys, h => by
      simp only [encodeNat, List.replicate_succ, List.cons_append] at h
      injection h with _ htail
      obtain ⟨rfl, rfl⟩ := encodeNat_prefix_eq a b xs ys htail
      exact ⟨rfl, rfl⟩

theorem encodeWord_inj : ∀ (a b : Word), encodeWord a = encodeWord b → a = b
  | [], [], _ => rfl
  | [], b :: _, h => by simp [encodeWord, encodeNat] at h
  | a :: _, [], h => by simp [encodeWord, encodeNat] at h
  | a :: as, b :: bs, h => by
      simp only [encodeWord, List.flatMap_cons] at h
      obtain ⟨rfl, hrest⟩ := encodeNat_prefix_eq a b _ _ h
      exact congrArg (a :: ·) (encodeWord_inj as bs hrest)

theorem encodeWord_prefix_iff : ∀ (l w : Word) (rest : List Mark),
    encodeWord w = encodeWord l ++ rest ↔ ∃ v, w = l ++ v ∧ rest = encodeWord v
  | [], w, rest => by
      simp only [encodeWord, List.flatMap_nil, List.nil_append]
      constructor
      · intro h; exact ⟨w, rfl, h.symm⟩
      · rintro ⟨v, rfl, rfl⟩; rfl
  | a :: l, [], rest => by
      simp only [encodeWord, List.flatMap_nil, List.flatMap_cons, List.nil_eq, List.append_eq_nil_iff]
      constructor
      · intro h
        exfalso
        cases a <;> simp [encodeNat, List.replicate_succ] at h
      · rintro ⟨v, ⟨hcon, _⟩, _⟩; cases hcon
  | a :: l, b :: w, rest => by
      simp only [encodeWord, List.flatMap_cons, List.append_assoc]
      constructor
      · intro h
        obtain ⟨rfl, hrest⟩ := encodeNat_prefix_eq b a _ _ h
        obtain ⟨v, rfl, rfl⟩ := (encodeWord_prefix_iff l w rest).mp hrest
        exact ⟨v, rfl, rfl⟩
      · rintro ⟨v, hcon, rfl⟩
        cases hcon
        change encodeNat a ++ List.flatMap encodeNat (l ++ v) =
          encodeNat a ++ (List.flatMap encodeNat l ++ List.flatMap encodeNat v)
        rw [List.flatMap_append]

theorem encodeWord_stripPrefix_some {l w v : Word} (h : stripPrefix l w = some v) :
    encodeWord w = encodeWord l ++ encodeWord v := by
  have hw := (stripPrefix_eq_some_iff l w v).mp h
  rw [hw, encodeWord_append]

theorem encodeWord_stripPrefix_none {l w : Word} (h : stripPrefix l w = none) :
    ¬ ∃ rest, encodeWord w = encodeWord l ++ rest := by
  rintro ⟨rest, hpre⟩
  obtain ⟨v, hv, _⟩ := (encodeWord_prefix_iff l w rest).mp hpre
  have hs := (stripPrefix_eq_some_iff l w v).mpr hv
  rw [h] at hs
  cases hs

/-! ## 6. Completeness of `checkerRules` for Both `check = true` and `check = false` -/

private theorem beq_uu : (Mark.u == .u) = true := rfl
private theorem beq_su : (Mark.wSep == .u) = false := rfl
private theorem if_beq_uu (a b : List Mark) : (if (Mark.u == .u) = true then a else b) = a := rfl
private theorem if_beq_su (a b : List Mark) : (if (Mark.wSep == .u) = true then a else b) = b := rfl

private theorem rtrans {a b b' c : List Mark}
    (h1 : Reach (inRules checkerRules) a b) (h2 : Reach (inRules checkerRules) b' c)
    (hb : b = b' := by simp only [if_beq_uu, if_beq_su, markData,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) :
    Reach (inRules checkerRules) a c := by
  subst hb; exact Reach.trans h1 h2

private theorem rcast {a a' b b' : List Mark}
    (h : Reach (inRules checkerRules) a' b')
    (ha : a = a' := by simp only [if_beq_uu, if_beq_su, markData,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
    (hb : b' = b := by simp only [if_beq_uu, if_beq_su, markData,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil]) :
    Reach (inRules checkerRules) a b := by
  subst ha; subst hb; exact h

private theorem rstep (a b : Mark) (r pre suf : List Mark)
    (h : lookupRule2 a b = some r := by rfl) :
    Reach (inRules checkerRules) (pre ++ [a, b] ++ suf) (pre ++ r ++ suf) :=
  reach_step_mem (lookupRule2_mem h) pre suf

private theorem passLeft_ruleMarks2 (a : Mark)
    (hu : ([.u, a], [a, .u]) ∈ checkerRules)
    (hs : ([.wSep, a], [a, .wSep]) ∈ checkerRules)
    (hm : ([.rMid, a], [a, .rMid]) ∈ checkerRules)
    (he : ([.rEnd, a], [a, .rEnd]) ∈ checkerRules)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [a] ++ suf) (pre ++ [a] ++ xs ++ suf) := by
  apply reach_passLeft a xs pre suf
  intro x hx
  rcases eq_ruleMark_of_isRule (hxs x hx) with rfl | rfl | rfl | rfl <;> assumption

private theorem passRight_ruleMarks2 (a : Mark)
    (hu : ([a, .u], [.u, a]) ∈ checkerRules)
    (hs : ([a, .wSep], [.wSep, a]) ∈ checkerRules)
    (hm : ([a, .rMid], [.rMid, a]) ∈ checkerRules)
    (he : ([a, .rEnd], [.rEnd, a]) ∈ checkerRules)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ [a] ++ xs ++ suf) (pre ++ xs ++ [a] ++ suf) := by
  apply reach_passRight a xs pre suf
  intro x hx
  rcases eq_ruleMark_of_isRule (hxs x hx) with rfl | rfl | rfl | rfl <;> assumption

private theorem passLeft_ruleMarks_ctx (a : Mark)
    (ha : a ∈ allActiveMarks) (hnr : isRightActive a = false) (hl : isLeftActive a = true)
    (hu : (.u, [a, .u]) ∈ rulesFor a) (hs : (.wSep, [a, .wSep]) ∈ rulesFor a)
    (hm : (.rMid, [a, .rMid]) ∈ rulesFor a) (he : (.rEnd, [a, .rEnd]) ∈ rulesFor a)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf src dst : List Mark)
    (hsrc : src = pre ++ xs ++ [a] ++ suf) (hdst : dst = pre ++ [a] ++ xs ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hsrc; subst hdst
  exact passLeft_ruleMarks2 a
    (mem_checkerRules_left ha hnr hl hu) (mem_checkerRules_left ha hnr hl hs)
    (mem_checkerRules_left ha hnr hl hm) (mem_checkerRules_left ha hnr hl he) hxs pre suf

private theorem passRight_ruleMarks_ctx (a : Mark)
    (ha : a ∈ allActiveMarks) (hr : isRightActive a = true)
    (hu : (.u, [.u, a]) ∈ rulesFor a) (hs : (.wSep, [.wSep, a]) ∈ rulesFor a)
    (hm : (.rMid, [.rMid, a]) ∈ rulesFor a) (he : (.rEnd, [.rEnd, a]) ∈ rulesFor a)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf src dst : List Mark)
    (hsrc : src = pre ++ [a] ++ xs ++ suf) (hdst : dst = pre ++ xs ++ [a] ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hsrc; subst hdst
  exact passRight_ruleMarks2 a
    (mem_checkerRules_right ha hr hu) (mem_checkerRules_right ha hr hs)
    (mem_checkerRules_right ha hr hm) (mem_checkerRules_right ha hr he) hxs pre suf

private theorem passLeft_data_ctx (a : Mark)
    (ha : a ∈ allActiveMarks) (hnr : isRightActive a = false) (hl : isLeftActive a = true)
    (hu : (.u, [a, .u]) ∈ rulesFor a) (hs : (.wSep, [a, .wSep]) ∈ rulesFor a)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isDataMark x = true)
    (pre suf src dst : List Mark)
    (hsrc : src = pre ++ xs ++ [a] ++ suf) (hdst : dst = pre ++ [a] ++ xs ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hsrc; subst hdst
  apply reach_passLeft a xs pre suf
  intro x hx
  rcases eq_u_or_wSep_of_isData (hxs x hx) with rfl | rfl
  · exact mem_checkerRules_left ha hnr hl hu
  · exact mem_checkerRules_left ha hnr hl hs

private theorem passRight_markedData_ctx (a : Mark)
    (ha : a ∈ allActiveMarks) (hr : isRightActive a = true)
    (hu : (.uMark, [.uMark, a]) ∈ rulesFor a) (hs : (.wSepMark, [.wSepMark, a]) ∈ rulesFor a)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isMarkedData x = true)
    (pre suf src dst : List Mark)
    (hsrc : src = pre ++ [a] ++ xs ++ suf) (hdst : dst = pre ++ xs ++ [a] ++ suf) :
    Reach (inRules checkerRules) src dst := by
  subst hsrc; subst hdst
  apply reach_passRight a xs pre suf
  intro x hx
  rcases eq_markedData_of_isMarked (hxs x hx) with rfl | rfl
  · exact mem_checkerRules_right ha hr hu
  · exact mem_checkerRules_right ha hr hs

private theorem passLeft_data2 (a : Mark)
    (hu : ([.u, a], [a, .u]) ∈ checkerRules)
    (hs : ([.wSep, a], [a, .wSep]) ∈ checkerRules)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isDataMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [a] ++ suf) (pre ++ [a] ++ xs ++ suf) := by
  apply reach_passLeft a xs pre suf
  intro x hx
  rcases eq_u_or_wSep_of_isData (hxs x hx) with rfl | rfl <;> assumption

private theorem passRight_markedData2 (a : Mark)
    (hu : ([a, .uMark], [.uMark, a]) ∈ checkerRules)
    (hs : ([a, .wSepMark], [.wSepMark, a]) ∈ checkerRules)
    {xs : List Mark} (hxs : ∀ x ∈ xs, isMarkedData x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ [a] ++ xs ++ suf) (pre ++ xs ++ [a] ++ suf) := by
  apply reach_passRight a xs pre suf
  intro x hx
  rcases eq_markedData_of_isMarked (hxs x hx) with rfl | rfl <;> assumption

/-! ### Phase 0: Lookup rule `i` in `RL` -/

private theorem passLeft_hSeekR {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [.hSeekR] ++ suf) (pre ++ [.hSeekR] ++ xs ++ suf) :=
  passLeft_ruleMarks2 .hSeekR (rmem .u .hSeekR [.hSeekR, .u]) (rmem .wSep .hSeekR [.hSeekR, .wSep])
    (rmem .rMid .hSeekR [.hSeekR, .rMid]) (rmem .rEnd .hSeekR [.hSeekR, .rEnd]) hxs pre suf

private theorem passRight_hBackToK_rules {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ [.hBackToK] ++ xs ++ suf) (pre ++ xs ++ [.hBackToK] ++ suf) :=
  passRight_ruleMarks2 .hBackToK (rmem .hBackToK .u [.u, .hBackToK]) (rmem .hBackToK .wSep [.wSep, .hBackToK])
    (rmem .hBackToK .rMid [.rMid, .hBackToK]) (rmem .hBackToK .rEnd [.rEnd, .hBackToK]) hxs pre suf

private theorem passLeft_hAdvR {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [.hAdvR] ++ suf) (pre ++ [.hAdvR] ++ xs ++ suf) :=
  passLeft_ruleMarks2 .hAdvR (rmem .u .hAdvR [.hAdvR, .u]) (rmem .wSep .hAdvR [.hAdvR, .wSep])
    (rmem .rMid .hAdvR [.hAdvR, .rMid]) (rmem .rEnd .hAdvR [.hAdvR, .rEnd]) hxs pre suf

private theorem passRight_hBackToStep_rules {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ [.hBackToStep] ++ xs ++ suf) (pre ++ xs ++ [.hBackToStep] ++ suf) :=
  passRight_ruleMarks2 .hBackToStep (rmem .hBackToStep .u [.u, .hBackToStep]) (rmem .hBackToStep .wSep [.wSep, .hBackToStep])
    (rmem .hBackToStep .rMid [.rMid, .hBackToStep]) (rmem .hBackToStep .rEnd [.rEnd, .hBackToStep]) hxs pre suf

private theorem phase0_rule_head_decomp (l0 r0 : Word) :
    ∃ (x : Mark) (tl : List Mark),
      encodeRule (l0, r0) = x :: tl ∧ (x = .u ∨ x = .wSep ∨ x = .rMid) ∧
      (∀ y ∈ tl, isRuleMark y = true) := by
  cases hl0 : encodeWord l0 with
  | nil =>
      refine ⟨.rMid, encodeWord r0 ++ [.rEnd], ?_, Or.inr (Or.inr rfl), ?_⟩
      · simp [encodeRule, hl0]
      · intro y hy
        rcases List.mem_append.mp hy with hr | he
        · exact data_isRuleMark (encodeWord_isData r0 y hr)
        · simp only [List.mem_singleton] at he; subst he; rfl
  | cons x xs =>
      have hx : isDataMark x = true := encodeWord_isData l0 x (by rw [hl0]; exact List.Mem.head _)
      have hxs : ∀ y ∈ xs, isDataMark y = true := fun y hy =>
        encodeWord_isData l0 y (by rw [hl0]; exact List.Mem.tail _ hy)
      have hx_or : x = .u ∨ x = .wSep ∨ x = .rMid := by
        rcases eq_u_or_wSep_of_isData hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      refine ⟨x, xs ++ [.rMid] ++ encodeWord r0 ++ [.rEnd], ?_, hx_or, ?_⟩
      · simp [encodeRule, hl0, List.append_assoc]
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with ((h1 | rfl) | h2) | rfl
        · exact data_isRuleMark (hxs y h1)
        · rfl
        · exact data_isRuleMark (encodeWord_isData r0 y h2)
        · rfl

private theorem phase0_hSeek_rule (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx) :
    ([hHead, .wSep], [.hSeekR]) ∈ checkerRules := by
  rcases hh with rfl | rfl
  · exact rmem .hStep .wSep [.hSeekR]
  · exact rmem .hIdx .wSep [.hSeekR]

private theorem phase0_hAdv_rule (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx) :
    ([hHead, .u], [.hAdvR]) ∈ checkerRules := by
  rcases hh with rfl | rfl
  · exact rmem .hStep .u [.hAdvR]
  · exact rmem .hIdx .u [.hAdvR]

private theorem phase0_checkR_nonempty (lr : Word × Word) (dropped : Rules)
    (leftTape : List Mark) (preRL : Rules) (certRest : List Mark) :
    Reach (inRules checkerRules)
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR, .hCheckR] ++
        encodeRules (lr :: dropped) ++ [.bRC] ++ certRest ++ [.bR])
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++
        encodeRules (lr :: dropped) ++ [.hBackToK, .bRC] ++ certRest ++ [.bR]) := by
  rcases lr with ⟨l0, r0⟩
  obtain ⟨x, tl, hxtl, hxor, htl⟩ := phase0_rule_head_decomp l0 r0
  have hmem_chk : ([.hCheckR, x], [x, .hBackToK]) ∈ checkerRules := by
    rcases hxor with rfl | rfl | rfl
    · exact rmem .hCheckR .u [.u, .hBackToK]
    · exact rmem .hCheckR .wSep [.wSep, .hBackToK]
    · exact rmem .hCheckR .rMid [.rMid, .hBackToK]
  have hcons : encodeRules ((l0, r0) :: dropped) = x :: tl ++ encodeRules dropped := by
    simp [encodeRules, hxtl]
  have s5a := reach_step_mem hmem_chk
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR])
    (tl ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have htl_drop : ∀ y ∈ tl ++ encodeRules dropped, isRuleMark y = true := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact htl y h1
    · exact encodeRules_isRuleMark dropped y h2
  have s5b := passRight_hBackToK_rules htl_drop
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR, x])
    ([.bRC] ++ certRest ++ [.bR])
  exact rcast (rtrans s5a s5b)
    (by rw [hcons]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    (by rw [hcons]; simp only [List.append_assoc, List.cons_append, List.nil_append])

private theorem phase0_base_hit (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx)
    (preRL : Rules) (lr : Word × Word) (dropped : Rules) (leftTape certRest : List Mark) :
    Reach (inRules checkerRules)
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules (lr :: dropped) ++
        [.bRC, hHead] ++ encodeNat 0 ++ certRest ++ [.bR])
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRule lr ++
        encodeRules dropped ++ [.bRC, .hReadK] ++ certRest ++ [.bR]) := by
  have s1 := reach_step_mem (phase0_hSeek_rule hHead hh)
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules (lr :: dropped) ++ [.bRC])
    (certRest ++ [.bR])
  have s2 := rstep .bRC .hSeekR [.hSeekR, .bRC]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules (lr :: dropped))
    (certRest ++ [.bR])
  have s3 := passLeft_hSeekR (encodeRules_isRuleMark (lr :: dropped))
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR])
    ([.bRC] ++ certRest ++ [.bR])
  have s4 := rstep .curR .hSeekR [.curR, .hCheckR]
    ([.bL] ++ leftTape ++ encodeRules preRL)
    (encodeRules (lr :: dropped) ++ [.bRC] ++ certRest ++ [.bR])
  have s5 := phase0_checkR_nonempty lr dropped leftTape preRL certRest
  have s6 := rstep .hBackToK .bRC [.bRC, .hReadK]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules (lr :: dropped))
    (certRest ++ [.bR])
  exact rcast (rtrans s1 (rtrans s2 (rtrans s3 (rtrans s4 (rtrans s5 s6)))))
    (by simp only [encodeNat, List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append])
    (by simp only [encodeRules, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append])

private theorem phase0_base_empty (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx)
    (preRL : Rules) (leftTape certRest : List Mark)
    (hleft : ∀ x ∈ leftTape, isInnerPassive x = true)
    (hcert : ∀ x ∈ certRest, isInnerPassive x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules [] ++
        [.bRC, hHead] ++ encodeNat 0 ++ certRest ++ [.bR])
      [.refuseMark] := by
  have s1 := reach_step_mem (phase0_hSeek_rule hHead hh)
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR, .bRC]) (certRest ++ [.bR])
  have s2 := rstep .bRC .hSeekR [.hSeekR, .bRC]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR]) (certRest ++ [.bR])
  have s3 := rstep .curR .hSeekR [.curR, .hCheckR]
    ([.bL] ++ leftTape ++ encodeRules preRL) ([.bRC] ++ certRest ++ [.bR])
  have s4 := rstep .hCheckR .bRC [.bRC, .wipeRefR]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR]) (certRest ++ [.bR])
  have hp : ∀ x ∈ leftTape ++ encodeRules preRL ++ [.curR, .bRC], isInnerPassive x = true := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | h2) | (rfl | rfl)
    · exact hleft x h1
    · exact rule_isInnerPassive (encodeRules_isRuleMark preRL x h2)
    · rfl
    · rfl
  have s5 := reach_wipeRefR (leftTape ++ encodeRules preRL ++ [.curR, .bRC]) certRest hp hcert
  exact rcast (rtrans s1 (rtrans s2 (rtrans s3 (rtrans s4 s5))))
    (by simp only [encodeNat, List.replicate_zero, List.nil_append, encodeRules, List.flatMap_nil,
      List.append_assoc, List.cons_append])
    rfl

private theorem phase0_adv_hit (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx)
    (i : Nat) (preRL : Rules) (lr : Word × Word) (dropped : Rules) (leftTape certRest : List Mark) :
    Reach (inRules checkerRules)
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules (lr :: dropped) ++
        [.bRC, hHead] ++ encodeNat (i + 1) ++ certRest ++ [.bR])
      ([.bL] ++ leftTape ++ encodeRules (preRL ++ [lr]) ++ [.curR] ++ encodeRules dropped ++
        [.bRC, .hIdx] ++ encodeNat i ++ certRest ++ [.bR]) := by
  rcases lr with ⟨l0, r0⟩
  have s1 := reach_step_mem (phase0_hAdv_rule hHead hh)
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules ((l0, r0) :: dropped) ++ [.bRC])
    (encodeNat i ++ certRest ++ [.bR])
  have s2 := rstep .bRC .hAdvR [.hAdvR, .bRC]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules ((l0, r0) :: dropped))
    (encodeNat i ++ certRest ++ [.bR])
  have s3 := passLeft_hAdvR (encodeRules_isRuleMark ((l0, r0) :: dropped))
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR])
    ([.bRC] ++ encodeNat i ++ certRest ++ [.bR])
  have s4 := rstep .curR .hAdvR [.hStepRule]
    ([.bL] ++ leftTape ++ encodeRules preRL)
    (encodeRules ((l0, r0) :: dropped) ++ [.bRC] ++ encodeNat i ++ certRest ++ [.bR])
  have hrl_eq : encodeRules ((l0, r0) :: dropped) =
      encodeWord l0 ++ [.rMid] ++ encodeWord r0 ++ [.rEnd] ++ encodeRules dropped := by
    simp [encodeRules, encodeRule, List.append_assoc]
  have hbody_marks : ∀ x ∈ encodeWord l0 ++ [.rMid] ++ encodeWord r0,
      ([.hStepRule, x], [x, .hStepRule]) ∈ checkerRules := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h1 | rfl) | h2
    · rcases eq_u_or_wSep_of_isData (encodeWord_isData l0 x h1) with rfl | rfl
      · exact rmem .hStepRule .u [.u, .hStepRule]
      · exact rmem .hStepRule .wSep [.wSep, .hStepRule]
    · exact rmem .hStepRule .rMid [.rMid, .hStepRule]
    · rcases eq_u_or_wSep_of_isData (encodeWord_isData r0 x h2) with rfl | rfl
      · exact rmem .hStepRule .u [.u, .hStepRule]
      · exact rmem .hStepRule .wSep [.wSep, .hStepRule]
  have s5 := reach_passRight .hStepRule (encodeWord l0 ++ [.rMid] ++ encodeWord r0)
    ([.bL] ++ leftTape ++ encodeRules preRL)
    ([.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeNat i ++ certRest ++ [.bR])
    hbody_marks
  have s6 := rstep .hStepRule .rEnd [.rEnd, .curR, .hBackToStep]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ (encodeWord l0 ++ [.rMid] ++ encodeWord r0))
    (encodeRules dropped ++ [.bRC] ++ encodeNat i ++ certRest ++ [.bR])
  have s7 := passRight_hBackToStep_rules (encodeRules_isRuleMark dropped)
    ([.bL] ++ leftTape ++ encodeRules preRL ++ (encodeWord l0 ++ [.rMid] ++ encodeWord r0 ++ [.rEnd]) ++ [.curR])
    ([.bRC] ++ encodeNat i ++ certRest ++ [.bR])
  have s8 := rstep .hBackToStep .bRC [.bRC, .hIdx]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ (encodeWord l0 ++ [.rMid] ++ encodeWord r0 ++ [.rEnd]) ++
      [.curR] ++ encodeRules dropped)
    (encodeNat i ++ certRest ++ [.bR])
  have hpre_eq : encodeRules (preRL ++ [(l0, r0)]) =
      encodeRules preRL ++ (encodeWord l0 ++ [.rMid] ++ encodeWord r0 ++ [.rEnd]) := by
    simp [encodeRules, encodeRule]
  exact rcast
    (rtrans s1 (rtrans s2 (rtrans s3 (rtrans s4 (rtrans s5 (rtrans s6 (rtrans s7 s8)))
      (by rw [hrl_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append])))))
    (by simp only [encodeNat, List.replicate_succ, List.cons_append, List.nil_append, List.append_assoc])
    (by rw [hpre_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append])

private theorem phase0_adv_empty (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx)
    (i : Nat) (preRL : Rules) (leftTape certRest : List Mark)
    (hleft : ∀ x ∈ leftTape, isInnerPassive x = true)
    (hcert : ∀ x ∈ certRest, isInnerPassive x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules [] ++
        [.bRC, hHead] ++ encodeNat (i + 1) ++ certRest ++ [.bR])
      [.refuseMark] := by
  have s1 := reach_step_mem (phase0_hAdv_rule hHead hh)
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR, .bRC])
    (encodeNat i ++ certRest ++ [.bR])
  have s2 := rstep .bRC .hAdvR [.hAdvR, .bRC]
    ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR])
    (encodeNat i ++ certRest ++ [.bR])
  have s3 := rstep .curR .hAdvR [.hStepRule]
    ([.bL] ++ leftTape ++ encodeRules preRL)
    ([.bRC] ++ encodeNat i ++ certRest ++ [.bR])
  have s4 := rstep .hStepRule .bRC [.bRC, .wipeRefR]
    ([.bL] ++ leftTape ++ encodeRules preRL)
    (encodeNat i ++ certRest ++ [.bR])
  have hp : ∀ x ∈ leftTape ++ encodeRules preRL ++ [.bRC], isInnerPassive x = true := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h1 | h2) | rfl
    · exact hleft x h1
    · exact rule_isInnerPassive (encodeRules_isRuleMark preRL x h2)
    · rfl
  have hsuf : ∀ x ∈ encodeNat i ++ certRest, isInnerPassive x = true := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact data_isInnerPassive (encodeNat_isData i x h1)
    · exact hcert x h2
  have s5 := reach_wipeRefR (leftTape ++ encodeRules preRL ++ [.bRC]) (encodeNat i ++ certRest) hp hsuf
  exact rcast (rtrans s1 (rtrans s2 (rtrans s3 (rtrans s4 s5))))
    (by simp only [encodeNat, List.replicate_succ, List.cons_append, encodeRules, List.flatMap_nil,
      List.append_assoc, List.nil_append])
    rfl

theorem phase0_lookup_rule_at (hHead : Mark) (hh : hHead = .hStep ∨ hHead = .hIdx) :
    ∀ (i : Nat) (preRL sufRL : Rules) (leftTape certRest : List Mark),
      (∀ x ∈ leftTape, isInnerPassive x = true) →
      (∀ x ∈ certRest, isInnerPassive x = true) →
      (i < sufRL.length →
        ∃ (taken : Rules) (lr : Word × Word) (dropped : Rules),
          sufRL = taken ++ [lr] ++ dropped ∧ taken.length = i ∧
          Reach (inRules checkerRules)
            ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules sufRL ++
              [.bRC, hHead] ++ encodeNat i ++ certRest ++ [.bR])
            ([.bL] ++ leftTape ++ encodeRules (preRL ++ taken) ++ [.curR] ++ encodeRule lr ++
              encodeRules dropped ++ [.bRC, .hReadK] ++ certRest ++ [.bR])) ∧
      (sufRL.length ≤ i →
        Reach (inRules checkerRules)
          ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules sufRL ++
            [.bRC, hHead] ++ encodeNat i ++ certRest ++ [.bR])
          [.refuseMark])
  | 0, preRL, sufRL, leftTape, certRest, hleft, hcert => by
      constructor
      · intro hlt
        cases sufRL with
        | nil => cases hlt
        | cons lr dropped =>
            refine ⟨[], lr, dropped, rfl, rfl, ?_⟩
            simpa only [List.append_nil, List.append_assoc] using
              phase0_base_hit hHead hh preRL lr dropped leftTape certRest
      · intro hle
        cases sufRL with
        | cons _ _ => simp at hle
        | nil => exact phase0_base_empty hHead hh preRL leftTape certRest hleft hcert
  | i + 1, preRL, sufRL, leftTape, certRest, hleft, hcert => by
      constructor
      · intro hlt
        cases sufRL with
        | nil => cases hlt
        | cons lr dropped =>
            have hstep1 := phase0_adv_hit hHead hh i preRL lr dropped leftTape certRest
            have ih := (phase0_lookup_rule_at .hIdx (Or.inr rfl) i (preRL ++ [lr]) dropped
              leftTape certRest hleft hcert).1 (by simp at hlt; omega)
            obtain ⟨taken, lr', dropped', hsuf_eq, hlen, hreach2⟩ := ih
            refine ⟨lr :: taken, lr', dropped', by simp [hsuf_eq], by simp [hlen], ?_⟩
            exact rcast (rtrans hstep1 hreach2) rfl
              (by simp only [encodeRules, List.append_assoc, List.cons_append, List.nil_append])
      · intro hle
        cases sufRL with
        | nil => exact phase0_adv_empty hHead hh i preRL leftTape certRest hleft hcert
        | cons lr dropped =>
            have hstep1 := phase0_adv_hit hHead hh i preRL lr dropped leftTape certRest
            have ih := (phase0_lookup_rule_at .hIdx (Or.inr rfl) i (preRL ++ [lr]) dropped
              leftTape certRest hleft hcert).2 (by simp at hle; omega)
            exact rtrans hstep1 ih

theorem phase0_lookup_rule
    (i : Nat) (preRL sufRL : Rules) (leftTape certRest : List Mark)
    (hleft : ∀ x ∈ leftTape, isInnerPassive x = true)
    (hcert : ∀ x ∈ certRest, isInnerPassive x = true) :
    (i < sufRL.length →
      ∃ (taken : Rules) (lr : Word × Word) (dropped : Rules),
        sufRL = taken ++ [lr] ++ dropped ∧ taken.length = i ∧
        Reach (inRules checkerRules)
          ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules sufRL ++
            [.bRC, .hStep] ++ encodeNat i ++ certRest ++ [.bR])
          ([.bL] ++ leftTape ++ encodeRules (preRL ++ taken) ++ [.curR] ++ encodeRule lr ++
            encodeRules dropped ++ [.bRC, .hReadK] ++ certRest ++ [.bR])) ∧
    (sufRL.length ≤ i →
      Reach (inRules checkerRules)
        ([.bL] ++ leftTape ++ encodeRules preRL ++ [.curR] ++ encodeRules sufRL ++
          [.bRC, .hStep] ++ encodeNat i ++ certRest ++ [.bR])
        [.refuseMark]) :=
  phase0_lookup_rule_at .hStep (Or.inl rfl) i preRL sufRL leftTape certRest hleft hcert

/-! ### Phase 1: Seek offset `k` in `w` (with clamping at `bWR`) -/

private theorem passLeft_hStartMatch {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [.hStartMatch] ++ suf) (pre ++ [.hStartMatch] ++ xs ++ suf) :=
  passLeft_ruleMarks2 .hStartMatch
    (rmem .u .hStartMatch [.hStartMatch, .u]) (rmem .wSep .hStartMatch [.hStartMatch, .wSep])
    (rmem .rMid .hStartMatch [.hStartMatch, .rMid]) (rmem .rEnd .hStartMatch [.hStartMatch, .rEnd]) hxs pre suf

private theorem phase1_base (wPre wSuf : Word) (preT rLeft rRight certRest : List Mark)
    (hrr : ∀ x ∈ rRight, isRuleMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord wSuf ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat 0 ++ certRest ++ [.bR])
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord (wPre ++ wSuf.take 0) ++ [.curW] ++
        encodeWord (wSuf.drop 0) ++ [.bWR] ++ rLeft ++ [.curR, .hMatchReadL] ++
        rRight ++ [.bRC] ++ certRest ++ [.bR]) := by
  have s1 := rstep .hReadK .wSep [.hStartMatch]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord wSuf ++ [.bWR] ++
      rLeft ++ [.curR] ++ rRight ++ [.bRC])
    (certRest ++ [.bR])
  have s2 := rstep .bRC .hStartMatch [.hStartMatch, .bRC]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord wSuf ++ [.bWR] ++
      rLeft ++ [.curR] ++ rRight)
    (certRest ++ [.bR])
  have s3 := passLeft_hStartMatch hrr
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord wSuf ++ [.bWR] ++ rLeft ++ [.curR])
    ([.bRC] ++ certRest ++ [.bR])
  have s4 := rstep .curR .hStartMatch [.curR, .hMatchReadL]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord wSuf ++ [.bWR] ++ rLeft)
    (rRight ++ [.bRC] ++ certRest ++ [.bR])
  exact rcast (rtrans s1 (rtrans s2 (rtrans s3 s4)))
    (by simp only [encodeNat, List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append])
    (by simp only [List.take_zero, List.drop_zero, List.append_nil, List.nil_append,
      List.append_assoc, List.cons_append])

private theorem phase1_walk_to_curW (k : Nat) (wPre : Word) (wMid preT rLeft rRight certRest : List Mark)
    (hwMid : ∀ m ∈ wMid, isDataMark m = true)
    (hrl : ∀ x ∈ rLeft, isRuleMark x = true)
    (hrr : ∀ x ∈ rRight, isRuleMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ wMid ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat (k + 1) ++ certRest ++ [.bR])
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.hStepW] ++ wMid ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC] ++ encodeNat k ++ certRest ++ [.bR]) := by
  have a1 := rstep .hReadK .u [.hAdvW]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ wMid ++ [.bWR] ++
      rLeft ++ [.curR] ++ rRight ++ [.bRC])
    (encodeNat k ++ certRest ++ [.bR])
  have hmem_adv : ∀ m ∈ wMid ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight ++ [.bRC],
      ([m, .hAdvW], [.hAdvW, m]) ∈ checkerRules := by
    intro m hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with ((((h1 | rfl) | h2) | rfl) | h3) | rfl
    · rcases eq_u_or_wSep_of_isData (hwMid m h1) with rfl | rfl
      · exact rmem .u .hAdvW [.hAdvW, .u]
      · exact rmem .wSep .hAdvW [.hAdvW, .wSep]
    · exact rmem .bWR .hAdvW [.hAdvW, .bWR]
    · rcases eq_ruleMark_of_isRule (hrl m h2) with rfl | rfl | rfl | rfl
      · exact rmem .u .hAdvW [.hAdvW, .u]
      · exact rmem .wSep .hAdvW [.hAdvW, .wSep]
      · exact rmem .rMid .hAdvW [.hAdvW, .rMid]
      · exact rmem .rEnd .hAdvW [.hAdvW, .rEnd]
    · exact rmem .curR .hAdvW [.hAdvW, .curR]
    · rcases eq_ruleMark_of_isRule (hrr m h3) with rfl | rfl | rfl | rfl
      · exact rmem .u .hAdvW [.hAdvW, .u]
      · exact rmem .wSep .hAdvW [.hAdvW, .wSep]
      · exact rmem .rMid .hAdvW [.hAdvW, .rMid]
      · exact rmem .rEnd .hAdvW [.hAdvW, .rEnd]
    · exact rmem .bRC .hAdvW [.hAdvW, .bRC]
  have a2 := reach_passLeft .hAdvW (wMid ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight ++ [.bRC])
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW])
    (encodeNat k ++ certRest ++ [.bR]) hmem_adv
  have a3 := rstep .curW .hAdvW [.hStepW]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre)
    (wMid ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight ++ [.bRC] ++ encodeNat k ++ certRest ++ [.bR])
  exact rcast (rtrans a1 (rtrans a2 a3))
    (by simp only [encodeNat, List.replicate_succ, List.cons_append, List.nil_append, List.append_assoc])
    (by simp only [List.append_assoc, List.cons_append, List.nil_append])

private theorem phase1_walk_back (k : Nat) (wPrefix wSuffix preT rLeft rRight certRest : List Mark)
    (hwSuf : ∀ m ∈ wSuffix, isDataMark m = true)
    (hrl : ∀ x ∈ rLeft, isRuleMark x = true)
    (hrr : ∀ x ∈ rRight, isRuleMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ preT ++ [.bTW] ++ wPrefix ++ [.curW, .hBackToK] ++ wSuffix ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC] ++ encodeNat k ++ certRest ++ [.bR])
      ([.bL] ++ preT ++ [.bTW] ++ wPrefix ++ [.curW] ++ wSuffix ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat k ++ certRest ++ [.bR]) := by
  have hmem_back : ∀ m ∈ wSuffix ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight,
      ([.hBackToK, m], [m, .hBackToK]) ∈ checkerRules := by
    intro m hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (((h1 | rfl) | h2) | rfl) | h3
    · rcases eq_u_or_wSep_of_isData (hwSuf m h1) with rfl | rfl
      · exact rmem .hBackToK .u [.u, .hBackToK]
      · exact rmem .hBackToK .wSep [.wSep, .hBackToK]
    · exact rmem .hBackToK .bWR [.bWR, .hBackToK]
    · rcases eq_ruleMark_of_isRule (hrl m h2) with rfl | rfl | rfl | rfl
      · exact rmem .hBackToK .u [.u, .hBackToK]
      · exact rmem .hBackToK .wSep [.wSep, .hBackToK]
      · exact rmem .hBackToK .rMid [.rMid, .hBackToK]
      · exact rmem .hBackToK .rEnd [.rEnd, .hBackToK]
    · exact rmem .hBackToK .curR [.curR, .hBackToK]
    · rcases eq_ruleMark_of_isRule (hrr m h3) with rfl | rfl | rfl | rfl
      · exact rmem .hBackToK .u [.u, .hBackToK]
      · exact rmem .hBackToK .wSep [.wSep, .hBackToK]
      · exact rmem .hBackToK .rMid [.rMid, .hBackToK]
      · exact rmem .hBackToK .rEnd [.rEnd, .hBackToK]
  have b1 := reach_passRight .hBackToK (wSuffix ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight)
    ([.bL] ++ preT ++ [.bTW] ++ wPrefix ++ [.curW])
    ([.bRC] ++ encodeNat k ++ certRest ++ [.bR]) hmem_back
  have b2 := rstep .hBackToK .bRC [.bRC, .hReadK]
    ([.bL] ++ preT ++ [.bTW] ++ wPrefix ++ [.curW] ++ wSuffix ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight)
    (encodeNat k ++ certRest ++ [.bR])
  exact rcast (rtrans b1 b2)
    (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    (by simp only [List.append_assoc, List.cons_append, List.nil_append])

private theorem phase1_clamp_nil (k : Nat) (wPre : Word) (preT rLeft rRight certRest : List Mark)
    (hrl : ∀ x ∈ rLeft, isRuleMark x = true)
    (hrr : ∀ x ∈ rRight, isRuleMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord [] ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat (k + 1) ++ certRest ++ [.bR])
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord [] ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat k ++ certRest ++ [.bR]) := by
  have w1 := phase1_walk_to_curW k wPre (encodeWord []) preT rLeft rRight certRest
    (encodeWord_isData []) hrl hrr
  have w2 := rstep .hStepW .bWR [.curW, .bWR, .hBackToK]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre)
    (rLeft ++ [.curR] ++ rRight ++ [.bRC] ++ encodeNat k ++ certRest ++ [.bR])
  have hmem_back : ∀ m ∈ rLeft ++ [.curR] ++ rRight, ([.hBackToK, m], [m, .hBackToK]) ∈ checkerRules := by
    intro m hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (h1 | rfl) | h2
    · rcases eq_ruleMark_of_isRule (hrl m h1) with rfl | rfl | rfl | rfl
      · exact rmem .hBackToK .u [.u, .hBackToK]
      · exact rmem .hBackToK .wSep [.wSep, .hBackToK]
      · exact rmem .hBackToK .rMid [.rMid, .hBackToK]
      · exact rmem .hBackToK .rEnd [.rEnd, .hBackToK]
    · exact rmem .hBackToK .curR [.curR, .hBackToK]
    · rcases eq_ruleMark_of_isRule (hrr m h2) with rfl | rfl | rfl | rfl
      · exact rmem .hBackToK .u [.u, .hBackToK]
      · exact rmem .hBackToK .wSep [.wSep, .hBackToK]
      · exact rmem .hBackToK .rMid [.rMid, .hBackToK]
      · exact rmem .hBackToK .rEnd [.rEnd, .hBackToK]
  have w3 := reach_passRight .hBackToK (rLeft ++ [.curR] ++ rRight)
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW, .bWR])
    ([.bRC] ++ encodeNat k ++ certRest ++ [.bR]) hmem_back
  have w4 := rstep .hBackToK .bRC [.bRC, .hReadK]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW, .bWR] ++ rLeft ++ [.curR] ++ rRight)
    (encodeNat k ++ certRest ++ [.bR])
  exact rcast
    (rtrans w1 (rtrans w2 (rtrans w3 w4))
      (by simp only [encodeWord, List.flatMap_nil, List.append_assoc, List.cons_append, List.nil_append]))
    rfl
    (by simp only [encodeWord, List.flatMap_nil, List.append_assoc, List.cons_append, List.nil_append])

private theorem phase1_step_cons (k : Nat) (wPre : Word) (x : Nat) (xs : Word)
    (preT rLeft rRight certRest : List Mark)
    (hrl : ∀ x ∈ rLeft, isRuleMark x = true)
    (hrr : ∀ x ∈ rRight, isRuleMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord (x :: xs) ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat (k + 1) ++ certRest ++ [.bR])
      ([.bL] ++ preT ++ [.bTW] ++ encodeWord (wPre ++ [x]) ++ [.curW] ++ encodeWord xs ++ [.bWR] ++
        rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat k ++ certRest ++ [.bR]) := by
  have w1 := phase1_walk_to_curW k wPre (encodeWord (x :: xs)) preT rLeft rRight certRest
    (encodeWord_isData (x :: xs)) hrl hrr
  have hrep : encodeWord (x :: xs) = List.replicate x .u ++ [.wSep] ++ encodeWord xs := by
    simp [encodeWord, encodeNat, List.append_assoc]
  have w2 := reach_passRight .hStepW (List.replicate x .u)
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre)
    ([.wSep] ++ encodeWord xs ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight ++ [.bRC] ++ encodeNat k ++ certRest ++ [.bR])
    (fun m hm => by
      rcases List.mem_replicate.mp hm with ⟨_, rfl⟩
      exact rmem .hStepW .u [.u, .hStepW])
  have w3 := rstep .hStepW .wSep [.wSep, .curW, .hBackToK]
    ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ List.replicate x .u)
    (encodeWord xs ++ [.bWR] ++ rLeft ++ [.curR] ++ rRight ++ [.bRC] ++ encodeNat k ++ certRest ++ [.bR])
  have w4 := phase1_walk_back k (encodeWord wPre ++ (List.replicate x .u ++ [.wSep])) (encodeWord xs)
    preT rLeft rRight certRest (encodeWord_isData xs) hrl hrr
  have hwpre_eq : encodeWord (wPre ++ [x]) = encodeWord wPre ++ (List.replicate x .u ++ [.wSep]) := by
    rw [encodeWord_append]; simp [encodeWord, encodeNat]
  exact rcast
    (rtrans w1 (rtrans w2 (rtrans w3 w4))
      (by rw [hrep]; simp only [List.append_assoc, List.cons_append, List.nil_append]))
    rfl (by rw [hwpre_eq])

theorem phase1_seek_offset :
    ∀ (k : Nat) (wPre wSuf : Word) (preT rLeft rRight certRest : List Mark),
      (∀ x ∈ rLeft, isRuleMark x = true) →
      (∀ x ∈ rRight, isRuleMark x = true) →
      Reach (inRules checkerRules)
        ([.bL] ++ preT ++ [.bTW] ++ encodeWord wPre ++ [.curW] ++ encodeWord wSuf ++ [.bWR] ++
          rLeft ++ [.curR] ++ rRight ++ [.bRC, .hReadK] ++ encodeNat k ++ certRest ++ [.bR])
        ([.bL] ++ preT ++ [.bTW] ++ encodeWord (wPre ++ wSuf.take k) ++ [.curW] ++
          encodeWord (wSuf.drop k) ++ [.bWR] ++ rLeft ++ [.curR, .hMatchReadL] ++
          rRight ++ [.bRC] ++ certRest ++ [.bR])
  | 0, wPre, wSuf, preT, rLeft, rRight, certRest, _, hrr =>
      phase1_base wPre wSuf preT rLeft rRight certRest hrr
  | k + 1, wPre, [], preT, rLeft, rRight, certRest, hrl, hrr =>
      rcast
        (Reach.trans (phase1_clamp_nil k wPre preT rLeft rRight certRest hrl hrr)
          (phase1_seek_offset k wPre [] preT rLeft rRight certRest hrl hrr))
        rfl (by simp only [List.take_nil, List.drop_nil])
  | k + 1, wPre, x :: xs, preT, rLeft, rRight, certRest, hrl, hrr =>
      rcast
        (Reach.trans (phase1_step_cons k wPre x xs preT rLeft rRight certRest hrl hrr)
          (phase1_seek_offset k (wPre ++ [x]) xs preT rLeft rRight certRest hrl hrr))
        rfl (by simp only [List.take_succ_cons, List.drop_succ_cons,
          List.append_assoc, List.cons_append, List.nil_append])

/-! ### Phase 2: Match `l_i` against `w.drop k`, copy `r_i`, and reset cursors -/

private theorem passLeft_carryMatch (xCarry : Mark)
    (hu : ([.u, xCarry], [xCarry, .u]) ∈ checkerRules)
    (hs : ([.wSep, xCarry], [xCarry, .wSep]) ∈ checkerRules)
    (hb : ([.bWR, xCarry], [xCarry, .bWR]) ∈ checkerRules)
    (hr : ([.curR, xCarry], [xCarry, .curR]) ∈ checkerRules)
    (hm : ([.rMid, xCarry], [xCarry, .rMid]) ∈ checkerRules)
    (he : ([.rEnd, xCarry], [xCarry, .rEnd]) ∈ checkerRules)
    (hum : ([.uMark, xCarry], [xCarry, .uMark]) ∈ checkerRules)
    (hsm : ([.wSepMark, xCarry], [xCarry, .wSepMark]) ∈ checkerRules)
    {ys rLeft preMark : List Mark}
    (hys : ∀ z ∈ ys, isDataMark z = true)
    (hrl : ∀ z ∈ rLeft, isRuleMark z = true)
    (hpm : ∀ z ∈ preMark, isMarkedData z = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules)
      (pre ++ (ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark) ++ [xCarry] ++ suf)
      (pre ++ [xCarry] ++ (ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark) ++ suf) := by
  refine rcast (reach_passLeft xCarry (ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark) pre suf ?_)
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with (((h1 | rfl) | h2) | rfl) | h3
  · rcases eq_u_or_wSep_of_isData (hys z h1) with rfl | rfl <;> assumption
  · exact hb
  · rcases eq_ruleMark_of_isRule (hrl z h2) with rfl | rfl | rfl | rfl <;> assumption
  · exact hr
  · rcases eq_markedData_of_isMarked (hpm z h3) with rfl | rfl <;> assumption

private theorem passRight_hToRMatch {ys rLeft : List Mark}
    (hys : ∀ z ∈ ys, isDataMark z = true)
    (hrl : ∀ z ∈ rLeft, isRuleMark z = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules)
      (pre ++ [.hToRMatch] ++ (ys ++ [.bWR] ++ rLeft) ++ suf)
      (pre ++ (ys ++ [.bWR] ++ rLeft) ++ [.hToRMatch] ++ suf) := by
  refine rcast (reach_passRight .hToRMatch (ys ++ [.bWR] ++ rLeft) pre suf ?_)
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with (h1 | rfl) | h2
  · rcases eq_u_or_wSep_of_isData (hys z h1) with rfl | rfl
    · exact rmem .hToRMatch .u [.u, .hToRMatch]
    · exact rmem .hToRMatch .wSep [.wSep, .hToRMatch]
  · exact rmem .hToRMatch .bWR [.bWR, .hToRMatch]
  · rcases eq_ruleMark_of_isRule (hrl z h2) with rfl | rfl | rfl | rfl
    · exact rmem .hToRMatch .u [.u, .hToRMatch]
    · exact rmem .hToRMatch .wSep [.wSep, .hToRMatch]
    · exact rmem .hToRMatch .rMid [.rMid, .hToRMatch]
    · exact rmem .hToRMatch .rEnd [.rEnd, .hToRMatch]

private theorem passRight_hMatchReadL_marked {ms : List Mark}
    (hms : ∀ z ∈ ms, isMarkedData z = true) (pre suf : List Mark) :
    Reach (inRules checkerRules)
      (pre ++ [.hMatchReadL] ++ ms ++ suf)
      (pre ++ ms ++ [.hMatchReadL] ++ suf) :=
  passRight_markedData2 .hMatchReadL
    (rmem .hMatchReadL .uMark [.uMark, .hMatchReadL])
    (rmem .hMatchReadL .wSepMark [.wSepMark, .hMatchReadL]) hms pre suf

private theorem phase2_carry_match (x : Mark) (hx : x = .u ∨ x = .wSep)
    (xs ys preMark wHead rLeft suf : List Mark)
    (hys : ∀ z ∈ ys, isDataMark z = true)
    (hrl : ∀ z ∈ rLeft, isRuleMark z = true)
    (hpm : ∀ z ∈ preMark, isMarkedData z = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ wHead ++ [.curW] ++ ys ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [.hMatchReadL] ++ (x :: xs) ++ [.rMid] ++ suf)
      ([.bL] ++ wHead ++ [.curW] ++
        (if x == .u then [.hChkWU] else [.hChkWS]) ++ ys ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [markData x] ++ xs ++ [.rMid] ++ suf) := by
  rcases hx with rfl | rfl
  · have s1 := rstep .hMatchReadL .u [.hMatchCarryU, .uMark]
      ([.bL] ++ wHead ++ [.curW] ++ ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark)
      (xs ++ [.rMid] ++ suf)
    have s2 := passLeft_carryMatch .hMatchCarryU
      (rmem .u .hMatchCarryU [.hMatchCarryU, .u])
      (rmem .wSep .hMatchCarryU [.hMatchCarryU, .wSep])
      (rmem .bWR .hMatchCarryU [.hMatchCarryU, .bWR])
      (rmem .curR .hMatchCarryU [.hMatchCarryU, .curR])
      (rmem .rMid .hMatchCarryU [.hMatchCarryU, .rMid])
      (rmem .rEnd .hMatchCarryU [.hMatchCarryU, .rEnd])
      (rmem .uMark .hMatchCarryU [.hMatchCarryU, .uMark])
      (rmem .wSepMark .hMatchCarryU [.hMatchCarryU, .wSepMark])
      hys hrl hpm ([.bL] ++ wHead ++ [.curW]) ([.uMark] ++ xs ++ [.rMid] ++ suf)
    have s3 := rstep .curW .hMatchCarryU [.curW, .hChkWU]
      ([.bL] ++ wHead)
      (ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [.uMark] ++ xs ++ [.rMid] ++ suf)
    exact rcast (rtrans s1 (rtrans s2 s3))
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [if_beq_uu, markData,
        List.append_assoc, List.cons_append, List.nil_append])
  · have s1 := rstep .hMatchReadL .wSep [.hMatchCarryS, .wSepMark]
      ([.bL] ++ wHead ++ [.curW] ++ ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark)
      (xs ++ [.rMid] ++ suf)
    have s2 := passLeft_carryMatch .hMatchCarryS
      (rmem .u .hMatchCarryS [.hMatchCarryS, .u])
      (rmem .wSep .hMatchCarryS [.hMatchCarryS, .wSep])
      (rmem .bWR .hMatchCarryS [.hMatchCarryS, .bWR])
      (rmem .curR .hMatchCarryS [.hMatchCarryS, .curR])
      (rmem .rMid .hMatchCarryS [.hMatchCarryS, .rMid])
      (rmem .rEnd .hMatchCarryS [.hMatchCarryS, .rEnd])
      (rmem .uMark .hMatchCarryS [.hMatchCarryS, .uMark])
      (rmem .wSepMark .hMatchCarryS [.hMatchCarryS, .wSepMark])
      hys hrl hpm ([.bL] ++ wHead ++ [.curW]) ([.wSepMark] ++ xs ++ [.rMid] ++ suf)
    have s3 := rstep .curW .hMatchCarryS [.curW, .hChkWS]
      ([.bL] ++ wHead)
      (ys ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [.wSepMark] ++ xs ++ [.rMid] ++ suf)
    exact rcast (rtrans s1 (rtrans s2 s3))
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [if_beq_su, markData,
        List.append_assoc, List.cons_append, List.nil_append])

private theorem phase2_ret_match (x : Mark) (hx : x = .u ∨ x = .wSep)
    (xs ys' preMark wHead rLeft suf : List Mark)
    (hys' : ∀ z ∈ ys', isDataMark z = true)
    (hrl : ∀ z ∈ rLeft, isRuleMark z = true)
    (hpm : ∀ z ∈ preMark, isMarkedData z = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ wHead ++ [.curW] ++
        (if x == .u then [.hChkWU] else [.hChkWS]) ++ (x :: ys') ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [markData x] ++ xs ++ [.rMid] ++ suf)
      ([.bL] ++ wHead ++ [.curW] ++ ys' ++ [.bWR] ++ rLeft ++ [.curR] ++
        (preMark ++ [markData x]) ++ [.hMatchReadL] ++ xs ++ [.rMid] ++ suf) := by
  have hpm' : ∀ z ∈ preMark ++ [markData x], isMarkedData z = true := by
    intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hpm z h1
    · simp only [List.mem_singleton] at h2; subst h2
      rcases hx with rfl | rfl <;> rfl
  rcases hx with rfl | rfl
  · have t1 := rstep .hChkWU .u [.hToRMatch]
      ([.bL] ++ wHead ++ [.curW])
      (ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [.uMark] ++ xs ++ [.rMid] ++ suf)
    have t2 := passRight_hToRMatch hys' hrl
      ([.bL] ++ wHead ++ [.curW])
      ([.curR] ++ preMark ++ [.uMark] ++ xs ++ [.rMid] ++ suf)
    have t3 := rstep .hToRMatch .curR [.curR, .hMatchReadL]
      ([.bL] ++ wHead ++ [.curW] ++ ys' ++ [.bWR] ++ rLeft)
      (preMark ++ [.uMark] ++ xs ++ [.rMid] ++ suf)
    have t4 := passRight_hMatchReadL_marked hpm'
      ([.bL] ++ wHead ++ [.curW] ++ ys' ++ [.bWR] ++ rLeft ++ [.curR])
      (xs ++ [.rMid] ++ suf)
    exact rcast (rtrans t1 (rtrans t2 (rtrans t3 t4)))
      (by simp only [if_beq_uu, markData, List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
  · have t1 := rstep .hChkWS .wSep [.hToRMatch]
      ([.bL] ++ wHead ++ [.curW])
      (ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [.wSepMark] ++ xs ++ [.rMid] ++ suf)
    have t2 := passRight_hToRMatch hys' hrl
      ([.bL] ++ wHead ++ [.curW])
      ([.curR] ++ preMark ++ [.wSepMark] ++ xs ++ [.rMid] ++ suf)
    have t3 := rstep .hToRMatch .curR [.curR, .hMatchReadL]
      ([.bL] ++ wHead ++ [.curW] ++ ys' ++ [.bWR] ++ rLeft)
      (preMark ++ [.wSepMark] ++ xs ++ [.rMid] ++ suf)
    have t4 := passRight_hMatchReadL_marked hpm'
      ([.bL] ++ wHead ++ [.curW] ++ ys' ++ [.bWR] ++ rLeft ++ [.curR])
      (xs ++ [.rMid] ++ suf)
    exact rcast (rtrans t1 (rtrans t2 (rtrans t3 t4)))
      (by simp only [if_beq_su, markData, List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])

theorem phase2_match_prefix_success :
    ∀ (xs preMark restW wHead rLeft sufRule : List Mark),
      (∀ x ∈ xs, isDataMark x = true) →
      (∀ m ∈ preMark, isMarkedData m = true) →
      (∀ x ∈ restW, isDataMark x = true) →
      (∀ m ∈ rLeft, isRuleMark m = true) →
      Reach (inRules checkerRules)
        ([.bL] ++ wHead ++ [.curW] ++ (xs ++ restW) ++ [.bWR] ++ rLeft ++ [.curR] ++
          preMark ++ [.hMatchReadL] ++ xs ++ [.rMid] ++ sufRule)
        ([.bL] ++ wHead ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++
          (preMark ++ xs.map markData) ++ [.hMatchReadL, .rMid] ++ sufRule)
  | [], _, _, _, _, _, _, _, _, _ => by simp; exact Reach.refl _
  | x :: xs, preMark, restW, wHead, rLeft, sufRule, hxs, hpm, hrw, hrl => by
      have hx : isDataMark x = true := hxs x (List.Mem.head _)
      have hxs' : ∀ y ∈ xs, isDataMark y = true := fun y hy => hxs y (List.Mem.tail _ hy)
      have hx_or := eq_u_or_wSep_of_isData hx
      have hys : ∀ z ∈ xs ++ restW, isDataMark z = true := fun z hz => by
        rcases List.mem_append.mp hz with h1 | h2
        · exact hxs' z h1
        · exact hrw z h2
      have hc := phase2_carry_match x hx_or xs (x :: xs ++ restW) preMark wHead rLeft sufRule
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | h1
          · exact hx
          · exact hys z h1)
        hrl hpm
      have hr := phase2_ret_match x hx_or xs (xs ++ restW) preMark wHead rLeft sufRule hys hrl hpm
      have hpm' : ∀ z ∈ preMark ++ [markData x], isMarkedData z = true := by
        intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hpm z h1
        · simp only [List.mem_singleton] at h2; subst h2
          rcases hx_or with rfl | rfl <;> rfl
      have ih := phase2_match_prefix_success xs (preMark ++ [markData x]) restW wHead rLeft sufRule
        hxs' hpm' hrw hrl
      exact rcast (rtrans hc (rtrans hr ih))
        (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append])

private theorem phase2_fail_nil (x : Mark) (hx : x = .u ∨ x = .wSep)
    (xs preMark wHead rLeft sufRule : List Mark)
    (hwh : ∀ m ∈ wHead, isInnerPassive m = true)
    (hsuf : ∀ z ∈ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule,
      isInnerPassive z = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ wHead ++ [.curW] ++
        (if x == .u then [.hChkWU] else [.hChkWS]) ++ [] ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule ++ [.bR])
      [.refuseMark] := by
  have href : Reach (inRules checkerRules)
      ([.bL] ++ wHead ++ [.curW] ++
        (if x == .u then [.hChkWU] else [.hChkWS]) ++ [] ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule ++ [.bR])
      ([.bL] ++ (wHead ++ [.curW, .bWR]) ++ [.wipeRefR] ++
        (rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule) ++ [.bR]) := by
    rcases hx with rfl | rfl
    · exact rcast (rstep .hChkWU .bWR [.bWR, .wipeRefR]
        ([.bL] ++ wHead ++ [.curW])
        (rLeft ++ [.curR] ++ preMark ++ [.uMark] ++ xs ++ [.rMid] ++ sufRule ++ [.bR]))
        (by simp only [if_beq_uu, markData,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [markData, List.append_assoc, List.cons_append, List.nil_append])
    · exact rcast (rstep .hChkWS .bWR [.bWR, .wipeRefR]
        ([.bL] ++ wHead ++ [.curW])
        (rLeft ++ [.curR] ++ preMark ++ [.wSepMark] ++ xs ++ [.rMid] ++ sufRule ++ [.bR]))
        (by simp only [if_beq_su, markData,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [markData, List.append_assoc, List.cons_append, List.nil_append])
  have hwipe := reach_wipeRefR (wHead ++ [.curW, .bWR])
    (rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule)
    (innerPassive_append hwh (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rfl))
    hsuf
  exact rtrans href hwipe

private theorem phase2_fail_mismatch (x y : Mark)
    (hx : x = .u ∨ x = .wSep) (hy : y = .u ∨ y = .wSep) (hne : x ≠ y)
    (xs ys' preMark wHead rLeft sufRule : List Mark)
    (hwh : ∀ m ∈ wHead, isInnerPassive m = true)
    (hsuf : ∀ z ∈ ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule,
      isInnerPassive z = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ wHead ++ [.curW] ++
        (if x == .u then [.hChkWU] else [.hChkWS]) ++ (y :: ys') ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule ++ [.bR])
      [.refuseMark] := by
  have href : Reach (inRules checkerRules)
      ([.bL] ++ wHead ++ [.curW] ++
        (if x == .u then [.hChkWU] else [.hChkWS]) ++ (y :: ys') ++ [.bWR] ++ rLeft ++ [.curR] ++
        preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule ++ [.bR])
      ([.bL] ++ (wHead ++ [.curW, y]) ++ [.wipeRefR] ++
        (ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule) ++ [.bR]) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact rcast (rstep .hChkWU .wSep [.wSep, .wipeRefR]
        ([.bL] ++ wHead ++ [.curW])
        (ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [.uMark] ++ xs ++ [.rMid] ++ sufRule ++ [.bR]))
        (by simp only [if_beq_uu, markData,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [markData, List.append_assoc, List.cons_append, List.nil_append])
    · exact rcast (rstep .hChkWS .u [.u, .wipeRefR]
        ([.bL] ++ wHead ++ [.curW])
        (ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [.wSepMark] ++ xs ++ [.rMid] ++ sufRule ++ [.bR]))
        (by simp only [if_beq_su, markData,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [markData, List.append_assoc, List.cons_append, List.nil_append])
    · exact absurd rfl hne
  have hy_in : isInnerPassive y = true := by rcases hy with rfl | rfl <;> rfl
  have hwipe := reach_wipeRefR (wHead ++ [.curW, y])
    (ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule)
    (innerPassive_append hwh (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rfl
      · exact hy_in))
    hsuf
  exact rtrans href hwipe

theorem phase2_match_prefix_fail :
    ∀ (xs ys preMark wHead rLeft sufRule : List Mark),
      (∀ x ∈ xs, isDataMark x = true) →
      (∀ y ∈ ys, isDataMark y = true) →
      (∀ m ∈ preMark, isMarkedData m = true) →
      (∀ m ∈ wHead, isInnerPassive m = true) →
      (∀ m ∈ rLeft, isRuleMark m = true) →
      (∀ m ∈ sufRule, isInnerPassive m = true) →
      (¬ ∃ rest, ys = xs ++ rest) →
      Reach (inRules checkerRules)
        ([.bL] ++ wHead ++ [.curW] ++ ys ++ [.bWR] ++ rLeft ++ [.curR] ++
          preMark ++ [.hMatchReadL] ++ xs ++ [.rMid] ++ sufRule ++ [.bR])
        [.refuseMark]
  | [], ys, _, _, _, _, _, _, _, _, _, _, hno =>
      False.elim (hno ⟨ys, rfl⟩)
  | x :: xs, ys, preMark, wHead, rLeft, sufRule, hxs, hys, hpm, hwh, hrl, hsuf, hno => by
      have hx : isDataMark x = true := hxs x (List.Mem.head _)
      have hxs' : ∀ z ∈ xs, isDataMark z = true := fun z hz => hxs z (List.Mem.tail _ hz)
      have hx_or := eq_u_or_wSep_of_isData hx
      have hmark_x : isInnerPassive (markData x) = true := by rcases hx_or with rfl | rfl <;> rfl
      have carry_to_chk := phase2_carry_match x hx_or xs ys preMark wHead rLeft (sufRule ++ [.bR])
        hys hrl hpm
      have hsuf_inner : ∀ z ∈ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule,
          isInnerPassive z = true :=
        innerPassive_append
          (innerPassive_append
            (innerPassive_append
              (innerPassive_append
                (innerPassive_append
                  (innerPassive_append (fun z hz => rule_isInnerPassive (hrl z hz))
                    (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; rfl))
                  (fun z hz => markedData_isInnerPassive (hpm z hz)))
                (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hmark_x))
              (fun z hz => data_isInnerPassive (hxs' z hz)))
            (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; rfl))
          hsuf
      cases ys with
      | nil =>
          exact rcast (rtrans carry_to_chk (phase2_fail_nil x hx_or xs preMark wHead rLeft sufRule hwh hsuf_inner))
            (by simp only [List.append_assoc]) rfl
      | cons y ys' =>
          have hy : isDataMark y = true := hys y (List.Mem.head _)
          have hys' : ∀ z ∈ ys', isDataMark z = true := fun z hz => hys z (List.Mem.tail _ hz)
          have hy_or := eq_u_or_wSep_of_isData hy
          by_cases hxy : x = y
          · subst hxy
            have hno' : ¬ ∃ rest, ys' = xs ++ rest := fun ⟨rest, h⟩ =>
              hno ⟨rest, by simp only [h, List.cons_append]⟩
            have h_back := phase2_ret_match x hx_or xs ys' preMark wHead rLeft (sufRule ++ [.bR])
              hys' hrl hpm
            have hpm' : ∀ z ∈ preMark ++ [markData x], isMarkedData z = true := by
              intro z hz
              rcases List.mem_append.mp hz with h1 | h2
              · exact hpm z h1
              · simp only [List.mem_singleton] at h2; subst h2
                rcases hx_or with rfl | rfl <;> rfl
            have ih := phase2_match_prefix_fail xs ys' (preMark ++ [markData x]) wHead rLeft sufRule
              hxs' hys' hpm' hwh hrl hsuf hno'
            exact rcast (rtrans carry_to_chk (rtrans h_back ih))
              (by simp only [List.append_assoc]) rfl
          · have hsuf_miss :
                ∀ z ∈ ys' ++ [.bWR] ++ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule,
                  isInnerPassive z = true := by
              intro z hz
              have hz' : z ∈ ys' ∨ z = .bWR ∨
                  z ∈ rLeft ++ [.curR] ++ preMark ++ [markData x] ++ xs ++ [.rMid] ++ sufRule := by
                simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] using hz
              rcases hz' with h1 | rfl | h2
              · exact data_isInnerPassive (hys' z h1)
              · rfl
              · exact hsuf_inner z h2
            exact rcast (rtrans carry_to_chk
              (phase2_fail_mismatch x y hx_or hy_or hxy xs ys' preMark wHead rLeft sufRule hwh hsuf_miss))
              (by simp only [List.append_assoc]) rfl

private theorem passLeft_carryCopy (xCarry : Mark)
    (hu : ([.u, xCarry], [xCarry, .u]) ∈ checkerRules)
    (hs : ([.wSep, xCarry], [xCarry, .wSep]) ∈ checkerRules)
    (hb : ([.bWR, xCarry], [xCarry, .bWR]) ∈ checkerRules)
    (hr : ([.curR, xCarry], [xCarry, .curR]) ∈ checkerRules)
    (hm : ([.rMid, xCarry], [xCarry, .rMid]) ∈ checkerRules)
    (he : ([.rEnd, xCarry], [xCarry, .rEnd]) ∈ checkerRules)
    (hum : ([.uMark, xCarry], [xCarry, .uMark]) ∈ checkerRules)
    (hsm : ([.wSepMark, xCarry], [xCarry, .wSepMark]) ∈ checkerRules)
    {restW rLeft lMarked preRMark : List Mark}
    (hrw : ∀ z ∈ restW, isDataMark z = true)
    (hrl : ∀ z ∈ rLeft, isRuleMark z = true)
    (hlm : ∀ z ∈ lMarked, isMarkedData z = true)
    (hpm : ∀ z ∈ preRMark, isMarkedData z = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules)
      (pre ++ (restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark) ++ [xCarry] ++ suf)
      (pre ++ [xCarry] ++ (restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark) ++ suf) := by
  refine rcast (reach_passLeft xCarry (restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark) pre suf ?_)
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with (((((h1 | rfl) | h2) | rfl) | h3) | rfl) | h4
  · rcases eq_u_or_wSep_of_isData (hrw z h1) with rfl | rfl <;> assumption
  · exact hb
  · rcases eq_ruleMark_of_isRule (hrl z h2) with rfl | rfl | rfl | rfl <;> assumption
  · exact hr
  · rcases eq_markedData_of_isMarked (hlm z h3) with rfl | rfl <;> assumption
  · exact hm
  · rcases eq_markedData_of_isMarked (hpm z h4) with rfl | rfl <;> assumption

private theorem passRight_hToRCopy {restW rLeft : List Mark}
    (hrw : ∀ z ∈ restW, isDataMark z = true)
    (hrl : ∀ z ∈ rLeft, isRuleMark z = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules)
      (pre ++ [.hToRCopy] ++ (restW ++ [.bWR] ++ rLeft) ++ suf)
      (pre ++ (restW ++ [.bWR] ++ rLeft) ++ [.hToRCopy] ++ suf) := by
  refine rcast (reach_passRight .hToRCopy (restW ++ [.bWR] ++ rLeft) pre suf ?_)
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with (h1 | rfl) | h2
  · rcases eq_u_or_wSep_of_isData (hrw z h1) with rfl | rfl
    · exact rmem .hToRCopy .u [.u, .hToRCopy]
    · exact rmem .hToRCopy .wSep [.wSep, .hToRCopy]
  · exact rmem .hToRCopy .bWR [.bWR, .hToRCopy]
  · rcases eq_ruleMark_of_isRule (hrl z h2) with rfl | rfl | rfl | rfl
    · exact rmem .hToRCopy .u [.u, .hToRCopy]
    · exact rmem .hToRCopy .wSep [.wSep, .hToRCopy]
    · exact rmem .hToRCopy .rMid [.rMid, .hToRCopy]
    · exact rmem .hToRCopy .rEnd [.rEnd, .hToRCopy]

private theorem phase2_copy_one (y : Mark) (hy : y = .u ∨ y = .wSep)
    (ys preRMark wPre restW rLeft lMarked sufRule : List Mark)
    (hpm : ∀ m ∈ preRMark, isMarkedData m = true)
    (hrw : ∀ x ∈ restW, isDataMark x = true)
    (hrl : ∀ m ∈ rLeft, isRuleMark m = true)
    (hlm : ∀ m ∈ lMarked, isMarkedData m = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ wPre ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++
        lMarked ++ [.rMid] ++ preRMark ++ [.hCopyReadR] ++ (y :: ys) ++ [.rEnd] ++ sufRule)
      ([.bL] ++ (wPre ++ [y]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++
        lMarked ++ [.rMid] ++ (preRMark ++ [markData y]) ++ [.hCopyReadR] ++ ys ++ [.rEnd] ++ sufRule) := by
  have hpm' : ∀ z ∈ preRMark ++ [markData y], isMarkedData z = true := by
    intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hpm z h1
    · simp only [List.mem_singleton] at h2; subst h2
      rcases hy with rfl | rfl <;> rfl
  rcases hy with rfl | rfl
  · have c1 := rstep .hCopyReadR .u [.hCopyCarryU, .uMark]
      ([.bL] ++ wPre ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark)
      (ys ++ [.rEnd] ++ sufRule)
    have c2 := passLeft_carryCopy .hCopyCarryU
      (rmem .u .hCopyCarryU [.hCopyCarryU, .u])
      (rmem .wSep .hCopyCarryU [.hCopyCarryU, .wSep])
      (rmem .bWR .hCopyCarryU [.hCopyCarryU, .bWR])
      (rmem .curR .hCopyCarryU [.hCopyCarryU, .curR])
      (rmem .rMid .hCopyCarryU [.hCopyCarryU, .rMid])
      (rmem .rEnd .hCopyCarryU [.hCopyCarryU, .rEnd])
      (rmem .uMark .hCopyCarryU [.hCopyCarryU, .uMark])
      (rmem .wSepMark .hCopyCarryU [.hCopyCarryU, .wSepMark])
      hrw hrl hlm hpm ([.bL] ++ wPre ++ [.curW]) ([.uMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c3 := rstep .curW .hCopyCarryU [.u, .curW, .hToRCopy]
      ([.bL] ++ wPre)
      (restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark ++ [.uMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c4 := passRight_hToRCopy hrw hrl
      ([.bL] ++ (wPre ++ [.u]) ++ [.curW])
      ([.curR] ++ lMarked ++ [.rMid] ++ preRMark ++ [.uMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c5 := rstep .hToRCopy .curR [.curR, .hSkipToMid]
      ([.bL] ++ (wPre ++ [.u]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft)
      (lMarked ++ [.rMid] ++ preRMark ++ [.uMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c6 := passRight_markedData2 .hSkipToMid
      (rmem .hSkipToMid .uMark [.uMark, .hSkipToMid])
      (rmem .hSkipToMid .wSepMark [.wSepMark, .hSkipToMid])
      hlm
      ([.bL] ++ (wPre ++ [.u]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR])
      ([.rMid] ++ preRMark ++ [.uMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c7 := rstep .hSkipToMid .rMid [.rMid, .hCopyReadR]
      ([.bL] ++ (wPre ++ [.u]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked)
      (preRMark ++ [.uMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c8 := passRight_markedData2 .hCopyReadR
      (rmem .hCopyReadR .uMark [.uMark, .hCopyReadR])
      (rmem .hCopyReadR .wSepMark [.wSepMark, .hCopyReadR])
      hpm'
      ([.bL] ++ (wPre ++ [.u]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid])
      (ys ++ [.rEnd] ++ sufRule)
    exact rcast (rtrans c1 (rtrans c2 (rtrans c3 (rtrans c4 (rtrans c5 (rtrans c6 (rtrans c7 c8)))))))
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [markData, List.append_assoc, List.cons_append, List.nil_append])
  · have c1 := rstep .hCopyReadR .wSep [.hCopyCarryS, .wSepMark]
      ([.bL] ++ wPre ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark)
      (ys ++ [.rEnd] ++ sufRule)
    have c2 := passLeft_carryCopy .hCopyCarryS
      (rmem .u .hCopyCarryS [.hCopyCarryS, .u])
      (rmem .wSep .hCopyCarryS [.hCopyCarryS, .wSep])
      (rmem .bWR .hCopyCarryS [.hCopyCarryS, .bWR])
      (rmem .curR .hCopyCarryS [.hCopyCarryS, .curR])
      (rmem .rMid .hCopyCarryS [.hCopyCarryS, .rMid])
      (rmem .rEnd .hCopyCarryS [.hCopyCarryS, .rEnd])
      (rmem .uMark .hCopyCarryS [.hCopyCarryS, .uMark])
      (rmem .wSepMark .hCopyCarryS [.hCopyCarryS, .wSepMark])
      hrw hrl hlm hpm ([.bL] ++ wPre ++ [.curW]) ([.wSepMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c3 := rstep .curW .hCopyCarryS [.wSep, .curW, .hToRCopy]
      ([.bL] ++ wPre)
      (restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid] ++ preRMark ++ [.wSepMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c4 := passRight_hToRCopy hrw hrl
      ([.bL] ++ (wPre ++ [.wSep]) ++ [.curW])
      ([.curR] ++ lMarked ++ [.rMid] ++ preRMark ++ [.wSepMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c5 := rstep .hToRCopy .curR [.curR, .hSkipToMid]
      ([.bL] ++ (wPre ++ [.wSep]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft)
      (lMarked ++ [.rMid] ++ preRMark ++ [.wSepMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c6 := passRight_markedData2 .hSkipToMid
      (rmem .hSkipToMid .uMark [.uMark, .hSkipToMid])
      (rmem .hSkipToMid .wSepMark [.wSepMark, .hSkipToMid])
      hlm
      ([.bL] ++ (wPre ++ [.wSep]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR])
      ([.rMid] ++ preRMark ++ [.wSepMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c7 := rstep .hSkipToMid .rMid [.rMid, .hCopyReadR]
      ([.bL] ++ (wPre ++ [.wSep]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked)
      (preRMark ++ [.wSepMark] ++ ys ++ [.rEnd] ++ sufRule)
    have c8 := passRight_markedData2 .hCopyReadR
      (rmem .hCopyReadR .uMark [.uMark, .hCopyReadR])
      (rmem .hCopyReadR .wSepMark [.wSepMark, .hCopyReadR])
      hpm'
      ([.bL] ++ (wPre ++ [.wSep]) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++ lMarked ++ [.rMid])
      (ys ++ [.rEnd] ++ sufRule)
    exact rcast (rtrans c1 (rtrans c2 (rtrans c3 (rtrans c4 (rtrans c5 (rtrans c6 (rtrans c7 c8)))))))
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [markData, List.append_assoc, List.cons_append, List.nil_append])

theorem phase2_copy_word_success :
    ∀ (ys preRMark wPre restW rLeft lMarked sufRule : List Mark),
      (∀ y ∈ ys, isDataMark y = true) →
      (∀ m ∈ preRMark, isMarkedData m = true) →
      (∀ x ∈ restW, isDataMark x = true) →
      (∀ m ∈ rLeft, isRuleMark m = true) →
      (∀ m ∈ lMarked, isMarkedData m = true) →
      Reach (inRules checkerRules)
        ([.bL] ++ wPre ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++
          lMarked ++ [.rMid] ++ preRMark ++ [.hCopyReadR] ++ ys ++ [.rEnd] ++ sufRule)
        ([.bL] ++ (wPre ++ ys) ++ [.curW] ++ restW ++ [.bWR] ++ rLeft ++ [.curR] ++
          lMarked ++ [.rMid] ++ (preRMark ++ ys.map markData) ++ [.hCopyReadR, .rEnd] ++ sufRule)
  | [], _, _, _, _, _, _, _, _, _, _, _ => by simp; exact Reach.refl _
  | y :: ys, preRMark, wPre, restW, rLeft, lMarked, sufRule, hys, hpm, hrw, hrl, hlm => by
      have hy : isDataMark y = true := hys y (List.Mem.head _)
      have hys' : ∀ z ∈ ys, isDataMark z = true := fun z hz => hys z (List.Mem.tail _ hz)
      have hy_or := eq_u_or_wSep_of_isData hy
      have one_sym := phase2_copy_one y hy_or ys preRMark wPre restW rLeft lMarked sufRule hpm hrw hrl hlm
      have hpm' : ∀ z ∈ preRMark ++ [markData y], isMarkedData z = true := by
        intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hpm z h1
        · simp only [List.mem_singleton] at h2; subst h2
          rcases hy_or with rfl | rfl <;> rfl
      have ih := phase2_copy_word_success ys (preRMark ++ [markData y]) (wPre ++ [y]) restW rLeft lMarked sufRule
        hys' hpm' hrw hrl hlm
      exact rcast (rtrans one_sym ih)
        rfl (by simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append])

theorem map_unmark_markData (xs : List Mark) (h : ∀ x ∈ xs, isDataMark x = true) :
    (xs.map markData).map unmarkData = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (List.Mem.head _)
      have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
      rcases eq_u_or_wSep_of_isData hx with rfl | rfl <;>
        simp [markData, unmarkData, hxs]

private theorem passLeft_hResetR {xs : List Mark} (hxs : ∀ x ∈ xs, isRuleMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [.hResetR] ++ suf) (pre ++ [.hResetR] ++ xs ++ suf) :=
  passLeft_ruleMarks2 .hResetR
    (rmem .u .hResetR [.hResetR, .u]) (rmem .wSep .hResetR [.hResetR, .wSep])
    (rmem .rMid .hResetR [.hResetR, .rMid]) (rmem .rEnd .hResetR [.hResetR, .rEnd]) hxs pre suf

private theorem passLeft_hResetW {xs : List Mark} (hxs : ∀ x ∈ xs, isDataMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [.hResetW] ++ suf) (pre ++ [.hResetW] ++ xs ++ suf) :=
  passLeft_data2 .hResetW
    (rmem .u .hResetW [.hResetW, .u]) (rmem .wSep .hResetW [.hResetW, .wSep]) hxs pre suf

private theorem passLeft_hPullW {xs : List Mark} (hxs : ∀ x ∈ xs, isDataMark x = true)
    (pre suf : List Mark) :
    Reach (inRules checkerRules) (pre ++ xs ++ [.hPullW] ++ suf) (pre ++ [.hPullW] ++ xs ++ suf) :=
  passLeft_data2 .hPullW
    (rmem .u .hPullW [.hPullW, .u]) (rmem .wSep .hPullW [.hPullW, .wSep]) hxs pre suf

theorem phase2_cleanup_and_reset
    (preT wLeft wRight : List Mark) (l r : Word) (preRL dropped : Rules) (certRest : List Mark)
    (hwl : ∀ x ∈ wLeft, isDataMark x = true)
    (hwr : ∀ x ∈ wRight, isDataMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW] ++ wRight ++ [.bWR] ++
        encodeRules preRL ++ [.curR] ++ (encodeWord l).map markData ++ [.rMid] ++
        (encodeWord r).map markData ++ [.hCopyReadR, .rEnd] ++ encodeRules dropped ++
        [.bRC] ++ certRest ++ [.bR])
      ([.bL] ++ preT ++ [.bTW, .curW] ++ (wLeft ++ wRight) ++ [.bWR, .curR] ++
        encodeRules (preRL ++ [(l, r)] ++ dropped) ++ [.bRC, .hStep] ++ certRest ++ [.bR]) := by
  have u1 := rstep .hCopyReadR .rEnd [.hUnmarkR, .rEnd]
    ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW] ++ wRight ++ [.bWR] ++
      encodeRules preRL ++ [.curR] ++ (encodeWord l).map markData ++ [.rMid] ++ (encodeWord r).map markData)
    (encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have hunmark_mem : ∀ z ∈ (encodeWord l).map markData ++ [.rMid] ++ (encodeWord r).map markData,
      ([z, .hUnmarkR], [.hUnmarkR, unmarkData z]) ∈ checkerRules := by
    intro z hz
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hz
    rcases hz with (⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩
    · rcases eq_u_or_wSep_of_isData (encodeWord_isData l a ha) with rfl | rfl
      · exact rmem .uMark .hUnmarkR [.hUnmarkR, .u]
      · exact rmem .wSepMark .hUnmarkR [.hUnmarkR, .wSep]
    · exact rmem .rMid .hUnmarkR [.hUnmarkR, .rMid]
    · rcases eq_u_or_wSep_of_isData (encodeWord_isData r a ha) with rfl | rfl
      · exact rmem .uMark .hUnmarkR [.hUnmarkR, .u]
      · exact rmem .wSepMark .hUnmarkR [.hUnmarkR, .wSep]
  have hmap : ((encodeWord l).map markData ++ [Mark.rMid] ++ (encodeWord r).map markData).map unmarkData =
      encodeWord l ++ [Mark.rMid] ++ encodeWord r := by
    simp [List.map_append, map_unmark_markData _ (encodeWord_isData l),
      map_unmark_markData _ (encodeWord_isData r), unmarkData]
  have u2 := reach_mapLeft .hUnmarkR unmarkData
    ((encodeWord l).map markData ++ [.rMid] ++ (encodeWord r).map markData)
    ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW] ++ wRight ++ [.bWR] ++ encodeRules preRL ++ [.curR])
    ([.rEnd] ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
    hunmark_mem
  have u3 := rstep .curR .hUnmarkR [.hResetR]
    ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW] ++ wRight ++ [.bWR] ++ encodeRules preRL)
    (encodeRule (l, r) ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have u4 := passLeft_hResetR (encodeRules_isRuleMark preRL)
    ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW] ++ wRight ++ [.bWR])
    (encodeRule (l, r) ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have u5 := rstep .bWR .hResetR [.hResetW, .bWR, .curR]
    ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW] ++ wRight)
    (encodeRules preRL ++ encodeRule (l, r) ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have u6 := passLeft_hResetW hwr
    ([.bL] ++ preT ++ [.bTW] ++ wLeft ++ [.curW])
    ([.bWR, .curR] ++ encodeRules preRL ++ encodeRule (l, r) ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have u7 := rstep .curW .hResetW [.hPullW]
    ([.bL] ++ preT ++ [.bTW] ++ wLeft)
    (wRight ++ [.bWR, .curR] ++ encodeRules preRL ++ encodeRule (l, r) ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have u8 := passLeft_hPullW hwl
    ([.bL] ++ preT ++ [.bTW])
    (wRight ++ [.bWR, .curR] ++ encodeRules preRL ++ encodeRule (l, r) ++ encodeRules dropped ++ [.bRC] ++ certRest ++ [.bR])
  have hrl_cat : encodeRules (preRL ++ [(l, r)] ++ dropped) =
      encodeRules preRL ++ encodeRule (l, r) ++ encodeRules dropped := by
    simp [encodeRules, List.append_assoc]
  have u9 := rstep .bTW .hPullW [.bTW, .curW, .hToStep]
    ([.bL] ++ preT)
    ((wLeft ++ wRight) ++ [.bWR, .curR] ++ encodeRules (preRL ++ [(l, r)] ++ dropped) ++ [.bRC] ++ certRest ++ [.bR])
  have u10_mem : ∀ z ∈ (wLeft ++ wRight) ++ [.bWR, .curR] ++ encodeRules (preRL ++ [(l, r)] ++ dropped),
      ([.hToStep, z], [z, .hToStep]) ∈ checkerRules := by
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((h1 | h2) | (rfl | rfl)) | h3
    · rcases eq_u_or_wSep_of_isData (hwl z h1) with rfl | rfl
      · exact rmem .hToStep .u [.u, .hToStep]
      · exact rmem .hToStep .wSep [.wSep, .hToStep]
    · rcases eq_u_or_wSep_of_isData (hwr z h2) with rfl | rfl
      · exact rmem .hToStep .u [.u, .hToStep]
      · exact rmem .hToStep .wSep [.wSep, .hToStep]
    · exact rmem .hToStep .bWR [.bWR, .hToStep]
    · exact rmem .hToStep .curR [.curR, .hToStep]
    · rcases eq_ruleMark_of_isRule (encodeRules_isRuleMark _ z h3) with rfl | rfl | rfl | rfl
      · exact rmem .hToStep .u [.u, .hToStep]
      · exact rmem .hToStep .wSep [.wSep, .hToStep]
      · exact rmem .hToStep .rMid [.rMid, .hToStep]
      · exact rmem .hToStep .rEnd [.rEnd, .hToStep]
  have u10 := reach_passRight .hToStep
    ((wLeft ++ wRight) ++ [.bWR, .curR] ++ encodeRules (preRL ++ [(l, r)] ++ dropped))
    ([.bL] ++ preT ++ [.bTW, .curW])
    ([.bRC] ++ certRest ++ [.bR]) u10_mem
  have u11 := rstep .hToStep .bRC [.bRC, .hStep]
    ([.bL] ++ preT ++ [.bTW, .curW] ++ (wLeft ++ wRight) ++ [.bWR, .curR] ++
      encodeRules (preRL ++ [(l, r)] ++ dropped))
    (certRest ++ [.bR])
  have u9_11 := rtrans u9 (rtrans u10 u11)
  have u8_11 := rtrans u8 u9_11
    (by rw [hrl_cat]; simp only [List.append_assoc, List.cons_append, List.nil_append])
  have u3_11 := rtrans u3 (rtrans u4 (rtrans u5 (rtrans u6 (rtrans u7 u8_11))))
  have u2_11 := rtrans u2 u3_11
    (by rw [hmap]; simp only [encodeRule, List.append_assoc, List.cons_append, List.nil_append])
  exact rcast (rtrans u1 u2_11)
    (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    (by simp only [List.append_assoc, List.cons_append, List.nil_append])

/-! ### Single-move simulation theorem (`applyMove_reach_some` / `applyMove_reach_none`) -/

private theorem getElem?_split {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α),
      xs[i]? = some x → i < xs.length ∧
      ∀ (taken : List α) (y : α) (dropped : List α),
        xs = taken ++ [y] ++ dropped → taken.length = i → y = x := by
  intro xs i x hget
  have hlt : i < xs.length := by
    by_cases hlt' : i < xs.length
    · exact hlt'
    · have hnone : xs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt')
      rw [hnone] at hget; cases hget
  refine ⟨hlt, ?_⟩
  intro taken y dropped heq hlen
  have h1 : (taken ++ [y] ++ dropped)[i]? = some y := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), hlen]
    simp
  rw [← heq, hget] at h1
  cases h1; rfl

theorem applyMove_reach_some {RL : Rules} {t w w' : Word} {m : Move} {ms : List Move}
    (hm : applyMove RL w m = some w') :
    Reach (inRules checkerRules) (encodeCheckerWord RL w t (m :: ms)) (encodeCheckerWord RL w' t ms) := by
  rcases m with ⟨i, k⟩
  unfold applyMove at hm
  cases hrl : RL[i]? with
  | none => rw [hrl] at hm; cases hm
  | some lr =>
      rcases lr with ⟨l, r⟩
      rw [hrl] at hm
      dsimp only at hm
      cases hsp : stripPrefix l (w.drop k) with
      | none => rw [hsp] at hm; cases hm
      | some v =>
          rw [hsp] at hm
          cases hm
          obtain ⟨hlt, huniq⟩ := getElem?_split RL i (l, r) hrl
          have hleft_passive : ∀ x ∈ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR],
              isInnerPassive x = true := by
            intro x hx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with ((h1 | (rfl | rfl)) | h2) | rfl
            · exact data_isInnerPassive (encodeWord_isData t x h1)
            · rfl
            · rfl
            · exact data_isInnerPassive (encodeWord_isData w x h2)
            · rfl
          have hcert_passive : ∀ x ∈ encodeNat k ++ encodeCert ms, isInnerPassive x = true := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact data_isInnerPassive (encodeNat_isData k x h1)
            · exact data_isInnerPassive (encodeCert_isData ms x h2)
          have p0 := (phase0_lookup_rule i [] RL
            (encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR])
            (encodeNat k ++ encodeCert ms)
            hleft_passive hcert_passive).1 hlt
          obtain ⟨taken, lr', dropped, hrl_eq, htaken_len, r0⟩ := p0
          have hlr_eq : lr' = (l, r) := huniq taken lr' dropped hrl_eq htaken_len
          subst hlr_eq
          have p1 := phase1_seek_offset k [] w (encodeWord t) (encodeRules taken)
            (encodeRule (l, r) ++ encodeRules dropped) (encodeCert ms)
            (encodeRules_isRuleMark taken)
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact encodeRule_isRuleMark (l, r) x h1
              · exact encodeRules_isRuleMark dropped x h2)
          have hdrop_eq : encodeWord (w.drop k) = encodeWord l ++ encodeWord v :=
            encodeWord_stripPrefix_some hsp
          have p2 := phase2_match_prefix_success (encodeWord l) [] (encodeWord v)
            (encodeWord t ++ [.bTW] ++ encodeWord (w.take k)) (encodeRules taken)
            (encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms ++ [.bR])
            (encodeWord_isData l) (fun _ h => by cases h) (encodeWord_isData v)
            (encodeRules_isRuleMark taken)
          have p2_step := rstep .hMatchReadL .rMid [.rMid, .hCopyReadR]
            ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord (w.take k) ++ [.curW] ++
              encodeWord v ++ [.bWR] ++ encodeRules taken ++ [.curR] ++ (encodeWord l).map markData)
            (encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms ++ [.bR])
          have p3 := phase2_copy_word_success (encodeWord r) []
            (encodeWord t ++ [.bTW] ++ encodeWord (w.take k)) (encodeWord v)
            (encodeRules taken) ((encodeWord l).map markData)
            (encodeRules dropped ++ [.bRC] ++ encodeCert ms ++ [.bR])
            (encodeWord_isData r) (fun _ h => by cases h) (encodeWord_isData v)
            (encodeRules_isRuleMark taken)
            (fun m hm => by
              rw [List.mem_map] at hm
              obtain ⟨a, ha, rfl⟩ := hm
              rcases eq_u_or_wSep_of_isData (encodeWord_isData l a ha) with rfl | rfl <;> rfl)
          have p4 := phase2_cleanup_and_reset (encodeWord t) (encodeWord (w.take k) ++ encodeWord r)
            (encodeWord v) l r taken dropped (encodeCert ms)
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact encodeWord_isData _ x h1
              · exact encodeWord_isData _ x h2)
            (encodeWord_isData v)
          have hw_split : encodeWord (w.take k ++ r ++ v) =
              (encodeWord (w.take k) ++ encodeWord r) ++ encodeWord v := by
            simp [encodeWord_append, List.append_assoc]
          have hrl_back : taken ++ [(l, r)] ++ dropped = RL := hrl_eq.symm
          unfold encodeCheckerWord
          have r0' : Reach (inRules checkerRules)
              ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR, .curR] ++
                encodeRules RL ++ [.bRC, .hStep] ++ encodeCert ((i, k) :: ms) ++ [.bR])
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord [] ++ [.curW] ++ encodeWord w ++
                [.bWR] ++ encodeRules taken ++ [.curR] ++ encodeRule (l, r) ++
                encodeRules dropped ++ [.bRC, .hReadK] ++ encodeNat k ++ encodeCert ms ++ [.bR]) :=
            rcast r0
              (by simp only [encodeRules, encodeCert, encodeMove, List.flatMap_cons,
                List.flatMap_nil, List.nil_append, List.append_assoc, List.cons_append])
              (by simp only [encodeRules, encodeWord, List.flatMap_nil,
                List.nil_append, List.append_assoc, List.cons_append])
          have p1' : Reach (inRules checkerRules)
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord [] ++ [.curW] ++ encodeWord w ++
                [.bWR] ++ encodeRules taken ++ [.curR] ++ encodeRule (l, r) ++
                encodeRules dropped ++ [.bRC, .hReadK] ++ encodeNat k ++ encodeCert ms ++ [.bR])
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord (w.take k) ++ [.curW] ++
                (encodeWord l ++ encodeWord v) ++ [.bWR] ++ encodeRules taken ++ [.curR, .hMatchReadL] ++
                [] ++ encodeWord l ++ [.rMid] ++
                (encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms ++ [.bR])) :=
            rcast p1
              (by simp only [encodeRule, List.append_assoc, List.cons_append, List.nil_append])
              (by rw [hdrop_eq]; simp only [encodeRule, List.append_assoc, List.cons_append, List.nil_append])
          have p2' : Reach (inRules checkerRules)
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord (w.take k) ++ [.curW] ++
                (encodeWord l ++ encodeWord v) ++ [.bWR] ++ encodeRules taken ++ [.curR, .hMatchReadL] ++
                [] ++ encodeWord l ++ [.rMid] ++
                (encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms ++ [.bR]))
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord (w.take k) ++ [.curW] ++
                encodeWord v ++ [.bWR] ++ encodeRules taken ++ [.curR] ++ (encodeWord l).map markData ++
                [.rMid] ++ [] ++ [.hCopyReadR] ++ encodeWord r ++ [.rEnd] ++
                (encodeRules dropped ++ [.bRC] ++ encodeCert ms ++ [.bR])) :=
            rcast (rtrans p2 p2_step)
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
          have p4' : Reach (inRules checkerRules)
              ([.bL] ++ encodeWord t ++ [.bTW] ++ (encodeWord (w.take k) ++ encodeWord r) ++ [.curW] ++
                encodeWord v ++ [.bWR] ++ encodeRules taken ++ [.curR] ++ (encodeWord l).map markData ++
                [.rMid] ++ (encodeWord r).map markData ++ [.hCopyReadR, .rEnd] ++ encodeRules dropped ++
                [.bRC] ++ encodeCert ms ++ [.bR])
              ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord (w.take k ++ r ++ v) ++ [.bWR, .curR] ++
                encodeRules RL ++ [.bRC, .hStep] ++ encodeCert ms ++ [.bR]) :=
            rcast p4
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by rw [hw_split, hrl_back])
          exact rtrans r0' (rtrans p1' (rtrans p2' (rtrans p3 p4')))

theorem applyMove_reach_none {RL : Rules} {t w : Word} {m : Move} {ms : List Move}
    (hm : applyMove RL w m = none) :
    Reach (inRules checkerRules) (encodeCheckerWord RL w t (m :: ms)) [.refuseMark] := by
  rcases m with ⟨i, k⟩
  have hleft_passive : ∀ x ∈ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR],
      isInnerPassive x = true := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((h1 | (rfl | rfl)) | h2) | rfl
    · exact data_isInnerPassive (encodeWord_isData t x h1)
    · rfl
    · rfl
    · exact data_isInnerPassive (encodeWord_isData w x h2)
    · rfl
  have hcert_passive : ∀ x ∈ encodeNat k ++ encodeCert ms, isInnerPassive x = true := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact data_isInnerPassive (encodeNat_isData k x h1)
    · exact data_isInnerPassive (encodeCert_isData ms x h2)
  unfold applyMove at hm
  cases hrl : RL[i]? with
  | none =>
      have hge : RL.length ≤ i := by
        by_cases hlt : i < RL.length
        · have hs : ∃ lr, RL[i]? = some lr :=
            ⟨RL[i]'hlt, List.getElem?_eq_getElem hlt⟩
          obtain ⟨lr, hsome⟩ := hs
          rw [hrl] at hsome; cases hsome
        · exact Nat.le_of_not_lt hlt
      have p0 := (phase0_lookup_rule i [] RL
        (encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR])
        (encodeNat k ++ encodeCert ms)
        hleft_passive hcert_passive).2 hge
      exact rcast p0
        (by simp only [encodeCheckerWord, encodeRules, encodeCert, encodeMove,
          List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_assoc, List.cons_append])
        rfl
  | some lr =>
      rcases lr with ⟨l, r⟩
      rw [hrl] at hm
      dsimp only at hm
      cases hsp : stripPrefix l (w.drop k) with
      | some v => rw [hsp] at hm; cases hm
      | none =>
          obtain ⟨hlt, huniq⟩ := getElem?_split RL i (l, r) hrl
          have p0 := (phase0_lookup_rule i [] RL
            (encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR])
            (encodeNat k ++ encodeCert ms)
            hleft_passive hcert_passive).1 hlt
          obtain ⟨taken, lr', dropped, hrl_eq, htaken_len, r0⟩ := p0
          have hlr_eq : lr' = (l, r) := huniq taken lr' dropped hrl_eq htaken_len
          subst hlr_eq
          have p1 := phase1_seek_offset k [] w (encodeWord t) (encodeRules taken)
            (encodeRule (l, r) ++ encodeRules dropped) (encodeCert ms)
            (encodeRules_isRuleMark taken)
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact encodeRule_isRuleMark (l, r) x h1
              · exact encodeRules_isRuleMark dropped x h2)
          have hno : ¬ ∃ rest, encodeWord (w.drop k) = encodeWord l ++ rest :=
            encodeWord_stripPrefix_none hsp
          have hsuf_passive : ∀ x ∈ encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms,
              isInnerPassive x = true := by
            intro x hx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (((h1 | rfl) | h2) | rfl) | h3
            · exact data_isInnerPassive (encodeWord_isData r x h1)
            · rfl
            · exact rule_isInnerPassive (encodeRules_isRuleMark dropped x h2)
            · rfl
            · exact data_isInnerPassive (encodeCert_isData ms x h3)
          have p2 := phase2_match_prefix_fail (encodeWord l) (encodeWord (w.drop k)) []
            (encodeWord t ++ [.bTW] ++ encodeWord (w.take k)) (encodeRules taken)
            (encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms)
            (encodeWord_isData l) (encodeWord_isData (w.drop k))
            (fun _ h => by cases h)
            (fun x hx => by
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with (h1 | rfl) | h2
              · exact data_isInnerPassive (encodeWord_isData t x h1)
              · rfl
              · exact data_isInnerPassive (encodeWord_isData (w.take k) x h2))
            (encodeRules_isRuleMark taken)
            hsuf_passive hno
          have r0' : Reach (inRules checkerRules)
              (encodeCheckerWord RL w t ((i, k) :: ms))
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord [] ++ [.curW] ++ encodeWord w ++
                [.bWR] ++ encodeRules taken ++ [.curR] ++ encodeRule (l, r) ++
                encodeRules dropped ++ [.bRC, .hReadK] ++ encodeNat k ++ encodeCert ms ++ [.bR]) :=
            rcast r0
              (by simp only [encodeCheckerWord, encodeRules, encodeCert, encodeMove,
                List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_assoc, List.cons_append])
              (by simp only [encodeRules, encodeWord, List.flatMap_nil,
                List.nil_append, List.append_assoc, List.cons_append])
          have p1' : Reach (inRules checkerRules)
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord [] ++ [.curW] ++ encodeWord w ++
                [.bWR] ++ encodeRules taken ++ [.curR] ++ encodeRule (l, r) ++
                encodeRules dropped ++ [.bRC, .hReadK] ++ encodeNat k ++ encodeCert ms ++ [.bR])
              ([.bL] ++ encodeWord t ++ [.bTW] ++ encodeWord (w.take k) ++ [.curW] ++
                encodeWord (w.drop k) ++ [.bWR] ++ encodeRules taken ++ [.curR] ++
                [] ++ [.hMatchReadL] ++ encodeWord l ++ [.rMid] ++
                (encodeWord r ++ [.rEnd] ++ encodeRules dropped ++ [.bRC] ++ encodeCert ms) ++ [.bR]) :=
            rcast p1
              (by simp only [encodeRule, List.append_assoc, List.cons_append, List.nil_append])
              (by simp only [encodeRule, List.append_assoc, List.cons_append, List.nil_append])
          exact rtrans r0' (rtrans p1' p2)

/-! ### Phase 3: Final word comparison `w == t` -/

theorem list_eq_nil_or_snoc {α : Type} :
    ∀ xs : List α, xs = [] ∨ ∃ init last, xs = init ++ [last]
  | [] => Or.inl rfl
  | x :: xs =>
      match list_eq_nil_or_snoc xs with
      | Or.inl rfl => Or.inr ⟨[], x, rfl⟩
      | Or.inr ⟨init, last, h⟩ => Or.inr ⟨x :: init, last, by rw [h]; rfl⟩

private theorem phase3_cmp_ws_nil (ts : List Mark) (hts : ∀ x ∈ ts, isDataMark x = true) :
    (ts = [] → Reach (inRules checkerRules) ([.bL] ++ ts ++ [.bTW, .curW] ++ [] ++ [.hFindCurW, .bR]) [.acceptMark]) ∧
    (ts ≠ [] → Reach (inRules checkerRules) ([.bL] ++ ts ++ [.bTW, .curW] ++ [] ++ [.hFindCurW, .bR]) [.refuseMark]) := by
  have e1 : Reach (inRules checkerRules)
      ([.bL] ++ ts ++ [.bTW, .curW] ++ [] ++ [.hFindCurW, .bR])
      ([.bL] ++ ts ++ [.hCheckTEmpty, .bR]) := by
    have s1 := rstep .curW .hFindCurW [.hCmpEmpty] ([.bL] ++ ts ++ [.bTW]) [.bR]
    have s2 := rstep .bTW .hCmpEmpty [.hCheckTEmpty] ([.bL] ++ ts) [.bR]
    exact rcast (rtrans s1 s2)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
  constructor
  · rintro rfl
    have s3 := rstep .bL .hCheckTEmpty [.bL, .wipeAccR] [] [.bR]
    have s4 := reach_wipeAccR [] [] (fun _ h => by cases h) (fun _ h => by cases h)
    exact rtrans e1 (rtrans s3 s4)
  · intro hne
    rcases list_eq_nil_or_snoc ts with rfl | ⟨tsInit, lastT, rfl⟩
    · exact False.elim (hne rfl)
    · have hlt : isDataMark lastT = true := hts lastT (by simp)
      have hti : ∀ x ∈ tsInit, isInnerPassive x = true := fun x hx =>
        data_isInnerPassive (hts x (by simp [hx]))
      have s3 : Reach (inRules checkerRules)
          ([.bL] ++ (tsInit ++ [lastT]) ++ [.hCheckTEmpty, .bR])
          ([.bL] ++ (tsInit ++ [lastT]) ++ [.wipeRefR] ++ [] ++ [.bR]) := by
        rcases eq_u_or_wSep_of_isData hlt with rfl | rfl
        · exact rcast (rstep .u .hCheckTEmpty [.u, .wipeRefR] ([.bL] ++ tsInit) [.bR])
            (by simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        · exact rcast (rstep .wSep .hCheckTEmpty [.wSep, .wipeRefR] ([.bL] ++ tsInit) [.bR])
            (by simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      have s4 := reach_wipeRefR (tsInit ++ [lastT]) []
        (innerPassive_append hti (fun z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact data_isInnerPassive hlt))
        (fun _ h => by cases h)
      exact rtrans e1 (rtrans s3 s4)

private theorem phase3_to_checkT (ts wsInit : List Mark) (lastW : Mark)
    (hlw : lastW = .u ∨ lastW = .wSep)
    (hwi : ∀ x ∈ wsInit, isDataMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ ts ++ [.bTW, .curW] ++ (wsInit ++ [lastW]) ++ [.hFindCurW, .bR])
      ([.bL] ++ ts ++ (if lastW == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR]) := by
  rcases hlw with rfl | rfl
  · have c1 := rstep .u .hFindCurW [.hCmpEndU] ([.bL] ++ ts ++ [.bTW, .curW] ++ wsInit) [.bR]
    have hmem : ∀ z ∈ [.curW] ++ wsInit, ([z, .hCmpEndU], [.hCmpEndU, z]) ∈ checkerRules := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h1
      · exact rmem .curW .hCmpEndU [.hCmpEndU, .curW]
      · rcases eq_u_or_wSep_of_isData (hwi z h1) with rfl | rfl
        · exact rmem .u .hCmpEndU [.hCmpEndU, .u]
        · exact rmem .wSep .hCmpEndU [.hCmpEndU, .wSep]
    have c2 := reach_passLeft .hCmpEndU ([.curW] ++ wsInit) ([.bL] ++ ts ++ [.bTW]) [.bR] hmem
    have c3 := rstep .bTW .hCmpEndU [.hCmpCheckTU, .bTW] ([.bL] ++ ts) ([.curW] ++ wsInit ++ [.bR])
    exact rcast (rtrans c1 (rtrans c2 c3))
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [if_beq_uu,
        List.append_assoc, List.cons_append, List.nil_append])
  · have c1 := rstep .wSep .hFindCurW [.hCmpEndS] ([.bL] ++ ts ++ [.bTW, .curW] ++ wsInit) [.bR]
    have hmem : ∀ z ∈ [.curW] ++ wsInit, ([z, .hCmpEndS], [.hCmpEndS, z]) ∈ checkerRules := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h1
      · exact rmem .curW .hCmpEndS [.hCmpEndS, .curW]
      · rcases eq_u_or_wSep_of_isData (hwi z h1) with rfl | rfl
        · exact rmem .u .hCmpEndS [.hCmpEndS, .u]
        · exact rmem .wSep .hCmpEndS [.hCmpEndS, .wSep]
    have c2 := reach_passLeft .hCmpEndS ([.curW] ++ wsInit) ([.bL] ++ ts ++ [.bTW]) [.bR] hmem
    have c3 := rstep .bTW .hCmpEndS [.hCmpCheckTS, .bTW] ([.bL] ++ ts) ([.curW] ++ wsInit ++ [.bR])
    exact rcast (rtrans c1 (rtrans c2 c3))
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [if_beq_su,
        List.append_assoc, List.cons_append, List.nil_append])

private theorem phase3_checkT_nil_refuse (wsInit : List Mark) (lastW : Mark)
    (hlw : lastW = .u ∨ lastW = .wSep)
    (hwi : ∀ x ∈ wsInit, isDataMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ [] ++ (if lastW == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR])
      [.refuseMark] := by
  have r1 : Reach (inRules checkerRules)
      ([.bL] ++ [] ++ (if lastW == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR])
      ([.bL] ++ [] ++ [.wipeRefR] ++ ([.bTW, .curW] ++ wsInit) ++ [.bR]) := by
    rcases hlw with rfl | rfl
    · exact rcast (rstep .bL .hCmpCheckTU [.bL, .wipeRefR] [] ([.bTW, .curW] ++ wsInit ++ [.bR]))
        (by simp only [if_beq_uu,
          List.cons_append, List.nil_append])
        (by simp only [List.cons_append, List.nil_append])
    · exact rcast (rstep .bL .hCmpCheckTS [.bL, .wipeRefR] [] ([.bTW, .curW] ++ wsInit ++ [.bR]))
        (by simp only [if_beq_su,
          List.cons_append, List.nil_append])
        (by simp only [List.cons_append, List.nil_append])
  have r2 := reach_wipeRefR [] ([.bTW, .curW] ++ wsInit) (fun _ h => by cases h)
    (fun z hz => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | rfl) | h1 <;> first | rfl | exact data_isInnerPassive (hwi z h1))
  exact rtrans r1 r2

private theorem phase3_checkT_match_step (tsInit wsInit : List Mark) (lastT : Mark)
    (hlt : lastT = .u ∨ lastT = .wSep)
    (hwi : ∀ x ∈ wsInit, isDataMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ (tsInit ++ [lastT]) ++ (if lastT == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR])
      ([.bL] ++ tsInit ++ [.bTW, .curW] ++ wsInit ++ [.hFindCurW, .bR]) := by
  have c4 : Reach (inRules checkerRules)
      ([.bL] ++ (tsInit ++ [lastT]) ++ (if lastT == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR])
      ([.bL] ++ tsInit ++ [.hCmpBack, .bTW, .curW] ++ wsInit ++ [.bR]) := by
    rcases hlt with rfl | rfl
    · exact rcast (rstep .u .hCmpCheckTU [.hCmpBack] ([.bL] ++ tsInit) ([.bTW, .curW] ++ wsInit ++ [.bR]))
        (by simp only [if_beq_uu,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    · exact rcast (rstep .wSep .hCmpCheckTS [.hCmpBack] ([.bL] ++ tsInit) ([.bTW, .curW] ++ wsInit ++ [.bR]))
        (by simp only [if_beq_su,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [List.append_assoc, List.cons_append, List.nil_append])
  have hmem : ∀ z ∈ [.bTW, .curW] ++ wsInit, ([.hCmpBack, z], [z, .hCmpBack]) ∈ checkerRules := by
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | rfl) | h1
    · exact rmem .hCmpBack .bTW [.bTW, .hCmpBack]
    · exact rmem .hCmpBack .curW [.curW, .hCmpBack]
    · rcases eq_u_or_wSep_of_isData (hwi z h1) with rfl | rfl
      · exact rmem .hCmpBack .u [.u, .hCmpBack]
      · exact rmem .hCmpBack .wSep [.wSep, .hCmpBack]
  have c5 := reach_passRight .hCmpBack ([.bTW, .curW] ++ wsInit) ([.bL] ++ tsInit) [.bR] hmem
  have c6 := rstep .hCmpBack .bR [.hFindCurW, .bR] ([.bL] ++ tsInit ++ [.bTW, .curW] ++ wsInit) []
  exact rcast (rtrans c4 (rtrans c5 c6)) rfl

private theorem phase3_checkT_mismatch_refuse (tsInit wsInit : List Mark) (lastT lastW : Mark)
    (hlt : lastT = .u ∨ lastT = .wSep) (hlw : lastW = .u ∨ lastW = .wSep) (hne : lastT ≠ lastW)
    (hti : ∀ x ∈ tsInit, isDataMark x = true)
    (hwi : ∀ x ∈ wsInit, isDataMark x = true) :
    Reach (inRules checkerRules)
      ([.bL] ++ (tsInit ++ [lastT]) ++ (if lastW == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR])
      [.refuseMark] := by
  have r1 : Reach (inRules checkerRules)
      ([.bL] ++ (tsInit ++ [lastT]) ++ (if lastW == .u then [.hCmpCheckTU] else [.hCmpCheckTS]) ++
        [.bTW, .curW] ++ wsInit ++ [.bR])
      ([.bL] ++ (tsInit ++ [lastT]) ++ [.wipeRefR] ++ ([.bTW, .curW] ++ wsInit) ++ [.bR]) := by
    rcases hlw with rfl | rfl <;> rcases hlt with rfl | rfl
    · exact absurd rfl hne
    · exact rcast (rstep .wSep .hCmpCheckTU [.wSep, .wipeRefR] ([.bL] ++ tsInit) ([.bTW, .curW] ++ wsInit ++ [.bR]))
        (by simp only [if_beq_uu,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    · exact rcast (rstep .u .hCmpCheckTS [.u, .wipeRefR] ([.bL] ++ tsInit) ([.bTW, .curW] ++ wsInit ++ [.bR]))
        (by simp only [if_beq_su,
          List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    · exact absurd rfl hne
  have hlt_d : isDataMark lastT = true := by rcases hlt with rfl | rfl <;> rfl
  have r2 := reach_wipeRefR (tsInit ++ [lastT]) ([.bTW, .curW] ++ wsInit)
    (innerPassive_append (fun x hx => data_isInnerPassive (hti x hx))
      (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact data_isInnerPassive hlt_d))
    (fun z hz => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | rfl) | h1 <;> first | rfl | exact data_isInnerPassive (hwi z h1))
  exact rtrans r1 r2

theorem phase3_compare_loop
    (n : Nat) (ts ws : List Mark)
    (hlen : ws.length = n)
    (hts : ∀ x ∈ ts, isDataMark x = true)
    (hws : ∀ x ∈ ws, isDataMark x = true) :
    (ts = ws → Reach (inRules checkerRules) ([.bL] ++ ts ++ [.bTW, .curW] ++ ws ++ [.hFindCurW, .bR]) [.acceptMark]) ∧
    (ts ≠ ws → Reach (inRules checkerRules) ([.bL] ++ ts ++ [.bTW, .curW] ++ ws ++ [.hFindCurW, .bR]) [.refuseMark]) := by
  rcases list_eq_nil_or_snoc ws with rfl | ⟨wsInit, lastW, rfl⟩
  · exact phase3_cmp_ws_nil ts hts
  · have hlw : isDataMark lastW = true := hws lastW (by simp)
    have hwi : ∀ x ∈ wsInit, isDataMark x = true := fun x hx => hws x (by simp [hx])
    have hlw_or := eq_u_or_wSep_of_isData hlw
    have to_checkT := phase3_to_checkT ts wsInit lastW hlw_or hwi
    rcases list_eq_nil_or_snoc ts with rfl | ⟨tsInit, lastT, rfl⟩
    · constructor
      · intro hcon; simp at hcon
      · intro _; exact rtrans to_checkT (phase3_checkT_nil_refuse wsInit lastW hlw_or hwi)
    · have hlt : isDataMark lastT = true := hts lastT (by simp)
      have hti : ∀ x ∈ tsInit, isDataMark x = true := fun x hx => hts x (by simp [hx])
      have hlt_or := eq_u_or_wSep_of_isData hlt
      by_cases hlast : lastT = lastW
      · subst hlast
        have hstep_match := phase3_checkT_match_step tsInit wsInit lastT hlt_or hwi
        have hlt_n : wsInit.length < n := by simp at hlen; omega
        have ih := phase3_compare_loop wsInit.length tsInit wsInit rfl hti hwi
        constructor
        · intro heq
          exact rtrans to_checkT (rtrans hstep_match (ih.1 (List.append_cancel_right heq)))
        · intro hne
          exact rtrans to_checkT (rtrans hstep_match (ih.2 (fun h => hne (by rw [h]))))
      · have hne_full : tsInit ++ [lastT] ≠ wsInit ++ [lastW] := by
          intro h; have := congrArg List.getLast? h; simp at this; exact hlast this
        constructor
        · intro hcon; exact False.elim (hne_full hcon)
        · intro _
          exact rtrans to_checkT
            (phase3_checkT_mismatch_refuse tsInit wsInit lastT lastW hlt_or hlw_or hlast hti hwi)
termination_by n

theorem phase3_erase_rules (RL : Rules) (t w : Word) :
    Reach (inRules checkerRules)
      (encodeCheckerWord RL w t [])
      ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.hFindCurW, .bR]) := by
  have e1 := rstep .hStep .bR [.hDone, .bR]
    ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR, .curR] ++ encodeRules RL ++ [.bRC]) []
  have e2 := rstep .bRC .hDone [.hEraseRules]
    ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR, .curR] ++ encodeRules RL) [.bR]
  have hmem : ∀ x ∈ [.curR] ++ encodeRules RL, ([x, .hEraseRules], [.hEraseRules]) ∈ checkerRules := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact rmem .curR .hEraseRules [.hEraseRules]
    · rcases eq_ruleMark_of_isRule (encodeRules_isRuleMark RL x hr) with rfl | rfl | rfl | rfl
      · exact rmem .u .hEraseRules [.hEraseRules]
      · exact rmem .wSep .hEraseRules [.hEraseRules]
      · exact rmem .rMid .hEraseRules [.hEraseRules]
      · exact rmem .rEnd .hEraseRules [.hEraseRules]
  have e3 := reach_eraseLeft .hEraseRules ([.curR] ++ encodeRules RL)
    ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord w ++ [.bWR]) [.bR] hmem
  have e4 := rstep .bWR .hEraseRules [.hFindCurW]
    ([.bL] ++ encodeWord t ++ [.bTW, .curW] ++ encodeWord w) [.bR]
  exact rcast (rtrans e1 (rtrans e2 (rtrans e3 e4)))
    (by simp only [encodeCheckerWord, encodeCert, List.flatMap_nil,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
    (by simp only [List.append_assoc, List.cons_append, List.nil_append])

theorem phase3_final_compare_accept (RL : Rules) (t w : Word) (heq : w = t) :
    Reach (inRules checkerRules) (encodeCheckerWord RL w t []) [.acceptMark] := by
  subst heq
  have h1 := phase3_erase_rules RL w w
  have h2 := (phase3_compare_loop (encodeWord w).length (encodeWord w) (encodeWord w)
    rfl (encodeWord_isData w) (encodeWord_isData w)).1 rfl
  exact Reach.trans h1 h2

theorem phase3_final_compare_refuse (RL : Rules) (t w : Word) (hne : w ≠ t) :
    Reach (inRules checkerRules) (encodeCheckerWord RL w t []) [.refuseMark] := by
  have h1 := phase3_erase_rules RL t w
  have hne_enc : encodeWord t ≠ encodeWord w := fun h => hne (encodeWord_inj t w h).symm
  have h2 := (phase3_compare_loop (encodeWord w).length (encodeWord t) (encodeWord w)
    rfl (encodeWord_isData t) (encodeWord_isData w)).2 hne_enc
  exact Reach.trans h1 h2

/-! ### Run simulation and bidirectional soundness/completeness theorems -/

theorem run_reach_some (RL : Rules) : ∀ (c : List Move) (w t x : Word),
    run RL w c = some x →
    Reach (inRules checkerRules) (encodeCheckerWord RL w t c) (encodeCheckerWord RL x t [])
  | [], w, t, x, h => by
      simp only [run] at h
      cases h
      exact Reach.refl _
  | m :: ms, w, t, x, h => by
      simp only [run] at h
      cases hm : applyMove RL w m with
      | none => rw [hm] at h; cases h
      | some w' =>
          rw [hm] at h
          exact Reach.trans (applyMove_reach_some hm) (run_reach_some RL ms w' t x h)

theorem run_reach_none (RL : Rules) : ∀ (c : List Move) (w t : Word),
    run RL w c = none →
    Reach (inRules checkerRules) (encodeCheckerWord RL w t c) [.refuseMark]
  | [], w, _, h => by simp [run] at h
  | m :: ms, w, t, h => by
      simp only [run] at h
      cases hm : applyMove RL w m with
      | none => exact applyMove_reach_none hm
      | some w' =>
          rw [hm] at h
          exact Reach.trans (applyMove_reach_some hm) (run_reach_none RL ms w' t h)

/-- Completeness for acceptance: every accepted certificate reaches `[acceptMark]`. -/
theorem checker_accept_of_check_true {RL : Rules} {s t : Word} {c : List Move}
    (hc : check RL s t c = true) :
    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark] := by
  have hrun := (check_true_iff RL s t c).mp hc
  exact Reach.trans (run_reach_some RL c s t t hrun) (phase3_final_compare_accept RL t t rfl)

/-- Completeness for refusal: every refused certificate reaches `[refuseMark]`. -/
theorem checker_refuse_of_check_false {RL : Rules} {s t : Word} {c : List Move}
    (hc : check RL s t c = false) :
    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.refuseMark] := by
  cases hrun : run RL s c with
  | none => exact run_reach_none RL c s t hrun
  | some x =>
      have hne : x ≠ t := fun h => by
        subst h
        have htrue : check RL s x c = true := (check_true_iff RL s x c).mpr hrun
        rw [htrue] at hc
        cases hc
      exact Reach.trans (run_reach_some RL c s t x hrun) (phase3_final_compare_refuse RL t x hne)

/-- Soundness: reaching `[acceptMark]` from `encodeCheckerWord RL s t c` forces `check RL s t c = true`. -/
theorem reach_accept_implies_check_true {RL : Rules} {s t : Word} {c : List Move}
    (hreach : Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark]) :
    check RL s t c = true := by
  cases hc : check RL s t c with
  | true => rfl
  | false =>
      have href := checker_refuse_of_check_false hc
      have heq := reach_unique_nf
        (by rw [encodeCheckerWord_activeCount]; decide)
        hreach acceptMark_irreducible href refuseMark_irreducible
      cases heq

/-- Soundness down to target rewriting: reaching `[acceptMark]` entails `Reach (inRules RL) s t`. -/
theorem reach_accept_implies_reach {RL : Rules} {s t : Word} {c : List Move}
    (hreach : Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark]) :
    Reach (inRules RL) s t :=
  check_sound (reach_accept_implies_check_true hreach)

/-- Equivalence theorem: `Reach` in `checkerRules` to `[acceptMark]` iff `ReachCertificate.check` returns `true`. -/
theorem reachChecker_iff_check (RL : Rules) (s t : Word) (c : List Move) :
    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark] ↔
    check RL s t c = true :=
  ⟨reach_accept_implies_check_true, checker_accept_of_check_true⟩

/-- Self-checking equivalence: `Reach (inRules RL) s t` iff some certificate reaches `[acceptMark]` under `checkerRules`. -/
theorem exists_reachChecker_iff_reach (RL : Rules) (s t : Word) :
    (∃ c : List Move, Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark]) ↔
    Reach (inRules RL) s t := by
  constructor
  · rintro ⟨c, hc⟩
    exact reach_accept_implies_reach hc
  · intro hreach
    obtain ⟨c, hc⟩ := check_complete hreach
    exact ⟨c, (reachChecker_iff_check RL s t c).mpr hc⟩

/-! ## 7. Fast Indexed Deterministic Stepper and Concrete Fixtures -/

/-- Single-pass deterministic step function over `checkerRules`. -/
def detStepAux (preRev : List Mark) : List Mark → Option (List Mark)
  | [] => none
  | [_] => none
  | a :: b :: rest =>
      if isRightActive a || isLeftActive b then
        match lookupRule2 a b with
        | some r => some (preRev.reverse ++ r ++ rest)
        | none => none
      else
        detStepAux (a :: preRev) (b :: rest)

def detStep (w : List Mark) : Option (List Mark) :=
  detStepAux [] w

theorem detStepAux_sound : ∀ (preRev xs w' : List Mark),
    detStepAux preRev xs = some w' → Step (inRules checkerRules) (preRev.reverse ++ xs) w'
  | _, [], _, h => by cases h
  | _, [_], _, h => by cases h
  | preRev, a :: b :: rest, w', h => by
      unfold detStepAux at h
      by_cases hact : (isRightActive a || isLeftActive b) = true
      · rw [if_pos hact] at h
        cases hlook : lookupRule2 a b with
        | none => rw [hlook] at h; cases h
        | some r =>
            rw [hlook] at h
            cases h
            exact ⟨preRev.reverse, rest, [a, b], r, lookupRule2_mem hlook,
              by simp [List.append_assoc], by simp [List.append_assoc]⟩
      · rw [if_neg hact] at h
        have ih := detStepAux_sound (a :: preRev) (b :: rest) w' h
        simpa [List.reverse_cons, List.append_assoc] using ih

theorem detStep_sound {w w' : List Mark} (h : detStep w = some w') :
    Step (inRules checkerRules) w w' :=
  detStepAux_sound [] w w' h

/-- Fuel-bounded execution of `detStep` halting at the first irreducible word. -/
def detRun : Nat → List Mark → List Mark
  | 0, w => w
  | n + 1, w =>
      match detStep w with
      | none => w
      | some w' => detRun n w'

theorem detRun_sound : ∀ (n : Nat) (w : List Mark),
    Reach (inRules checkerRules) w (detRun n w)
  | 0, w => Reach.refl w
  | n + 1, w => by
      unfold detRun
      cases hstep : detStep w with
      | none => exact Reach.refl w
      | some w' => exact Reach.head (detStep_sound hstep) (detRun_sound n w')

/-- Completeness of `lookupPartner` when partner keys in `rs` are distinct. -/
theorem lookupPartner_complete {x : Mark} {rs : List (Mark × List Mark)} {rhs : List Mark}
    (hnodup : allDistinct (rs.map Prod.fst) = true)
    (hmem : (x, rhs) ∈ rs) :
    lookupPartner x rs = some rhs := by
  induction rs with
  | nil => cases hmem
  | cons q rs ih =>
      rcases q with ⟨p, r0⟩
      simp only [List.map_cons, allDistinct, (Bool.and_eq_true _ _), (Bool.not_eq_true' _)] at hnodup
      unfold lookupPartner
      by_cases heq : (p == x) = true
      · rw [if_pos heq]
        have hp : p = x := beq_iff_eq.mp heq
        subst hp
        cases hmem with
        | head => rfl
        | tail _ ht =>
            have hc : (rs.map Prod.fst).contains p = true :=
              List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(p, rhs), ht, rfl⟩)
            rw [hc] at hnodup
            cases hnodup.1
      · rw [if_neg heq]
        cases hmem with
        | head => exact absurd (beq_iff_eq.mpr rfl) heq
        | tail _ ht => exact ih hnodup.2 ht

/-- Completeness of `lookupRule2`: every rule pair `([a, b], rhs)` in `checkerRules` is found. -/
theorem lookupRule2_complete {a b : Mark} {rhs : List Mark}
    (hmem : ([a, b], rhs) ∈ checkerRules) :
    lookupRule2 a b = some rhs := by
  obtain ⟨m, hm, hex⟩ := checkerRules_mem_decomp hmem
  have hok := markRulesOk_of_mem hm
  unfold markRulesOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hpol, hnodup⟩, hrules⟩ := hok
  unfold rulesExpandedFor at hex
  unfold lookupRule2
  cases hrm : isRightActive m with
  | true =>
      rw [if_pos hrm] at hex
      rcases List.mem_map.mp hex with ⟨⟨x, r0⟩, hxmem, hpair⟩
      cases hpair
      rw [if_pos hrm]
      exact lookupPartner_complete hnodup hxmem
  | false =>
      rw [if_neg (by rw [hrm]; decide)] at hex
      have hlm : isLeftActive m = true := by
        cases hlm' : isLeftActive m with
        | true => rfl
        | false =>
            rw [hrm, hlm'] at hpol
            cases hpol
      rw [if_pos hlm] at hex
      rcases List.mem_map.mp hex with ⟨⟨x, r0⟩, hxmem, hpair⟩
      cases hpair
      have hxrule := (List.all_eq_true.mp hrules) (x, r0) hxmem
      simp only [Bool.and_eq_true] at hxrule
      have hnx : isActive x = false := by
        cases hxact : isActive x with
        | false => rfl
        | true => rw [hxact] at hxrule; cases hxrule.1
      have hnrx : isRightActive x = false := by
        cases hrx : isRightActive x with
        | false => rfl
        | true =>
            have hax : isActive x = true := by simp [isActive, hrx]
            rw [hnx] at hax
            cases hax
      rw [if_neg (by rw [hnrx]; decide), if_pos hlm]
      exact lookupPartner_complete hnodup hxmem

/-- Skipping any passive prefix `u` locates the unique active rule `[a, b] → r` in `detStepAux`. -/
theorem detStepAux_skip_passive :
    ∀ (u preRev v : List Mark) {a b : Mark} {r : List Mark},
      (∀ z ∈ u, isActive z = false) →
      ([a, b], r) ∈ checkerRules →
      detStepAux preRev (u ++ [a, b] ++ v) = some (preRev.reverse ++ u ++ r ++ v)
  | [], preRev, v, a, b, r, _, hm => by
      have hs := checkerRules_shape_of_mem hm
      unfold ruleShapeOk at hs
      have hact : (isRightActive a || isLeftActive b) = true := by
        have h1 := ((Bool.and_eq_true _ _).mp hs).1
        rcases (Bool.or_eq_true _ _).mp h1 with hra | hlb
        · have h' := (Bool.and_eq_true _ _).mp hra
          simp [h'.1]
        · have h' := (Bool.and_eq_true _ _).mp hlb
          simp [h'.2]
      simp only [List.nil_append, List.cons_append]
      unfold detStepAux
      rw [if_pos hact, lookupRule2_complete hm]
      simp [List.append_assoc]
  | x :: u', preRev, v, a, b, r, hpass, hm => by
      have hx : isActive x = false := hpass x (List.Mem.head _)
      have hnrx : isRightActive x = false := by
        cases hrx : isRightActive x with
        | false => rfl
        | true =>
            have hax : isActive x = true := by simp [isActive, hrx]
            rw [hx] at hax
            cases hax
      have hu' : ∀ z ∈ u', isActive z = false := fun z hz => hpass z (List.Mem.tail _ hz)
      cases u' with
      | nil =>
          have hs := checkerRules_shape_of_mem hm
          unfold ruleShapeOk at hs
          have h1 := ((Bool.and_eq_true _ _).mp hs).1
          have hnla : isLeftActive a = false := by
            rcases (Bool.or_eq_true _ _).mp h1 with hra | hlb
            · have h' := (Bool.and_eq_true _ _).mp hra
              cases hla : isLeftActive a with
              | false => rfl
              | true => exact absurd ⟨h'.1, hla⟩ (right_not_left_active a)
            · have h' := (Bool.and_eq_true _ _).mp hlb
              cases hla : isLeftActive a with
              | false => rfl
              | true =>
                  have haa : isActive a = true := by simp [isActive, hla]
                  rw [haa] at h'
                  cases h'.1
          have hskip : (isRightActive x || isLeftActive a) = false := by rw [hnrx, hnla]; rfl
          simp only [List.cons_append, List.nil_append]
          unfold detStepAux
          rw [if_neg (by rw [hskip]; decide)]
          have ih := detStepAux_skip_passive [] (x :: preRev) v hu' hm
          simpa [List.reverse_cons, List.append_assoc] using ih
      | cons y u'' =>
          have hy : isActive y = false := hpass y (List.Mem.tail _ (List.Mem.head _))
          have hnly : isLeftActive y = false := by
            cases hly : isLeftActive y with
            | false => rfl
            | true =>
                have hay : isActive y = true := by simp [isActive, hly]
                rw [hy] at hay
                cases hay
          have hskip : (isRightActive x || isLeftActive y) = false := by rw [hnrx, hnly]; rfl
          simp only [List.cons_append]
          unfold detStepAux
          rw [if_neg (by rw [hskip]; decide)]
          have ih := detStepAux_skip_passive (y :: u'') (x :: preRev) v hu' hm
          simpa [List.reverse_cons, List.append_assoc] using ih

/-- Completeness of `detStep` on `activeCount ≤ 1` words: every `Step` is produced by `detStep`. -/
theorem detStep_complete {w w' : List Mark} (hw : activeCount w ≤ 1)
    (hs : Step (inRules checkerRules) w w') :
    detStep w = some w' := by
  obtain ⟨u, v, l, r, hm, heq, heq'⟩ := hs
  have hs_ok := checkerRules_shape_of_mem hm
  unfold ruleShapeOk at hs_ok
  cases l with
  | nil => cases hs_ok
  | cons a l1 =>
      cases l1 with
      | nil => cases hs_ok
      | cons b l2 =>
          cases l2 with
          | cons _ _ => cases hs_ok
          | nil =>
              have hab_act : activeCount [a, b] = 1 := by
                have h1 := ((Bool.and_eq_true _ _).mp hs_ok).1
                rcases (Bool.or_eq_true _ _).mp h1 with hra | hlb
                · have h' := (Bool.and_eq_true _ _).mp hra
                  have ha : isActive a = true := by simp [isActive, h'.1]
                  have hb : isActive b = false := by
                    cases hb' : isActive b with
                    | false => rfl
                    | true => rw [hb'] at h'; cases h'.2
                  simp [activeCount, ha, hb]
                · have h' := (Bool.and_eq_true _ _).mp hlb
                  have ha : isActive a = false := by
                    cases ha' : isActive a with
                    | false => rfl
                    | true => rw [ha'] at h'; cases h'.1
                  have hb : isActive b = true := by simp [isActive, h'.2]
                  simp [activeCount, ha, hb]
              have hu0 : activeCount u = 0 := by
                rw [heq, activeCount_append, activeCount_append, hab_act] at hw
                omega
              have hupass := passive_of_activeCount_zero hu0
              unfold detStep
              rw [heq]
              rw [detStepAux_skip_passive u [] v hupass hm]
              simp [heq', List.append_assoc]

/-- On `activeCount ≤ 1` words, `detStep` halts (`none`) iff the word is `Irreducible`. -/
theorem detStep_none_iff_irreducible {w : List Mark} (hw : activeCount w ≤ 1) :
    detStep w = none ↔ Irreducible (inRules checkerRules) w := by
  constructor
  · intro hnone x hstep
    have hsome := detStep_complete hw hstep
    rw [hnone] at hsome
    cases hsome
  · intro hirr
    cases h : detStep w with
    | none => rfl
    | some w' => exact absurd (detStep_sound h) (hirr w')

/-- If `detStep w = none`, then `detRun` leaves `w` unchanged for any fuel budget. -/
theorem detRun_eq_of_none {w : List Mark} (hnone : detStep w = none) :
    ∀ n : Nat, detRun n w = w
  | 0 => rfl
  | n + 1 => by simp [detRun, hnone]

/-- Any `m`-step `ReachN` path to an irreducible normal form is matched by `detRun n` whenever `m ≤ n`. -/
theorem detRun_eq_of_reachN :
    ∀ {m n : Nat} {w nf : List Mark},
      m ≤ n → activeCount w ≤ 1 →
      ReachN (inRules checkerRules) m w nf →
      Irreducible (inRules checkerRules) nf →
      detRun n w = nf
  | 0, n, w, nf, _, hw, hr, hirr => by
      cases hr
      have hnone : detStep w = none := (detStep_none_iff_irreducible hw).mpr hirr
      exact detRun_eq_of_none hnone n
  | m + 1, 0, _, _, hle, _, _, _ => by cases hle
  | m + 1, n + 1, w, nf, hle, hw, hr, hirr => by
      cases hr with
      | succ hwx hxn =>
          have hstep := detStep_complete hw hwx
          unfold detRun
          rw [hstep]
          exact detRun_eq_of_reachN (Nat.le_of_succ_le_succ hle)
            (step_preserves_active_le_one hw hwx) hxn hirr

/-- Completeness of `detRun` on `activeCount ≤ 1` words: every reachable irreducible normal form `nf`
is produced by `detRun n` for all fuel budgets `n ≥ N`. -/
theorem detRun_complete_of_reach_nf {w nf : List Mark}
    (hw : activeCount w ≤ 1)
    (hr : Reach (inRules checkerRules) w nf)
    (hirr : Irreducible (inRules checkerRules) nf) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → detRun n w = nf := by
  obtain ⟨m, hm⟩ := reach_to_reachN hr
  exact ⟨m, fun _ hle => detRun_eq_of_reachN hle hw hm hirr⟩

theorem reach_accept_not_refuse {w : List Mark} (ha : activeCount w ≤ 1)
    (hacc : Reach (inRules checkerRules) w [.acceptMark]) :
    ¬ Reach (inRules checkerRules) w [.refuseMark] := by
  intro href
  have heq := reach_unique_nf ha hacc acceptMark_irreducible href refuseMark_irreducible
  cases heq

theorem reach_refuse_not_accept {w : List Mark} (ha : activeCount w ≤ 1)
    (href : Reach (inRules checkerRules) w [.refuseMark]) :
    ¬ Reach (inRules checkerRules) w [.acceptMark] := by
  intro hacc
  have heq := reach_unique_nf ha hacc acceptMark_irreducible href refuseMark_irreducible
  cases heq

/-- Truncated mid-move after rule index `i = 0` (`[.hReadK, .bR] → [.wipeRefL]`). -/
def truncatedSwapCertWord : List Mark :=
  [.bL] ++ encodeWord [2, 2, 1] ++ [.bTW, .curW] ++ encodeWord [1, 2, 2] ++
    [.bWR, .curR] ++ encodeRules swapRules ++ [.bRC, .hStep] ++ encodeNat 0 ++ [.bR]

/-- Truncated mid-rule-index (`[.u, .bR]` without `.wSep` reaches `[.hIdx, .bR] → [.wipeRefL]`). -/
def truncatedRuleIdxCertWord : List Mark :=
  [.bL] ++ encodeWord [2, 2, 1] ++ [.bTW, .curW] ++ encodeWord [1, 2, 2] ++
    [.bWR, .curR] ++ encodeRules swapRules ++ [.bRC, .hStep, .u, .bR]

/-- Empty-LHS rule `([], [1])` testing `k ≥ w.length` clamping (`[2]` at offset `5` becomes `[2, 1]`). -/
def appendEmptyLhsRules : Rules := [([], [1])]

private theorem length_flatMap_sum {α β : Type} (f : α → List β) :
    ∀ xs : List α, (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.length_append, length_flatMap_sum f xs]

theorem stage10_reach_checker_rule_counts :
    allMarksOk = true ∧
    checkerRules.length = 278 := by
  refine ⟨allMarks_ok, ?_⟩
  unfold checkerRules
  rw [length_flatMap_sum]
  rfl

theorem stage10_reach_checker_decided :
    check swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)] = true ∧
    detRun 80 (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) = [.refuseMark] ∧
    check swapRules [1, 2, 2] [1, 2, 2] [(0, 1)] = false ∧
    check swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)] = false ∧
    detRun 80 truncatedSwapCertWord = [.refuseMark] ∧
    detRun 80 truncatedRuleIdxCertWord = [.refuseMark] ∧
    check appendEmptyLhsRules [2] [2, 1] [(0, 5)] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stage10_reach_checker_fixtures :
    Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)]) [.acceptMark] ∧
    ¬ Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)]) [.refuseMark] ∧
    Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.refuseMark] ∧
    ¬ Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.acceptMark] ∧
    Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(0, 1)]) [.refuseMark] ∧
    ¬ Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(0, 1)]) [.acceptMark] ∧
    Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)]) [.refuseMark] ∧
    ¬ Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)]) [.acceptMark] ∧
    Reach (inRules checkerRules) truncatedSwapCertWord [.refuseMark] ∧
    ¬ Reach (inRules checkerRules) truncatedSwapCertWord [.acceptMark] ∧
    Reach (inRules checkerRules) truncatedRuleIdxCertWord [.refuseMark] ∧
    ¬ Reach (inRules checkerRules) truncatedRuleIdxCertWord [.acceptMark] ∧
    Reach (inRules checkerRules)
      (encodeCheckerWord appendEmptyLhsRules [2] [2, 1] [(0, 5)]) [.acceptMark] := by
  have hdec := stage10_reach_checker_decided
  have h1 : Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)]) [.acceptMark] :=
    checker_accept_of_check_true hdec.1
  have h2 : Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.refuseMark] :=
    hdec.2.1 ▸ detRun_sound 80 _
  have h3 : Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(0, 1)]) [.refuseMark] :=
    checker_refuse_of_check_false hdec.2.2.1
  have h4 : Reach (inRules checkerRules)
      (encodeCheckerWord swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)]) [.refuseMark] :=
    checker_refuse_of_check_false hdec.2.2.2.1
  have h5 : Reach (inRules checkerRules) truncatedSwapCertWord [.refuseMark] :=
    hdec.2.2.2.2.1 ▸ detRun_sound 80 _
  have h6 : Reach (inRules checkerRules) truncatedRuleIdxCertWord [.refuseMark] :=
    hdec.2.2.2.2.2.1 ▸ detRun_sound 80 _
  have h7 : Reach (inRules checkerRules)
      (encodeCheckerWord appendEmptyLhsRules [2] [2, 1] [(0, 5)]) [.acceptMark] :=
    checker_accept_of_check_true hdec.2.2.2.2.2.2
  refine ⟨h1, reach_accept_not_refuse (by rw [encodeCheckerWord_activeCount]; decide) h1,
    h2, reach_refuse_not_accept (by rw [encodeCheckerWord_activeCount]; decide) h2,
    h3, reach_refuse_not_accept (by rw [encodeCheckerWord_activeCount]; decide) h3,
    h4, reach_refuse_not_accept (by rw [encodeCheckerWord_activeCount]; decide) h4,
    h5, reach_refuse_not_accept (by decide) h5,
    h6, reach_refuse_not_accept (by decide) h6, h7⟩

end WitnessedDifference.ReachCheckerAsReach
