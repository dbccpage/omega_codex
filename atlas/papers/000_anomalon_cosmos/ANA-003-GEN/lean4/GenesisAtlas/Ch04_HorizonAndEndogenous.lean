import GenesisAtlas.Ch03_SnMssnCapacity

/-!
# Chapter 4 — Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Dynamic static-predictor refusal and exact depth-`(T + 1)` adaptive lookahead separation
   (`SameReportTree ↔ obsTrajectory`);
2. One-copy bit-erasing complementarity (`no_adaptive_strategy_recovers_both_complementary_bits`,
   `disturb_strategy_collision`, `disturb_no_xor_recovery`);
3. Endogenous self-improvement unlocking legal internal actions (`endogenous_self_improvement_unlocks_A`)
   while leaving invariant structural limits intact (`structural_limit_B_survives_all_self_improvement`)
   and mirror pooling blind to handedness (`mirror_pooling_cannot_recover_handedness`).
-/

namespace GenesisAtlas.Ch04

open GenesisAtlas.Ch03

/-! ## 4.1 Dynamic Lookahead & Bounded-Horizon Obstructions -/

structure DynamicSystem (X : Type u) (A : Type v) (P : Type w) where
  rep  : X → P
  step : X → A → X

structure DynamicObstruction {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : Type (max u v) where
  x : X
  y : X
  a : A
  sameRep  : sys.rep x = sys.rep y
  diffNext : sys.rep (sys.step x a) ≠ sys.rep (sys.step y a)

theorem no_static_next_predictor {X : Type u} {A : Type v} {P : Type w}
    {sys : DynamicSystem X A P} (obs : DynamicObstruction sys) :
    ¬ ∃ f : P → A → P, ∀ s b, f (sys.rep s) b = sys.rep (sys.step s b) := by
  rintro ⟨f, hf⟩
  apply obs.diffNext
  rw [← hf obs.x obs.a, ← hf obs.y obs.a, obs.sameRep]

structure DynamicNeedObstruction {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) (need : X → Y) : Type (max u v r) where
  x : X
  y : X
  sameNow  : sys.rep x = sys.rep y
  sameNext : ∀ a, sys.rep (sys.step x a) = sys.rep (sys.step y a)
  diffNeed : need x ≠ need y

theorem no_static_next_need_decoder {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    {sys : DynamicSystem X A P} {need : X → Y}
    (obs : DynamicNeedObstruction sys need) :
    ¬ ∃ dec : P → (A → P) → Y,
        ∀ s, dec (sys.rep s) (fun a => sys.rep (sys.step s a)) = need s := by
  rintro ⟨dec, hdec⟩
  apply obs.diffNeed
  have hx : dec (sys.rep obs.x) (fun a => sys.rep (sys.step obs.x a)) = need obs.x := hdec obs.x
  have hy : dec (sys.rep obs.y) (fun a => sys.rep (sys.step obs.y a)) = need obs.y := hdec obs.y
  have hFun : (fun a => sys.rep (sys.step obs.x a)) = (fun a => sys.rep (sys.step obs.y a)) :=
    funext obs.sameNext
  rw [obs.sameNow, hFun, hy] at hx
  exact hx.symm

def SameReportTree {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : Nat → X → X → Prop
  | 0, _, _ => True
  | t + 1, x, y => sys.rep x = sys.rep y ∧ ∀ a : A, SameReportTree sys t (sys.step x a) (sys.step y a)

inductive AdaptiveStrategy (A : Type v) (P : Type w) (Y : Type r) : Nat → Type (max v w r) where
  | decide (ans : P → Y) : AdaptiveStrategy A P Y 0
  | act {t : Nat} (a : A) (next : P → AdaptiveStrategy A P Y t) : AdaptiveStrategy A P Y (t + 1)

def evalStrategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) : {t : Nat} → AdaptiveStrategy A P Y t → X → Y
  | 0, .decide ans, x => ans (sys.rep x)
  | _ + 1, .act a next, x => evalStrategy sys (next (sys.rep x)) (sys.step x a)

theorem sameReportTree_blinds_strategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) :
    ∀ {t : Nat} (s : AdaptiveStrategy A P Y t) {x y : X},
      SameReportTree sys (t + 1) x y → evalStrategy sys s x = evalStrategy sys s y
  | _, .decide _, _, _, hTree => by
    simp only [evalStrategy]
    rw [hTree.1]
  | _, .act a next, _, y, hTree => by
    rcases hTree with ⟨hRep, hNext⟩
    simp only [evalStrategy]
    rw [hRep]
    exact sameReportTree_blinds_strategy sys (next (sys.rep y)) (hNext a)

def obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) (x : X) : List A → List P
  | [] => [sys.rep x]
  | a :: rest => sys.rep x :: obsTrajectory sys (sys.step x a) rest

theorem sameReportTree_iff_obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) :
    ∀ (t : Nat) (x y : X),
      SameReportTree sys (t + 1) x y ↔
        ∀ actions : List A, actions.length ≤ t →
          obsTrajectory sys x actions = obsTrajectory sys y actions
  | 0, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons _ _ => simp at hLen
    · intro hAll
      refine ⟨?_, fun _ => trivial⟩
      have hNil := hAll [] (Nat.zero_le 0)
      simp only [obsTrajectory, List.cons.injEq] at hNil
      exact hNil.1
  | t + 1, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons a rest =>
        simp only [obsTrajectory, List.cons.injEq]
        have hRest : SameReportTree sys (t + 1) (sys.step x a) (sys.step y a) := hTree.2 a
        have hTail :=
          (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mp
            hRest rest (by simpa using hLen)
        exact ⟨hTree.1, hTail⟩
    · intro hAll
      refine ⟨?_, ?_⟩
      · have hNil := hAll [] (Nat.zero_le _)
        simp only [obsTrajectory, List.cons.injEq] at hNil
        exact hNil.1
      · intro a
        apply (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mpr
        intro rest hLen
        have hCons := hAll (a :: rest) (by simpa using Nat.succ_le_succ hLen)
        simp only [obsTrajectory, List.cons.injEq] at hCons
        exact hCons.2

def horizonSys (T : Nat) : DynamicSystem (Bool × Nat) Unit Bool where
  rep  := fun s => if T + 1 ≤ s.2 then s.1 else false
  step := fun s _ => (s.1, s.2 + 1)

private theorem horizonSys_sameReportTree (T : Nat) :
    ∀ (d k : Nat), d + k ≤ T + 1 →
      SameReportTree (horizonSys T) d (false, k) (true, k)
  | 0, _, _ => trivial
  | d + 1, k, h => by
    have hNot : ¬ (T + 1 ≤ k) := by omega
    refine ⟨by simp [horizonSys, hNot], ?_⟩
    intro _
    exact horizonSys_sameReportTree T d (k + 1) (by omega)

def runUnitsAndRead : (d : Nat) → AdaptiveStrategy Unit Bool Bool d
  | 0 => .decide id
  | d + 1 => .act () (fun _ => runUnitsAndRead d)

private theorem runUnitsAndRead_eval (T : Nat) :
    ∀ (d : Nat) (b : Bool) (k : Nat),
      evalStrategy (horizonSys T) (runUnitsAndRead d) (b, k) =
        if T + 1 ≤ k + d then b else false
  | 0, b, k => by simp [runUnitsAndRead, evalStrategy, horizonSys]
  | d + 1, b, k => by
    have ih := runUnitsAndRead_eval T d b (k + 1)
    have hStep : (horizonSys T).step (b, k) () = (b, k + 1) := rfl
    simp only [runUnitsAndRead, evalStrategy]
    rw [hStep, ih]
    have hArith : k + 1 + d = k + (d + 1) := by omega
    rw [hArith]

theorem strict_horizon_separation (T : Nat) :
    SameReportTree (horizonSys T) (T + 1) (false, 0) (true, 0) ∧
    ∃ s : AdaptiveStrategy Unit Bool Bool (T + 1),
      evalStrategy (horizonSys T) s (false, 0) = false ∧
      evalStrategy (horizonSys T) s (true, 0) = true := by
  refine ⟨horizonSys_sameReportTree T (T + 1) 0 (by omega), ⟨runUnitsAndRead (T + 1), ?_, ?_⟩⟩
  · rw [runUnitsAndRead_eval]; simp
  · rw [runUnitsAndRead_eval]; simp

/-! ## 4.2 One-Copy Bit-Erasing Complementarity & Policy-Dependent Disturbance -/

inductive MeasAct where
  | mZ
  | mX

def compSys : DynamicSystem (Bool × Bool × Option Bool) MeasAct (Option Bool) where
  rep  := fun s => s.2.2
  step := fun s a => match a with
    | .mZ => (s.1, false, some s.1)
    | .mX => (false, s.2.1, some s.2.1)

theorem no_adaptive_strategy_recovers_both_complementary_bits
    (t : Nat) (s : AdaptiveStrategy MeasAct (Option Bool) (Bool × Bool) t) :
    ¬ (∀ z x : Bool, evalStrategy compSys s (z, x, none) = (z, x)) := by
  intro hAll
  cases s with
  | decide ans =>
    have h00 := hAll false false
    have h01 := hAll false true
    simp only [evalStrategy, compSys] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | act a next =>
    cases a with
    | mZ =>
      have h00 := hAll false false
      have h01 := hAll false true
      simp only [evalStrategy, compSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | mX =>
      have h00 := hAll false false
      have h10 := hAll true false
      simp only [evalStrategy, compSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)

def measureFirstBit : AdaptiveStrategy MeasAct (Option Bool) Bool 1 :=
  .act .mZ (fun _ => .decide (fun r => r.getD false))

theorem compSys_resolves_single_bit_at_horizon_one (z x : Bool) :
    evalStrategy compSys measureFirstBit (z, x, none) = z := by
  cases z <;> rfl

structure ReplySystem (X A O : Type) where
  step : X → A → X
  reply : X → A → O

inductive ReplyTree (A O Y : Type) : Nat → Type where
  | done {d : Nat} (out : Y) : ReplyTree A O Y d
  | ask {d : Nat} (a : A) (next : O → ReplyTree A O Y d) : ReplyTree A O Y (d + 1)

def evalTree {X A O Y : Type} (S : ReplySystem X A O) :
    {t : Nat} → ReplyTree A O Y t → X → Y
  | _, .done y, _ => y
  | _, .ask a k, x => evalTree S (k (S.reply x a)) (S.step x a)

abbrev BitPair := Bool × Bool

def bitAt (x : BitPair) (a : Bool) : Bool := if a then x.2 else x.1
def pairXor (x : BitPair) : Bool := Bool.xor x.1 x.2

def disturbSys : ReplySystem BitPair Bool Bool where
  reply := bitAt
  step := fun x a => if a then (false, x.2) else (x.1, false)

def altPair (a : Bool) : BitPair := if a then (true, false) else (false, true)
def zeroPair : BitPair := (false, false)

theorem disturb_erases (a : Bool) :
    disturbSys.reply zeroPair a = disturbSys.reply (altPair a) a ∧
    disturbSys.step zeroPair a = disturbSys.step (altPair a) a ∧
    bitAt zeroPair (!a) ≠ bitAt (altPair a) (!a) := by
  cases a <;> decide

theorem disturb_pairwise_detectable (x y : BitPair) (hne : x ≠ y) :
    ∃ a : Bool, disturbSys.reply x a ≠ disturbSys.reply y a := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  all_goals first
    | exact absurd rfl hne
    | exact ⟨false, by decide⟩
    | exact ⟨true, by decide⟩

def lostInput {Y : Type} {d : Nat} : ReplyTree Bool Bool Y d → BitPair
  | .done _ => (false, true)
  | .ask a _ => altPair a

theorem disturb_strategy_collision {Y : Type} {d : Nat} (s : ReplyTree Bool Bool Y d) :
    evalTree disturbSys s zeroPair = evalTree disturbSys s (lostInput s) ∧
    pairXor zeroPair ≠ pairXor (lostInput s) := by
  cases s with
  | done _ =>
    refine ⟨rfl, ?_⟩
    change pairXor zeroPair ≠ pairXor (false, true)
    decide
  | ask a f =>
    obtain ⟨hRep, hStep, _⟩ := disturb_erases a
    refine ⟨?_, ?_⟩
    · simp only [evalTree, lostInput, hRep, hStep]
    · change pairXor zeroPair ≠ pairXor (altPair a)
      cases a <;> decide

theorem disturb_no_xor_recovery {d : Nat} (s : ReplyTree Bool Bool Bool d) :
    ¬ (∀ x : BitPair, evalTree disturbSys s x = pairXor x) := by
  intro hGood
  obtain ⟨hEq, hSep⟩ := disturb_strategy_collision s
  apply hSep
  rw [← hGood zeroPair, ← hGood (lostInput s)]
  exact hEq

/-! ## 4.3 Endogenous Self-Improvement vs. Invariant Structural Limits & Mirror Transversality -/

abbrev AmbientState := Bool × Bool × Bool

inductive WorldAct where
  | probe
  | buildInstrument
  | inspectA

def ambientSys : ReplySystem AmbientState WorldAct (Option Bool) where
  reply := fun s a => match a with
    | .probe => none
    | .buildInstrument => some true
    | .inspectA => if s.2.2 then some s.1 else none
  step := fun s a => match a with
    | .probe => s
    | .buildInstrument => (s.1, s.2.1, true)
    | .inspectA => s

def NoBuildAction {Y : Type} : {d : Nat} → ReplyTree WorldAct (Option Bool) Y d → Prop
  | _, .done _ => True
  | _, .ask .buildInstrument _ => False
  | _, .ask .probe next => ∀ o, NoBuildAction (next o)
  | _, .ask .inspectA next => ∀ o, NoBuildAction (next o)

theorem present_arrangement_blind_to_A {Y : Type} {d : Nat}
    (s : ReplyTree WorldAct (Option Bool) Y d) (hNo : NoBuildAction s) (b : Bool) :
    evalTree ambientSys s (false, b, false) = evalTree ambientSys s (true, b, false) := by
  induction d with
  | zero =>
    cases s with
    | done => rfl
  | succ d ih =>
    cases s with
    | done => rfl
    | ask a next =>
      cases a with
      | buildInstrument => exact False.elim hNo
      | probe => exact ih (next none) (hNo none)
      | inspectA => exact ih (next none) (hNo none)

def calibrateAndInspectA : ReplyTree WorldAct (Option Bool) Bool 2 :=
  .ask .buildInstrument (fun _ => .ask .inspectA (fun r => .done (r.getD false)))

theorem endogenous_self_improvement_unlocks_A (s : AmbientState) :
    evalTree ambientSys calibrateAndInspectA s = s.1 := by
  rcases s with ⟨a, b, cal⟩
  cases a <;> rfl

theorem structural_limit_B_survives_all_self_improvement {Y : Type} :
    ∀ (d : Nat) (s : ReplyTree WorldAct (Option Bool) Y d) (a cal : Bool),
      evalTree ambientSys s (a, false, cal) = evalTree ambientSys s (a, true, cal) := by
  intro d
  induction d with
  | zero =>
    intro s a cal
    cases s with
    | done => rfl
  | succ d ih =>
    intro s a cal
    cases s with
    | done => rfl
    | ask act next =>
      cases act with
      | probe => exact ih (next none) a cal
      | buildInstrument => exact ih (next (some true)) a true
      | inspectA =>
        cases cal with
        | false => exact ih (next none) a false
        | true => exact ih (next (some a)) a true

abbrev MirrorState := Bool × Bool

def mirrorInv (s : MirrorState) : MirrorState := (s.1, !s.2)
def echoRep (s : MirrorState) : Bool := s.1
def asymRep (s : MirrorState) : Bool := s.2

theorem echoRep_inv (s : MirrorState) : echoRep (mirrorInv s) = echoRep s := rfl

theorem mirror_pooling_cannot_recover_handedness (k : Nat) (dec : (Fin k → Bool) → Bool) :
    ¬ (∀ s : MirrorState, dec (fun _ => echoRep s) = s.2) := by
  intro hGood
  have hF := hGood (false, false)
  have hT := hGood (false, true)
  simp only [echoRep] at hF hT
  rw [hF] at hT
  exact absurd hT (by decide)

theorem mirror_transverse_channel_resolves :
    ∀ s : MirrorState, (echoRep s, asymRep s) = s := by
  intro ⟨_, _⟩
  rfl

end GenesisAtlas.Ch04

