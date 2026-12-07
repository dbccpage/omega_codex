/-!
Cosmos quartet, Init only.
AuthorityEffect: None.

One file for the finite witnesses that remain after the glm, genesis_original,
gemini, and combined sources are consolidated. Kernel declarations are not Terms.
`S(n)` and a global MSS-N index are not defined. ANA-001 is not assigned.
The bytes `<>` do not supply an occurrence. OWE-05 stays open.
-/

set_option autoImplicit false

namespace Cosmos

namespace Ground

abbrev Difference (X R : Type) := X → X → R
abbrev ZeroRelation (R : Type) := R → Prop

theorem g01DifferenceAndZeroRelation (X R : Type) :
    (Difference X R = (X → X → R)) ∧ (ZeroRelation R = (R → Prop)) :=
  ⟨rfl, rfl⟩

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

def NoSameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  ¬ Sameness D Z x y

theorem g02SamenessIsZero {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) :
    Sameness D Z x y = Z (D x y) := rfl

def sameBit : Bool → Bool → Bool
  | false, false => true
  | true, true => true
  | false, true => false
  | true, false => false

def bitZero (result : Bool) : Prop := result = true

theorem g03DiagonalZeroSeparates {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) {x y : X}
    (diag : Z (D x x)) (off : ¬ Z (D x y)) : x ≠ y := by
  intro same
  cases same
  exact off diag

theorem g03BoolFalseNeTrue : false ≠ true :=
  g03DiagonalZeroSeparates sameBit bitZero rfl (fun h => Bool.noConfusion h)

theorem ne_of_noSameness_local {X R : Type}
    {D : Difference X R} {Z : ZeroRelation R} {x y : X}
    (diag_x : Sameness D Z x x) (h : NoSameness D Z x y) : x ≠ y :=
  g03DiagonalZeroSeparates D Z diag_x h

theorem diag_zero_failure_countermodel :
    let D : Difference Unit Unit := fun _ _ => ()
    let Z : ZeroRelation Unit := fun _ => False
    NoSameness D Z () () ∧ (() : Unit) = () :=
  ⟨fun h => h, rfl⟩

def triRel (x y : Fin 3) : Prop :=
  x = y ∨ (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
        ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)

theorem triRel_refl (x : Fin 3) : triRel x x := Or.inl rfl

theorem triRel_symm {x y : Fin 3} (h : triRel x y) : triRel y x := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))

theorem non_transitive_blocks_quotient :
    ¬ ∃ (L : Type) (q : Fin 3 → L), ∀ x y, q x = q y ↔ triRel x y := by
  rintro ⟨L, q, hq⟩
  have h01 : q ⟨0, by decide⟩ = q ⟨1, by decide⟩ :=
    (hq _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h12 : q ⟨1, by decide⟩ = q ⟨2, by decide⟩ :=
    (hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h02 : triRel ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (hq _ _).mp (h01.trans h12)
  rcases h02 with hEq | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have hVal : (0 : Nat) = 2 := congrArg Fin.val hEq
    omega
  · simp at h2
  · simp at h1
  · simp at h1
  · simp at h1

structure ReportTask (X P Y : Type) where
  rep : X → P
  need : X → Y

structure Obstruction {X P Y : Type} (T : ReportTask X P Y) where
  x : X
  y : X
  sameRep : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

def Eliminable {X P Y : Type} (T : ReportTask X P Y) : Prop :=
  ∃ decode : P → Y, ∀ x, decode (T.rep x) = T.need x

theorem not_eliminable_of_obstruction {X P Y : Type}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T := by
  rintro ⟨decode, hDec⟩
  apply obs.diffNeed
  rw [← hDec obs.x, ← hDec obs.y, obs.sameRep]

theorem no_single_report_matches_separated_targets {X R : Type}
    {D : Difference X R} {Z : ZeroRelation R}
    (symm : ∀ {a b}, Sameness D Z a b → Sameness D Z b a)
    (trans : ∀ {a b c}, Sameness D Z a b → Sameness D Z b c → Sameness D Z a c)
    {g₁ g₂ : X} (hApart : NoSameness D Z g₁ g₂) :
    ¬ ∃ r : X, Sameness D Z r g₁ ∧ Sameness D Z r g₂ := by
  rintro ⟨r, h₁, h₂⟩
  exact hApart (trans (symm h₁) h₂)

theorem triangle_local_edges_valid_but_no_global_2coloring :
    (∃ c01 : Fin 3 → Bool, c01 0 ≠ c01 1) ∧
    (∃ c12 : Fin 3 → Bool, c12 1 ≠ c12 2) ∧
    (∃ c20 : Fin 3 → Bool, c20 2 ≠ c20 0) ∧
    ¬ ∃ c : Fin 3 → Bool, c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨⟨fun i => decide (i.val = 1), by decide⟩,
          ⟨fun i => decide (i.val = 2), by decide⟩,
          ⟨fun i => decide (i.val = 0), by decide⟩, ?_⟩
  rintro ⟨c, h01, h12, h20⟩
  cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
    simp [hc0, hc1, hc2] at h01 h12 h20

theorem coveringInequality (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps)
    (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hmul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  omega

theorem coveringExample :
    let N : Nat := 4
    let cellWidth : Int := 3
    let eps : Int := 2
    let L : Int := 12
    cellWidth ≤ 2 * eps ∧ L ≤ (N : Int) * cellWidth ∧ 0 ≤ (N : Int) ∧
      L ≤ (N : Int) * (2 * eps) := by
  decide

/-- The instance `n = 100`, `c0 = 0`, `c1 = 1`, `eps = 1` fails the ceiling
`n ≤ 2 + ceil((c1 - c0) / eps)`. For these positive integers, ceil(1/1) = 1. -/
theorem refusedCeilingN100 :
    ¬ ((100 : Int) ≤ 2 + ((1 - 0 + (1 - 1)) / 1)) := by
  decide

def chsh (a b c d : Int) : Int := a + b + c - d

theorem g21 : chsh 1 1 1 (-1) = 4 := by
  unfold chsh
  decide

theorem g22 : (14 : Int) * 14 < 8 * (5 * 5) := by
  decide

theorem g23Pair : ((14 : Int), (2 : Int) * 5) = (14, 10) := by
  decide

def leftCompare (x _y : Bool) : Bool := x
def ineqCompare (x y : Bool) : Bool := x != y
def countsAsZero (b : Bool) : Prop := b = false

theorem g06SheetsDisagree :
    countsAsZero (leftCompare false true) ∧ ¬ countsAsZero (ineqCompare false true) := by
  show leftCompare false true = false ∧ ineqCompare false true ≠ false
  decide

theorem g22PairNeG23Pair :
    ((14 : Int) * 14, (8 : Int) * ((5 : Int) * 5)) ≠ ((14 : Int), (2 : Int) * 5) := by
  decide

def g39Prose : Nat × Nat × Nat × Nat × Nat := (2, 4, 6, 1, 0)
def g39Code : Nat × Nat × Nat × Nat × Nat := (2, 3, 4, 5, 6)

theorem g39RecordsDisagree : g39Prose ≠ g39Code := by
  decide

theorem g39CodeFiveDistinct :
    g39Code.1 ≠ g39Code.2.1 ∧ g39Code.1 ≠ g39Code.2.2.1 ∧
    g39Code.1 ≠ g39Code.2.2.2.1 ∧ g39Code.1 ≠ g39Code.2.2.2.2 ∧
    g39Code.2.1 ≠ g39Code.2.2.1 ∧ g39Code.2.1 ≠ g39Code.2.2.2.1 ∧
    g39Code.2.1 ≠ g39Code.2.2.2.2 ∧
    g39Code.2.2.1 ≠ g39Code.2.2.2.1 ∧ g39Code.2.2.1 ≠ g39Code.2.2.2.2 ∧
    g39Code.2.2.2.1 ≠ g39Code.2.2.2.2 := by
  decide

/-- Edges of the combined cochain: three vertices, seven directed edges,
two triangles on edges (0,1,2) and (3,4,5). Edge 6 is a loop and adds nothing. -/
def edgeEnds (e : Fin 7) : Nat × Nat :=
  match e.val with
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 0)
  | 3 => (0, 1)
  | 4 => (1, 2)
  | 5 => (2, 0)
  | _ => (0, 0)

def d0Entry (e : Fin 7) (v : Fin 3) : Int :=
  let u := (edgeEnds e).1
  let w := (edgeEnds e).2
  if u = w then 0
  else (if v.val = u then -1 else 0) + (if v.val = w then 1 else 0)

def triSum (t : Fin 2) (v : Fin 3) : Int :=
  if t.val = 0 then
    d0Entry ⟨0, by decide⟩ v + d0Entry ⟨1, by decide⟩ v + d0Entry ⟨2, by decide⟩ v
  else
    d0Entry ⟨3, by decide⟩ v + d0Entry ⟨4, by decide⟩ v + d0Entry ⟨5, by decide⟩ v

theorem cochainD1D0Zero :
    triSum ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 ∧
    triSum ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧
    triSum ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 ∧
    triSum ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 ∧
    triSum ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 ∧
    triSum ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
  decide

theorem owe05SingletonCarrierBlocksIrreflInhabited :
    ¬ ∃ r : Unit → Unit → Bool,
        (∀ x, r x x = false) ∧ (∃ x y, r x y = true) := by
  intro ⟨r, hIrr, ⟨x, y, hInh⟩⟩
  cases x
  cases y
  exact Bool.noConfusion ((hIrr ()).symm.trans hInh)

inductive ReceiptName where
  | current | livReendorses | concernOnly | missingAck
  | livWithdraws | bothWithdraw | bothThenLiv | grantRevoked
  | wrongTarget | sharedAllowance | badEvidence | wrongReference
  | questionRevision | candidateChanges | sourceChanges | policyChanges
  deriving DecidableEq

inductive ReceiptLabel where
  | verified
  | invalidateAndRecheck
  deriving DecidableEq

inductive WriteEffect where
  | applied
  | ackMissing
  | withheld
  | revisionRequired
  deriving DecidableEq

structure ReceiptRow where
  name : ReceiptName
  label : ReceiptLabel
  effect : WriteEffect
  deriving DecidableEq

def wrote (effect : WriteEffect) : Bool :=
  effect == .applied || effect == .ackMissing

def receiptRows : List ReceiptRow := [
  ⟨.current, .verified, .applied⟩,
  ⟨.livReendorses, .verified, .applied⟩,
  ⟨.concernOnly, .verified, .applied⟩,
  ⟨.missingAck, .verified, .ackMissing⟩,
  ⟨.livWithdraws, .verified, .withheld⟩,
  ⟨.bothWithdraw, .verified, .withheld⟩,
  ⟨.bothThenLiv, .verified, .withheld⟩,
  ⟨.grantRevoked, .verified, .withheld⟩,
  ⟨.wrongTarget, .verified, .withheld⟩,
  ⟨.sharedAllowance, .verified, .withheld⟩,
  ⟨.badEvidence, .verified, .withheld⟩,
  ⟨.wrongReference, .verified, .withheld⟩,
  ⟨.questionRevision, .verified, .revisionRequired⟩,
  ⟨.candidateChanges, .invalidateAndRecheck, .withheld⟩,
  ⟨.sourceChanges, .invalidateAndRecheck, .withheld⟩,
  ⟨.policyChanges, .invalidateAndRecheck, .revisionRequired⟩,
]

def verifiedRows : List ReceiptRow :=
  receiptRows.filter fun row => row.label == .verified

def writerRows : List ReceiptRow :=
  verifiedRows.filter fun row => wrote row.effect

def crossPairs : List ReceiptRow → List (ReceiptName × ReceiptName)
  | [] => []
  | head :: tail =>
      (tail.filterMap fun right =>
        if wrote head.effect != wrote right.effect then
          some (head.name, right.name)
        else
          none) ++ crossPairs tail

def receiptCross : List (ReceiptName × ReceiptName) :=
  crossPairs verifiedRows

def pairDisagrees (pair : ReceiptName × ReceiptName) : Bool :=
  match verifiedRows.find? (fun row => row.name == pair.1),
        verifiedRows.find? (fun row => row.name == pair.2) with
  | some left, some right =>
      left.label == .verified && right.label == .verified &&
        wrote left.effect != wrote right.effect
  | _, _ => false

theorem verifiedPairSplit :
    receiptRows.length = 16 ∧
    verifiedRows.length = 13 ∧
    writerRows.length = 4 ∧
    receiptCross.length = 36 ∧
    receiptCross.any (fun pair => pair == (.current, .wrongReference)) = true ∧
    receiptCross.all pairDisagrees = true := by
  decide

def markBytes : List Nat := [('<').toNat, ('>').toNat]

inductive ByteParty where
  | reader
  | mark
  deriving DecidableEq

def liveActs : List (ByteParty × ByteParty) :=
  [(.reader, .mark), (.mark, .reader)]

def replayActs : List (ByteParty × ByteParty) := []

def byteDecoderSeparates (sameReport sameActs : Bool) : Bool :=
  not (sameReport && not sameActs)

theorem occurrenceFromBytes :
    markBytes = [60, 62] ∧
    liveActs ≠ [] ∧
    replayActs = [] ∧
    liveActs ≠ replayActs ∧
    byteDecoderSeparates true (liveActs == replayActs) = false ∧
    (if byteDecoderSeparates true (liveActs == replayActs) then (0 : Nat) else 1) = 1 := by
  decide

def orbitPairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

def orbitVerdicts : List Nat :=
  orbitPairs.map fun pair => pair.1 ^^^ pair.2

theorem freeOrbitVerdicts :
    orbitPairs = [(0, 0), (0, 1), (1, 0), (1, 1)] ∧
    orbitVerdicts = [0, 1, 1, 0] ∧
    orbitVerdicts.length = orbitPairs.length ∧
    orbitVerdicts ≠ markBytes := by
  decide

inductive OweParty where
  | liv | tom | ada | bea | a | b | c
  deriving DecidableEq

inductive OweAct where
  | witness | answer | left | right | ask | x | y
  deriving DecidableEq

inductive OweOccasion where
  | owe05 | other | zero | named | another | blank
  deriving DecidableEq

def occasionNamed : Option OweOccasion → Bool
  | none => false
  | some .blank => false
  | some _ => true

structure OwePerf where
  actor : Option OweParty
  toward : Option OweParty
  act : Option OweAct
  occasion : Option OweOccasion
  deriving DecidableEq

structure OweDirected where
  actor : OweParty
  toward : OweParty
  act : OweAct
  deriving DecidableEq

def acceptPerf (occasion : Option OweOccasion) (item : OwePerf) : Option OweDirected :=
  match item.actor, item.toward, item.act with
  | some actor, some toward, some act =>
      if actor == toward then none
      else if occasionNamed occasion = false then none
      else if item.occasion != occasion then none
      else some ⟨actor, toward, act⟩
  | _, _, _ => none

def recordsAgree (occasion : Option OweOccasion) (items : List OwePerf) : Bool :=
  let directed := items.filterMap (acceptPerf occasion)
  if items.length == directed.length && directed.length == 2 then
    match directed with
    | [left, right] => left.actor == right.toward && left.toward == right.actor
    | _ => false
  else
    false

def bothWays (occasion : OweOccasion) (left right : OweParty)
    (leftAct rightAct : OweAct) : List OwePerf :=
  [ ⟨some left, some right, some leftAct, some occasion⟩,
    ⟨some right, some left, some rightAct, some occasion⟩ ]

theorem reciprocalPairResolves :
    recordsAgree (some .owe05) (bothWays .owe05 .liv .tom .witness .answer) = true ∧
    recordsAgree (some .other) (bothWays .other .ada .bea .left .right) = true ∧
    recordsAgree (some .zero) (bothWays .zero .a .b .ask .answer) = true := by
  decide

theorem orderReversalAgrees :
    recordsAgree (some .zero) (bothWays .zero .a .b .ask .answer) = true ∧
    recordsAgree (some .zero) (List.reverse (bothWays .zero .a .b .ask .answer)) = true := by
  decide

theorem samePartyBlocked :
    recordsAgree (some .named) (bothWays .named .a .a .x .y) = false := by
  decide

theorem missingFieldsBlocked :
    recordsAgree (some .named)
      [ ⟨some .a, some .b, some .ask, some .named⟩,
        ⟨some .b, some .a, none, some .named⟩ ] = false ∧
    recordsAgree (some .named)
      [ ⟨none, some .b, some .x, some .named⟩,
        ⟨some .b, some .a, some .y, some .named⟩ ] = false := by
  decide

theorem mismatchedOccasionBlocked :
    recordsAgree (some .named)
      [ ⟨some .a, some .b, some .ask, some .named⟩,
        ⟨some .b, some .a, some .answer, some .another⟩ ] = false ∧
    recordsAgree none (bothWays .named .a .b .ask .answer) = false ∧
    recordsAgree (some .blank) (bothWays .named .a .b .ask .answer) = false := by
  decide

theorem searchStoppedLeavesRequirement :
    let freshMoves : Nat := 0
    let requirements : Nat := 1
    freshMoves = 0 ∧ requirements ≠ 0 := by
  decide

theorem threeOneGlyphReports :
    let stock : Nat := 1
    let demands : Nat := 3
    stock < demands ∧ demands - stock = 2 := by
  decide

def wordLengths : List Nat := [1, 2, 3]

theorem wordLengthsSeparateWithOneGlyph :
    wordLengths = [1, 2, 3] ∧ wordLengths.length = 3 ∧
      (wordLengths[0]'(by decide) ≠ wordLengths[1]'(by decide)) ∧
      (1 : Nat) = 1 := by
  decide

theorem twoKeepOrders : ([0, 1] : List Nat) ≠ [1, 0] := by
  decide

def renameBit (b : Bool) : Bool := !b

theorem oneRenameMoves : renameBit false = true := by
  decide

theorem twoRenamesReturn : renameBit (renameBit false) = false := by
  decide

theorem thirdBitSeparatesLeaves :
    ((0, 0, 0, 0) : Nat × Nat × Nat × Nat) ≠ (0, 0, 1, 0) := by
  decide

theorem classifiedCountsDiffer : (4 : Nat) ≠ 1 := by
  decide

/-- Recorded split: the two indices named by the Postnikov reading of the tower
are not one index. This does not build a Postnikov tower. -/
def snPi0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 0

theorem postnikovPi0Split : snPi0 0 ≠ snPi0 1 := by
  decide

/-- Declared carrier prefix `(0, 1, 2, 2, 4, 5, 6)` against `1 + g + 3 g^2`. -/
def carrierCardPrefix : List Nat := [0, 1, 2, 2, 4, 5, 6]

def baseCard (g : Nat) : Nat := 1 + g + 3 * g * g

theorem snCarrierNeBaseCard :
    carrierCardPrefix[1]'(by decide) ≠ baseCard 1 ∧
    carrierCardPrefix[3]'(by decide) ≠ baseCard 1 := by
  decide

/-- `F(s) = (4s-1)(4s-3)` vanishes at `1/4` and `3/4` and is `-1` at `1/2`,
written with a cleared denominator so the statement stays in `Int`. -/
theorem mssnSymmetryMissesHalf :
    ((4 * 1 - 4) : Int) = 0 ∧
    ((4 * 3 - 4) : Int) = 8 ∧
    ((4 * 1 - 2) * (4 * 1 - 6) : Int) = -4 ∧
    ((4 * 1 - 4) * (4 * 3 - 12) : Int) = 0 ∧
    ((4 * 3 - 4) * (4 * 3 - 12) : Int) = 0 := by
  decide

end Ground

namespace CertifiedStage

structure Stage (X : Type) where
  glyphCount : Nat
  Expr : Type
  rep : X → Expr

structure LawfulLift {X : Type} (S S' : Stage X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : ∀ x y, glyphEmbed x = glyphEmbed y → x = y
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj : addedGlyphs = 0 → ∀ e', ∃ e, embed e = e'
  forget : S'.Expr → S.Expr
  forget_rep : ∀ x, forget (S'.rep x) = S.rep x

theorem LawfulLift.sectionLaw {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem LawfulLift.embed_inj {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') {e₁ e₂ : S.Expr} (hEq : l.embed e₁ = l.embed e₂) : e₁ = e₂ := by
  have h1 : l.retract (l.embed e₁) = some e₁ := l.sectionLaw e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := l.sectionLaw e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem LawfulLift.retract_off_image_none {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem LawfulLift.preservesPrior {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

theorem genesis_lawful_lift_rejects_off_image_fabrication
    {X : Type} {S S' : Stage X} (l : LawfulLift S S')
    (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none :=
  LawfulLift.retract_off_image_none l e' hOut

theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) (a b : U) : a = b := by
  subst hU
  cases a
  cases b
  rfl

theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB
  exact Bool.noConfusion

theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hZero⟩
  have hSurj := l.zeroCost_surj hZero
  rcases hSurj (cast hS'.symm true) with ⟨e₁, he₁⟩
  rcases hSurj (cast hS'.symm false) with ⟨e₂, he₂⟩
  have hEqExpr : e₁ = e₂ := subsingleton_of_eq_unit hS e₁ e₂
  rw [hEqExpr, he₂] at he₁
  exact cast_true_ne_false hS' he₁.symm

theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E Y : Type} (e₀ : E) (y₀ : Y) :
    ¬ ∀ z : E ⊕ (E × Y), ∃ e : E, Sum.inl e = z := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

theorem rule1_elimination_nonvacuous :
    let S : Stage Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ (∀ x y : Bool, S'.rep x = S'.rep y → x = y) := by
  let S : Stage Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun _ e => by
      constructor
      · intro h
        injection h with hEq
        exact hEq.symm
      · intro h
        subst h
        rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

def Resolves {X Y : Type} (need : X → Y) (S' : Stage X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

theorem resolves_blocks_constant_report_on_bool :
    ¬ Resolves (id : Bool → Bool)
        { glyphCount := 1, Expr := Unit, rep := fun _ : Bool => () } := by
  intro hRes
  exact Bool.noConfusion (hRes false true rfl)

theorem repCompat_blocks_obstruction_resolution {X Y : Type}
    {S S' : Stage X} {need : X → Y} (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Ground.Obstruction (Ground.ReportTask.mk S.rep need)) :
    ¬ Resolves need S' := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

structure ExtensionClass (X Y : Type) (S : Stage X) (_need : X → Y) where
  Admissible : (S' : Stage X) → LawfulLift S S' → Prop

inductive EvolutionStep {X Y : Type} (S : Stage X) (need : X → Y)
    (C : ExtensionClass X Y S need) where
  | eliminate (S' : Stage X) (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
  | minimalLift (k : Nat) (kPos : 0 < k) (S' : Stage X) (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck (noRes : ∀ (S' : Stage X) (lift : LawfulLift S S'),
      C.Admissible S' lift → ¬ Resolves need S')

theorem eliminate_not_minimalLift {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need}
    (S₁ : Stage X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

theorem stuck_not_resolvable {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need}
    (hStuck : ∀ (S' : Stage X) (l : LawfulLift S S'),
      C.Admissible S' l → ¬ Resolves need S')
    (S₁ : Stage X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

theorem minimalLift_rules_out_zero_cost {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  omega

theorem minimalLift_cost_unique {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ l₂.addedGlyphs := min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ l₁.addedGlyphs := min₂ S₁ l₁ ha₁ hr₁
  omega

def HasCapacity {X : Type} (cap : Nat → Nat) (S : Stage X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), ∀ a b, code a = code b → a = b

theorem hasCapacityIdOneForcesSubsingleton {X : Type} (S : Stage X)
    (hCount : S.glyphCount = 1) (hCap : HasCapacity id S)
    (e₁ e₂ : S.Expr) : e₁ = e₂ := by
  rcases hCap with ⟨code, hInj⟩
  apply hInj
  apply Fin.ext
  have h1 : (code e₁).val < S.glyphCount := (code e₁).isLt
  have h2 : (code e₂).val < S.glyphCount := (code e₂).isLt
  have h1' : (code e₁).val < 1 := hCount ▸ h1
  have h2' : (code e₂).val < 1 := hCount ▸ h2
  omega

theorem twoSeparatedDemandsRefuseIdCapOne :
    ¬ HasCapacity id ({ glyphCount := 1, Expr := Fin 2, rep := id } : Stage (Fin 2)) := by
  intro hCap
  have hEq := hasCapacityIdOneForcesSubsingleton
    ({ glyphCount := 1, Expr := Fin 2, rep := id } : Stage (Fin 2)) rfl hCap
    ⟨0, by decide⟩ ⟨1, by decide⟩
  exact Nat.zero_ne_one (congrArg Fin.val hEq)

theorem replicate_length {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

theorem replicate_eq_length {α : Type} {a : α} {m n : Nat}
    (h : List.replicate m a = List.replicate n a) : m = n := by
  have hLen := congrArg List.length h
  rw [replicate_length, replicate_length] at hLen
  exact hLen

def listRep (m : Nat) : Fin m → List (Fin 1) :=
  fun i => List.replicate i.val ⟨0, by decide⟩

theorem listRep_injective (m : Nat) (x y : Fin m) (h : listRep m x = listRep m y) : x = y := by
  apply Fin.ext
  exact replicate_eq_length h

theorem nil_ne_oneGlyphList :
    ([] : List (Fin 1)) ≠ [⟨0, by decide⟩] := by
  decide

/-- One glyph, reports `List (Fin 1)` of length `i`, separates `Fin m` for every `m`,
and still fails `HasCapacity id` once `m ≥ 2` because the expression type does not
inject into `Fin 1`. -/
theorem glm_unbounded_list_violates_genesis_hasCapacity (m : Nat) (_hm : 2 ≤ m) :
    let S : Stage (Fin m) :=
      { glyphCount := 1, Expr := List (Fin 1), rep := listRep m }
    (∀ x y, S.rep x = S.rep y → x = y) ∧ ¬ HasCapacity id S := by
  refine ⟨?_, ?_⟩
  · intro x y h
    exact listRep_injective m x y h
  · intro hCap
    have hEq := hasCapacityIdOneForcesSubsingleton
      { glyphCount := 1, Expr := List (Fin 1), rep := listRep m } rfl hCap
      ([] : List (Fin 1)) [⟨0, by decide⟩]
    exact nil_ne_oneGlyphList hEq

end CertifiedStage

namespace ForgetEmbedCompat

theorem zeroCostDoesNotResolveBool :
    ¬ ∃ S S' : CertifiedStage.Stage Bool,
        S.Expr = Unit ∧ S'.Expr = Bool ∧
        ∃ l : CertifiedStage.LawfulLift S S', l.addedGlyphs = 0 := by
  intro ⟨S, S', hS, hS', l, hZero⟩
  exact CertifiedStage.no_zeroCost_lift_unit_to_bool S S' hS hS' ⟨l, hZero⟩

end ForgetEmbedCompat

namespace SubsetSchedule

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_zero : pow2 0 = 1 := rfl
theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl
theorem pow2_one : pow2 1 = 2 := rfl
theorem pow2_two : pow2 2 = 4 := rfl

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih =>
      have h1 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
      omega

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  have h := pow2_ge_succ n
  omega

theorem pow2_mono (a : Nat) : ∀ b : Nat, a ≤ b → pow2 a ≤ pow2 b := by
  intro b
  induction b with
  | zero =>
      intro h
      cases a with
      | zero => exact Nat.le_refl _
      | succ m => exact absurd h (Nat.not_succ_le_zero m)
  | succ k ih =>
      intro h
      cases (by omega : a ≤ k ∨ a = k + 1) with
      | inl hle =>
          have h1 := ih hle
          have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
          omega
      | inr heq =>
          subst heq
          exact Nat.le_refl _

theorem pow2_ge_double (n : Nat) : 2 * n ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_succ 0
  | succ k ih =>
      have h1 := pow2_ge_succ k
      have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
      omega

theorem tower_strict (n : Nat) : n < pow2 n := pow2_ge_succ n

theorem pow2_gap' (a d : Nat) (_h : 1 ≤ a) : d ≤ pow2 (a + d) - pow2 a := by
  induction d with
  | zero => omega
  | succ j ih =>
      have h1 : pow2 (a + (j + 1)) = 2 * pow2 (a + j) := pow2_succ (a + j)
      have h2 := pow2_pos (a + j)
      have h3 := pow2_mono a (a + j) (by omega)
      omega

theorem pow2_gap (a : Nat) : ∀ b : Nat, 1 ≤ a → a ≤ b → b - a ≤ pow2 b - pow2 a := by
  intro b h1 h2
  have hd := pow2_gap' a (b - a) h1
  have hsym : pow2 b = pow2 (a + (b - a)) := by
    congr 1
    omega
  omega

def UofS (S : Nat) : Nat := pow2 S - S

theorem eliminate_floor (S : Nat) : 1 ≤ UofS S := by
  have h := tower_strict S
  show 1 ≤ pow2 S - S
  omega

theorem eliminate_loses_patterns (S : Nat) (h : 1 ≤ S) : pow2 (S - 1) < pow2 S := by
  have h1 : pow2 S = 2 * pow2 (S - 1) := by
    cases S with
    | zero => omega
    | succ _ => rfl
  have h2 := pow2_pos (S - 1)
  omega

theorem cost0_cannot_win (S : Nat) : 1 ≤ UofS S := eliminate_floor S

theorem pow2OneLtThree : pow2 1 < 3 := by
  decide

/-- Subset-naming schedule. `lift_cap` is a modeling postulate of this family. -/
structure Universe where
  S : Nat → Nat
  ground : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)

def frugal : Universe where
  S := fun n => n
  ground := rfl
  lift_min := fun _ => Nat.le_refl _
  lift_cap := pow2_ge_succ

theorem frugal_S (n : Nat) : frugal.S n = n := rfl
theorem frugal_lift (n : Nat) : frugal.S (n + 1) = frugal.S n + 1 := rfl

def U (u : Universe) (n : Nat) : Nat := UofS (u.S n)

theorem U_ground_one (u : Universe) : U u 0 = 1 := by
  show pow2 (u.S 0) - u.S 0 = 1
  rw [u.ground, pow2_zero]

theorem S_one_forced (u : Universe) : u.S 1 = 1 := by
  have hg : u.S 0 = 0 := u.ground
  have h1 : u.S 0 + 1 ≤ u.S 1 := u.lift_min 0
  have h2 : u.S 1 ≤ pow2 (u.S 0) := u.lift_cap 0
  have hp : pow2 (u.S 0) = 1 := by rw [u.ground, pow2_zero]
  omega

theorem S_two_forced (u : Universe) : u.S 2 = 2 := by
  have hs1 : u.S 1 = 1 := S_one_forced u
  have h1 : u.S 1 + 1 ≤ u.S 2 := u.lift_min 1
  have h2 : u.S 2 ≤ pow2 (u.S 1) := u.lift_cap 1
  have hp : pow2 (u.S 1) = 2 := by rw [S_one_forced u, pow2_one]
  omega

theorem S_three_range (u : Universe) : u.S 3 = 3 ∨ u.S 3 = 4 := by
  have hs2 : u.S 2 = 2 := S_two_forced u
  have h1 : u.S 2 + 1 ≤ u.S 3 := u.lift_min 2
  have h2 : u.S 3 ≤ pow2 (u.S 2) := u.lift_cap 2
  have hp : pow2 (u.S 2) = 4 := by rw [S_two_forced u, pow2_two]
  omega

theorem S_mono (u : Universe) (n : Nat) : u.S n ≤ u.S (n + 1) := by
  have h := u.lift_min n
  omega

theorem S_ge_one (u : Universe) : ∀ n, 1 ≤ n → 1 ≤ u.S n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
      intro _
      cases (by omega : k = 0 ∨ 1 ≤ k) with
      | inl h0 =>
          subst h0
          have hg := u.ground
          have h1 := u.lift_min 0
          omega
      | inr hpos =>
          have h1 := ih (by omega)
          have h2 := u.lift_min k
          omega

theorem S_ge_id (u : Universe) : ∀ n, n ≤ u.S n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have h1 := ih
      have h2 := u.lift_min k
      omega

theorem U_min_frugal (u : Universe) (n : Nat) : U frugal n ≤ U u n := by
  have h1 := S_ge_id u n
  show pow2 n - n ≤ pow2 (u.S n) - u.S n
  cases (by omega : n = 0 ∨ 1 ≤ n) with
  | inl h0 =>
      subst h0
      rw [u.ground, pow2_zero]
      omega
  | inr hpos =>
      have h2 : 1 ≤ u.S n := S_ge_one u n hpos
      have h3 := pow2_gap n (u.S n) hpos h1
      have h4 := pow2_mono n (u.S n) h1
      omega

theorem backlog_never_zero (u : Universe) (n : Nat) : 1 ≤ U u n := by
  have h := tower_strict (u.S n)
  show 1 ≤ pow2 (u.S n) - u.S n
  omega

def greedyS : Nat → Nat
  | 0 => 0
  | n + 1 => pow2 (greedyS n)

def greedy : Universe where
  S := greedyS
  ground := rfl
  lift_min := by
    intro n
    show greedyS n + 1 ≤ greedyS (n + 1)
    exact pow2_ge_succ (greedyS n)
  lift_cap := by
    intro n
    exact Nat.le_refl _

theorem frugalBacklogLedger :
    (List.range 7).map (fun n => U frugal n) = [1, 1, 2, 5, 12, 27, 58] := by
  decide

theorem greedyBacklogLedger :
    (List.range 4).map (fun n => U greedy n) = [1, 1, 2, 12] := by
  decide

theorem subsetScheduleFrugalNeCarrier :
    frugal.S 3 = 3 ∧ Ground.carrierCardPrefix[3]'(by decide) = 2 ∧ 3 ≠ 2 := by
  decide

def maxLen {α : Type} (f : Nat → List α) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxLen f n) (f n).length

theorem maxLen_ge {α : Type} (f : Nat → List α) :
    ∀ (n i : Nat), i < n → (f i).length ≤ maxLen f n := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro i hi
      have he : maxLen f (k + 1) = max (maxLen f k) ((f k).length) := rfl
      cases (by omega : i < k ∨ i = k) with
      | inl hlt =>
          have h := ih i hlt
          omega
      | inr heq =>
          subst heq
          omega

theorem len_replicate {α : Type} (n : Nat) (a : α) : (List.replicate n a).length = n :=
  CertifiedStage.replicate_length n a

def extend {s : Nat} (f : Fin (pow2 s) → List (Fin s)) : Nat → List (Fin s) :=
  fun i => if h : i < pow2 s then f ⟨i, h⟩ else []

theorem diagonal (s : Nat) (hs : 0 < s) (f : Fin (pow2 s) → List (Fin s)) :
    ∃ w : List (Fin s), ∀ p : Fin (pow2 s), f p ≠ w := by
  refine ⟨List.replicate (maxLen (extend f) (pow2 s) + 1) ⟨0, hs⟩, ?_⟩
  intro p heq
  have h0 : extend f p.val = f p := by
    unfold extend
    rw [dif_pos (Fin.isLt p)]
  have h1 : (extend f p.val).length = maxLen (extend f) (pow2 s) + 1 := by
    rw [h0, heq, len_replicate]
  have h2 := maxLen_ge (extend f) (pow2 s) p.val (Fin.isLt p)
  omega

structure ScheduleLift (a b : Nat) where
  embed : Fin a → Fin b
  embedInj : ∀ x y, embed x = embed y → x = y
  retract : Fin b → Option (Fin a)
  retract_embed : ∀ e, retract (embed e) = some e

theorem glm_lift_allows_off_image_fabrication :
    ∃ l : ScheduleLift 1 2,
      (∀ e : Fin 1, l.embed e ≠ ⟨1, by decide⟩) ∧
      l.retract ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
  refine ⟨{
    embed := fun _ => ⟨0, by decide⟩
    embedInj := fun x y _ => by
      apply Fin.ext
      have hx : x.val = 0 := by have h := x.isLt; omega
      have hy : y.val = 0 := by have h := y.isLt; omega
      omega
    retract := fun _ => some ⟨0, by decide⟩
    retract_embed := fun e => by
      congr 1
      apply Fin.ext
      have he : e.val = 0 := by have h := e.isLt; omega
      omega
  }, ?_, rfl⟩
  intro e hEq
  have hVal : (0 : Nat) = 1 := congrArg Fin.val hEq
  exact Nat.zero_ne_one hVal

def NON_DESCENT {n : Nat} : Option (Fin n) := none

theorem nonDescentIsNone {n : Nat} : (NON_DESCENT : Option (Fin n)) = none := rfl

end SubsetSchedule

namespace PreGenesis

/-- OWE-05 stays open: this alias records the singleton block and does not
supply an occurrence for the inscription. -/
theorem owe05RemainsOpen :
    ¬ ∃ r : Unit → Unit → Bool,
        (∀ x, r x x = false) ∧ (∃ x y, r x y = true) :=
  Ground.owe05SingletonCarrierBlocksIrreflInhabited

end PreGenesis

section AxiomCensus

#print axioms Ground.g01DifferenceAndZeroRelation
#print axioms Ground.g02SamenessIsZero
#print axioms Ground.g03DiagonalZeroSeparates
#print axioms Ground.g03BoolFalseNeTrue
#print axioms Ground.ne_of_noSameness_local
#print axioms Ground.diag_zero_failure_countermodel
#print axioms Ground.triRel_refl
#print axioms Ground.triRel_symm
#print axioms Ground.non_transitive_blocks_quotient
#print axioms Ground.not_eliminable_of_obstruction
#print axioms Ground.no_single_report_matches_separated_targets
#print axioms Ground.triangle_local_edges_valid_but_no_global_2coloring
#print axioms Ground.coveringInequality
#print axioms Ground.coveringExample
#print axioms Ground.refusedCeilingN100
#print axioms Ground.g21
#print axioms Ground.g22
#print axioms Ground.g23Pair
#print axioms Ground.g06SheetsDisagree
#print axioms Ground.g22PairNeG23Pair
#print axioms Ground.g39RecordsDisagree
#print axioms Ground.g39CodeFiveDistinct
#print axioms Ground.cochainD1D0Zero
#print axioms Ground.owe05SingletonCarrierBlocksIrreflInhabited
#print axioms Ground.verifiedPairSplit
#print axioms Ground.occurrenceFromBytes
#print axioms Ground.freeOrbitVerdicts
#print axioms Ground.reciprocalPairResolves
#print axioms Ground.orderReversalAgrees
#print axioms Ground.samePartyBlocked
#print axioms Ground.missingFieldsBlocked
#print axioms Ground.mismatchedOccasionBlocked
#print axioms Ground.searchStoppedLeavesRequirement
#print axioms Ground.threeOneGlyphReports
#print axioms Ground.wordLengthsSeparateWithOneGlyph
#print axioms Ground.twoKeepOrders
#print axioms Ground.oneRenameMoves
#print axioms Ground.twoRenamesReturn
#print axioms Ground.thirdBitSeparatesLeaves
#print axioms Ground.classifiedCountsDiffer
#print axioms Ground.postnikovPi0Split
#print axioms Ground.snCarrierNeBaseCard
#print axioms Ground.mssnSymmetryMissesHalf
#print axioms CertifiedStage.LawfulLift.sectionLaw
#print axioms CertifiedStage.LawfulLift.embed_inj
#print axioms CertifiedStage.LawfulLift.retract_off_image_none
#print axioms CertifiedStage.LawfulLift.preservesPrior
#print axioms CertifiedStage.genesis_lawful_lift_rejects_off_image_fabrication
#print axioms CertifiedStage.subsingleton_of_eq_unit
#print axioms CertifiedStage.cast_true_ne_false
#print axioms CertifiedStage.no_zeroCost_lift_unit_to_bool
#print axioms CertifiedStage.oracle_sum_cheat_blocked_by_zeroCost_surj
#print axioms CertifiedStage.rule1_elimination_nonvacuous
#print axioms CertifiedStage.resolves_blocks_constant_report_on_bool
#print axioms CertifiedStage.repCompat_blocks_obstruction_resolution
#print axioms CertifiedStage.eliminate_not_minimalLift
#print axioms CertifiedStage.stuck_not_resolvable
#print axioms CertifiedStage.minimalLift_rules_out_zero_cost
#print axioms CertifiedStage.minimalLift_cost_unique
#print axioms CertifiedStage.hasCapacityIdOneForcesSubsingleton
#print axioms CertifiedStage.twoSeparatedDemandsRefuseIdCapOne
#print axioms CertifiedStage.replicate_length
#print axioms CertifiedStage.replicate_eq_length
#print axioms CertifiedStage.listRep_injective
#print axioms CertifiedStage.nil_ne_oneGlyphList
#print axioms CertifiedStage.glm_unbounded_list_violates_genesis_hasCapacity
#print axioms ForgetEmbedCompat.zeroCostDoesNotResolveBool
#print axioms SubsetSchedule.pow2_zero
#print axioms SubsetSchedule.pow2_succ
#print axioms SubsetSchedule.pow2_one
#print axioms SubsetSchedule.pow2_two
#print axioms SubsetSchedule.pow2_ge_succ
#print axioms SubsetSchedule.pow2_pos
#print axioms SubsetSchedule.pow2_mono
#print axioms SubsetSchedule.pow2_ge_double
#print axioms SubsetSchedule.tower_strict
#print axioms SubsetSchedule.pow2_gap'
#print axioms SubsetSchedule.pow2_gap
#print axioms SubsetSchedule.eliminate_floor
#print axioms SubsetSchedule.eliminate_loses_patterns
#print axioms SubsetSchedule.cost0_cannot_win
#print axioms SubsetSchedule.pow2OneLtThree
#print axioms SubsetSchedule.frugal_S
#print axioms SubsetSchedule.frugal_lift
#print axioms SubsetSchedule.U_ground_one
#print axioms SubsetSchedule.S_one_forced
#print axioms SubsetSchedule.S_two_forced
#print axioms SubsetSchedule.S_three_range
#print axioms SubsetSchedule.S_mono
#print axioms SubsetSchedule.S_ge_one
#print axioms SubsetSchedule.S_ge_id
#print axioms SubsetSchedule.U_min_frugal
#print axioms SubsetSchedule.backlog_never_zero
#print axioms SubsetSchedule.frugalBacklogLedger
#print axioms SubsetSchedule.greedyBacklogLedger
#print axioms SubsetSchedule.subsetScheduleFrugalNeCarrier
#print axioms SubsetSchedule.maxLen_ge
#print axioms SubsetSchedule.len_replicate
#print axioms SubsetSchedule.diagonal
#print axioms SubsetSchedule.glm_lift_allows_off_image_fabrication
#print axioms SubsetSchedule.nonDescentIsNone
#print axioms PreGenesis.owe05RemainsOpen

end AxiomCensus

end Cosmos
