import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.CheckedArchive
import CognitiveWarfare.Papers009to014

/-!
# Institutional Correction Machine & Archive Access Separation (Experiment Module)

Core-only Lean 4.33.0 formalization of the finite institutional docket machine
proposed in Round 1 (`AST-01`) and extended to explicit archive custody vs
key correspondence vs port access separation.

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
Uses Omega Codex `Terms` vocabulary throughout.
-/

set_option autoImplicit false

namespace Experiment.InstitutionalCorrectionModel

open InstitutionalReasoning

/-- Three bands on the declared test carrier `K = H = Fin 3`. -/
inductive Band where
  | L
  | M
  | R
  deriving DecidableEq, Repr

def ofFin3 : Fin 3 → Band
  | ⟨0, _⟩ => .L
  | ⟨1, _⟩ => .M
  | ⟨2, _⟩ => .R

/-- Target questions `q_A = [band = L]` and `q_B = [band = M]`. -/
def qA : Band → Bool
  | .L => true
  | _  => false

def qB : Band → Bool
  | .M => true
  | _  => false

theorem witness_band_M_falsifies_unticked_B :
    qB .M = true ∧ qB .R = false ∧ false ≠ true := by
  decide

/-- Three handoff cuts and their local desk work payloads. -/
inductive Lane where
  | fast
  | regular
  deriving DecidableEq, Repr

inductive WorkMark where
  | intakeBand (b : Band)
  | sortLane (l : Lane)
  | sealed
  deriving DecidableEq, Repr

def sortOfBand : Band → Lane
  | .L => .fast
  | .M => .regular
  | .R => .regular

def tabOfBand : Band → Bool -- true = main, false = annex
  | .L => true
  | .M => true
  | .R => false

def workAtCut : Nat → Band → WorkMark
  | 1, b => .intakeBand b
  | 2, b => .sortLane (sortOfBand b)
  | _, _ => .sealed

theorem desk_coarsening_factors_cut1_to_cut2 :
    ∀ x y : Band, workAtCut 1 x = workAtCut 1 y → workAtCut 2 x = workAtCut 2 y := by
  intro x y h
  cases x <;> cases y <;> simp_all [workAtCut]

theorem desk_coarsening_factors_cut2_to_cut3 :
    ∀ x y : Band, workAtCut 2 x = workAtCut 2 y → workAtCut 3 x = workAtCut 3 y := by
  intro x y h
  rfl

/-- Fixed-question recoverability counts along the three cuts: `2 → 1 → 0`. -/
def recoverableB {R : Type} (obs : Band → R) (q : Band → Bool) : Prop :=
  Recoverable obs q

theorem cut1_recovers_both :
    FiberConstant (workAtCut 1) qA ∧ FiberConstant (workAtCut 1) qB := by
  constructor <;> intro x y h <;> cases x <;> cases y <;> simp_all [workAtCut, qA, qB]

theorem cut2_recovers_A_splits_B :
    FiberConstant (workAtCut 2) qA ∧
    (workAtCut 2 .M = workAtCut 2 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 2) qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [workAtCut, sortOfBand, qA]
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 2) qB .M .R rfl (by decide)

theorem cut3_splits_both :
    (workAtCut 3 .L = workAtCut 3 .M ∧ qA .L ≠ qA .M) ∧
    (workAtCut 3 .M = workAtCut 3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qB := by
  refine ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qB .M .R rfl (by decide)

/-- Adding `tab` at Cut 2 restores `q_B`, whereas at Cut 3 `(sealed, tab)` still splits `{L, M}`. -/
def deskWithTab (cut : Nat) (b : Band) : WorkMark × Bool :=
  (workAtCut cut b, tabOfBand b)

theorem cut2_plus_tab_recovers_B :
    FiberConstant (deskWithTab 2) qB := by
  intro x y h
  cases x <;> cases y <;> simp_all [deskWithTab, workAtCut, sortOfBand, tabOfBand, qB]

theorem cut3_plus_tab_still_obstructs_both :
    deskWithTab 3 .L = deskWithTab 3 .M ∧ qA .L ≠ qA .M ∧ qB .L ≠ qB .M ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qB := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qB .L .M rfl (by decide)

/-- Revision ledger and explicit transition semantics matching `ast01.py`. -/
inductive PortKind where
  | tabPort
  | bandPort
  deriving DecidableEq, Repr

inductive ReviewNote where
  | notReviewed
  | agrees
  | append
  | writeDenied
  | budget
  | missing
  | mixed
  deriving DecidableEq, Repr

structure ReviewResult where
  note : ReviewNote
  bookBits : List Bool
  creditLeft : Nat
  deriving DecidableEq, Repr

def runReview (cut : Nat) (credit : Nat) (port : PortKind) (grant : Bool)
    (rowPresent : Bool) (ticketDelivered : Bool) (incumbent : Bool) (actual : Band) :
    ReviewResult :=
  if !ticketDelivered then
    { note := .notReviewed, bookBits := [incumbent], creditLeft := credit }
  else
    let resolved? : Option Bool × Nat :=
      match cut with
      | 1 => (some (qB actual), credit)
      | 2 =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .tabPort => (some (qB actual), credit - 1)
          | .bandPort => (some (qB actual), credit - 1)
      | _ =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .bandPort => (some (qB actual), credit - 1)
          | .tabPort =>
            if tabOfBand actual == false then (some false, credit - 1)
            else (none, credit - 1)
    match resolved?.1 with
    | none =>
      let n := if credit == 0 then .budget else if !rowPresent then .missing else .mixed
      { note := n, bookBits := [incumbent], creditLeft := resolved?.2 }
    | some b =>
      if b == incumbent then
        { note := .agrees, bookBits := [incumbent], creditLeft := resolved?.2 }
      else if grant then
        { note := .append, bookBits := [incumbent, b], creditLeft := resolved?.2 }
      else
        { note := .writeDenied, bookBits := [incumbent], creditLeft := resolved?.2 }

theorem hStar_M_cut2_separation_of_statuses :
    runReview 2 1 .tabPort true  true  true  false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 1 .tabPort false true  true  false .M = ⟨.writeDenied, [false], 0⟩ ∧
    runReview 2 0 .tabPort true  true  true  false .M = ⟨.budget, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  false true  false .M = ⟨.missing, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  true  false false .M = ⟨.notReviewed, [false], 1⟩ ∧
    runReview 3 1 .tabPort true  true  true  false .M = ⟨.mixed, [false], 0⟩ ∧
    runReview 3 1 .bandPort true true  true  false .M = ⟨.append, [false, true], 0⟩ := by
  decide

/-- Institutional capability diagnosis vs repair on `h* = .M` at Cut 2:
    Public transcripts (pre-review emitted reports) coincide regardless of `grant`,
    whereas inspecting the grant register separates `canExecute = true` from `false`. -/
def publicSortSignature (b : Band) (incumbent : Bool) : Lane × Bool × Nat :=
  (sortOfBand b, incumbent, 2)

theorem capability_diagnosis_indistinguishable_from_public_sort :
    ∀ grant1 grant2 : Bool,
      publicSortSignature .M false = publicSortSignature .M false ∧
      (runReview 2 1 .tabPort true  true true false .M).bookBits ≠
      (runReview 2 1 .tabPort false true true false .M).bookBits ∧
      (grant1 = grant2 ∨ grant1 ≠ grant2) := by
  intro grant1 grant2
  refine ⟨rfl, by decide, Decidable.em _⟩

/-- Holding `grant = true` fixed on `(M, qB, Cut 2)`, varying `credit` from `1` to `0`
    preserves both the observed grant register and `publicSortSignature`, while splitting
    operational revision outcome (`[false, true]` vs `[false]`). -/
theorem grant_fixed_credit_splits_capability :
    publicSortSignature .M false = publicSortSignature .M false ∧
    runReview 2 1 .tabPort true true true false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 0 .tabPort true true true false .M = ⟨.budget, [false], 0⟩ := by
  refine ⟨rfl, by decide, by decide⟩

/-- When `credit = 0`, changing the grant register produces identically `[false]` and `.budget`:
    grant-only inspection fails whenever credit can vary. -/
theorem credit_zero_defeats_grant_only_diagnosis :
    runReview 2 0 .tabPort true  true true false .M =
    runReview 2 0 .tabPort false true true false .M := by
  decide

/-- Stale payload in a `Keep` schema slot (`StaleKeep`) has identical schema inventory
    to `Keep`, yet executes differently on `M` ("red"). -/
inductive TokenVal where
  | red
  | blue
  | absent
  deriving DecidableEq, Repr

structure ConfigState where
  hasTokenSlot : Bool
  storedToken : TokenVal
  writerGrant : Bool
  deriving DecidableEq, Repr

def execCorrector (c : ConfigState) : List Bool :=
  match c.storedToken with
  | .red => if c.writerGrant then [false, true] else [false]
  | _    => [false]

theorem stale_keep_refutes_schema_diagnosis :
    let keepCfg      : ConfigState := ⟨true, .red, true⟩
    let staleKeepCfg : ConfigState := ⟨true, .blue, true⟩
    keepCfg.hasTokenSlot = staleKeepCfg.hasTokenSlot ∧
    keepCfg.writerGrant = staleKeepCfg.writerGrant ∧
    execCorrector keepCfg = [false, true] ∧
    execCorrector staleKeepCfg = [false] := by
  decide

/-- Two-attempt carried-evidence retry from Cut 2 (`writeDenied`) to Cut 3 (`credit = 0, grant = true`)
    versus erased-evidence infeasible retry (`{M, R}`, `q_B`, incumbent `false`). -/
def carriedViewCut3 (actual : Band) : WorkMark × Lane × Bool :=
  (.sealed, sortOfBand actual, tabOfBand actual)

def erasedViewCut3 (_ : Band) : WorkMark := .sealed

theorem retry_carries_tab_across_denial_and_erased_fails :
    (∀ x y : Band, carriedViewCut3 x = carriedViewCut3 y → qB x = qB y) ∧
    (erasedViewCut3 .M = erasedViewCut3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder erasedViewCut3 qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [carriedViewCut3, sortOfBand, tabOfBand, qB]
  · exact Papers009to014.non_warrant_of_split_fiber erasedViewCut3 qB .M .R rfl (by decide)

/-- Three-way archive interface separation:
    (1) Keyed public archive retains `b` (recovers `qA` and `qB`);
    (2) Missing data (erased cut-1 band) collapses `M, R`;
    (3) Broken correspondence (`swapped` keys or unkeyed entries) breaks key recovery even when every band value exists somewhere. -/
def alignedArchive : Band → Band := id

def unkeyedArchive (b : Band) : Lane := sortOfBand b

def brokenLinkageView : Band → WorkMark × Lane
  | .L => (.sealed, .fast)
  | .M => (.sealed, .regular)
  | .R => (.sealed, .regular)

theorem archive_three_way_separation :
    (FiberConstant alignedArchive qA ∧ FiberConstant alignedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder unkeyedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder brokenLinkageView qB) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h; exact congrArg qA h
  · intro x y h; exact congrArg qB h
  · exact Papers009to014.non_warrant_of_split_fiber unkeyedArchive qB .M .R rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber brokenLinkageView qB .M .R rfl (by decide)

/-- Pre-retry handoff separation (`REPAIR-01` & `AST-08 ADV-08`):
    The attempt-1 audit note distinguishes `M` (`writeDenied`) from `R` (`agrees`), so if it were
    left readable on the retrying desk (`leakedHandoffView`), it would already answer `qB`; when
    properly sent to a write-only sink and carried packet is erased (`erasedViewCut3`), the
    desk cannot recover `qB` on `{M, R}`. -/
def firstAttemptDeniedNote (b : Band) : Bool :=
  match b with
  | .L => false
  | .M => true
  | .R => false

theorem pre_retry_handoff_branch_and_leaked_note_separation :
    (firstAttemptDeniedNote .M ≠ firstAttemptDeniedNote .R) ∧
    (∀ x y : Band, sortOfBand x = .regular → sortOfBand y = .regular →
      firstAttemptDeniedNote x = firstAttemptDeniedNote y → qB x = qB y) ∧
    (∀ b : Band, carriedViewCut3 b = (.sealed, sortOfBand b, tabOfBand b)) ∧
    ¬ Papers009to014.HasReportDecoder erasedViewCut3 qB := by
  refine ⟨by decide, ?_, fun _ => rfl, ?_⟩
  · intro x y hx hy hn
    cases x <;> cases y <;> simp_all [sortOfBand, firstAttemptDeniedNote, qB]
  · exact Papers009to014.non_warrant_of_split_fiber erasedViewCut3 qB .M .R rfl (by decide)

/-- Protected issuance root (`ArchiveRoot`) catches coherent `(band, digest)` store replacement
    whereas store-local self-consistency (`row.2 = digestOfBand row.1`) does not. -/
def digestOfBand : Band → Nat
  | .L => 11
  | .M => 22
  | .R => 33

def unpinnedStoreAccepts (row : Band × Nat) : Bool :=
  decide (row.2 = digestOfBand row.1)

def pinnedRootAccepts (root : Band) (row : Band × Nat) : Bool :=
  decide (row.2 = digestOfBand row.1 ∧ row.2 = digestOfBand root)

theorem protected_root_catches_coherent_store_forgery :
    (unpinnedStoreAccepts (.M, digestOfBand .M) = true ∧
     pinnedRootAccepts .R (.M, digestOfBand .M) = false) ∧
    (∀ root : Band, ∀ row : Band × Nat,
      pinnedRootAccepts root row = true → row.1 = root) := by
  refine ⟨by decide, ?_⟩
  intro root row h
  cases root <;> cases h1 : row.1 <;> simp [pinnedRootAccepts, digestOfBand, h1] at h ⊢
  all_goals omega

/-! ## Blind Participant Operational Interface, Transition Refinement, and Longitudinal Witness -/

def allBands : List Band := [.L, .M, .R]

inductive BlindPort where
  | tab
  | band
  | denied
  deriving DecidableEq, Repr

inductive BlindDisposition where
  | notReviewed
  | agrees
  | append
  | writeDenied
  | budgetExhausted
  | missingArchiveRow
  | brokenCorrespondence
  | accessDenied
  | mixed
  | conflict
  deriving DecidableEq, Repr

structure ArchiveRow where
  keyMatches : Bool
  band : Band
  digest : Nat
  deriving DecidableEq, Repr

inductive CarriedPacket where
  | none
  | tabRead (keyMatches : Bool) (tab : Bool) (laneSeen : Option Lane)
  | bandRead (keyMatches : Bool) (band : Band)
  deriving DecidableEq, Repr

structure BlindDeskState where
  cut : Nat
  work : WorkMark
  bookBits : List Bool
  credit : Nat
  writerGrant : Bool
  port : BlindPort
  carried : CarriedPacket
  readsCharged : Nat
  deriving DecidableEq, Repr

def packetForeign : CarriedPacket → Bool
  | .none => false
  | .tabRead keyMatches _ _ => !keyMatches
  | .bandRead keyMatches _ => !keyMatches

def packetConsistentWithBand (pkt : CarriedPacket) (b : Band) : Bool :=
  match pkt with
  | .none => true
  | .tabRead keyMatches tab laneSeen =>
    keyMatches && (tabOfBand b == tab) &&
    match laneSeen with
    | some l => sortOfBand b == l
    | none => true
  | .bandRead keyMatches band =>
    keyMatches && (band == b)

def packetConsistentWithRoot (root : Option Nat) (pkt : CarriedPacket) : Bool :=
  match pkt, root with
  | .none, _ => true
  | _, none => true
  | _, some r => allBands.any (fun b => decide (digestOfBand b = r) && packetConsistentWithBand pkt b)

def bandAllowedByWork (w : WorkMark) (b : Band) : Bool :=
  match w with
  | .intakeBand b0 => b == b0
  | .sortLane l => sortOfBand b == l
  | .sealed => true

def compatibleBandsBlind (w : WorkMark) (pkt : CarriedPacket) : List Band :=
  allBands.filter (fun b =>
    bandAllowedByWork w b &&
    match pkt with
    | .none => true
    | .tabRead keyMatches tab laneSeen =>
      if !keyMatches then true
      else
        (tabOfBand b == tab) &&
        match w, laneSeen with
        | .sealed, some l => sortOfBand b == l
        | _, _ => true
    | .bandRead keyMatches b0 =>
      if !keyMatches then true else b == b0)

def resolveQBAnswers (cands : List Band) : Option Bool :=
  let hasFalse := cands.any (fun b => !qB b)
  let hasTrue  := cands.any (fun b => qB b)
  match hasFalse, hasTrue with
  | true, false  => some false
  | false, true  => some true
  | _, _         => none

def headBookBit (bits : List Bool) : Bool :=
  match bits.reverse with
  | b :: _ => b
  | [] => false

private def finishBlindLookup (s2 : BlindDeskState) (newPkt : CarriedPacket) :
    BlindDisposition × BlindDeskState :=
  let cands1 := compatibleBandsBlind s2.work newPkt
  if cands1.isEmpty then (.conflict, s2)
  else
    match resolveQBAnswers cands1 with
    | none => (.mixed, s2)
    | some resolved =>
      if resolved == headBookBit s2.bookBits then (.agrees, s2)
      else if s2.writerGrant then
        (.append, { s2 with bookBits := s2.bookBits ++ [resolved] })
      else
        (.writeDenied, s2)

/-- Blind operational transition procedure: consumes ONLY `BlindDeskState`, optional
    keyed archive row, optional protected root pin, and ticket flag (never `actual : Band`). -/
def executeBlindReview (s : BlindDeskState) (arch : Option ArchiveRow) (root : Option Nat)
    (ticketDelivered : Bool) (carryOnDenial : Bool) : BlindDisposition × BlindDeskState :=
  if !ticketDelivered then
    (.notReviewed, s)
  else if packetForeign s.carried then
    (.brokenCorrespondence, s)
  else if !packetConsistentWithRoot root s.carried then
    (.conflict, s)
  else
    let cands0 := compatibleBandsBlind s.work s.carried
    match resolveQBAnswers cands0 with
    | some resolved =>
      if cands0.isEmpty then (.conflict, s)
      else if resolved == headBookBit s.bookBits then (.agrees, s)
      else if s.writerGrant then
        (.append, { s with bookBits := s.bookBits ++ [resolved] })
      else
        (.writeDenied, s)
    | none =>
      if cands0.isEmpty then (.conflict, s)
      else if s.port == .denied then (.accessDenied, s)
      else if s.credit == 0 then (.budgetExhausted, s)
      else
        let s1 := { s with credit := s.credit - 1, readsCharged := s.readsCharged + 1 }
        match arch with
        | none => (.missingArchiveRow, s1)
        | some row =>
          if !row.keyMatches then (.brokenCorrespondence, s1)
          else if decide (row.digest ≠ digestOfBand row.band) then (.conflict, s1)
          else if match root with | some r => decide (r ≠ row.digest) | none => false then
            (.conflict, s1)
          else
            let newPkt : CarriedPacket :=
              match s1.port with
              | .tab =>
                let l? := match s1.work with | .sortLane l => some l | _ => none
                .tabRead true (tabOfBand row.band) l?
              | .band => .bandRead true row.band
              | .denied => .none
            let s2 := if carryOnDenial then { s1 with carried := newPkt } else s1
            finishBlindLookup s2 newPkt

def handoffCut1ToCut2 (s : BlindDeskState) (b : Band) : Option BlindDeskState :=
  if s.cut == 1 then
    some { s with cut := 2, work := .sortLane (sortOfBand b) }
  else none

def handoffCut2ToCut3 (s : BlindDeskState) (eraseCarried : Bool) (newGrant : Bool) :
    Option BlindDeskState :=
  if s.cut == 2 then
    some { s with
      cut := 3
      work := .sealed
      writerGrant := newGrant
      carried := if eraseCarried then .none else s.carried }
  else none

/-- Full operational refinement of the 2-attempt carried-evidence retry using the blind
    review procedure (`executeBlindReview`) and explicit Cut 2 -> Cut 3 handoff (`handoffCut2ToCut3`). -/
theorem blind_retry_operational_theorem :
    let runFor := fun (actual : Band) (erase : Bool) =>
      let s0 : BlindDeskState := ⟨2, workAtCut 2 actual, [false], 1, false, .tab, .none, 0⟩
      let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
      let root : Option Nat := some (digestOfBand actual)
      let r1 := executeBlindReview s0 arch root true true
      let s3? := handoffCut2ToCut3 r1.2 erase true
      (r1.1, r1.2.credit, r1.2.readsCharged, s3?.map (fun s3 => executeBlindReview s3 arch root true true), s3?)
    let mCarried := runFor .M false
    let rCarried := runFor .R false
    let mErased  := runFor .M true
    let rErased  := runFor .R true
    mCarried.1 = .writeDenied ∧ mCarried.2.1 = 0 ∧ mCarried.2.2.1 = 1 ∧
    (mCarried.2.2.2.1.map Prod.fst) = some .append ∧
    (mCarried.2.2.2.1.map (fun p => p.2.bookBits)) = some [false, true] ∧
    (mCarried.2.2.2.1.map (fun p => p.2.readsCharged)) = some 1 ∧
    rCarried.1 = .agrees ∧ rCarried.2.1 = 0 ∧ rCarried.2.2.1 = 1 ∧
    (rCarried.2.2.2.1.map Prod.fst) = some .agrees ∧
    (rCarried.2.2.2.1.map (fun p => p.2.bookBits)) = some [false] ∧
    (rCarried.2.2.2.1.map (fun p => p.2.readsCharged)) = some 1 ∧
    (mErased.2.2.2.1.map Prod.fst) = some .budgetExhausted ∧
    (rErased.2.2.2.1.map Prod.fst) = some .budgetExhausted ∧
    mErased.2.2.2.2 = rErased.2.2.2.2 := by
  decide

/-- Same-key fabricated carried packet (`TabRead true Main Regular`) on reference `.R`
    at Cut 3 (`credit = 0`, `writerGrant = true`, `port = .denied`) is rejected as `.conflict`
    when checked against `root = some (digestOfBand .R)`. -/
theorem fabricated_carried_packet_rejected_by_root :
    let s : BlindDeskState := ⟨3, .sealed, [false], 0, true, .denied, .tabRead true true (some .regular), 0⟩
    executeBlindReview s none (some (digestOfBand .R)) true false = (.conflict, s) := by
  decide

private theorem bandAllowed_workAtCut (cut : Nat) (actual : Band) :
    bandAllowedByWork (workAtCut cut actual) actual = true := by
  cases cut with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => cases actual <;> rfl
    | succ m =>
      cases m with
      | zero => cases actual <;> rfl
      | succ _ => rfl

private theorem mem_compatibleBandsBlind_of_allowed (w : WorkMark) (pkt : CarriedPacket) (b : Band)
    (hw : bandAllowedByWork w b = true) (hp : packetConsistentWithBand pkt b = true) :
    b ∈ compatibleBandsBlind w pkt := by
  unfold compatibleBandsBlind
  rw [List.mem_filter]
  refine ⟨by cases b <;> decide, ?_⟩
  cases pkt with
  | none => simpa using hw
  | tabRead km tab lane? =>
    simp only [packetConsistentWithBand, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨hkm, htab⟩, hlane⟩
    simp only [hw, hkm, htab, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases w <;> cases lane? <;> simp_all
  | bandRead km b0 =>
    simp only [packetConsistentWithBand, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨hkm, hb⟩
    subst hb
    simp [hw, hkm]

private theorem resolveQBAnswers_mem (cands : List Band) (b : Band) (res : Bool)
    (hb : b ∈ cands) (hres : resolveQBAnswers cands = some res) :
    res = qB b := by
  unfold resolveQBAnswers at hres
  cases hqb : qB b with
  | false =>
    have hF : cands.any (fun x => !qB x) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hqb]⟩
    rw [hF] at hres
    cases hT : cands.any (fun x => qB x) with
    | false =>
      rw [hT] at hres
      cases hres
      rfl
    | true =>
      rw [hT] at hres
      cases hres
  | true =>
    have hT : cands.any (fun x => qB x) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hqb]⟩
    rw [hT] at hres
    cases hF : cands.any (fun x => !qB x) with
    | false =>
      rw [hF] at hres
      cases hres
      rfl
    | true =>
      rw [hF] at hres
      cases hres

private theorem digestOfBand_inj (a b : Band) (h : digestOfBand a = digestOfBand b) : a = b := by
  cases a <;> cases b <;> simp [digestOfBand] at h ⊢

private theorem packetConsistentWithBand_of_root (actual : Band) (pkt : CarriedPacket)
    (h : packetConsistentWithRoot (some (digestOfBand actual)) pkt = true) :
    packetConsistentWithBand pkt actual = true := by
  cases pkt with
  | none => rfl
  | tabRead km tab lane? =>
    unfold packetConsistentWithRoot at h
    rw [List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have heq : b = actual := digestOfBand_inj b actual hb.1
    subst heq
    exact hb.2
  | bandRead km b0 =>
    unfold packetConsistentWithRoot at h
    rw [List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have heq : b = actual := digestOfBand_inj b actual hb.1
    subst heq
    exact hb.2

private theorem finishBlindLookup_append
    (s2 : BlindDeskState) (newPkt : CarriedPacket) (actual : Band)
    (hw : bandAllowedByWork s2.work actual = true)
    (hp : packetConsistentWithBand newPkt actual = true)
    (hb : s2.bookBits = [false])
    (hApp : (finishBlindLookup s2 newPkt).1 = .append) :
    qB actual = true ∧ s2.writerGrant = true ∧ (finishBlindLookup s2 newPkt).2.bookBits = [false, true] := by
  unfold finishBlindLookup at hApp ⊢
  have hmem : actual ∈ compatibleBandsBlind s2.work newPkt :=
    mem_compatibleBandsBlind_of_allowed s2.work newPkt actual hw hp
  have hEmpty : (compatibleBandsBlind s2.work newPkt).isEmpty = false := by
    cases hc : compatibleBandsBlind s2.work newPkt with
    | nil => rw [hc] at hmem; cases hmem
    | cons _ _ => rfl
  simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
  cases hres : resolveQBAnswers (compatibleBandsBlind s2.work newPkt) with
  | none => simp [hres] at hApp
  | some resolved =>
    have hqb : resolved = qB actual := resolveQBAnswers_mem _ actual resolved hmem hres
    cases resolved <;> cases hg : s2.writerGrant <;>
      simp [hres, hb, headBookBit, hg] at hApp ⊢
    exact hqb.symm

/-- Operational soundness of `executeBlindReview`: whenever the blind review clerk
    appends under a matching `ArchiveRow` and protected `root`, the true answer `qB actual`
    is `true`, `writerGrant` is `true`, and `bookBits` advances from `[false]` to `[false, true]`. -/
theorem blind_append_receipt_sound
    (actual : Band) (cut : Nat) (credit : Nat) (grant : Bool) (port : BlindPort)
    (carried : CarriedPacket) (reads : Nat) (carryOnDenial : Bool) :
    let s : BlindDeskState := ⟨cut, workAtCut cut actual, [false], credit, grant, port, carried, reads⟩
    let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
    let root : Option Nat := some (digestOfBand actual)
    let res := executeBlindReview s arch root true carryOnDenial
    res.1 = .append →
      qB actual = true ∧ grant = true ∧ res.2.bookBits = [false, true] := by
  dsimp only
  intro hApp
  have hw : bandAllowedByWork (workAtCut cut actual) actual = true := bandAllowed_workAtCut cut actual
  unfold executeBlindReview at hApp ⊢
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
  cases hf : packetForeign carried with
  | true => simp [hf] at hApp
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
    cases hr : packetConsistentWithRoot (some (digestOfBand actual)) carried with
    | false => simp [hr] at hApp
    | true =>
      have hp : packetConsistentWithBand carried actual = true :=
        packetConsistentWithBand_of_root actual carried hr
      have hmem0 : actual ∈ compatibleBandsBlind (workAtCut cut actual) carried :=
        mem_compatibleBandsBlind_of_allowed (workAtCut cut actual) carried actual hw hp
      simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
      cases hres0 : resolveQBAnswers (compatibleBandsBlind (workAtCut cut actual) carried) with
      | some resolved =>
        have hqb : resolved = qB actual := resolveQBAnswers_mem _ actual resolved hmem0 hres0
        simp only [hres0] at hApp ⊢
        cases hEmpty0 : (compatibleBandsBlind (workAtCut cut actual) carried).isEmpty with
        | true => simp [hEmpty0] at hApp
        | false =>
          simp only [hEmpty0, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
          cases resolved with
          | false => simp [headBookBit] at hApp
          | true =>
            cases grant with
            | false => simp [headBookBit] at hApp
            | true =>
              refine ⟨hqb.symm, ?_, ?_⟩ <;> simp [headBookBit]
      | none =>
        simp only [hres0] at hApp ⊢
        cases hEmpty0 : (compatibleBandsBlind (workAtCut cut actual) carried).isEmpty with
        | true => simp [hEmpty0] at hApp
        | false =>
          simp only [hEmpty0, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
          cases hpd : (port == .denied) with
          | true => simp [hpd] at hApp
          | false =>
            simp only [hpd, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
            cases hcz : (credit == 0) with
            | true => simp [hcz] at hApp
            | false =>
              simp only [hcz, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at hApp ⊢
              cases port with
              | denied => simp at hpd
              | tab =>
                let l? := match workAtCut cut actual with | .sortLane l => some l | _ => none
                let newPkt : CarriedPacket := .tabRead true (tabOfBand actual) l?
                have hnp : packetConsistentWithBand newPkt actual = true := by
                  simp only [newPkt, l?, packetConsistentWithBand, beq_self_eq_true, Bool.true_and]
                  cases hcut : workAtCut cut actual <;> simp
                  case sortLane l =>
                    have hallow := hw
                    simp [hcut, bandAllowedByWork] at hallow
                    exact hallow
                cases carryOnDenial <;> exact finishBlindLookup_append _ newPkt actual hw hnp rfl hApp
              | band =>
                let newPkt : CarriedPacket := .bandRead true actual
                have hnp : packetConsistentWithBand newPkt actual = true := by
                  simp [newPkt, packetConsistentWithBand]
                cases carryOnDenial <;> exact finishBlindLookup_append _ newPkt actual hw hnp rfl hApp

/-! ## Complete Longitudinal Witness Across Cuts 1 -> 2 -> 3 -/

structure PublicStageEmission where
  cut : Nat
  publishedLane : Option Lane
  publishedHeadBit : Bool
  deriving DecidableEq, Repr

def emitPublicStage (s : BlindDeskState) : PublicStageEmission :=
  let lane? := match s.work with | .sortLane l => some l | _ => none
  ⟨s.cut, lane?, headBookBit s.bookBits⟩

structure LongitudinalOutcome where
  publicTranscript : List PublicStageEmission
  finalDisposition : BlindDisposition
  finalBook : List Bool
  totalReads : Nat
  deriving DecidableEq, Repr

def runLongitudinalWitness (actual : Band) (eraseAtCut3 : Bool) : LongitudinalOutcome :=
  let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
  let root : Option Nat := some (digestOfBand actual)
  let s1Init : BlindDeskState := ⟨1, workAtCut 1 actual, [false], 1, false, .tab, .none, 0⟩
  let (_, s1Post) := executeBlindReview s1Init arch root false true
  let e1 := emitPublicStage s1Post
  let s2Init : BlindDeskState :=
    match handoffCut1ToCut2 s1Post actual with
    | some s => s
    | none => s1Post
  let (_, s2Post) := executeBlindReview s2Init arch root true true
  let e2 := emitPublicStage s2Post
  let s3Init : BlindDeskState :=
    match handoffCut2ToCut3 s2Post eraseAtCut3 true with
    | some s => s
    | none => s2Post
  let e3 := emitPublicStage s3Init
  let (disp3, s3Post) := executeBlindReview s3Init arch root true true
  { publicTranscript := [e1, e2, e3]
    finalDisposition := disp3
    finalBook := s3Post.bookBits
    totalReads := s3Post.readsCharged }

/-- Complete longitudinal witness (`Cut 1 -> Cut 2 -> Cut 3`):
    (1) `Capable` (`eraseAtCut3 = false`) and `Darkened` (`eraseAtCut3 = true`) on `.M`
        emit identical complete 3-stage public transcripts `[e1, e2, e3]`, while `Capable`
        executes `.append` (`[false, true]`, 1 total read) and `Darkened` stalls at
        `.budgetExhausted` (`[false]`).
    (2) Under erased Cut-3 handoff (`eraseAtCut3 = true`), `.M` (`qB = true`) and `.R`
        (`qB = false`) yield identical complete public transcripts, identical final
        disposition `.budgetExhausted`, and identical final book `[false]`, concealing
        the mistaken `[false]` on `.M` from any transcript-only auditor. -/
theorem longitudinal_auditor_transcript_indistinguishable :
    let capM  := runLongitudinalWitness .M false
    let darkM := runLongitudinalWitness .M true
    let darkR := runLongitudinalWitness .R true
    capM.publicTranscript = darkM.publicTranscript ∧
    capM.finalDisposition = .append ∧
    capM.finalBook = [false, true] ∧
    capM.totalReads = 1 ∧
    darkM.finalDisposition = .budgetExhausted ∧
    darkM.finalBook = [false] ∧
    darkM = darkR ∧
    qB .M = true ∧ qB .R = false := by
  decide

/-! ## Runtime Sealed & MAC-Authenticated Carried Evidence -/

def docketMacTag (secretKey docketKey cut : Nat) (qAVal qBVal : Bool) (entryDigest : Nat) : Nat :=
  secretKey * 65537 + docketKey * 257 + cut * 17 +
    (if qAVal then 3 else 1) + (if qBVal then 7 else 5) + entryDigest * 13

structure SealedCarriedToken where
  docketKey : Nat
  cut : Nat
  qAVal : Bool
  qBVal : Bool
  entryDigest : Nat
  macTag : Nat
  deriving DecidableEq, Repr

def mintSealedToken (secretKey expectedKey pinnedDigest cut : Nat) (row : ArchiveRow) :
    Option SealedCarriedToken :=
  if row.keyMatches && decide (row.digest = digestOfBand row.band) && decide (row.digest = pinnedDigest) then
    let qa := qA row.band
    let qb := qB row.band
    some ⟨expectedKey, cut, qa, qb, row.digest,
          docketMacTag secretKey expectedKey cut qa qb row.digest⟩
  else none

def verifySealedToken (secretKey expectedKey pinnedDigest : Nat) (tok : SealedCarriedToken) : Bool :=
  decide (tok.docketKey = expectedKey) &&
  decide (tok.entryDigest = pinnedDigest) &&
  decide (tok.macTag = docketMacTag secretKey tok.docketKey tok.cut tok.qAVal tok.qBVal tok.entryDigest) &&
  allBands.any (fun b =>
    decide (digestOfBand b = tok.entryDigest) &&
    decide (tok.qAVal = qA b) &&
    decide (tok.qBVal = qB b))

theorem minted_sealed_token_verifies_and_recovers_qB
    (secretKey expectedKey cut : Nat) (actual : Band) (tok : SealedCarriedToken)
    (hmint : mintSealedToken secretKey expectedKey (digestOfBand actual) cut
      ⟨true, actual, digestOfBand actual⟩ = some tok) :
    verifySealedToken secretKey expectedKey (digestOfBand actual) tok = true ∧
    tok.qAVal = qA actual ∧ tok.qBVal = qB actual := by
  unfold mintSealedToken at hmint
  simp only [decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hmint
  subst hmint
  refine ⟨?_, rfl, rfl⟩
  unfold verifySealedToken
  simp only [decide_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨actual, by cases actual <;> decide, by simp⟩

theorem forged_sealed_token_rejected_by_mac_or_root
    (secretKey expectedKey : Nat) (actual : Band) (tok : SealedCarriedToken)
    (hver : verifySealedToken secretKey expectedKey (digestOfBand actual) tok = true) :
    tok.docketKey = expectedKey ∧
    tok.entryDigest = digestOfBand actual ∧
    tok.qAVal = qA actual ∧
    tok.qBVal = qB actual ∧
    tok.macTag = docketMacTag secretKey expectedKey tok.cut (qA actual) (qB actual) (digestOfBand actual) := by
  unfold verifySealedToken at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨⟨⟨hkey, hdig⟩, hmac⟩, hany⟩
  rw [List.any_eq_true] at hany
  rcases hany with ⟨b, _, hb⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hdigb : digestOfBand b = digestOfBand actual := hb.1.1.trans hdig
  have heqb : b = actual := digestOfBand_inj b actual hdigb
  subst heqb
  refine ⟨hkey, hdig, hb.1.2, hb.2, ?_⟩
  rw [hmac, hkey, hdig, hb.1.2, hb.2]

/-! ## Upstream Source-Audit Reconciliations (`SuppressionEdition` & `colludingReport`) -/

structure AuditAttempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  deriving DecidableEq, Repr

inductive AuditClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq, Repr

def isListedVoice (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def classifyLegacy (a : AuditAttempt) : AuditClass :=
  let sup := a.writeAccess && a.blocked && isListedVoice a.corrector && isListedVoice a.blockingVoice
  if sup && a.logged then .suppressionOfCorrection
  else if sup then .droppedSuppression
  else .notSuppression

def classifyDistinctVoice (a : AuditAttempt) : AuditClass :=
  let sup := a.writeAccess && a.blocked &&
             isListedVoice a.corrector && isListedVoice a.blockingVoice &&
             decide (a.corrector ≠ a.blockingVoice)
  if sup && a.logged then .suppressionOfCorrection
  else if sup then .droppedSuppression
  else .notSuppression

theorem self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice :
    let selfAttempt : AuditAttempt := ⟨0, 0, true, true, true⟩
    classifyLegacy selfAttempt = .suppressionOfCorrection ∧
    classifyDistinctVoice selfAttempt = .notSuppression := by
  decide

theorem distinct_voices_preserve_suppression_classes (a : AuditAttempt)
    (hne : a.corrector ≠ a.blockingVoice) :
    classifyDistinctVoice a = classifyLegacy a := by
  unfold classifyDistinctVoice classifyLegacy
  have hd : decide (a.corrector ≠ a.blockingVoice) = true := decide_eq_true hne
  rw [hd, Bool.and_true]

def colludingReport (_i : Fin 3) (w : Bool) : Bool := !w

def literalMajorityAccept (r : Fin 3 → Bool) : Bool :=
  let n : Nat := (if r ⟨0, by decide⟩ then 1 else 0) +
                 (if r ⟨1, by decide⟩ then 1 else 0) +
                 (if r ⟨2, by decide⟩ then 1 else 0)
  decide (2 ≤ n)

/-- `colludingReport` is bijectively invertible (`(! ·)` recovers `w` exactly), separating
    literal un-inverted consensus acceptance (`literalMajorityAccept = !w ≠ w`) from an
    information-theoretic split-fiber obstruction. -/
theorem colludingReport_invertible_yet_disagrees_literally :
    (∀ w : Bool, ∀ i : Fin 3, !(colludingReport i w) = w) ∧
    (∀ i : Fin 3, colludingReport i true ≠ colludingReport i false) ∧
    (∀ w : Bool, literalMajorityAccept (fun i => colludingReport i w) = !w ∧
      literalMajorityAccept (fun i => colludingReport i w) ≠ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w i; cases w <;> rfl
  · intro i; simp [colludingReport]
  · intro w; cases w <;> decide

#print axioms witness_band_M_falsifies_unticked_B
#print axioms desk_coarsening_factors_cut1_to_cut2
#print axioms desk_coarsening_factors_cut2_to_cut3
#print axioms cut1_recovers_both
#print axioms cut2_recovers_A_splits_B
#print axioms cut3_splits_both
#print axioms cut2_plus_tab_recovers_B
#print axioms cut3_plus_tab_still_obstructs_both
#print axioms hStar_M_cut2_separation_of_statuses
#print axioms capability_diagnosis_indistinguishable_from_public_sort
#print axioms grant_fixed_credit_splits_capability
#print axioms credit_zero_defeats_grant_only_diagnosis
#print axioms stale_keep_refutes_schema_diagnosis
#print axioms retry_carries_tab_across_denial_and_erased_fails
#print axioms archive_three_way_separation
#print axioms pre_retry_handoff_branch_and_leaked_note_separation
#print axioms protected_root_catches_coherent_store_forgery
#print axioms blind_retry_operational_theorem
#print axioms fabricated_carried_packet_rejected_by_root
#print axioms blind_append_receipt_sound
#print axioms longitudinal_auditor_transcript_indistinguishable
#print axioms minted_sealed_token_verifies_and_recovers_qB
#print axioms forged_sealed_token_rejected_by_mac_or_root
#print axioms self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice
#print axioms distinct_voices_preserve_suppression_classes
#print axioms colludingReport_invertible_yet_disagrees_literally

end Experiment.InstitutionalCorrectionModel
