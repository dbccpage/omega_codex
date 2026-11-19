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
Uses Omega Codex `Terms` vocabulary rather than "admission".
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
    { note := .agrees, bookBits := [incumbent], creditLeft := credit }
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
    runReview 2 1 .tabPort true  true  false false .M = ⟨.agrees, [false], 1⟩ ∧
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
    versus erased-evidence impossible retry (`{M, R}`, `q_B`, incumbent `false`). -/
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

#print axioms witness_band_M_falsifies_unticked_B
#print axioms desk_coarsening_factors_cut1_to_cut2
#print axioms cut1_recovers_both
#print axioms cut2_recovers_A_splits_B
#print axioms cut3_splits_both
#print axioms cut2_plus_tab_recovers_B
#print axioms cut3_plus_tab_still_obstructs_both
#print axioms hStar_M_cut2_separation_of_statuses
#print axioms capability_diagnosis_indistinguishable_from_public_sort
#print axioms credit_zero_defeats_grant_only_diagnosis
#print axioms stale_keep_refutes_schema_diagnosis
#print axioms retry_carries_tab_across_denial_and_erased_fails
#print axioms archive_three_way_separation
#print axioms pre_retry_handoff_branch_and_leaked_note_separation
#print axioms protected_root_catches_coherent_store_forgery

end Experiment.InstitutionalCorrectionModel
