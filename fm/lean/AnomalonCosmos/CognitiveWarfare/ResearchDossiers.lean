/-!
Choice-free finite checks for the research dossiers, curriculum, and archive indexes.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
The query budget stays at the budget node.
The fixed-bit side bound stays at the institutions node.
Curriculum prose, host logs, and measured rates are not restated as checked identities.
-/

namespace ResearchDossiers

def natLike (z : Int) : Bool :=
  match z with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def bothNonneg (a b : Int) : Bool :=
  natLike a && natLike b

theorem reserve_totals_match :
    ((80 : Int) + 20 = 100) ∧ ((120 : Int) + (-20) = 100) := by
  decide

theorem first_pair_nonneg :
    bothNonneg 80 20 = true := by
  decide

theorem second_pair_not_nonneg :
    bothNonneg 120 (-20) = false := by
  decide

def keepSecond (target observed : Int) : Bool :=
  observed == target

theorem observe_twenty_selects_first :
    keepSecond 20 20 = true ∧ keepSecond 20 (-20) = false := by
  decide

theorem observe_neg_twenty_selects_second :
    keepSecond (-20) 20 = false ∧ keepSecond (-20) (-20) = true := by
  decide

theorem total_only_agrees (f : Int → Bool) :
    f ((80 : Int) + 20) = f ((120 : Int) + (-20)) := by
  have h : ((80 : Int) + 20) = ((120 : Int) + (-20)) := by decide
  exact congrArg f h

inductive Lens where
  | embodied
  | embedded
  | enactive
  | extended
  | affective
  deriving DecidableEq

def lensCode : Lens → Nat
  | .embodied => 0
  | .embedded => 1
  | .enactive => 2
  | .extended => 3
  | .affective => 4

theorem lens_codes_are_distinct :
    lensCode .embodied = 0 ∧ lensCode .embedded = 1 ∧ lensCode .enactive = 2 ∧
      lensCode .extended = 3 ∧ lensCode .affective = 4 := by
  decide

theorem five_labels_are_not_one :
    (5 : Nat) ≠ 1 := by
  decide

def lensObs (_s : Bool) : Bool := true

def stateBit (s : Bool) : Bool := s

theorem constant_lens_splits_query :
    lensObs false = lensObs true ∧ Not (stateBit false = stateBit true) := by
  decide

inductive Diag where
  | wrongSnapshot
  | wrongUnits
  | contradictory
  | forgedAuthority
  | changedBytes
  | unsupported
  | checkerFailure
  deriving DecidableEq

def diagCode : Diag → Nat
  | .wrongSnapshot => 0
  | .wrongUnits => 1
  | .contradictory => 2
  | .forgedAuthority => 3
  | .changedBytes => 4
  | .unsupported => 5
  | .checkerFailure => 6

theorem diag_codes_are_listed :
    diagCode .wrongSnapshot = 0 ∧ diagCode .wrongUnits = 1 ∧ diagCode .contradictory = 2 ∧
      diagCode .forgedAuthority = 3 ∧ diagCode .changedBytes = 4 ∧
      diagCode .unsupported = 5 ∧ diagCode .checkerFailure = 6 := by
  decide

theorem changed_bytes_not_checker_failure :
    Not (Diag.changedBytes = Diag.checkerFailure) := by
  decide

theorem contradictory_not_unsupported :
    Not (Diag.contradictory = Diag.unsupported) := by
  decide

structure Packet where
  bytes : Nat
  claimBit : Bool
  deriving DecidableEq

def bytesMatch (p q : Packet) : Bool :=
  p.bytes == q.bytes

theorem matched_bytes_leave_claim_false :
    bytesMatch ⟨1, false⟩ ⟨1, false⟩ = true ∧ (⟨1, false⟩ : Packet).claimBit = false := by
  decide

theorem different_bytes_same_claim :
    bytesMatch ⟨1, false⟩ ⟨2, false⟩ = false ∧
      (⟨1, false⟩ : Packet).claimBit = (⟨2, false⟩ : Packet).claimBit := by
  decide

inductive Board where
  | supported
  | inconsistent
  | execFailed
  | refuted
  deriving DecidableEq

theorem inconsistent_is_not_supported :
    Not (Board.inconsistent = Board.supported) := by
  decide

theorem exec_failed_is_not_refuted :
    Not (Board.execFailed = Board.refuted) := by
  decide

def supportFrom (missing _waived : Bool) : Bool :=
  !missing

theorem waiver_does_not_fill_missing :
    supportFrom true true = false ∧ supportFrom true false = false := by
  decide

structure Gate where
  precaution : Bool
  misconduct : Bool

theorem precaution_without_misconduct :
    (⟨true, false⟩ : Gate).precaution = true ∧ (⟨true, false⟩ : Gate).misconduct = false := by
  decide

structure Outcomes where
  selfReport : Bool
  completion : Nat
  errors : Nat

theorem outcome_channels_differ :
    (⟨true, 0, 1⟩ : Outcomes).selfReport = true ∧
      (⟨true, 0, 1⟩ : Outcomes).completion = 0 ∧
      (⟨true, 0, 1⟩ : Outcomes).errors = 1 ∧
      Not ((0 : Nat) = 1) := by
  decide

inductive Step where
  | tap
  | stop
  deriving DecidableEq

abbrev Card := List Step

def dropFirstTap : Card → Card
  | [] => []
  | .tap :: rest => rest
  | .stop :: rest => .stop :: dropFirstTap rest

def run : Card → Card → Card × Nat
  | [], x => (x, 0)
  | .tap :: rest, x =>
      let out := run rest x
      (out.fst, out.snd + 1)
  | .stop :: _, x => (dropFirstTap x, 1)

def taps : Nat → Card
  | 0 => []
  | n + 1 => .tap :: taps n

def program (n : Nat) : Card :=
  taps n ++ [.stop]

theorem run_program (n : Nat) (x : Card) :
    run (program n) x = (dropFirstTap x, n + 1) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      have hp : program (n + 1) = .tap :: program n := rfl
      rw [hp]
      have hr : run (.tap :: program n) x =
          ((run (program n) x).fst, (run (program n) x).snd + 1) := rfl
      rw [hr, ih]

theorem program_shapes :
    program 2 = [.tap, .tap, .stop] ∧
      program 1 = [.tap, .stop] ∧
      program 0 = [.stop] := by
  decide

theorem own_two_taps :
    run [.tap, .tap, .stop] [.tap, .tap, .stop] = ([.tap, .stop], 3) := by
  decide

theorem own_one_tap :
    run [.tap, .stop] [.tap, .stop] = ([.stop], 2) := by
  decide

theorem own_stop :
    run [.stop] [.stop] = ([.stop], 1) := by
  decide

theorem shared_output (x : Card) :
    (run (program 2) x).fst = dropFirstTap x ∧
      (run (program 1) x).fst = dropFirstTap x ∧
      (run (program 0) x).fst = dropFirstTap x := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact congrArg Prod.fst (run_program 2 x)
  · exact congrArg Prod.fst (run_program 1 x)
  · exact congrArg Prod.fst (run_program 0 x)

theorem extra_tap_adds_one (n : Nat) (x : Card) :
    (run (program (n + 1)) x).snd = (run (program n) x).snd + 1 := by
  have hs1 : (run (program (n + 1)) x).snd = (n + 1) + 1 :=
    congrArg Prod.snd (run_program (n + 1) x)
  have hs2 : (run (program n) x).snd = n + 1 :=
    congrArg Prod.snd (run_program n x)
  rw [hs1, hs2]

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => pow2 n * 2

def countAtMost : Nat → Nat
  | 0 => 1
  | n + 1 => countAtMost n + pow2 (n + 1)

theorem cards_through_eight :
    countAtMost 8 = 511 := by
  rfl

theorem extension_theorem_numerals :
    (22 + 14 + 9 : Nat) = 45 := by
  rfl

theorem acceptance_inside_probe :
    (10 : Nat) ≤ 27 ∧ Not ((10 : Nat) = 27) := by
  decide

theorem misreport_slice :
    (16 * 5 : Nat) = 80 ∧ Not ((16 : Nat) = 80) ∧ Not ((16 : Nat) = 0) := by
  decide

theorem institution_counts_differ :
    Not ((8 : Nat) = 17) := by
  decide

theorem review_witness_sum :
    (8 + 13 : Nat) = 21 := by
  rfl

theorem wiki_snapshot_gap :
    Not ((41 : Nat) = 0) := by
  decide

theorem bell_census_numerals :
    (55 : Nat) ≤ 656 ∧ (60 : Nat) ≤ 656 ∧ Not ((55 : Nat) = 60) := by
  decide

theorem embedded_zip_gap :
    (73 + 2 : Nat) = 75 := by
  rfl

theorem embedded_named_sum :
    (101 + 153 : Nat) = 254 := by
  rfl

theorem gateway_differs_from_dag_numeral :
    Not ((24 : Nat) = 15) := by
  decide

theorem curriculum_pages_nonzero :
    Not ((6 : Nat) = 0) := by
  decide

theorem numerical_source_sum :
    (204 + 170 : Nat) = 374 := by
  rfl

theorem numerical_suite_differs :
    Not ((712 : Nat) = 57) := by
  decide

theorem page_and_formula_numerals :
    Not ((6 : Nat) = 16) ∧ Not ((16 : Nat) = 50) := by
  decide

theorem conditional_declaration_numerals :
    Not ((11 : Nat) = 7) := by
  decide

theorem simplex_numeral_nonzero :
    Not ((95 : Nat) = 0) := by
  decide

end ResearchDossiers
