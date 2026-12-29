import Aleph.«0.0.0.0.3.Obstruction»

/-!
# Aleph.«0.9.1.0.1.AuthIncompleteness» — compatibility adapter

AuthorityEffect: None.

Relocated from `0.0.0.0.5.AuthIncompleteness.lean` and rebuilt as a thin
compatibility adapter over `Aleph.«0.0.0.0.3.Obstruction»`. Every theorem
keeps the legacy `AuthorizationIncompleteness` namespace and signature while
delegating to `Aleph.Obstruction.O_blocks_factors` and `Aleph.Obstruction.Factors`.

Paper key: `authorization_an_incompleteness_theory`.
Terms: the hypotheses of each declaration.
-/

namespace AuthorizationIncompleteness

/-- A report-only authorizer decides validity exactly when validity
    factors through the report. -/
def FactorsThrough {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) (authorize : Report → Bool) : Prop :=
  ∀ proposal, authorize (report proposal) = valid proposal

/-- A report is adequate for a validity predicate exactly when the
    predicate is constant on every report fiber. -/
def Adequate {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) : Prop :=
  ∀ left right, report left = report right → valid left = valid right

/-- Any totally correct report-only authorizer requires report adequacy. -/
theorem total_authorization_requires_adequacy {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (authorize : Report → Bool)
    (h : FactorsThrough report valid authorize) :
    Adequate report valid := by
  intro left right sameReport
  calc
    valid left = authorize (report left) := (h left).symm
    _ = authorize (report right) := congrArg authorize sameReport
    _ = valid right := h right

/-- A single validity-splitting report fiber blocks every report-only
    total authorizer (delegates to `Aleph.Obstruction.O_blocks_factors`). -/
theorem split_fiber_blocks_total_authorization {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (split : ∃ left right,
      report left = report right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : Report → Bool,
      FactorsThrough report valid authorize) := by
  rcases split with ⟨left, right, sameReport, differentValidity⟩
  exact Aleph.Obstruction.O_blocks_factors report valid ⟨sameReport, differentValidity⟩

/-- A tiny submitted packet. -/
structure Packet where
  semanticBit : Bool

def selfReceipt (_packet : Packet) : Unit := ()

def toyValid (packet : Packet) : Bool := packet.semanticBit

theorem self_receipt_splits_validity :
    ∃ left right : Packet,
      selfReceipt left = selfReceipt right ∧ toyValid left ≠ toyValid right := by
  refine ⟨{ semanticBit := false }, { semanticBit := true }, rfl, ?_⟩
  decide

theorem self_receipt_blocks_authorization :
    ¬ (∃ authorize : Unit → Bool,
      FactorsThrough selfReceipt toyValid authorize) :=
  split_fiber_blocks_total_authorization selfReceipt toyValid
    self_receipt_splits_validity

def completeReceipt (packet : Packet) : Bool := toyValid packet

theorem complete_receipt_decides_toy_contract :
    FactorsThrough completeReceipt toyValid id :=
  fun _ => rfl

end AuthorizationIncompleteness

#print axioms AuthorizationIncompleteness.total_authorization_requires_adequacy
#print axioms AuthorizationIncompleteness.split_fiber_blocks_total_authorization
#print axioms AuthorizationIncompleteness.self_receipt_blocks_authorization
#print axioms AuthorizationIncompleteness.complete_receipt_decides_toy_contract

