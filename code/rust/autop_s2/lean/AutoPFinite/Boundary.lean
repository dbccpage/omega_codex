import AutoPFinite.Core
import WitnessedDifference.HiddenChordSquare

namespace AutoPFinite
namespace Boundary

structure Board where
  id : Cell .nat
  version : Cell .nat
  outer : Cell .bits
  editable : Cell .mask
  deriving DecidableEq

structure Offer where
  board : Cell .nat
  instrument : Fin 4
  price : Cell .nat
  deriving DecidableEq

structure Request where
  board : Board
  offers : List Offer
  budget : Cell .nat
  deriving DecidableEq

def prepare (board : Board) (offers : List Offer) (budget : Cell .nat) : Result Request :=
  if offers.all (fun o => decide (o.board = board.id)) &&
      (offers.map Offer.instrument).eraseDups.length == offers.length then
    .ok ⟨board, offers, budget⟩
  else .error .refused

theorem preparation_preserves (b : Board) (os : List Offer) (budget : Cell .nat)
    (r : Request) (h : prepare b os budget = .ok r) :
    r.board = b ∧ r.offers = os ∧ r.budget = budget := by
  unfold prepare at h
  split at h
  next => cases h; exact ⟨rfl, rfl, rfl⟩
  next => cases h

theorem offer_scope_preserved (b : Board) (os : List Offer) (budget : Cell .nat)
    (r : Request) (h : prepare b os budget = .ok r) (o : Offer) :
    o ∈ r.offers ↔ o ∈ os := by rw [(preparation_preserves b os budget r h).2.1]

structure Context where
  profile : String
  contractDigest : String
  sourceDigest : String
  inputDigest : String
  entry : String
  request : Cell .nat
  publicRequest : Request
  deriving DecidableEq

structure Reading where
  context : Context
  offer : Offer
  value : Bool
  deriving DecidableEq

/- Digest fields are compared as supplied strings. This is not an assumption
   of injectivity for SHA-256 or authentication of a physical instrument. -/
def checkEvidence (expected actual : Context) (ledger : List Reading) (reading : Reading) : Bool :=
  decide (actual = expected ∧ reading.context = expected ∧
    reading.offer ∈ expected.publicRequest.offers ∧ reading ∈ ledger)

theorem evidence_binding (expected actual : Context) (ledger : List Reading) (reading : Reading)
    (h : checkEvidence expected actual ledger reading = true) :
    actual = expected ∧ reading.context = expected ∧
      reading.offer ∈ expected.publicRequest.offers ∧ reading ∈ ledger :=
  of_decide_eq_true h

theorem unissued_reading_rejected (expected actual : Context) (ledger : List Reading) (reading : Reading)
    (h : reading ∉ ledger) : checkEvidence expected actual ledger reading = false := by
  simp [checkEvidence, h]

open WitnessedDifference.EditableChordSquare WitnessedDifference.HiddenChordSquare

def outer (b : Board) : OuterBits :=
  ⟨b.outer.val.testBit 0, b.outer.val.testBit 1, b.outer.val.testBit 2, b.outer.val.testBit 3⟩

def edges (n : Fin 32) : EdgeBits :=
  ⟨n.val.testBit 0, n.val.testBit 1, n.val.testBit 2, n.val.testBit 3, n.val.testBit 4⟩

def checkFiniteRepair (b : Board) (hidden : Bool) (edit : Fin 32) : Bool :=
  isMinimumEdit (edges b.editable) (complete (outer b) hidden) (edges edit)

theorem finite_repair_correct (b : Board) (hidden : Bool) (edit : Fin 32)
    (h : checkFiniteRepair b hidden edit = true) :
    MinimumEdit (edges b.editable) (complete (outer b) hidden) (edges edit) :=
  (isMinimumEdit_spec _ _ _).mp h

/- The hidden completion here is a model input supplied by the authority.
   The Rust S1 checker obtains it from its admitted instrument; that adapter
   is compared on the finite corpus, not assumed formally verified. -/
def acceptRepair (expected actual : Context) (ledger : List Reading)
    (reading : Reading) (hidden : Bool) (edit : Fin 32) : Bool :=
  checkEvidence expected actual ledger reading &&
    checkFiniteRepair expected.publicRequest.board hidden edit

theorem accepted_repair_bound_and_minimum (expected actual : Context) (ledger : List Reading)
    (reading : Reading) (hidden : Bool) (edit : Fin 32)
    (h : acceptRepair expected actual ledger reading hidden edit = true) :
    actual = expected ∧ reading ∈ ledger ∧
    MinimumEdit (edges expected.publicRequest.board.editable)
      (complete (outer expected.publicRequest.board) hidden) (edges edit) := by
  simp only [acceptRepair, Bool.and_eq_true] at h
  obtain ⟨he, hr⟩ := h
  have hb := evidence_binding expected actual ledger reading he
  exact ⟨hb.1, hb.2.2.2, finite_repair_correct _ _ _ hr⟩

def preparationTrace (_ : Result Request) : List Reading := []
theorem preparation_has_no_read (b : Board) (os : List Offer) (budget : Cell .nat) :
    preparationTrace (prepare b os budget) = [] := rfl

end Boundary
end AutoPFinite
