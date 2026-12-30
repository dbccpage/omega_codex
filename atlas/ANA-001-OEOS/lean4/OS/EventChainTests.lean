import EventChain

open OEOS

set_option maxRecDepth 8192

/- Executable controls for the event-chain binding logic, using a
    TOY digest function. This is not SHA-256 and establishes nothing
    about SHA-256: it exercises `checkChain`'s accept/refuse behaviour
    inside the kernel on the fixture event sequence. The running
    checker with real SHA-256 is `event_chain_check.py`; see
    `EVENT_CHAIN_RECEIPT.md`. -/

/-- Toy digest: a polynomial byte fold expanded to 32 bytes. Fixture
    only — collision resistance is neither claimed nor needed for
    these controls, whose point is the checker's branching logic. -/
def toyHash (bs : List UInt8) : Digest :=
  let acc := bs.foldl (fun a b => a * 31 + b.toNat) 5381
  ⟨(List.range 4).flatMap fun i => encNat (acc + i * 2654435761)⟩

/-- The happy-path event sequence of `Tests.lean`, as applied by
    `step`: enqueue, preflight, start, finishExecution, verify. -/
def fixtureEvents : List Event :=
  [.enqueue, .preflight, .start ⟨7⟩ ⟨1, 1, 10⟩,
   .finishExecution .succeeded ⟨2, 3, 20⟩, .verify ⟨9⟩ ⟨1⟩ .accepted]

/-- Same sequence with one payload field changed
    (`finishExecution` costMicro 20 → 21). -/
def tamperedEvents : List Event :=
  [.enqueue, .preflight, .start ⟨7⟩ ⟨1, 1, 10⟩,
   .finishExecution .succeeded ⟨2, 3, 21⟩, .verify ⟨9⟩ ⟨1⟩ .accepted]

/-- Same sequence with `preflight` and `start` swapped. -/
def reorderedEvents : List Event :=
  [.enqueue, .start ⟨7⟩ ⟨1, 1, 10⟩, .preflight,
   .finishExecution .succeeded ⟨2, 3, 20⟩, .verify ⟨9⟩ ⟨1⟩ .accepted]

/-- Same sequence with the last event dropped. -/
def truncatedEvents : List Event :=
  [.enqueue, .preflight, .start ⟨7⟩ ⟨1, 1, 10⟩,
   .finishExecution .succeeded ⟨2, 3, 20⟩]

def fixtureHead : Digest := chainHead toyHash genesis fixtureEvents

theorem toy_valid_accepted :
    checkChain toyHash fixtureHead fixtureEvents = true := by decide

theorem toy_tampered_refused :
    checkChain toyHash fixtureHead tamperedEvents = false := by decide

theorem toy_reordered_refused :
    checkChain toyHash fixtureHead reorderedEvents = false := by decide

theorem toy_truncated_refused :
    checkChain toyHash fixtureHead truncatedEvents = false := by decide

theorem toy_wrong_head_refused :
    checkChain toyHash genesis fixtureEvents = false := by decide

#print axioms toy_valid_accepted
#print axioms toy_tampered_refused
#print axioms toy_reordered_refused
#print axioms toy_truncated_refused
#print axioms toy_wrong_head_refused
