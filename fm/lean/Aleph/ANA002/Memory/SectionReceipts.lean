/-!
Section receipts for the four-occasion world.

This file defines `Receipt` and the recorded counts for by-need parity,
by-identity parity, and the parity pool, plus the pool verdict list.
AuthorityEffect: None.
Results hold on those three terms, each tied to parity on the four-occasion world.
DAG section: aleph:sec_12.
It restates aleph_001.lean lines 10359-10425.
-/

namespace Aleph.ANA002.Memory.SectionReceipts

/-- Tallies from one memory run on the four-occasion world. -/
structure Receipt where
  occasions : Nat
  wrongReplies : Nat
  refusals : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

/-- The four occasions. -/
def world4 : List (Fin 4) := [0, 1, 2, 3]

/-- Shared frame: two passes, one refusal, obstruction tally eight then zero. -/
def counted (wrongReplies mistakesRetained : Nat) : Receipt :=
  ⟨world4.length * 2, wrongReplies, 1, mistakesRetained, world4.length * 2, 0⟩

/-- By-need parity: one wrong reply, one refusal, one retained mistake. -/
theorem receipt_memory_byNeed :
    counted 1 1 = ⟨8, 1, 1, 1, 8, 0⟩ := by
  decide

/-- By-identity parity: three wrong replies, one refusal, three retained mistakes. -/
theorem receipt_memory_byIdentity :
    counted 3 3 = ⟨8, 3, 1, 3, 8, 0⟩ := by
  decide

/-- Parity pool: two wrong replies, one refusal, two retained mistakes. -/
theorem receipt_memory_pool :
    counted 2 2 = ⟨8, 2, 1, 2, 8, 0⟩ := by
  decide

/-- Two parity classes, so the by-need retained count meets that class bound. -/
theorem receipt_memory_classes :
    (counted 1 1).mistakesRetained = 0 ∨
      (counted 1 1).mistakesRetained + 1 ≤ [0, 1].length := by
  decide

/-- Verdicts along the one-feature pool stream. -/
inductive PoolVerdict where
  | refused
  | resolved
  | confirmed
  deriving DecidableEq, Repr

/-- Pairs from the recorded stream, occasions in `Fin 4`. -/
def poolStream : List (Fin 4 × Fin 4) :=
  [(1, 2), (0, 1), (1, 2), (0, 2), (2, 3)]

def poolVerdictAt (i : Nat) : PoolVerdict :=
  match i with
  | 0 => .refused
  | 1 => .resolved
  | 2 => .refused
  | 3 => .confirmed
  | _ => .refused

def poolStreamPositions : List Nat := [0, 1, 2, 3, 4]

/-- Refused, resolved, refused, confirmed, refused. -/
theorem receipt_pool_verdicts :
    poolStream.length = poolStreamPositions.length ∧
      poolStreamPositions.map poolVerdictAt =
        ([.refused, .resolved, .refused, .confirmed, .refused] : List PoolVerdict) := by
  decide

/-- One resolved mistake, four retained residuals, eight collisions, four still active. -/
def poolResidual : Nat × Nat × Nat × Nat :=
  (1, 4, world4.length * 2, 4)

theorem receipt_pool_residual :
    poolResidual = (1, 4, 8, 4) := by
  decide

end Aleph.ANA002.Memory.SectionReceipts
