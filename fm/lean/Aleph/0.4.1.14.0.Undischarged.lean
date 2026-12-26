/-!
# Named statements that are not proofs

`Undischarged P` elaborates and displays `P`. It has no proof of `P`.
Open, conjecture, cited, standard, imported, and interpretive claims use it
so a ledger row is a declaration without being reported as proved.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

/-- The statement `P`, named and not discharged. -/
structure Undischarged (P : Prop) : Type where
  same : P = P

/-- Build the undischarged statement. `rfl` shows the name denotes `P`. -/
def undischarged (P : Prop) : Undischarged P :=
  ⟨rfl⟩

/-- A body-only packaging id. Not a mathematical theorem. -/
structure PackagingOnly (claimId : String) : Type where
  notUpgraded : Unit

/-- A ledger row the manuscript has withdrawn. The historical words are not asserted. -/
structure WithdrawnClaim (claimId : String) : Type where
  notACurrentTheorem : Unit

/-- A conjecture or open sentence. The sentence is not a proof. -/
structure OpenSentence (sentence : String) : Type where
  notDischarged : Unit

/-- A scope fence, citation, or interpretive row. Not a theorem. -/
structure ScopeFence (sentence : String) : Type where
  notATheorem : Unit

end Aleph.Discovery
