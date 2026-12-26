/-!
# Aleph.«0.2.4.0.22.U0Beginning»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/U0Beginning.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/-!
# Reading U0 in Lean

Three small examples for Jeremy. The types, names, and rules below belong to
our description. Each theorem can be read by asking what we had to give it.
-/

namespace U0Beginning

/-- An act of denial gives an example of an act on this occasion. -/
theorem denialHere {ActHere : Type} (denial : ActHere) : Nonempty ActHere :=
  ⟨denial⟩

/-- The entries are the two marks offered for comparison, one each way. -/
def Reciprocal {Name : Type} (entry : Name → Name → Prop) (i you : Name) : Prop :=
  entry i you ∧ entry you i

/-- In this little model the only entry a party offers is a positive mark. -/
def positiveMark {Name : Type} (_ _ : Name) : Prop := True

theorem sameNameFits : Reciprocal positiveMark () () :=
  ⟨True.intro, True.intro⟩

theorem differentNamesFit : Reciprocal positiveMark false true ∧ false ≠ true :=
  ⟨⟨True.intro, True.intro⟩, by decide⟩

/-- If a self-mark is ruled out, even the outward entry separates the names. -/
theorem distinctIfNoSelfMark {Name : Type} {entry : Name → Name → Prop}
    {i you : Name} (both : Reciprocal entry i you)
    (noSelfMark : ∀ name, ¬ entry name name) : i ≠ you := by
  intro same
  cases same
  exact noSelfMark i both.1

/-- Three descriptions a participant might offer about touching a cloth. -/
inductive Description where
  | spreadingFilm
  | clingingDamp
  | dry
  deriving DecidableEq

def saysWet : Description → Bool
  | .spreadingFilm | .clingingDamp => true
  | .dry => false

theorem oneWordTwoDescriptions :
    saysWet .spreadingFilm = saysWet .clingingDamp ∧
    Description.spreadingFilm ≠ Description.clingingDamp :=
  ⟨rfl, by decide⟩

end U0Beginning
