/-!
# Aleph.Mark — the bare mark `<>`

AuthorityEffect: None.

The S(0) carrier: the bare mark `<>`, read as a carrier, has no elements. The
token `<>` is a presentation, not an element. This file also fixes the two
relation words every later file uses, `Irrefl` and `Symm`, so the library
needs no outside module for them.

Terms: Lean core host type theory (`Type`, `Prop`, `=`, `Empty`). Nothing else.

Source: §0 of `AnomalonCosmos/TheAleph/aleph.lean` and of
`AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` (`aleph:sec_0` in the cosmos DAG).
-/

namespace Aleph

/-- The S(0) carrier: the bare mark has no elements. -/
abbrev Bare : Type := Empty

/-- A relation with no loop: no occasion is related to itself. -/
def Irrefl {α : Type} (r : α → α → Prop) : Prop := ∀ x, ¬ r x x

/-- A relation that reads the same in both directions. -/
def Symm {α : Type} (r : α → α → Prop) : Prop := ∀ x y, r x y → r y x

/-- A witnessed pair of an irreflexive relation has two distinct ends. -/
theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (h : Irrefl r) {a b : α}
    (hab : r a b) : a ≠ b := by
  intro e
  subst e
  exact h a hab

/-- Nothing is required on `<>`: every property of its elements holds vacuously. -/
theorem bare_nothing_required (P : Bare → Prop) : ∀ h, P h :=
  fun h => nomatch h

/-- No difference is witnessed on `<>`. -/
theorem bare_no_witness (r : Bare → Bare → Prop) : ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

/-- Every relation on `<>` is irreflexive, vacuously. -/
theorem bare_every_relation_irrefl (r : Bare → Bare → Prop) : Irrefl r :=
  fun x => nomatch x

/-- Every relation on `<>` is symmetric, vacuously. -/
theorem bare_every_relation_symm (r : Bare → Bare → Prop) : Symm r :=
  fun x => nomatch x

/-- A constant question needs no report structure: any report decodes it. -/
theorem constant_question_decodes {H R A : Type} (report : H → R) (answer : A) :
    ∃ decode : R → A, ∀ h, decode (report h) = answer :=
  ⟨fun _ => answer, fun _ => rfl⟩

end Aleph

