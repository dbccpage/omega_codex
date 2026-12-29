/- RETIRED (PR #1285 remediation): superseded by Engine.lean (Tier 1). Every declaration below has a named Engine equivalent; see MIGRATION_LEDGER.md. Retained compiled until Jeremy deletes this file (push path cannot delete). Do not add new results here. -/

/-
LiftForget.lean — section/retraction asymmetry and projection loss.

holds_on Terms: none beyond Lean core logic and stated hypotheses.
Domain/codomain: arbitrary types `α`, `β` and functions between them, plus
explicit finite countermodels on `Bool`/`Unit`.
Does NOT establish: that any particular lift/forget pair in the paper
satisfies or fails these laws; it fixes exactly what the one-sided law
`F ∘ L = id` does and does not buy. Cf. the Aleph Projection Obstruction
and TransformationDescent owners (cited, not imported): this file is the
standalone minimal interface those results would be compared against.
-/

namespace AlephMonster.LiftForget

/-- `L` is a section of `F` (equivalently `F` is a retraction of `L`):
forgetting after lifting recovers the input. This is a one-sided law. -/
def IsSection {α β : Type} (L : α → β) (F : β → α) : Prop :=
  ∀ x, F (L x) = x

/-- Bijectivity, restated from core `Function.Injective`/`Surjective`
(`Function.Bijective` is not in Lean core, so it is not imported). -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-- A section is injective: the one-sided law already forbids `L`
collapsing two inputs.

holds_on Terms: `IsSection L F` as a hypothesis.
Does NOT establish: surjectivity of `L`, or `L ∘ F = id`. -/
theorem injective_of_section {α β : Type} {L : α → β} {F : β → α}
    (h : IsSection L F) : Function.Injective L := by
  intro x y hxy
  have := congrArg F hxy
  rw [h x, h y] at this
  exact this

/-- A retraction is surjective: every input is the forgetful image of its
own lift.

holds_on Terms: `IsSection L F` as a hypothesis.
Does NOT establish: injectivity of `F`, or `L ∘ F = id`. -/
theorem surjective_of_retraction {α β : Type} {L : α → β} {F : β → α}
    (h : IsSection L F) : Function.Surjective F := by
  intro x
  exact ⟨L x, h x⟩

/-- Exact reconstruction criterion: both one-sided laws together give
bijectivity of both maps. One law alone does not (see countermodel
below); the second law is precisely the extra priced Term.

holds_on Terms: `∀ x, F (L x) = x` and `∀ y, L (F y) = y`.
Does NOT establish: either law from the other. -/
theorem bijective_of_mutual_inverse {α β : Type} {L : α → β} {F : β → α}
    (hFL : ∀ x, F (L x) = x) (hLF : ∀ y, L (F y) = y) :
    IsBijective L ∧ IsBijective F := by
  constructor
  · exact ⟨injective_of_section hFL, fun y => ⟨F y, hLF y⟩⟩
  · exact ⟨fun x y hxy => by
        have := congrArg L hxy
        rw [hLF x, hLF y] at this
        exact this,
      surjective_of_retraction hFL⟩

/-! ## Finite countermodel: `F ∘ L = id` does not imply `L ∘ F = id` -/

/-- Lift the unique element of `Unit` to `false : Bool`. -/
def liftUnitBool : Unit → Bool := fun _ => false

/-- Forget a `Bool` to `Unit`. -/
def forgetBoolUnit : Bool → Unit := fun _ => ()

/-- The one-sided law holds for the countermodel pair. -/
theorem forget_after_lift_id :
    ∀ x : Unit, forgetBoolUnit (liftUnitBool x) = x := by
  intro x
  cases x
  rfl

/-- The other composite is not the identity: `true` is not recovered.
Hence `F ∘ L = id` does not imply `L ∘ F = id` in general.

holds_on Terms: none; explicit finite countermodel.
Does NOT establish: failure for any other specific pair; it refutes the
general implication only. -/
theorem lift_after_forget_not_id :
    ¬ ∀ y : Bool, liftUnitBool (forgetBoolUnit y) = y := by
  intro h
  have h1 := h true
  simp [liftUnitBool] at h1

/-- Projection loss, stated as nonunique completion: the forgetful map
has two distinct lifts of the same image, so the image does not
determine the lift.

holds_on Terms: none; explicit finite countermodel.
Does NOT establish: how much information any richer projection loses;
that must be priced per projection. -/
theorem forgetBoolUnit_nonunique_lifts :
    ∃ x y : Bool, x ≠ y ∧ forgetBoolUnit x = forgetBoolUnit y :=
  ⟨true, false, by decide, rfl⟩

/-- The same loss for a product projection: first-coordinate projection
identifies points differing in the second coordinate. -/
theorem fst_nonunique_lifts :
    ∃ x y : Bool × Bool, x ≠ y ∧ x.1 = y.1 :=
  ⟨(true, true), (true, false), by decide, rfl⟩

end AlephMonster.LiftForget
