import Aleph.«1.2.0.0.29.IncidenceIdentity»

/-!
# Aleph.«1.2.0.0.18.EdgeWithoutNodes»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/EdgeWithoutNodes.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.18.EdgeWithoutNodes` is a filing address.
-/


/-! A local contrast takes an occurrence index and two formal port positions.
Its syntax has no type of world occupants. A filling interprets the positions
in a supplied type. Occurrence indices and Boolean spellings belong to the host. -/
namespace WitnessedDifference.EdgeWithoutNodes

open OmegaCodex.IncidenceIdentity

/-- Both arguments belong to the same occurrence by construction. -/
inductive LocalQuestion (I : Type) where
  | same (edge : I) (a b : Bool)

def answer {I : Type} : LocalQuestion I → Prop
  | .same _ a b => a = b

theorem exchange_preserves_answer {I : Type} (i : I) (a b : Bool) :
    answer (.same i (!a) (!b)) ↔ answer (.same i a b) := by
  change ((!a) = (!b)) ↔ a = b
  cases a <;> cases b <;> decide

/-- A distinguished port that respects exchange would have to be fixed by it. -/
theorem no_exchange_fixed_port : ¬ ∃ b : Bool, (!b) = b := by decide

def reading {I X : Type} (fill : Pole I → X) : LocalQuestion I → Prop
  | .same i a b => fill (i, a) = fill (i, b)

theorem reading_iff_answer {I X : Type} {fill : Pole I → X}
    (apart : LocallyDistinct fill) (q : LocalQuestion I) : reading fill q ↔ answer q := by
  cases q with
  | same i a b => exact local_identity_iff apart i a b

/-- When a vertex interpretation is requested, even one occurrence needs a vertex. -/
theorem no_empty_filling {I : Type} (i : I) : ¬ Nonempty (Pole I → Empty) :=
  fun ⟨fill⟩ => nomatch fill (i, false)

/-- Two edges of a path on three occupants, in a chosen presentation. -/
def pathFill : Pole Bool → Fin 3
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 1
  | (true, true) => 2

def Touch {X : Type} (fill : Pole Bool → X) : Prop :=
  ∃ a b : Bool, fill (false, a) = fill (true, b)

theorem path_has_one_junction :
    LocallyDistinct pathFill ∧
    ∀ a b : Bool, pathFill (false, a) = pathFill (true, b) ↔ a = true ∧ b = false := by
  constructor
  · intro i
    cases i <;> decide
  · intro a b
    cases a <;> cases b <;> decide

theorem disjoint_has_no_junction : LocallyDistinct freshFill ∧ ¬ Touch freshFill := by
  constructor
  · intro i h
    exact Bool.noConfusion (congrArg Prod.snd h)
  · rintro ⟨a, b, h⟩
    exact Bool.noConfusion (congrArg Prod.fst h)

/-- Even a classifier with access to every local equality cannot tell whether
the two edges share an occupant across all locally distinct interpretations. -/
theorem no_local_junction_classifier :
    ¬ ∃ classify : (LocalQuestion Bool → Prop) → Prop,
        ∀ (X : Type) (fill : Pole Bool → X), LocallyDistinct fill →
          (classify (reading fill) ↔ Touch fill) := by
  rintro ⟨classify, correct⟩
  have sameReadings : reading pathFill = reading freshFill := by
    funext q
    exact propext ((reading_iff_answer path_has_one_junction.1 q).trans
      (reading_iff_answer disjoint_has_no_junction.1 q).symm)
  have yes := (correct _ pathFill path_has_one_junction.1).mpr ⟨true, false, rfl⟩
  rw [sameReadings] at yes
  exact disjoint_has_no_junction.2 ((correct _ freshFill disjoint_has_no_junction.1).mp yes)

#print axioms exchange_preserves_answer
#print axioms no_exchange_fixed_port
#print axioms reading_iff_answer
#print axioms no_empty_filling
#print axioms path_has_one_junction
#print axioms disjoint_has_no_junction
#print axioms no_local_junction_classifier

end WitnessedDifference.EdgeWithoutNodes
