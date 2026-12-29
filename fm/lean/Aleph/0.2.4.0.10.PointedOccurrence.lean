import Aleph.«0.0.2.1.4.OccurrenceSupport»
import Aleph.«1.2.0.0.18.EdgeWithoutNodes»
import WitnessedDifference.ExternalWitness
import Aleph.«1.1.0.0.126.OccurrenceCoverage»

/-!
# Aleph.«0.2.4.0.10.PointedOccurrence»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/PointedOccurrence.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.PointedOccurrence

open WitnessedDifference
open OmegaCodex.IncidenceIdentity (LocallyDistinct)

/-- An involution describes the orbit of a supplied point even on a carrier with many orbits. -/
def PairOrbit {X : Type} (flip : X → X) : Prop :=
  ∀ x y, y = x ∨ y = flip x

/-- The historical pairwise condition is vacuous on Empty. The maintained Ends
has an occupied orbit, so a term of the carrier is a separate requirement. -/
theorem ends_iff {X : Type} (flip : X → X) (invol : ∀ x, flip (flip x) = x)
    (free : ∀ x, flip x ≠ x) :
    (∃ e : Aleph.Unpointed.Ends X, e.swap = flip) ↔ Nonempty X ∧ PairOrbit flip := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨a, covers⟩ := e.oneOrbit
    refine ⟨⟨a⟩, ?_⟩
    intro x y
    rcases covers x with hx | hx
    · rw [hx]
      exact covers y
    · rcases covers y with hy | hy
      · exact Or.inr (by rw [hx, hy, e.invol])
      · exact Or.inl (hy.trans hx.symm)
  · rintro ⟨⟨a⟩, pairs⟩
    exact ⟨⟨flip, free, a, pairs a⟩, rfl⟩

theorem empty_flip :
    (∀ x : Empty, id (id x) = x) ∧ (∀ x : Empty, id x ≠ x) ∧ PairOrbit (@id Empty) ∧
      ¬ Nonempty (Aleph.Unpointed.Ends Empty) := by
  refine ⟨(by intro x; cases x), (by intro x; cases x), (by intro x; cases x), ?_⟩
  rintro ⟨e⟩
  obtain ⟨x, _⟩ := e.oneOrbit
  exact nomatch x

def flipFirst (p : Bool × Bool) : Bool × Bool := (!p.1, p.2)

theorem four_two_cycles :
    (∀ p, flipFirst (flipFirst p) = p) ∧ (∀ p, flipFirst p ≠ p) ∧ ¬ PairOrbit flipFirst := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, c⟩
    cases b <;> rfl
  · rintro ⟨b, c⟩ h
    cases b <;> cases h
  intro h
  rcases h (false, false) (false, true) with h | h <;> cases h

theorem swap_invariant_relation (r : Bool → Bool → Prop)
    (inv : ∀ x y, r x y ↔ r (!x) (!y)) (irr : ∀ x, ¬ r x x)
    (edge : r false true ∨ r true false) :
    ∀ x y, r x y ↔ Aleph.PointedRelations.S2 x y := by
  have ft : r false true := edge.elim id ((inv true false).mp)
  have tf : r true false := (inv false true).mp ft
  intro x y
  cases x <;> cases y <;> simp [Aleph.PointedRelations.S2, irr, ft, tf]

theorem supported_one_iff {X : Type} (s t : Unit → X) :
    Beginning.Supported s t ↔ ∀ v, s () = v ∨ t () = v := by
  constructor
  · intro h v
    obtain ⟨⟨⟩, hv⟩ := h v
    exact hv
  · intro h v
    exact ⟨(), h v⟩

theorem inhabited_edges_need_filling (I : Type) (i : I) :
    ¬ Nonempty (OmegaCodex.IncidenceIdentity.Pole I → Empty) :=
  EdgeWithoutNodes.no_empty_filling i

theorem initial_with_no_boolean_licence :
    Aleph.PointedRelations.Initial Beginning.oneOcc ∧
      ∀ s : ExternalWitness.Lic Bool, ExternalWitness.Irrefl s → ∀ c x y, ¬ s.L c x y :=
  ⟨Beginning.oneOcc_initial, ExternalWitness.no_licence_on_bool⟩

theorem triangle_supported_without_coloring :
    Beginning.Supported (fun i => OccurrenceCoverage.triangleFill (i, false))
        (fun i => OccurrenceCoverage.triangleFill (i, true)) ∧
    LocallyDistinct OccurrenceCoverage.triangleFill ∧
    ¬ ∃ color : Fin 3 → Bool, LocallyDistinct (color ∘ OccurrenceCoverage.triangleFill) := by
  refine ⟨fun v => ⟨v, Or.inl rfl⟩, OccurrenceCoverage.triangle_distinct,
    OccurrenceCoverage.triangle_has_no_boolean_coloring⟩

#print axioms PairOrbit
#print axioms ends_iff
#print axioms empty_flip
#print axioms flipFirst
#print axioms four_two_cycles
#print axioms swap_invariant_relation
#print axioms supported_one_iff
#print axioms inhabited_edges_need_filling
#print axioms initial_with_no_boolean_licence
#print axioms triangle_supported_without_coloring

end OmegaCodexEschaton.PointedOccurrence
