import Aleph.«0.0.2.0.0.PointedInitiality»
import Aleph.«0.0.2.1.3.PositiveApartness»

/-!
# Primitive axiomatics: the One (terminal) and apartness independence

Staged 2026-12-15 (Task C). AuthorityEffect: None.

Owners reused, not duplicated:
* `Aleph.PointedRelations.PtdRel / Hom / Initial / loop / d2 / comp / idH`
  (`0.0.1.0.0.PointedRelations`, `0.0.2.0.0.PointedInitiality`), which already
  prove `d2_initial`, `initial_carrier_bool`, `initial_edge_iff`,
  `initial_unique_endo`.  No terminal-object statement for `loop` in this
  signature was found in the local estate (agg1282, 2026-12-13).
  Two-initials unique isomorphism is NOT reproved here: it is already
  owned by `PrimitiveCats.initials_iso` (`1.2.0.0.9.PrimitiveCats`) in a
  field-identical parallel `PtdRel`/`Hom`/`Initial` signature; the two
  signatures have no bridge module in the local estate, which is itself
  a dedupe obligation (see notes C_coda_owners.md).
* `Aleph.Apartness.IsApart` (irrefl/symm/cotrans fields,
  `0.0.1.2.0.Apartness`) with countermodel ingredients already owned by
  `Apartness.triSymRel` (`0.0.2.1.3.PositiveApartness`) and
  `PrimitiveCore.cotrans_auto_on_two` (`0.0.2.3.1.PrimitiveCore`).
  `PrimitiveCore`'s nine-reading matrix prices readings W/A/Bs/Bc/Bl/C/D/E/F;
  it does not state independence of the three `IsApart` fields as such.

Terms: Lean core only; no Mathlib, no choice, no classical instance.
What this does not establish: anything about the unfetched ANA-110 /
ANA-666 / ANA-668 paper texts; any continuum, codimension, or physical
reading of "one" or "coda"; minimality of any axiom system beyond the
three stated field-independence countermodels.
-/

namespace Aleph.Discovery.CodaPrimitiveAxiomatics

open Aleph.PointedRelations

/-! ## The One: `loop` is terminal, and terminal = subsingleton carrier -/

/-- Terminal pointed relation: exactly one morphism in from every object.
Dual of `Initial`, in the same admitted signature. -/
def Terminal (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom T P, ∀ h' : Hom T P, h' = h

/-- The one-point reflexive object is terminal.  Existence is the constant
map; uniqueness is pointwise because the carrier is `Unit`. -/
theorem loop_terminal : Terminal loop := by
  intro T
  refine ⟨⟨fun _ => (), rfl, rfl, fun _ _ _ => trivial⟩, ?_⟩
  intro h'
  apply hom_ext
  funext x
  cases h'.f x
  rfl

/-- A terminal object has a subsingleton carrier.  The probe object has
carrier `Bool × Bool`, points `(false,false)`, `(true,false)`, the single
edge between them, and a free third point `(false,true)` whose image is
unconstrained; uniqueness forces any two points of `P` to agree.
In particular a terminal `P` has `P.a = P.b`: the two designated points
of the One coincide, unlike an initial object (`initial_a_ne_b`). -/
theorem terminal_subsingleton {P : PtdRel} (hP : Terminal P) :
    ∀ x y : P.X, x = y := by
  intro x y
  let T : PtdRel :=
    ⟨Bool × Bool,
     fun p q => p = (false, false) ∧ q = (true, false),
     (false, false), (true, false), ⟨rfl, rfl⟩⟩
  let mk (z : P.X) : Hom T P :=
    ⟨fun p => if p.2 then z else if p.1 then P.b else P.a,
     rfl, rfl,
     fun p q hpq => by
       rw [hpq.1, hpq.2]
       exact P.w⟩
  obtain ⟨h, hu⟩ := hP T
  have e : mk x = mk y := (hu (mk x)).trans (hu (mk y)).symm
  have := congrArg (fun k : Hom T P => k.f (false, true)) e
  exact this

/-- Conversely every subsingleton-carrier pointed relation is terminal:
the map is forced pointwise, and edge preservation reduces to `P.w`
after rewriting both images to the designated points. -/
theorem terminal_of_subsingleton {P : PtdRel}
    (hsub : ∀ x y : P.X, x = y) : Terminal P := by
  intro T
  refine ⟨⟨fun _ => P.a, rfl, hsub P.a P.b,
    fun _ _ _ => (congrArg (P.r P.a) (hsub P.a P.b)).mpr P.w⟩, ?_⟩
  intro h'
  apply hom_ext
  funext x
  exact hsub _ _

/-- Characterization of the One in this signature. -/
theorem terminal_iff_subsingleton {P : PtdRel} :
    Terminal P ↔ ∀ x y : P.X, x = y :=
  ⟨terminal_subsingleton, terminal_of_subsingleton⟩

/-- Degenerate control, empty side: no pointed relation has an empty
carrier, because the designated point `a` inhabits it.  So "the One"
cannot be presented by `Empty`/`PEmpty` in this signature. -/
theorem no_empty_carrier (P : PtdRel) : Nonempty P.X := ⟨P.a⟩

/-- The initial and terminal objects are distinct in the strong sense:
`d2` is not terminal (its carrier is not a subsingleton) and `loop`
is not initial (its designated points coincide, contra `initial_a_ne_b`). -/
theorem d2_not_terminal : ¬ Terminal d2 := by
  intro h
  have := terminal_subsingleton h false true
  exact Bool.noConfusion this

theorem loop_not_initial : ¬ Initial loop := by
  intro h
  exact initial_a_ne_b h rfl

/-! ## Independence of the three `IsApart` fields

Each law fails in a finite model satisfying the other two, so no field
of `Aleph.Apartness.IsApart` follows from the other two.  Minimal
carriers: `Unit` (irrefl), `Bool` (symm), `Fin 3` (cotrans; on `Bool`
irrefl already forces cotrans by `PrimitiveCore.cotrans_auto_on_two`,
and on a subsingleton irrefl leaves no witnessed pair at all). -/

/-- Symmetry + cotransitivity do not imply irreflexivity:
the universal relation on `Unit`. -/
theorem symm_cotrans_not_irrefl :
    ∃ r : Unit → Unit → Prop,
      (∀ x y, r x y → r y x) ∧
      (∀ x y, r x y → ∀ z, r x z ∨ r z y) ∧
      ¬ (∀ x, ¬ r x x) :=
  ⟨fun _ _ => True, fun _ _ h => h, fun _ _ _ _ => Or.inl trivial,
   fun h => h () trivial⟩

/-- Irreflexivity + cotransitivity do not imply symmetry:
the oriented witness `PrimDiff.D2` on `Bool`. -/
theorem irrefl_cotrans_not_symm :
    ∃ r : Bool → Bool → Prop,
      (∀ x, ¬ r x x) ∧
      (∀ x y, r x y → ∀ z, r x z ∨ r z y) ∧
      ¬ (∀ x y, r x y → r y x) := by
  refine ⟨PrimDiff.D2, PrimDiff.D2_irrefl,
    PrimitiveCore.cotrans_auto_on_two _ PrimDiff.D2_irrefl, ?_⟩
  intro hsymm
  have h := hsymm false true ⟨rfl, rfl⟩
  exact Bool.noConfusion h.1

/-- Irreflexivity + symmetry do not imply cotransitivity:
`Apartness.triSymRel` on `Fin 3` (edge `0—1`, bystander `2`). -/
theorem irrefl_symm_not_cotrans :
    ∃ r : Fin 3 → Fin 3 → Prop,
      (∀ x, ¬ r x x) ∧
      (∀ x y, r x y → r y x) ∧
      ¬ (∀ x y, r x y → ∀ z, r x z ∨ r z y) := by
  refine ⟨Apartness.triSymRel, Apartness.triSymRel_irrefl,
    Apartness.triSymRel_symm, ?_⟩
  intro hco
  obtain ⟨h02, h21, _h01⟩ := Apartness.symm_without_cotrans_breaks_trans
  rcases hco 0 1 (Or.inl ⟨rfl, rfl⟩) 2 with h | h
  · exact h02 h
  · exact h21 h

/-- Degenerate controls for apartness.  Empty carrier: the empty
relation is an apartness vacuously but witnesses no pair.  Singleton:
an apartness on `Unit` witnesses no pair, and its relation is empty. -/
theorem empty_isApart_no_pair :
    Aleph.Apartness.IsApart (fun x y : Empty => x = y) ∧
    ¬ ∃ x y : Empty, x = y :=
  ⟨⟨fun x => x.elim, fun x => x.elim, fun x => x.elim⟩,
   fun ⟨x, _, _⟩ => x.elim⟩

theorem singleton_isApart_no_pair {r : Unit → Unit → Prop}
    (h : Aleph.Apartness.IsApart r) : ¬ r () () :=
  h.irrefl ()

end Aleph.Discovery.CodaPrimitiveAxiomatics

#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.loop_terminal
#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.terminal_iff_subsingleton
#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.symm_cotrans_not_irrefl
#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.irrefl_cotrans_not_symm
#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.irrefl_symm_not_cotrans
#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.d2_not_terminal
#print axioms Aleph.Discovery.CodaPrimitiveAxiomatics.loop_not_initial
