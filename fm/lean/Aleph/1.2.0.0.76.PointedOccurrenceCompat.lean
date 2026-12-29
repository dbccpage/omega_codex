import Aleph.«0.2.4.0.10.PointedOccurrence»
import Aleph.«0.4.4.0.9.Bridge»
import Aleph.«0.4.4.0.8.Breaking»
import Aleph.«1.2.0.0.9.PrimitiveCats»
import Aleph.«1.2.0.0.18.EdgeWithoutNodes»
import WitnessedDifference.ExternalWitness
import Aleph.«1.1.0.0.126.OccurrenceCoverage»

/-!
# Aleph.«1.2.0.0.76.PointedOccurrenceCompat»

AuthorityEffect: None.

Relocated from `0.2.4.0.11.PointedOccurrenceCompat` to eliminate upward-rung
imports (`0.4.4.0.8`, `0.4.4.0.9`, `1.2.0.0.9`, `1.2.0.0.18`, `1.1.0.0.126`).
Also absorbs the three summary wrappers moved from `0.2.4.0.10.PointedOccurrence`.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.PointedOccurrenceCompat

open OmegaCodexEschaton.PointedOccurrence
open WitnessedDifference

def toPointed (P : PrimitiveCats.PtdRel) : Aleph.PointedRelations.PtdRel :=
  ⟨P.X, P.r, P.a, P.b, P.w⟩

def toHom {P Q : PrimitiveCats.PtdRel} (h : PrimitiveCats.Hom P Q) :
    Aleph.PointedRelations.Hom (toPointed P) (toPointed Q) := ⟨h.f, h.ha, h.hb, h.hr⟩

def fromHom {P Q : PrimitiveCats.PtdRel} (h : Aleph.PointedRelations.Hom (toPointed P) (toPointed Q)) :
    PrimitiveCats.Hom P Q := ⟨h.f, h.ha, h.hb, h.hr⟩

theorem initial_iff (P : PrimitiveCats.PtdRel) :
    PrimitiveCats.Initial P ↔ Aleph.PointedRelations.Initial (toPointed P) := by
  constructor
  · intro h Q
    obtain ⟨f, only⟩ := h ⟨Q.X, Q.r, Q.a, Q.b, Q.w⟩
    refine ⟨toHom f, fun g => ?_⟩
    exact congrArg toHom (only (fromHom g))
  · intro h Q
    obtain ⟨f, only⟩ := h (toPointed Q)
    exact ⟨fromHom f, fun g => congrArg fromHom (only (toHom g))⟩

theorem frozen_initial : type_of% PrimitiveCats.d2_initial :=
  (initial_iff PrimitiveCats.d2Obj).mpr Aleph.PointedRelations.d2_initial

theorem frozen_swap_invariant : type_of% @Bridge.equivariant_witness_is_S2 :=
  by
    intro S hinv hi hedge x y
    refine (swap_invariant_relation S hinv hi hedge x y).trans ?_
    cases x <;> cases y <;> simp [Aleph.PointedRelations.S2, PrimDiff.S2, PrimDiff.Sym, PrimDiff.D2, Aleph.Relation.directed]

/-- Two different interpreted ends must actually occur in the output token list.
Under this link to the replay, the frozen history needs another datum token. -/
theorem distinct_recorded_ends_require_token (t0 : Nat) (h : List Derivation.TEvent)
    {res : Derivation.TRegime}
    (ok : Derivation.replayT h ⟨[], [], [], [], []⟩ = some res)
    (fill : OmegaCodex.IncidenceIdentity.Pole Unit → Nat)
    (apart : OmegaCodex.IncidenceIdentity.LocallyDistinct fill)
    (recorded : ∀ b, fill ((), b) ∈ res.tokens) :
    ∃ e ∈ h, ∃ tok, e = Derivation.TEvent.admitDatum tok ∧ tok ≠ t0 := by
  apply Bridge.second_token_required t0 h ok
  have hl := recorded false
  have hr := recorded true
  cases ht : res.tokens with
  | nil => simp [ht] at hl
  | cons t ts =>
    cases ts with
    | nil =>
      simp [ht] at hl hr
      exact False.elim (apart () (hl.trans hr.symm))
    | cons u us => simp [ht]

theorem frozen_ends (B : Breaking.Break) :
    (∃ e : Aleph.Unpointed.Ends B.Whole, e.swap = B.e) ↔ Nonempty B.Whole ∧ Breaking.SingleOrbit B :=
  ends_iff B.e B.e_involutive B.e_no_fixed

theorem frozen_empty : ¬ Nonempty (Aleph.Unpointed.Ends Breaking.emptyBreak.Whole) := empty_flip.2.2.2

theorem frozen_four : type_of% Breaking.fourBreak_not_singleOrbit := four_two_cycles.2.2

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
    OmegaCodex.IncidenceIdentity.LocallyDistinct OccurrenceCoverage.triangleFill ∧
    ¬ ∃ color : Fin 3 → Bool,
        OmegaCodex.IncidenceIdentity.LocallyDistinct (color ∘ OccurrenceCoverage.triangleFill) := by
  refine ⟨fun v => ⟨v, Or.inl rfl⟩, OccurrenceCoverage.triangle_distinct,
    OccurrenceCoverage.triangle_has_no_boolean_coloring⟩

#print axioms inhabited_edges_need_filling
#print axioms initial_with_no_boolean_licence
#print axioms triangle_supported_without_coloring

#print axioms toPointed
#print axioms toHom
#print axioms fromHom
#print axioms initial_iff
#print axioms frozen_initial
#print axioms frozen_swap_invariant
#print axioms distinct_recorded_ends_require_token
#print axioms frozen_ends
#print axioms frozen_empty
#print axioms frozen_four

end OmegaCodexEschaton.PointedOccurrenceCompat
