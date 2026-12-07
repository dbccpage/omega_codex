import OmegaCodexEschaton.PointedOccurrence
import Derivation.Bridge
import Derivation.Breaking
import Derivation.PrimitiveCats

set_option autoImplicit false
namespace OmegaCodexEschaton.PointedOccurrenceCompat

open OmegaCodexEschaton.PointedOccurrence
open WitnessedDifference

def toPointed (P : PrimitiveCats.PtdRel) : PointedInitiality.PtdRel :=
  ⟨P.X, P.r, P.a, P.b, P.w⟩

def toHom {P Q : PrimitiveCats.PtdRel} (h : PrimitiveCats.Hom P Q) :
    PointedInitiality.Hom (toPointed P) (toPointed Q) := ⟨h.f, h.ha, h.hb, h.hr⟩

def fromHom {P Q : PrimitiveCats.PtdRel} (h : PointedInitiality.Hom (toPointed P) (toPointed Q)) :
    PrimitiveCats.Hom P Q := ⟨h.f, h.ha, h.hb, h.hr⟩

theorem initial_iff (P : PrimitiveCats.PtdRel) :
    PrimitiveCats.Initial P ↔ PointedInitiality.Initial (toPointed P) := by
  constructor
  · intro h Q
    obtain ⟨f, only⟩ := h ⟨Q.X, Q.r, Q.a, Q.b, Q.w⟩
    refine ⟨toHom f, fun g => ?_⟩
    exact congrArg toHom (only (fromHom g))
  · intro h Q
    obtain ⟨f, only⟩ := h (toPointed Q)
    exact ⟨fromHom f, fun g => congrArg fromHom (only (toHom g))⟩

theorem frozen_initial : type_of% PrimitiveCats.d2_initial :=
  (initial_iff PrimitiveCats.d2Obj).mpr PointedInitiality.d2_initial

theorem frozen_swap_invariant : type_of% @Bridge.equivariant_witness_is_S2 :=
  by
    intro S hinv hi hedge x y
    refine (swap_invariant_relation S hinv hi hedge x y).trans ?_
    cases x <;> cases y <;> simp [PointedInitiality.S2, PrimDiff.S2, PrimDiff.Sym, PrimDiff.D2]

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
    (∃ e : Unnamed.Ends B.Whole, e.swap = B.e) ↔ Nonempty B.Whole ∧ Breaking.SingleOrbit B :=
  ends_iff B.e B.e_involutive B.e_no_fixed

theorem frozen_empty : ¬ Nonempty (Unnamed.Ends Breaking.emptyBreak.Whole) := empty_flip.2.2.2

theorem frozen_four : type_of% Breaking.fourBreak_not_singleOrbit := four_two_cycles.2.2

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
