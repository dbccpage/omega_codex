import Aleph.«0.2.5.0.8.FourStartingPoints»
import Aleph.«1.2.0.0.28.Ignition»
import Aleph.«0.0.2.4.1.UnaryDescent»
import Aleph.«0.3.3.0.1.PassageReports»
import Aleph.«1.2.0.0.22.EncounterPerformance»

/-!
# Aleph.«0.2.5.0.4.ContextReadings»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/ContextReadings.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# From a well-formed question to a declared observation

A datum occupies a position in a supplied finite regime. Each well-formed
context gives one column listing the positions where its plug is derivable.
The ordered column readings can be computed. Readout descent and a party's
warrant then have the same zero classes, with different quantifiers.
-/
namespace OmegaCodex.Genesis.GenesisReadings

open Derivation PrimitivePassage DiffInterface
open OmegaCodex.Cosmos.EncounterPerformance

/-- Only the data registered in the regime enter a compiled column. -/
def contextColumn (r : Regime) (c : Ctx) : List Nat :=
  (List.range r.data).filter fun d => decide (derivable r (plug c d))

theorem mem_contextColumn (r : Regime) (c : Ctx) (d : Fin r.data) :
    d.val ∈ contextColumn r c ↔ derivable r (plug c d.val) := by
  simp [contextColumn, d.isLt]

def contextColumns (r : Regime) : List (List Nat) :=
  (Ignition.ctxList r).map (contextColumn r)

/-- Finite executable presentation of the historical contextual collapse. -/
theorem collapsed_iff_zero (r : Regime) (i j : Fin r.data) :
    collapsed r i.val j.val ↔ zeroP (contextColumns r) i.val j.val = true := by
  rw [zero_iff_reading, reading_eq_iff]
  constructor
  · intro same col member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    exact (mem_contextColumn r c i).trans
      ((same c (Ignition.mem_ctxList.mp hc)).trans (mem_contextColumn r c j).symm)
  · intro same c hc
    have member : contextColumn r c ∈ contextColumns r :=
      List.mem_map.mpr ⟨c, Ignition.mem_ctxList.mpr hc, rfl⟩
    exact (mem_contextColumn r c i).symm.trans
      ((same _ member).trans (mem_contextColumn r c j))

/-- An actual context separating the two registrations can be returned to the reader. -/
def separatingContext (r : Regime) (i j : Fin r.data) : Option Ctx :=
  (Ignition.ctxList r).find? fun c => decide (Ignition.question r c i.val ≠ Ignition.question r c j.val)

/-- The particular returned context is well formed and gives opposite verdicts. -/
theorem returned_context_sound {r : Regime} {i j : Fin r.data} {c : Ctx}
    (found : separatingContext r i j = some c) :
    wfCtx r c ∧ ¬ (derivable r (plug c i.val) ↔ derivable r (plug c j.val)) := by
  unfold separatingContext at found
  refine ⟨Ignition.mem_ctxList.mp (List.mem_of_find?_eq_some found), ?_⟩
  have split : decide (Ignition.question r c i.val ≠ Ignition.question r c j.val) = true :=
    List.find?_some (p := fun key => decide (Ignition.question r key i.val ≠ Ignition.question r key j.val)) found
  exact fun equiv => (of_decide_eq_true split) ((Ignition.question_eq_iff ..).mpr equiv)

theorem separatingContext_spec (r : Regime) (i j : Fin r.data) :
    (separatingContext r i j).isSome = true ↔ separable r i.val j.val := by
  cases found : separatingContext r i j with
  | some c => exact ⟨fun _ => ⟨c, returned_context_sound found⟩, fun _ => rfl⟩
  | none =>
    refine ⟨fun yes => Bool.noConfusion yes, ?_⟩
    rintro ⟨c, valid, split⟩
    unfold separatingContext at found
    have denied := List.find?_eq_none.mp found c (Ignition.mem_ctxList.mpr valid)
    exact (denied (decide_eq_true (fun eq => split ((Ignition.question_eq_iff ..).mp eq)))).elim

def contextView (r : Regime) (i : Fin r.data) : List Bool :=
  columnReading (contextColumns r) i.val

theorem collapsed_iff_view (r : Regime) (i j : Fin r.data) :
    collapsed r i.val j.val ↔ contextView r i = contextView r j :=
  (collapsed_iff_zero r i j).trans (zero_iff_reading _ _ _)

theorem separated_positions {r : Regime} {i j : Fin r.data} (h : separable r i.val j.val) :
    i ≠ j :=
  Eschaton.Relation.ne_of_local_refusal (R := fun x y : Fin r.data => separable r x.val y.val)
    h (fun self => separable_not_collapsed self (fun _ _ => Iff.rfl))

/-- One readout on every quotient class. The archive requires agreement on every collapsed pair. -/
theorem readout_descends_iff (r : Regime) {Y : Type} (f : Fin r.data → Y) :
    (∃ g : ObsQuotient (kernelObs (contextView r)) → Y,
      ∀ i, g (ObsQuotient.mk _ i) = f i) ↔
      ∀ i j : Fin r.data, collapsed r i.val j.val → f i = f j := by
  rw [ObsDescent.descend_exists_iff]
  constructor
  · intro respects i j same
    exact respects i j ((collapsed_iff_view r i j).mp same)
  · intro respects i j same
    exact respects i j ((collapsed_iff_view r i j).mpr same)

/-- The pointed claim at one position only needs its own class. -/
theorem context_warrant_iff (r : Regime) (claim : Fin r.data → Prop) (here : Fin r.data) :
    WarrantsAt (contextView r) claim here ↔
      ∀ i : Fin r.data, collapsed r i.val here.val → claim i := by
  rw [warrantsAt_iff]
  constructor
  · intro sound i same
    exact sound i ((collapsed_iff_view r i here).mp same)
  · intro sound i same
    exact sound i ((collapsed_iff_view r i here).mpr same)

end OmegaCodex.Genesis.GenesisReadings
