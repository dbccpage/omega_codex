import Aleph.«0.0.2.3.2.DiffInterface»
import Aleph.«0.1.3.1.1.ContextEvaluation»
import Aleph.«0.2.5.0.8.FourStartingPoints»
import Aleph.«1.2.0.0.28.Ignition»
import Aleph.«0.0.2.1.1.ZeroEquivalence»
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
