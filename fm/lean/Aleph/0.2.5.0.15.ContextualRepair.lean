import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.1.3.1.0.GrammarMinimum»
import Aleph.«0.2.5.0.4.ContextReadings»

/-!
# A contextual repair of one requested pair

AuthorityEffect: None.

Relocated from `0.1.3.2.0.ContextualRepair.lean` (R1) to `0.2.5.0.15` (R4)
because it depends on `0.2.5.0.4.ContextReadings` (R4).

The two Boolean cases are embedded as two supplied registrations. Their
demand keeps the case. Their initial report consists of the computed columns
for all well-formed contexts on the source regime. Execution uses the
four-constructor derivation grammar and must preserve the registered requirements.
The returned context distinguishes these two target registrations.
-/

namespace Aleph.ContextualRepair

open Derivation OmegaCodex.Genesis.GenesisReadings

def pairIndex {r : Regime} (i j : Fin r.data) : Bool → Fin r.data
  | false => i
  | true => j

theorem pairIndex_injective {r : Regime} {i j : Fin r.data} (distinct : i ≠ j)
    (x y : Bool) (same : pairIndex i j x = pairIndex i j y) : x = y := by
  cases x <;> cases y <;> simp_all [pairIndex]

def pairReport (r : Regime) (i j : Fin r.data) (side : Bool) : List Bool :=
  contextView r (pairIndex i j side)

theorem obstruction_iff_collapsed (r : Regime) (i j : Fin r.data) :
    Obstruction.O (pairReport r i j) id false true ↔ collapsed r i.val j.val :=
  ⟨fun h => (collapsed_iff_view r i j).mpr h.1,
    fun h => ⟨(collapsed_iff_view r i j).mp h, by decide⟩⟩

/-- The before-state obstruction, execution, preserved obligations and
returned separating context all refer to the same operation. -/
theorem executed_pair_repair {r : Regime} (i j : Fin r.data) (δ : List Item)
    (blocked : collapsed r i.val j.val) (valid : validResponse r i.val j.val δ) :
    Obstruction.O (pairReport r i j) id false true ∧
    ∃ s, ∃ kept : r.data ≤ s.data, applyDelta r δ = some s ∧
      (∀ q ∈ r.reqs, separable s q.1 q.2) ∧
      ¬ Obstruction.O (pairReport s (i.castLE kept) (j.castLE kept)) id false true ∧
      ∃ c, separatingContext s (i.castLE kept) (j.castLE kept) = some c ∧
        wfCtx s c ∧ ¬ (derivable s (plug c i.val) ↔ derivable s (plug c j.val)) := by
  obtain ⟨s, applied, separated, preserved⟩ := valid
  have kept := applyDelta_data_le applied
  let i' := i.castLE kept
  let j' := j.castLE kept
  have success := (separatingContext_spec s i' j').mpr separated
  refine ⟨(obstruction_iff_collapsed r i j).mpr blocked, s, kept, applied, preserved, ?_, ?_⟩
  · exact fun obs => separable_not_collapsed separated ((obstruction_iff_collapsed s i' j').mp obs)
  · cases found : separatingContext s i' j' with
    | none => rw [found] at success; cases success
    | some c => exact ⟨c, rfl, returned_context_sound found⟩

/-- Replay the minimizing unary operation on each task, including the
genesis registration present only on F. Both searches return a unary hole. -/
theorem unary_replays :
    applyDelta R2L deltaU0 = some U0 ∧
    separatingContext U0 ⟨0, by decide⟩ ⟨1, by decide⟩ = some ⟨0, [none]⟩ ∧
    applyDelta R2F deltaU1 = some U0F ∧
    separatingContext U0F ⟨1, by decide⟩ ⟨2, by decide⟩ = some ⟨0, [none]⟩ := by decide

#print axioms pairIndex_injective
#print axioms obstruction_iff_collapsed
#print axioms executed_pair_repair
#print axioms unary_replays

end Aleph.ContextualRepair

