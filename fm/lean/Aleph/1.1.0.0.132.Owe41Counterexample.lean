import Aleph.«1.1.0.0.124.ObstructionReadings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/Owe41Counterexample.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# OWE-41 as worded is refuted on listings

OWE-41 (owed, `dag/derivation_dag.json`) asks for every state `g` with `LoopFree g`, `St.WF g`,
`g.a = 0` and `g.b = 0 ∨ g.b = 1` an `n` with `Reach17 givenA g n` and `n + 3 = costA g`.

The fixture `clearedRev` of `WitnessedDifference.ObstructionReadings` (DER-95) meets all four
hypotheses, has `costA clearedRev = 4`, so `n` would be `1`; `fewest_depends_on_listing` of the
same module states that no `ReachAll givenA clearedRev 1` exists, and `Reach17.toReachAll` carries a
`Reach17` run to a `ReachAll` run. So the obligation as formulated on lists is false.

This module records that refutation and nothing else. It does not discharge OWE-41 and does not
state a replacement; a candidate replacement (a listing hypothesis, or a conclusion up to
permutation of listings) is open (see `dag/derivations/08_succession/owe_41_*.md`).

Source: the counterexample text of the 2026-11-13 review of PR #77 (item 77-C), compiled there
against the reviewed head c4247148381623c7006717dd558b4b81ae74f9e1; reconstructed here unchanged
apart from naming. Layer: structural obstruction. Core Lean only.
-/

namespace WitnessedDifference.Owe41Counterexample

open WitnessedDifference.ObstructionReadings

theorem clearedRev_wf : St.WF clearedRev := by
  simp [St.WF, clearedRev]

theorem clearedRev_loopFree : LoopFree clearedRev := by
  intro x h
  exact List.not_mem_nil h

theorem clearedRev_hyps :
    clearedRev.a = 0 ∧ (clearedRev.b = 0 ∨ clearedRev.b = 1) := by
  decide

theorem clearedRev_cost : costA clearedRev = 4 := by
  decide

/-- The OWE-41 conclusion fails at `clearedRev`, which meets all OWE-41 hypotheses. -/
theorem owe41_counterexample :
    ¬ ∃ n, Reach17 givenA clearedRev n ∧ n + 3 = costA clearedRev := by
  rintro ⟨n, hreach, hcost⟩
  have hc : costA clearedRev = 4 := by decide
  have hn : n = 1 := by omega
  subst n
  exact fewest_depends_on_listing.2.2.2.2.2.2.1 hreach.toReachAll

/-- OWE-41 as stated on listings is false: some state meets the hypotheses and not the conclusion. -/
theorem owe41_as_worded_false :
    ¬ ∀ g : St, St.WF g → LoopFree g → g.a = 0 → (g.b = 0 ∨ g.b = 1) →
      ∃ n, Reach17 givenA g n ∧ n + 3 = costA g := by
  intro h
  exact owe41_counterexample
    (h clearedRev clearedRev_wf clearedRev_loopFree clearedRev_hyps.1 clearedRev_hyps.2)

end WitnessedDifference.Owe41Counterexample
