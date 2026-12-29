/- Imported so that this repository carries its own Lean evidence.
   Original sha256: fb93c9f5733e92d52e89df3da4ab8183ded4cf103514b6ba0d3141cfadc26165 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.WitnessedDifference.WitnessedDifference.WdpBatch11Rep
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/
/-
  WitnessedDifference/WdpBatch11Rep.lean

  Representative theorems re-exported for Batch 11 derivations:
  1. PGW-RUNG6-SUCCESSION-ELEMENT-COUNT (GENESIS, TFQ-0469)
  2. PGW-RUNG7-DURATION-UNDER-CHANGING (GENESIS, TFQ-0470)
  3. PGW-RUNG8-ELEMENT-COUNT-ACROSS-ISO (GENESIS, TFQ-0471)
  4. PGW-RUNG9-TWO-NESS-OBSERVATIONAL-CLASSES (GENESIS, TFQ-0472)
  5. PGW-RUNG10-RESPONDER-ADJACENCY-REACH (GENESIS, TFQ-0473)
-/
import Imported.WitnessedDifference.WitnessedDifference.WdpBatch11

namespace WitnessedDifference.WdpBatch11Rep

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch10
open WitnessedDifference.WdpBatch11

export WitnessedDifference.WdpBatch11 (
  rung6_succession_element_count_and_countermodels
  rung7_duration_under_changing_and_gap_countermodels
  rung8_element_count_across_iso_and_clean_stutter
  rung9_twoness_observational_classes_and_stage_bounds
  rung10_exhaustion_and_responder_move_witness
)

end WitnessedDifference.WdpBatch11Rep
