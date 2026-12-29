/- Imported so that this repository carries its own Lean evidence.
   Original sha256: bc49f2f3c659583494e3e796ac38a509874bcc8931aeb04542aff9e5b68aab24 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.WitnessedDifference.WitnessedDifference.WdpBatch10Rep
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/
/-
  WitnessedDifference/WdpBatch10Rep.lean

  Representative-theorem companion module for `WitnessedDifference.WdpBatch10`.
-/
import Imported.WitnessedDifference.WitnessedDifference.WdpBatch10

namespace WitnessedDifference.WdpBatch10Rep

open WitnessedDifference.WdpBatch10

abbrev rep_l1_imp_complex_field :=
  @l1_imp_complex_field_selection_and_gaussian_standin

abbrev rep_rung2a_stake_declared_label :=
  @rung2a_stake_declared_label_and_growth_cases

abbrev rep_rung3_first_demand_index :=
  @rung3_first_demand_index_uniqueness_and_countermodels

abbrev rep_rung4_index_up_to_isomorphism :=
  @rung4_uniform_transport_and_nonuniform_escape

abbrev rep_rung5_symmetry_along_history :=
  @rung5_symmetry_step_law_and_both_ways_witness

end WitnessedDifference.WdpBatch10Rep
