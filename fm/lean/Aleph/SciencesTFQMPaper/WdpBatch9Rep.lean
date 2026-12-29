/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 81ca7d21875428bf3eb3c0e8a572ec1d48a67e305a8b0846681620f0fd871956 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.WitnessedDifference.WitnessedDifference.WdpBatch9Rep
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/
/-
  WitnessedDifference/WdpBatch9Rep.lean

  Representative-theorem companion module for `WitnessedDifference.WdpBatch9`.
-/
import Imported.WitnessedDifference.WitnessedDifference.WdpBatch9

namespace WitnessedDifference.WdpBatch9Rep

open WitnessedDifference.WdpBatch9

abbrev rep_genesis_three_axis_verdict :=
  @genesis_three_axis_verdict_and_w1_collision_certificate

abbrev rep_rung0_inheritance_replay :=
  @rung0_inheritance_replay_and_unbounded_supply_datum_inertia

abbrev rep_rung2b_stake_menu :=
  @rung2b_stake_menu_no_member_both_invariant_and_two_kinded

abbrev rep_forced_census_column :=
  @forced_census_column_twelve_row_verdict_and_countermodel

abbrev rep_l1_residual_sector_weights_declared :=
  @l1_residual_sector_weights_unweighted_and_weighted_characterization

end WitnessedDifference.WdpBatch9Rep
