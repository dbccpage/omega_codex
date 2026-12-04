# DER-9317

Finite tagged admission for the fifteenth seed. The Lean module is `fm/lean/WitnessedDifference/H3DischargeFifteenth.lean`. The Rust source is `code/rust/checks/checks_g10/src/h3_discharge_fifteenth.rs`. The Rust test is `code/rust/checks/checks_g10/tests/h3_discharge_fifteenth.rs`.

Two acts, add-term then record, reach the admitted one-term tag. Each single act misses that tag. On one concrete state, swapping the two marks leaves the admitted flag unchanged. The rename home is `admission_swap`, `admission_swap_admitted`, and `Step15.swap`. This admission bit is not the aggregate `AdmissionCount`.

full_recovery_honest: yes

Open clauses: none. The two-act bound and the rename theorems are in the Lean module. The aggregate pair count stays outside this account.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Lower bound. Task: reach the admitted one-term result from the empty unadmitted tag. Comparison class: the four changes, each landing unadmitted, and the separate record act. Cost measure: the number of acts. The unadmitted one-term tag costs 1. The admitted one-term tag costs 2.
