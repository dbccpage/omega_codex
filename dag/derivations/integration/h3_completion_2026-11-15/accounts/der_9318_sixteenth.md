# DER-9318

Finite potential on the four one-term states for the sixteenth seed. The Lean module is `fm/lean/WitnessedDifference/H3DischargeSixteenth.lean`. The Rust source is `code/rust/checks/checks_g10/src/h3_discharge_sixteenth.rs`. The Rust test is `code/rust/checks/checks_g10/tests/h3_discharge_sixteenth.rs`.

The four states are empty, term, loop, and pair. Potential is at most 2. The fragment has 4 results and 16 recorded pairs. Identification keeps the r count, the s count, and the recorded pairs, and drops one term.

The Rust source calls `carrying_census(1, 2, 2)` and `carrying_census(3, 5, 2)` and returns each census. The bound-3 call is the finite check whose `results` field the existing test reads as 167. That check is not the 27889-pair statement.

full_recovery_honest: no

Status of the 27889-pair clause: still-open (OWE-26).

Open clauses: the 27889-pair statement stays still-open (OWE-26). It is not this census. Reach for every record state stays open with that clause.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Lower bound. Task: send a one-term record to its r count, s count, and recorded pairs, and keep those three under identification while one term is dropped. Comparison class: the four one-term states empty, term, loop, and pair. Cost measure: recorded pairs, together with the one term identification drops.

## Close

The seed row is recovery=partial. The finite search is the shipped census called by the Rust check of this node. The carrying criterion for every well-formed state stays OWE-26.
