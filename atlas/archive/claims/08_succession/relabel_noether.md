# DER-348 · A finite Noether statement for one relabelling

Configurations are any type and a cost assigns an integer to each step. Take
a relabelling `s` with inverse `t` that keeps every step cost. It keeps the
action of every path.

The charge of a step `u → v` is the cost with the far end moved forward by
`s` minus the cost with it moved back by `t`. A middle configuration is
stationary for the relabelling when moving it forward and moving it back
give the same two-step cost. That holds exactly when the charge of the step
into it equals the charge of the step out of it. So along a path whose
interior configurations are all stationary, every step carries the charge of
the first step.

For the quadratic cost `a (y - x)^2` and the shift of the integers the
charge is `4a` times the step, and for `a` not zero such a path has equal
steps. A relabelling that is its own inverse carries no charge. The cost
`x y`, which the shift does not keep, has a stationary configuration across
which the charge changes.

No phase, no derivative and no limit is used or stated here.

- [DAG JSON, node DER-348](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/08_succession/der_348_relabel_noether.md).
- Lean [`WitnessedDifference.RelabelNoether`](../../../lean4/WitnessedDifference/RelabelNoether.lean): `action_kept`, `odd_variation`, `stationary_iff_charge_kept`, `charge_conserved`, `involution_charge_zero`, `quad_charge`, `quad_stationary_has_equal_steps`, `needs_symmetry`, with axioms within `propext` and `Quot.sound` in the [receipt](../../../docs/wdp_relabel_noether_verification.json).
- Rust [`spine_succession` tests of `relabel_noether`](../../../code/rust/src/spine/succession/relabel_noether.rs) check the statements on every cost table on three and four residues that a rotation keeps, and the quadratic fixture on a range of integers.
- Page with sources, readings and limits: [docs/wdp_relabel_noether.md](../../../docs/wdp_relabel_noether.md).
