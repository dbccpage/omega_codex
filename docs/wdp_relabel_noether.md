# A finite Noether statement for one relabelling (where action first appears, slice 6)

Node DER-348. Lean module `WitnessedDifference.RelabelNoether`
(`lean4/WitnessedDifference/RelabelNoether.lean`, 10 theorems, receipt
`dag/derivations/08_succession/lean_receipts/wdp_relabel_noether_verification.json`). Rust mirror
`code/rust/src/spine/succession/relabel_noether.rs`. Spine rung 3 (Succession).

Tags used on this page: Witnessed (a Lean statement, checked in core Lean 4.33.0),
Derived (follows from witnessed statements by a written step), Supplied (taken as input),
Reading (an interpretation no theorem states).

## The question

Item 7 of the study asks for a finite Noether statement for a relabelling symmetry: a
symmetry of the cost, a stationary path, and a count that does not change along it. The
question is whether that can be said with a relabelling and a finite difference only, with
no derivative and no phase.

## Supplied

- A type of configurations and an integer cost on steps (admission
  `S5_additive_cost_target`).
- A relabelling `s` with inverse `t` that keeps every step cost (`Symmetry L s t`). These
  are hypotheses of each statement.

Not used: a phase, an amplitude carrier, a root, a derivative.

## Statements

| Statement | Lean name | Tag |
|---|---|---|
| A symmetry keeps the action of every path over the full step relation; the inverse keeps every step cost | `action_kept`, `keep_inverse` | Witnessed |
| Two-step cost with the middle moved forward, minus the same with it moved back, equals the charge of the step in minus the charge of the step out | `odd_variation` | Witnessed |
| A middle configuration is stationary for the relabelling exactly when the two charges are equal | `stationary_iff_charge_kept` | Witnessed |
| If the configurations `p 1` to `p n` are stationary, the steps `0` to `n` all carry the charge of the first step | `charge_conserved` | Witnessed |
| A relabelling that is its own inverse carries no charge, for any cost | `involution_charge_zero` | Witnessed |
| The shift of the integers keeps `a (y - x)^2`; the charge of `u -> v` is `4 a (v - u)`; for `a` not zero a path with stationary interior has equal steps | `shift_symmetry`, `quad_charge`, `quad_stationary_has_equal_steps` | Witnessed |
| For the cost `x y`, which the shift does not keep, the configuration 5 between 1 and -1 is stationary and the charges are 2 and 10 | `needs_symmetry` | Witnessed |
| A path whose steps all carry the same charge has a stationary interior | none; from `stationary_iff_charge_kept` at each interior configuration | Derived |

## Readings (not Lean statements)

- The charge as a discrete momentum: for the quadratic cost it is `4a` times the step.
- "Equal steps" as motion at constant velocity.

## Prior nodes used or compared

- DER-343: `Relabel`, `push`, `total_kept` (through DER-344; used for `action_kept`).
- DER-344: the full step relation `Full` (imported).
- TFQ-0550: `FinitePath`, `duration` (through DER-343).
- DER-107 `charge_const`: a first-order statement on integer polynomial weights over pairs
  of integers with a supplied generator and dual numbers. Compared, not imported. The
  statement here has no derivative and takes any configuration type.
- DER-345 `amp_relabel`: a mapped list with its transported kernel keeps the amplitude.
  Compared, not imported.

## Finite check

`cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test spine_succession relabel_noether`
runs eight tests in checked `i128` arithmetic. The finite carriers are the residues `0..m`
with a cost table of `m * m` integers and a rotation as the relabelling. Every table with
entries in `{-1, 0, 2}` on three residues (19683 tables) and in `{0, 1}` on four residues
(65536 tables) is tested against rotations by 1 and 2, and by 1, 2 and 3. A rotation keeps the table in
342 pairs of table and rotation; a table kept by more than one rotation is counted once
for each.

| Test | Range |
|---|---|
| `stationary_exactly_when_the_charge_is_kept` | the 342 kept pairs, all `x0, x, x2` |
| `charge_is_conserved_along_stationary_paths` | the 342 kept pairs, all paths of five configurations, both directions |
| `a_symmetry_keeps_the_action_of_every_path` | the 342 kept pairs, all paths of four configurations, forward and back |
| `an_involution_carries_no_charge` | rotation of four residues by two, every 97th table of the 65536 |
| `without_the_symmetry_the_charge_can_change` | tables on three residues the rotation does not keep; the cost `x y` at `1, 5, -1` |
| `quadratic_cost_and_the_shift` | integers `-3..=3`, `a` in `-3..=3`, all paths of four configurations |
| `short_paths_are_refused_outside_the_carrier` | one configuration and two configurations, inside and outside the carrier |
| `invalid_inputs_are_refused` | zero modulus, table of the wrong length, configuration outside the carrier, overflow |

A mirror on finite instances, not a proof. A refused computation fails the test; two
refusals do not count as agreement. The functions on a path admit every configuration of
the path before anything else, so a path with no step (one configuration) or no interior
(two configurations) is refused when a configuration is outside the carrier. For admitted
configurations the action of one configuration is zero and two configurations have a
stationary interior.

## Mutations

`code/rust/checks/checks_g09/tests/test_relabel_noether_mutations.rs`: 14 one-place changes
of a statement or definition, each of which must fail to compile, with the unchanged file
as control. None removes a hypothesis by name.

## What this does not show

- Stationarity against any variation other than one place forward and one place back
  along the relabelling.
- Anything for a relabelling that is its own inverse beyond a zero charge.
- A relabelling without an inverse, or a cost kept only up to a function of the ends.
- Any link from the charge to a phase, to the path sum or to the quadratic middle sum.
- The statement over real configurations with a one-parameter group and a derivative
  (OWE-46), and every limit.
- That any cost is a physical action.
