# Pairing, additive action and phase on finite paths (where action first appears, slices 1 to 3)

Node DER-343. Lean module `WitnessedDifference.PathAction`
(`fm/lean/Math/WitnessedDifference/PathAction.lean`, 29 theorems, receipt
`dag/derivations/08_succession/evidence/lean_receipts/wdp_path_action_verification.json`). Rust mirror
`code/rust/math/information_theory/succession/path_action.rs`. Spine rung 3 (Succession).

Tags used on this page: Witnessed (a Lean statement on main, checked in core Lean 4.33.0),
Derived (follows from witnessed statements by a written step), Supplied (taken as input).

## The question

Where in the chain does action first exist, and how far does the chain reach towards a
phase before something has to be supplied?

Answer for these three slices. Action already existed on main as `FinitePath.duration`
(TFQ-0550): a per-step value in any additive monoid, summed along a typed path. This node
adds the three statements that make it an action in the working sense: it pairs invariantly
with relabellings, it is the only kind of additive value on paths, and a phase is a
multiplicative reading of it.

## Supplied

| Input | Where it enters | Status |
|---|---|---|
| The step relation `N` | every statement | Supplied |
| The per-step cost | every statement about `action` | Supplied; the DAG names it `S5_additive_cost_target` (OWE-03) |
| The carrier of phases (`PhaseCarrier`: an associative product with a unit) and the unit phase `z` | every statement about `pathPhase` | Supplied |
| A full turn, `pow z n = one` | `pow_mod`, `phase_of_action_mod` | Hypothesis. Over the integers it holds only for `1` and `-1` (`int_turn_is_sign`) |

Nothing in the module selects a cost or a carrier.

## Statements

All Witnessed. Names are those of the Lean file.

**Pairing.**

- `Relabel N M` maps configurations and carries steps of `N` to steps of `M`.
  `push` sends paths forward and `pull` brings per-step values back.
- `push_append`: `push r (append p q) = append (push r p) (push r q)`.
- `pairing_invariant`: `duration wt (push r p) = duration (pull r wt) p`, for values in any
  additive monoid.
- `pull_difference`: the pullback of `potentialWeight f` is `potentialWeight (f ∘ r.on)`.
- `one_step`, `difference_on_step`: one step paired with a value is that value; one step
  paired with a difference `f` is `f b - f a`.
- `total_kept`: if `wt (r.step s) = wt s` for every step, then
  `duration wt (push r p) = duration wt p`.
- `unmoved_value_changes`, `moved_value_agrees`: on two points with the flip, a value that is
  not moved gives a different number, and the moved value gives the same one.

**Action.**

- `action` is an abbreviation of `duration`; `action_nil`, `action_append`.
- `Additive F`: `F` is zero on empty paths and `F (append p q) = F p + F q`.
- `additive_is_action`: an additive `F` equals the action of `stepCost F`, its value on
  one-step paths. `action_additive` is the converse; `additive_unique` says the per-step
  cost fixes the value.
- `action_tells_paths_apart`: the fixture cost `lop` gives the one-step path and a
  three-step path between the same ends the actions 1 and 2.
- `lop_not_a_difference`: `lop` is `f y - f x` for no `f : Bool → Int`.

**Phase.** Costs are natural numbers here.

- `PhaseCarrier.pow_add`, `one_pow`, `pow_mul_turn`, `pow_mod`: powers add; if `pow z n` is
  the unit then `pow z s = pow z (s % n)`.
- `pathPhase_eq_pow_action`: the product of the step phases is `pow z (action cost p)`.
- `pathPhase_append`: concatenation goes to the product.
- `phase_of_action_mod`: with a full turn at `n`, two paths whose actions agree modulo `n`
  have the same phase.
- `phase_kept`: a relabelling that keeps every per-step cost keeps every phase.
- `sign_turn`, `sign_even`, `sign_odd`, `sign_of_path`: with `-1` over the integers the phase
  of a path is `1` for even action and `-1` for odd action.
- `int_turn_is_sign`: an integer `z` with `pow z n = 1` for some `n > 0` is `1` or `-1`.
- `phase_forgets_action`: actions 0 and 2 have the same sign.

## Readings (not Lean statements)

- "The Lagrangian is the per-step cost": `additive_is_action` is the finite content.
  The functional must vanish on empty paths and add under concatenation.
- "hbar is the number of action units in one full turn": `phase_of_action_mod` is the finite
  content, with `n` in the place of that number.
- "The sign is the first rung": `sign_of_path` with `int_turn_is_sign`. Over the
  integers no unit phase other than `1` and `-1` has a full turn. A
  carrier with a fourth root of one (the Gaussian integers in the Rust mirror) is an input.
- "A difference is covariant and a step contravariant": here this means only that values
  are pulled back and paths pushed forward. No metric and no dual space is declared.

## Prior nodes used or compared

- TFQ-0550, TFQ-0551 (`Succession`): `FinitePath`, `append`, `duration`, `duration_append`,
  `duration_potential`. Imported, not restated.
- DER-125 (`PathDependentCost`): the same additive-versus-exact content on lists of moves
  under a step function (`additive_eq_edgeSum`). `additive_is_action` is its form on typed
  paths. Not imported.
- TFQ-0639 (`GuardedChainTransport`): `pairing_preserved` is the linear form of
  `pairing_invariant`, on integer vectors. Not imported.
- DER-330 (`ExchangeSignCharacter`): the sign as the one nontrivial character of the
  exchange. `sign_of_path` is the same sign read along a path. No theorem joins the two.
- DER-176 (`DyadicCharacterStabilization`): `pow_add` for a primitive root given as a
  hypothesis, and `no_integer_fourth_root`. `int_turn_is_sign` is a separate proof of the
  integer fact for every `n`.
- TFQ-0615 (`AmplitudeBridge`): a walk amplitude from the phase `(3 + 4i)/5`, which has no
  full turn. `pathPhase` covers that case too, since no turn is assumed outside
  `pow_mod` and `phase_of_action_mod`.

## Finite check

`cargo test --manifest-path code/rust/Cargo.toml --test spine_succession path_action`
runs six finite mirror tests and an input-validation regression. The Rust mirror
returns `None` for invalid paths or relabellings and for arithmetic outside its
bounded representation. Action uses checked `i128` partial sums. Phase costs
must fit in `u64`, and every intermediate phase product must fit its carrier.

| Test | Range | Count |
|---|---|---|
| `pairing_invariant_all_relations_and_maps` | all 512 step relations on 3 points, all 27 maps into the complete graph, 4 value tables, paths of at most 4 steps | `4 * 27 *` the number of paths, the latter recounted from matrix powers |
| `unmoved_value_changes_and_total_kept` | complete graph on 2 points, all 81 cost tables over 0..2, all 4 maps | 96 map-table pairs keep every total, 228 change one |
| `action_adds_and_is_fixed_by_its_steps` | all 81 tables, composable pairs of paths of at most 3 steps | 36450 pairs; control: the squared step count does not add |
| `action_tells_paths_apart` | the Lean fixture; potentials in -8..8 | none reproduces the cost |
| `phase_is_the_unit_phase_to_the_action` | integers with `-1`, `1`, `3`; Gaussian integers with `i` and `1 + 2i`; turns of 1/3 and 1/12 | 36450 pairs per carrier |
| `sign_and_the_integers` | all 81 tables, paths of at most 4 steps, `z` in -40..40, `n` in 1..12 | the integers with a turn are `-1` and `1` |
| `path_action_refuses_invalid_input_and_overflow` | invalid vertices and relabellings, action and phase bounds, large modular products | invalid inputs return `None` and large residues reduce exactly |

## Mutations

`code/rust/checks/checks_g09/tests/test_path_action_mutations.rs`: 16 one-place changes of
a statement or definition, each of which must fail to compile, with the unchanged file as
control. None removes a hypothesis by name.

## What this does not show

- No sum over paths: no amplitude, no interference, no composition law. That is the next slice.
- Actions are natural numbers in the phase statements. A signed action needs an inverse
  phase and is not stated.
- No root of one other than `-1` is constructed in Lean. The ring for larger `n` stays owed
  (OWE-49).
- No stationarity, no conserved count, no limit.
- Nothing says which cost is the right one, or that any cost is a physical action.
