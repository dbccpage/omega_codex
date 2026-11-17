# Certified guarded transition planner

## Result

For a declared finite state carrier, action table, non-negative action costs,
state invariant, and belief-game goal predicate, a proposed finite action word
has exactly two externally visible outcomes.

1. **Accepted receipt.** The receipt records the initial and final state, the
   action word, charged total, and budget. Replay establishes that every action
   was declared and supported at the current state, each successor was in the
   declared carrier and safe, the total did not exceed budget, and the final
   state satisfies the declared goal.
2. **Typed refusal.** Initial-invariant failure, unknown or unsupported action,
   exhausted budget, rejected successor, and unmet goal are distinguished. A
   refusal returns the original state. The preview is transactional, so a
   successful prefix cannot become an unrecorded partial mutation.

The word `goal` is intentionally model-relative. To use this as a belief-game
planner, take a state to be the finite belief state and supply the goal predicate
from the game. This package does not assert that a goal represents an external
world property, that a cost is complete, or that a supplied model includes every
possible transition.

## Composition

The package composes three already bounded ingredients rather than introducing a
new universal solver.

- [Guarded updates](../guarded_update_invariant/README.md) supplies safety
  preservation for a finite sequence of proposed transitions.
- [Finite-prefix budget](../finite_prefix_budget/README.md) supplies the local
  charge accounting principle.
- [State-changing intervention planning](../action_dependent_query_planning/README.md)
  supplies the finite state-changing and observation-sensitive planning setting.

The local Lean statement proves the generic guard and budget facts and the
accepted-or-original-state refusal boundary. The Rust module implements a finite
table instance and independently replays receipts. The scoped replay and its
axiom census are recorded in [results.json](results.json). It contains no
`sorryAx`; the budget lemma uses Lean's reported `propext` and `Quot.sound`, and
the two decision-boundary lemmas use `propext`.

## Scope boundary

This is the Omega Engine V1 execution boundary, not an optimality theorem. It
does not establish that the supplied word is least-cost, that all actions have
been enumerated, or that the state model is physically complete. Exact adaptive
optimality remains the separate DER-340-style finite belief-game result. The
Paper 012 shared-first-action trap remains a regression case for a planner that
chooses words rather than a single stationary observation.

## Anomalon port

The native port uses the existing finite belief-game solver. The caller
supplies a safety mask and a rational budget. The guard admits an action only
when all its possible successors are safe. A checked policy receipt exposes the
first action and exact worst-case cost. A typed refusal returns the initial
belief index. The solver and receipt checker operate on the declared model.

The Lean theorem `guarded_policy_reaches_goal` checks the corresponding
branching argument for natural costs. Selected Bellman rows supply positive
charges and a remaining allowance for each possible successor. Induction on
the allowance proves goal reachability within budget along every branch of the
selected policy. A finite rational cost table can use natural units after
multiplication by a common denominator.

The Paper 012 replay refused the joint belief before setup and verified both
singleton policies at cost two. All 39 traces and their summaries matched the
historical comparison. Anomalon records the tested source hashes and command
in `omega_engine/crates_rs/omega_wdp_action_host/experiments/paper_012_guarded_replay.json`.

## Replay

```text
lean +leanprover/lean4:v4.35.0 lean4/CertifiedGuardedTransitionPlanner.lean
cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test certified_guarded_transition_planner
```

The Lean source is [CertifiedGuardedTransitionPlanner.lean](../../../lean4/CertifiedGuardedTransitionPlanner.lean).
The native implementation is [certified_guarded_transition_planner.rs](../../../code/rust/src/certified_guarded_transition_planner.rs),
with [focused tests](../../../code/rust/tests/certified_guarded_transition_planner.rs).
