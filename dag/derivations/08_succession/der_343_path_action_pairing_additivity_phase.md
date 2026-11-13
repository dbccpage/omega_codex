---
id: "DER-343"
code: "ACT-PATH-ACTION-PAIRING-ADDITIVITY-PHASE"
title: "Action on Finite Paths: the Pairing of a Per-Step Value with a Path Is Kept by Relabelling; Every Additive Value on Paths Is the Sum of a Per-Step Cost; the Phase of a Path Is the Unit Phase to the Power of Its Action, and over the Integers the Only Phase with a Full Turn Is the Sign"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PathAction"
lean_file: "lean4/WitnessedDifference/PathAction.lean"
receipt: "docs/wdp_path_action_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "TFQ-0550"
  - "TFQ-0551"
children:
  - "OWE-49"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_path_action_mutations.rs"
  - "code/rust/tests/spine/succession.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-343: Action on Finite Paths: the Pairing of a Per-Step Value with a Path Is Kept by Relabelling; Every Additive Value on Paths Is the Sum of a Per-Step Cost; the Phase of a Path Is the Unit Phase to the Power of Its Action, and over the Integers the Only Phase with a Full Turn Is the Sign

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), SUPPLIED (an input of the statement), READING (an interpretation that no theorem states), OPEN (no answer is claimed).

Layer: formal distinctions on declared finite paths. None is an operational specification or a performed witnessing, and none is a statement about a physical system, an integral, a limit or an equation of motion.

**Declared presentation.** The path type is that of TFQ-0550: for a step relation `N` on configurations, `FinitePath N a b` is a typed list of steps from `a` to `b`, `append` joins two paths, and `duration w p` sums a per-step value `w` along `p`. This node adds:

    Relabel N M   a map `on` of configurations with `step : N a b → M (on a) (on b)`
    push r p      the path p sent forward along r
    pull r w      the per-step value w brought back along r
    action        duration, read as cost
    Additive F    F (nil a) = 0 and F (append p q) = F p + F q
    stepCost F    the value of F on one-step paths
    PhaseCarrier  one, mul, with associativity and the two unit laws
    pow z n       z multiplied n times
    pathPhase     the product of pow z (cost s) over the steps s of a path.

SUPPLIED: the step relation, the per-step cost, the phase carrier and the unit phase `z`.

**What is derived.**

1. Pairing. `duration w (push r p) = duration (pull r w) p` for values in any additive monoid. Pushing respects concatenation. The pullback of the difference of `f` is the difference of `f ∘ on`, and one step paired with the difference of `f` is `f b − f a`. If a relabelling of one step relation keeps every per-step value, it keeps every path total. Control: with the flip on two points and a value that is 1 on one orientation only, the unmoved value gives a different number.
2. Action. `action` adds under concatenation. Every `Additive F` equals the action of `stepCost F`, and two additive values with the same step costs are equal. Control: one cost gives two paths with the same ends the actions 1 and 2, and it is the difference of no function `Bool → Int`.
3. Phase (costs in `Nat`). `pathPhase C z cost p = C.pow z (action cost p)`, and concatenation goes to the product. If `C.pow z n = C.one`, then `C.pow z s = C.pow z (s % n)`, so two paths whose actions agree modulo `n` have the same phase. A relabelling that keeps every cost keeps every phase.
4. The sign. Over the integers with `z = −1` the phase of a path is `1` when its action is even and `−1` when it is odd. An integer `z` with `pow z n = 1` for some `n > 0` is `1` or `−1`. Control: the phase does not give back the action.

No minimum is stated in this node.

## §2. Derivation

Step 1 (pairing). `push_append` and `pairing_invariant` are inductions on the path; the cons case of the second is the definition of `pull`. `pull_difference` holds by unfolding. `one_step` is the right unit law of the monoid; `difference_on_step` is `duration_potential` of TFQ-0551 on a one-step path. `total_kept` rewrites with `pairing_invariant` and replaces `pull r w` by `w` step by step, using the premise. `unmoved_value_changes` and `moved_value_agrees` are decided on the fixture `Any`, `flip`, `lop`, `up`.

Step 2 (action). `action_append` is `duration_append` of TFQ-0550. For `additive_is_action`, a path `cons s t` is `append (cons s nil) t`, so the join law gives `F (cons s t) = F (cons s nil) + F t`, and the induction hypothesis rewrites `F t`. `action_additive` is the converse. `additive_unique` compares the two actions step by step. `action_tells_paths_apart` is decided; `lop_not_a_difference` reads the two orientations of the fixture cost and finds `1 = f true − f false` and `0 = f false − f true` together, which no integers satisfy.

Step 3 (phase). `pow_add` is an induction using associativity and the left unit law. `pow_mul_turn`: `pow z (n * k) = one` when `pow z n = one`. `pow_mod` writes `s = n * (s / n) + s % n`. `pathPhase_eq_pow_action` is an induction on the path using `pow_add`; `pathPhase_append` and `phase_of_action_mod` follow from it with `action_append` and `pow_mod`; `phase_kept` follows from `total_kept`.

Step 4 (the sign). `sign_turn` is decided; `sign_even` is `pow_mul_turn`; `sign_odd` adds one factor. `sign_of_path` splits the action as `2k` or `2k + 1`. `int_turn_is_sign`: from `z * pow z k = 1` the absolute value of `z` divides 1.

**Rust verification.** `cargo test --manifest-path code/rust/Cargo.toml --test spine_succession path_action` runs six finite mirror tests with checked integers. The finite cases include `pairing_invariant` on all 512 step relations on three points with all 27 maps and four value tables; `total_kept` and its failure on all 81 cost tables over 0..2 on two points with all four maps (96 pairs keep every total, 228 change one); additivity on 36450 composable pairs; the phase identities on eight carrier and unit-phase choices, among them the Gaussian integers with `i`; the parity sign; and the integers `z` in −40..40 with a turn at some `n` in 1..12, which are `−1` and `1`. A separate regression covers invalid paths, invalid relabellings, overflow, and large modular products.

## §3. Lean Correspondence

Module `WitnessedDifference.PathAction` in `lean4/WitnessedDifference/PathAction.lean`, receipt `docs/wdp_path_action_verification.json`: 29 theorems on `leanprover/lean4:v4.33.0`, with dependencies within `propext` and `Quot.sound`. The module imports `WitnessedDifference.Succession` only.

All 29 theorems of the receipt are bound to this node:

- `push_append`
- `pairing_invariant`
- `pull_difference`
- `one_step`
- `difference_on_step`
- `total_kept`
- `unmoved_value_changes`
- `moved_value_agrees`
- `action_nil`
- `action_append`
- `additive_is_action`
- `action_additive`
- `additive_unique`
- `action_tells_paths_apart`
- `lop_not_a_difference`
- `pow_add`
- `one_pow`
- `pow_mul_turn`
- `pow_mod`
- `pathPhase_eq_pow_action`
- `pathPhase_append`
- `phase_of_action_mod`
- `phase_kept`
- `sign_turn`
- `sign_even`
- `sign_odd`
- `sign_of_path`
- `int_turn_is_sign`
- `phase_forgets_action`

The four names `pow_add`, `one_pow`, `pow_mul_turn`, `pow_mod` are declared inside `namespace PhaseCarrier`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic (S0_lean_core_host).
- from `OWE-03` (requires_admission): the per-step cost and its additive target are inputs of every statement about action (S5_additive_cost_target).
- from `TFQ-0550` (derives): `FinitePath`, `append`, `duration` and `duration_append` are imported.
- from `TFQ-0551` (derives): `potentialWeight` and `duration_potential` are imported.
- to `OWE-49` (motivates_bridge; OWED): over the integers the only phase with a full turn is the sign; a carrier with a primitive root for larger `n` is owed there.

Compared and not imported: DER-125 (`additive_eq_edgeSum` on lists of moves), TFQ-0639 (`pairing_preserved` on integer vectors), DER-330 (the sign as the nontrivial character of the exchange), DER-176 (`pow_add` for a supplied primitive root, `no_integer_fourth_root`), TFQ-0615 (a walk amplitude from a phase with no full turn).

## §5. Source Provenance and Differences from the Source

New statements for the first three slices of the study "where action first appears" of 2026-11-13. Nothing is copied from a legacy repository. The working picture that the study tests (configurations and paths, a difference paired with a step, action as an additive count, phase as a power of a root of one) was Supplied as the study's brief; no outside text is quoted in this node, and no statement here is attributed to an outside source.

Named modelling inputs (not Lean axioms): the step relation, the per-step cost, the phase carrier, the unit phase, and the fixture `Any`, `flip`, `lop`, `up`, `round`.

## §6. Limits and What Is Not Claimed

- No sum over paths is formed, so nothing is said about amplitudes, interference or a composition law.
- In the phase statements the cost is a natural number. A signed action needs an inverse of the unit phase and is not stated.
- No root of one other than `−1` is constructed in Lean; the Gaussian carrier appears in the Rust mirror only.
- `total_kept` and `phase_kept` are invariance statements. No conserved count and no stationarity condition is stated.
- "Covariant" and "contravariant" mean pullback of values and pushforward of paths. No metric, dual space or momentum is declared.
- Not claimed: that any cost is a physical action, that `n` is a physical constant, or any limit.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
