---
id: "DER-126"
code: "L57-PREFIX-THREADS-TWIN-QUOTIENT-ORBIT-PERIODICITY"
title: "Prefix Threads, Even Subsystem, Twin Quotient and Orbit Eventual Periodicity"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.PrefixThreads"
lean_file: "fm/lean/Math/WitnessedDifference/PrefixThreads.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_threads_verification.json"
parents:
  - "TFQ-0553"
  - "DER-67"
  - "DER-34"
  - "OWE-01"
  - "OWE-03"
children:
  - "DER-168"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_prefix_threads_mutations.rs"
ledger_rows:
  - "N23"
  - "N25"
  - "N26"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-126: Prefix Threads, Even Subsystem, Twin Quotient and Orbit Eventual Periodicity

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. No interval is identified and no topology is used.

A stage `Stage c n` is a word `Fin n -> Fin c`. The bond `bond n` forgets the last entry of a
word of length `n + 1`. A thread `Thread c` is a family of stages, one per length, each the bond
of the next. In plain English:

1. Threads are the same thing as infinite sequences `Nat -> Fin c`: `ofSeq` and `toSeq` are
   mutually inverse. A family that satisfies the bond only from scale 2 on is not a thread.
2. Looking only at even scales loses nothing: restriction to even scales is a bijection onto the
   even-scale threads.
3. The shift is not a function of the observed 2-prefix; a 3-prefix suffices.
4. A letter map `F : Fin c -> Fin c` lifts to threads, and lifting respects composition.
5. Twins. For a position `p` and a digit `a` with `a + 1 < c`, the two sequences
   `w_0 .. w_(p-1), a, c-1, c-1, ...` and `w_0 .. w_(p-1), a+1, 0, 0, ...` are distinct threads,
   related by the chosen relation `TwinRel`, equal in the quotient, in disjoint depth-`p+1`
   cylinders, and their base-`c` integer valuations differ by exactly 1 at every depth `p + 1 + k`.
6. Orbit periodicity. If `g` maps `[0, n)` into itself and `x < n` then there are `i`, `k` with
   `0 < k`, `i + k <= n` and `orbit g x (i + k + t) = orbit g x (i + t)` for all `t`.
   Task: find a repetition of an orbit. Comparison class: every `g` on `[0, n)` and `x < n`.
   Cost measure: `i + k`. The bound `n` is attained on the `n`-cycle.

## §2. Derivation

Threads and sequences. `entry_stable` (entries do not depend on the scale read), `toSeq_ofSeq`,
`ofSeq_toSeq`, `toSeq_injective`, `ofSeq_injective`. Negative fixture: `eventual_agrees` (the
family `eventualFam` over `Fin 2` satisfies the bond for `n >= 2`) and `eventual_not_compatible`
(it does not for all `n`).

Even subsystem. `eentry_stable`, `etoSeq_eofSeq`, `eofSeq_etoSeq`; `restrictEven_eq :
restrictEven t = eofSeq (toSeq t)`, `restrictEven_injective`, `restrictEven_surjective`.

Shift locality. `shift_not_local` (threads over `Fin 2`) and `shift_not_local_list` (lists): no
`phi` computes the shifted 2-prefix from the 2-prefix. `shift_local_on_three_prefix` and
`shift_local_on_three_prefix_thread`: a `phi` on 3-prefixes exists.

Pointwise step. `bond_stepStage` (the stage-level square), `toSeq_stepThread`,
`stepThread_eq_ofSeq : stepThread F t = ofSeq (fun i => F (toSeq t i))`, `stepThread_comp`.

Twins. Coordinates: `twinLo_below`, `twinHi_below`, `twinLo_at`, `twinHi_at`, `twinLo_above`,
`twinHi_above`. `twins_distinct_and_related`: agreement below `p`, difference at `p`, distinct
threads, `TwinRel`. `twin_collapse_cylinders_disjoint`: equal images under `toQuotient`, each in
its own cylinder `Cyl (p+1)`, and no thread in both. `unrelated_of_quotient_ne`: distinct quotient
points have unrelated representatives (one direction only). Valuation: with
`dval c s 0 = 0`, `dval c s (m+1) = c * dval c s m + s m`,

    dval_twin_diff : dval c twinHi (p+1+k) = dval c twinLo (p+1+k) + 1.

Fixtures: `twin_fixture_binary`, `dval_fixture_binary` (values 3 and 4 at depth 3 in base 2).

Orbits. `orbit_lt` (the orbit stays below `n`), `orbit_add_periodic` (one repetition propagates),
`orbit_eventually_periodic` (the collision among the first `n + 1` orbit points comes from
`ObserverResolution.pigeonhole_resolution_limit`, TFQ-0553). Attainment: `cyc_maps`, `cyc_orbit`,
`cycle_period_sum_ge` (every repetition on the `n`-cycle from 0 has `n <= i + k`),
`cycle_period_sum_eq` (for `0 < n` some repetition has `i + k = n`), `cycle_fixture_four`.
Negative fixture: `orbit_succ`, `succ_orbit_not_periodic` (the successor on all of `Nat` has no
repetition, so the hypothesis that `g` maps `[0, n)` into itself is needed).

## §3. Lean Correspondence

Module `WitnessedDifference.PrefixThreads` in `fm/lean/Math/WitnessedDifference/PrefixThreads.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_threads_verification.json`: 43 theorems, axiom tally Quot.sound, propext: 32; none: 10; propext: 1. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 43 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`entry_stable`, `toSeq_ofSeq`, `ofSeq_toSeq`, `toSeq_injective`, `ofSeq_injective`, `eventual_agrees`, `eventual_not_compatible`, `eentry_stable`, `etoSeq_eofSeq`, `eofSeq_etoSeq`, `restrictEven_eq`, `restrictEven_injective`, `restrictEven_surjective`, `shift_not_local`, `shift_not_local_list`, `shift_local_on_three_prefix`, `shift_local_on_three_prefix_thread`, `bond_stepStage`, `toSeq_stepThread`, `stepThread_eq_ofSeq`, `stepThread_comp`, `twinLo_below`, `twinHi_below`, `twinLo_at`, `twinHi_at`, `twinLo_above`, `twinHi_above`, `twins_distinct_and_related`, `twin_collapse_cylinders_disjoint`, `unrelated_of_quotient_ne`, `dval_twin_diff`, `twin_fixture_binary`, `dval_fixture_binary`, `orbit_lt`, `orbit_add_periodic`, `orbit_eventually_periodic`, `cyc_maps`, `cyc_orbit`, `cycle_period_sum_ge`, `cycle_period_sum_eq`, `cycle_fixture_four`, `orbit_succ`, `succ_orbit_not_periodic`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_prefix_threads_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `S5_additive_cost_target`.

Edges:

- from `TFQ-0553` (derives): Imports ObserverResolution: pigeonhole_resolution_limit gives the collision in the orbit.
- from `DER-67` (extends_to): Sits beside the dyadic towers and compatible projective families without importing them; adds the thread/sequence bijection, the twin quotient and the base-c valuation difference.
- from `DER-34` (extends_to): Sits beside the stabilization pigeonhole bound without importing it; adds the orbit eventual periodicity bound i + k <= n with attainment on the n-cycle.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): The bound i + k <= n is an upper bound on an additive count of orbit steps, with attainment on the n-cycle.
- to `DER-168` (derives): The finite computation instantiates 4 statements of this module at a stated bound and extends none of them beyond it.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/coherent_process_limits/lean/Limits.lean`, `Periodic.lean`,
`research/target_b_dynamics/lean/Limits.lean`, `Commute.lean`,
`research/twin_pricing/lean/TwinRelation.lean`, `QuotientTopology.lean`.

Differences recorded in the node: the quotient-distinctness statement is one direction only (the
legacy name said iff); the valuation is for every base; the stage-level square and
`toSeq_stepThread` are definitional helpers; the legacy 192-run census is replaced by the
`n`-cycle (the census itself is DER-168).

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: carrier `Fin c`; bonding as prefix
  restriction; `TwinRel` as a chosen equivalence closure; `Quotient` of that setoid; the base-`c`
  integer valuation; the hypothesis that `g` maps `[0, n)` into itself.
- The valuation is an integer at each finite depth. No real number, limit or interval point is
  constructed; "the twins are the same real" is not stated.
- No topology: cylinders are predicates. Every topological claim is OWE-10.
- OPEN/OWED (node): fork compatibility (needs the legacy `Control`), general cofinal restriction
  beyond even scales, the relation to the dyadic towers (DER-67 is beside this module, not imported).
- `i + k <= n` is an upper bound on the first repetition; the node's additive-cost admission
  (`S5_additive_cost_target`) covers reading it as a count of orbit steps.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
