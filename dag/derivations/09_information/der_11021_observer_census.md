# DER-11021. Observer census on small carriers, and six observers on three-node graphs

Discharges OWE-3634. A finite census in Lean and Rust; the statement for every carrier is DER-158.

## §1. What is checked

Two legacy Python scripts recorded their outputs as JSON. The scripts are not carried. Their
recorded outputs are in this repository:

- `dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/obs_factor_output.json`
- `dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/architectures_output.json`

`code/rust/checks/checks_g07/tests/test_observer_census.rs` (5 tests) recomputes every number in
both files with the kernel-join functions of `code/rust/src/presentation/observers/kernels.rs`,
the Rust mirror of DER-158, and compares field by field. Every field agrees.

`fm/lean/Math/WitnessedDifference/ObserverCensus.lean` (core only, no imports, axioms within propext,
9 theorems, each closed by `decide`) carries the census table of §2 and the equivalence on every
listed pair:

| Theorem | Content |
| --- | --- |
| `parts4_distinct_kernels` | the fifteen listed partitions of four points have fifteen different kernels |
| `census2`, `census3`, `census4` | the five numbers of each row of the table in §2 |
| `iff2`, `iff3`, `iff4` | on every listed pair, a non-constant common invariant is listed exactly when the join is not total |
| `example_no_common`, `example_joint_injective` | the recorded example on three points, classes `{0,1}\|{2}` and `{0,2}\|{1}` |

`code/rust/checks/checks_g09/tests/test_observer_census_mutations.rs` holds seven statement
mutations of the Lean module that fail to compile. The extra-readout counts and everything in §3
are Rust only.

## §2. Census on carriers of size 2, 3 and 4

An observer matters only through its kernel, so the census runs over set partitions. For every
ordered pair of partitions the test checks:

- kernel inclusion against the existence of a map between the images;
- the existence of a non-constant common invariant, by search over every partition, against the
  join of the two kernels not being total (Lean `nonconstant_common_iff_join_not_total` in
  `WitnessedDifference.KernelJoin`).

| Carrier size | Partitions | Pairs, both non-constant | With only constant common invariants | Neither determines the other | Of those, the pair read together is injective |
| --- | --- | --- | --- | --- | --- |
| 2 | 2 | 1 | 0 | 0 | 0 |
| 3 | 5 | 16 | 6 | 6 | 6 |
| 4 | 15 | 196 | 90 | 120 | 84 |

Least number of extra two-valued readouts that, read with the first observer, determine the
second: on size 3, none for 7 pairs and one for 9; on size 4, none for 45 pairs, one for 135 and
two for 16.

## §3. Observers on the eight graphs on three labelled nodes

Five supplied state observers: edge count with node count (A), the unlabelled graph (B), a coarse
class "at least two edges" (D), the presence of the labelled edge `(0,1)` (E), and edge parity
(A2). One supplied change observer (C) reads, for an ordered pair of different graphs, the number
of edges on which they differ.

- Block counts: A 4, B 4, D 2, E 2, A2 2.
- A and B have the same kernel on three nodes. Each determines D and A2.
- E is determined by none of the other four and determines none of them. With each of the other
  four it shares only constant invariants.
- D and A2 are each non-constant and share only constant invariants.
- C takes 3 values on the 56 changes. It determines the parity of the change in edge count and
  does not determine its sign.

All 20 ordered pairs of state observers are compared with the recorded output for kernel order
and for the number of join classes.

## §4. What is not carried

- **A statement for larger carriers.** The census is finite. DER-158 carries the equivalence for
  every carrier.
- **Any reading of the six observers.** They are supplied tables on a supplied world of eight
  graphs. The legacy script calls them architectures; nothing is said here about any system
  that is not one of these tables.
- **The legacy entry `mirror_underdetermination`.** It counts partitions and nothing else, since
  the table it names does not depend on the assignment. The test recomputes the count only.
- **A minimum.** No lower bound is stated. The extra-readout counts are least values found by
  search on carriers of size at most 4: task, determine the second observer from the first and
  the extra readouts; comparison class, every family of two-valued readouts on the carrier; cost
  measure, the number of readouts.

## §5. Provenance

Legacy source: CW at `eb1089653539be9ea14c7c86426487ab1cfceb72`,
`atlas/archive/007_mathematics_without_a_human_container/code/obs_factor.py` and
`code/architectures.py`. Registered as OWE-3634 by the claim intake of 2026-11-16, which listed
the scripts under their earlier path `papers/007_mathematics_without_a_human_container/code/`.
The Rust check is new; no legacy code is copied.

Admissions: `S0_lean_core_host`.
