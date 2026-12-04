# Computation wave: from the primitive difference to Boole, Shannon, Turing, P and NP

Date: 2026-11-11. Source folder: `atlas/archive/090_computation_complexity_pvnp/` (README.md, from_first_mark_to_quantum_computing.md,
computation_proofs.md, p_vs_np_and_eth_from_genesis.md, checks/complexity_checks.py) at omega_codex main
416cd75994001b7f4e0c30de1b728c6dbdd88215. Legacy Lean: TFQM (`dbccpage/theory_of_finite_quantum_mechanics`) at
fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d (`fm/lean/Studies/GenesisComputation.lean`, `GenesisCompTM.lean`, `GenesisCompUniv.lean`,
`Qc*.lean`, `AuthIncompleteness/*.lean`), Lean 4.35 with Mathlib; 19L57G1@217130a `Budgets.lean`. Every module here is a
core-only restatement in Lean 4.33 (no Mathlib, no `Classical.choice`, no `sorry`; axioms `propext` and `Quot.sound` only).

P versus NP is not settled here. Every P or NP statement in this wave is relative to a declared cost model. The Turing-machine
instance of its laws is owed (OWE-54), and so, separately, is the equivalence of the model classes with the standard P
and NP (OWE-62): instantiating the laws does not give the standard classes, since the degenerate `fnModel` satisfies
them with P = NP. The diagonal halting result (DER-188) is about a declared allowed class of deciders; reading it as
undecidability by computable deciders needs the bridge OWE-63. The open question itself is recorded as OWE-51.

## 1. Nodes

Ids DER-182..DER-194 and OWE-51..OWE-61 were assigned by `register_computation_nodes.py` from main c63603b with DER-173 (PR #40),
DER-174..DER-181 and OWE-47..OWE-50 (PR #42) reserved; PR #41 merged them. OWE-62 and OWE-63 come from the review
follow-up, applied as a delta on main 1144ada (the script reproduces the whole wave from 1ebe8c6 with DER-173 reserved). If main moves, re-run the scripts in this folder on the new
main (see section 6); the placeholders C00..C13 and O01..O11 stay fixed.

| Placeholder | Node | Module or kind | Theorems | Status |
|---|---|---|---|---|
| C00 | DER-182 | `Computation.Rewriting` (shared base: Step, Reach, contexts) | 5 | DERIVED |
| C01 | DER-183 | `Computation.BooleFromDifference` | 24 | DERIVED |
| C02 | DER-184 | `Computation.BinaryCoding` | 19 | DERIVED |
| C03 | DER-185 | `Computation.CircuitCounting` | 44 | DERIVED |
| C04 | DER-186 | `Computation.WordRewriting` | 91 | DERIVED |
| C05 | DER-187 | `Computation.TuringRewriting` | 62 | DERIVED |
| C06 | DER-188 | `Computation.DiagonalHalting` | 35 | DERIVED_CONDITIONALLY on OWE-55 |
| C07 | DER-189 | `Computation.AuthorizationBoundary` | 52 | DERIVED |
| C07 | DER-190 | `Computation.AuthorizationMachines` | 51 | DERIVED |
| C08 | DER-191 | `Computation.PolyTimeClasses` | 81 | DERIVED_CONDITIONALLY on OWE-54 |
| C09 | DER-192 | `Computation.TagColouring` (+ checks port) | 78 | DERIVED |
| C10 | DER-193 | `Computation.SignedSumCount` (+ checks port) | 60 | DERIVED |
| C13 | DER-194 | `Computation.FaultToleranceRecurrences` (QCV 2.1-2.5) | 68 | DERIVED |
| O01 | OWE-51 | P versus NP for the Turing cost model | - | OPEN |
| O02 | OWE-52 | Cook-Levin, Book-Otto | - | IMPORTED |
| O03 | OWE-53 | Karp: colouring, MAX-CUT; ETH conditional recorded, not used | - | IMPORTED |
| O04 | OWE-54 | TM0 cost semantics, pairing, projection and guard costs satisfy the cost-model laws | - | OWED |
| O05 | OWE-55 | fixed interpreter machine in the rewriting model | - | OWED |
| O06 | OWE-56 | unbounded fresh-mark supply, for operational realization claims only | - | host admission |
| O07 | OWE-57 | TM0 output form of the interpreter | - | OPEN |
| O08 | OWE-58 | Phi1 coefficient dichotomy | - | OWED, conjecture |
| O09 | OWE-59 | Shannon entropy and coding theorems (real host, reuses OWE-46's admission) | - | OWED |
| O10 | OWE-60 | uniform quantum circuits and BQP | - | OWED |
| O11 | OWE-61 | QCV 2.6-2.7: trace-distance and Bloch decay (complex host) | - | OWED |
| O12 | OWE-62 | InP(M_TM) iff standard P, NP(M_TM, pair) iff standard NP | - | OWED |
| O13 | OWE-63 | the allowed class is the computable predicates, premises discharged for the interpreter | - | OWED |

670 new theorems; the checks port `scripts/check_complexity_small_instances.py` (six atlas checks with fixed seeds and
three refusal controls) is a python check of DER-192 and DER-193. Derivation papers: `dag/derivations/29_computation/`,
one per DERIVED node, each claim labelled DERIVED, CONDITIONAL, IMPORTED, OPEN or READING.

## 2. Route

primitive difference (DER-01) -> Boole: the two-slot carrier is Bool with not; the difference alone gives only affine
functions, and/or/constants only monotone ones; with an admitted NAND, Shannon expansion and NAND completeness with size
at most 10 2^n - 7 (DER-183) -> binary coding: an injective fixed-width code of N letters exists iff N <= 2^w (DER-184)
-> Shannon counting: fewer NAND circuits than truth tables leaves a function without a small circuit (DER-185) -> words
and rewriting (DER-182, DER-186) -> Turing machines by rewriting, halting as irreducible reach (DER-187) -> the
diagonal halting obstruction for declared program systems, conditional on a fixed interpreter (DER-188, OWE-55) ->
authorization boundary and machines (DER-189, DER-190) -> P and NP over a declared cost model (DER-191, OWE-54, OWE-51)
-> tags and colourings, max cut, signed sums as model counts (DER-192, DER-193; NP-hardness imported, OWE-52, OWE-53)
-> fault-tolerance recurrences (DER-194; OWE-61 for the complex part).

## 3. Reviews

Every slice had an independent adversarial review. The compact ledger is `REVIEW_LEDGER.md` in this folder. Verdicts before
rework: VERIFIED for C03, C05, C10, C07 (Lean content); PLAUSIBLE for C01, C02, C04, C06, C08, C09, C11, C13. No slice was
refuted. Main findings and what changed:

- C06: the first headline assumed a premise classically equivalent to its conclusion. Reworked to the `Realises`
  admission of DER-108 plus closure under negation or the flipped diagonal; a second review confirmed the premise is
  strictly stronger than the conclusion and that the owed O05 bundle contains no undecidability statement. Each part of
  O05 is shown needed by a fixture.
- C08: `PvsNP` renamed `PEqualsNP` (NP within P in the model); it holds in the degenerate `fnModel`, which the docstring
  says. Pairing laws split so each theorem takes only what it uses; the branching theorem renamed
  `choice_replay_iff_branching_reach` and scoped to an abstract step system.
- C13: the bounded-overhead theorem was weaker than the legacy (natural bound only); now restated with a rational bound;
  unreported restatements listed.
- C04: the verdict no longer returns `unreachable` for a start longer than the bound, which removes a hypothesis the
  redesign had introduced; upstream nodes corrected.
- C07: by-definition results labelled; provenance of the legacy `Core.lean` corrected; mutations rewritten to fail on
  content.
- C09, C10: countermodels added for every hypothesis the review found unshown; `degree` is syntactic degree.

### PR #41 review

Jeremy's adversarial review asked for six changes; all are made:

- OWE-54 is now an explicit list of obligations (machine cost semantics; pairing, projection and guard costs), and
  the class equivalence in both directions is the separate owed node OWE-62.
- OWE-63 owes the bridge from the allowed class of DER-188 to the computable predicates. DER-188's statement says it
  may not be promoted to unconditional undecidability; `bool_fixed_interpreter_fixture` shows the gap.
- Receipts now bind the whole transitive Lean import closure (`import_closure`, SHA-256 per file). The checker hashes
  the source and closure before the build and refuses if either changed after it; the validator checks every digest.
  `tests/test_lean_receipts.py::ImportClosureTests` edits a transitive import and requires the receipt to fail.
- OWE-56 (fresh-mark supply) attaches only to operational realization claims. The carried theorems work over Lean's
  List and do not use it.
- The review ledger is `REVIEW_LEDGER.md`.
- The mutation campaign is a separate CI job (`computation-mutations`, on manual dispatch and pushes to main). Each
  mutant has a timeout (`OMEGA_MUTATION_TIMEOUT`, default 600 s); a timeout is reported INCONCLUSIVE and fails the run.
  It does not count as a kill.

## 4. Not carried (NONCLAIM ledger)

- The reported 2026 refutation of the Exponential Time Hypothesis and Conditional 5.2 (p_vs_np_and_eth_from_genesis.md
  section 5.2, 5.4): unchecked report, not a premise of any node.
- Readings: the certificate as an exogenous payment (section 2.2), presentation family versus intrinsic (section 6), the
  sign problem as the passage from Z to Z/2 (section 4.4). Interpretations, no theorem.
- Computational irreducibility (section 7): no theorem; the time hierarchy and Blum speedup are cited only.
- Section 4.1 (three places the sign appears) is carried by the existing sign nodes (DER-155 and its neighbours) and the
  `check_sn_characters` port, not by a new node.

## 5. Atlas coverage (for the deletion question)

| Atlas file and section | Carried by |
|---|---|
| computation_proofs.md 1.0-1.5, 1.10 | DER-182, DER-186; supply for realised machines as OWE-56 |
| computation_proofs.md 1.6 | DER-187 |
| computation_proofs.md 1.7 | OWE-55 (fixed interpreter), OWE-57 (output form) |
| computation_proofs.md 1.8 | DER-188 (conditional on OWE-55; computable reading owed as OWE-63) |
| computation_proofs.md 1.9 | DER-184 |
| computation_proofs.md 2.1-2.5 | DER-194 |
| computation_proofs.md 2.6-2.7 | OWE-61 |
| computation_proofs.md 3.0-3.5 | DER-189, DER-190; transport 3.1 in DER-188 |
| from_first_mark_to_quantum_computing.md 1-2 | DER-183, DER-184, DER-187, OWE-54, OWE-56 |
| from_first_mark_to_quantum_computing.md 3-4 | DER-191, OWE-51, OWE-52, OWE-62 |
| from_first_mark_to_quantum_computing.md 5-6 | DER-183 (reversible embedding), OWE-60 |
| p_vs_np_and_eth_from_genesis.md 1-2 | DER-187, DER-188, DER-191; readings in section 4 above |
| p_vs_np_and_eth_from_genesis.md 3 | DER-192, OWE-53 |
| p_vs_np_and_eth_from_genesis.md 4.2-4.3 | DER-192, OWE-58 |
| p_vs_np_and_eth_from_genesis.md 5.3 | DER-193 |
| p_vs_np_and_eth_from_genesis.md 4.1, 4.4, 5.1-5.2, 5.4, 6-8 | NONCLAIM ledger above |
| checks/complexity_checks.py | scripts/check_complexity_small_instances.py (DER-192, DER-193) |
| README.md | this report |

Nothing is deleted in this wave. Deleting the folder needs Jeremy's agreement after merge.

## 6. Reproducing and renumbering

From a clean checkout of main with the slice directory at hand:

    python3 research/integration/computation_2026-11-11/register_computation_nodes.py --repo . --slices <slices> --reserve <ids held by open PRs>
    python3 research/integration/computation_2026-11-11/generate_computation_papers.py --repo .
    python3 scripts/generate_tripartite_correspondence_audit.py && python3 scripts/generate_test_gap_catalog.py
    (restore CRLF on dag/tripartite_correspondence_audit.md and both dag/test_gap_catalog.* files)
    python3 research/integration/computation_2026-11-11/update_count_literals.py . '<old counts JSON>'

The committed copies of the slices are the files under `lean4/Computation/` and `tests/`; `manifest.json` holds every
node text and edge, and `ids.json` the placeholder-to-id map of this run.
