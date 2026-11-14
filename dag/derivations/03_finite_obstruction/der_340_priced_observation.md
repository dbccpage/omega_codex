---
id: "DER-340"
code: "WDP-FINITE-PRICED-OBSERVATION"
status: "DERIVED"
parents:
  - OWE-01
  - OWE-03
children:
  - DER-339
lean_module: "PricedObservation"
lean_theorems:
  - "sufficient_iff_hits"
  - "fixedOpt_spec"
  - "V_bellman"
  - "optimalTree_spec"
  - "adaptiveOpt_spec"
  - "feasibility_iff"
  - "same_rational_prices"
rust_oracle: "NONE_YET"
rust_oracle_gap: "OBL-04 remains open for independent comparison over the declared family; the Rust targets check Lean artifacts."
test_tiers:
  unit: "code/rust/checks/checks_g09/tests/priced_observation_digests.rs"
  integration: "code/rust/checks/checks_g09/tests/priced_observation_digests.rs"
  e2e: "code/rust/checks/checks_g09/tests/priced_observation_digests.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-340 · Finite priced observation

## §1. Mathematical Statement

The [Atlas claim](../../../atlas/atlas_claim_ledger.md#der-340)
corresponds to `DER-340` in the [DAG JSON](../../derivation_dag.json).
This derivation registers the exact finite part of GEN-WDP-47, §14.6 of the
[archived WDP text](../../../atlas/archive/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md)
at Omega Codex revision `23625844698e11754968b147eaed837790862152`. The
[original OBL-03 report](der_340/evidence/priced_observation.md) gives the
source-to-theorem correspondence, including the historical scope decisions.

States are `Fin n`, instruments are `Fin k`, and equality on report, answer,
and measurement labels is decidable. The supplied report is free and each
deterministic measurement returns a label at the same state on every read.
Prices are natural numerators in one unit. The rational interpretation
assumes a positive common denominator. Fixed suites pay once per member.
Adaptive strategies pay for each read and take the maximum path price over
all initial states. A sufficient suite hits every separating set for an
equal-report, different-answer pair. The report-first adaptive optimum is
the maximum of the Bellman optima over the report fibers and is at most the
fixed-suite optimum. Both optima are finite exactly when the full shelf
separates every such pair.

## §2. Formal Proof Correspondence

1. A suite works precisely when equal reports and equal suite outcomes force
   equal answers. Equivalently it hits the separating set of each equal-report,
   different-answer pair. `sufficient_iff_hits` gives the equivalence.
   Enumerating subsets yields `fixedOpt_spec` and `fixedOpt_eq_inf_iff`.
2. Within one report fiber, a constant-answer list costs zero. Otherwise a
   splitting read gives smaller outcome lists. Minimize the read price plus
   the maximum branch cost, with infinity when there is no feasible option.
   `branch_shorter`, `Vf_stable`, `V_bellman`, and `bellman_unique` justify
   this recursion.
3. `V_le_wc` bounds every correct finite tree, including trees with
   repeated or non-splitting reads. `optimalTree_spec` attains finite
   values by selecting a minimizing read and recursing. `V_eq_inf_iff`
   characterizes infeasible fibers. `adaptiveOpt_spec` and
   `optimalStrategy_spec` combine the fibers. A fixed suite can be executed
   as a tree, giving `adaptiveOpt_le_fixedOpt`.
4. `feasibility_iff` equates fixed and adaptive feasibility with absence
   of a pair left unresolved by the entire shelf. `same_rational_prices`
   uses positive rescaling to relate equivalent rational price presentations.
   The named Lean fixtures give fixed and adaptive costs 7 and 4 on the
   four-state example, fixed cost 3 on the integer Fano example, and
   infeasibility on the submitted negative example.

The [Lean source](../../../lean4/PricedObservation.lean) and its
[source-bound receipt](../../../dag/derivations/03_finite_obstruction/lean_receipts/priced_observation_verification.json)
cover 99 theorems. The receipt records 17 with no axioms, 29 using only
`propext`, and 53 using `propext` and `Quot.sound`. DER-339 uses this
generic decision-tree model via its repair-correctness equivalence.

## §3. Computational Complexity / Mechanics

- `checks_g02` [`check_primitive_difference`](../../../code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs)
  verifies the source binding and theorem axiom inventory for the module.
- `checks_g09` [`priced_observation_digests` binary](../../../code/rust/checks/checks_g09/src/bin/priced_observation_digests.rs)
  uses the [digest implementation](../../../code/rust/checks/checks_g09/src/priced_observation_digests.rs)
  to recompute the [statement digest table](../../../docs/priced_observation_statement_digests.json)
  from Lean. The [same-named test target](../../../code/rust/checks/checks_g09/tests/priced_observation_digests.rs)
  verifies the table covers the source declarations.
- `checks_g09` [`test_priced_observation_mutations`](../../../code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs)
  checks the original with regression fixtures and rejects specified changes
  to its Lean statements and decision logic. The frontmatter lists the digest
coverage test for the audit tiers that reference the stored declaration table.
The live digest binary separately checks the full path from Lean to that table.

```powershell
lake build PricedObservation
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module PricedObservation --verify-receipt
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --bin priced_observation_digests -- --check
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test priced_observation_digests --test test_priced_observation_mutations
```

These Rust targets verify the Lean artifacts. The independent OBL-04 family
comparison, report monotonicity, LP and packing bounds, and approximate
decoding remain outside the registered claim.

## §4. Falsification Criteria / Negative Controls

The submitted negative fixture contains an unresolved pair under the full
shelf and has infinite fixed and adaptive cost. The Rust mutation suite
checks rejection of specified changes to the Lean statements and decision
logic.
