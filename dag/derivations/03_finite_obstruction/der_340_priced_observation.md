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
rust_oracle_gap: "OBL-04 is closed for the declared finite scope by Anomalon's external comparison. The local Rust targets check Lean artifacts."
test_tiers:
  unit: "code/rust/checks/checks_g09/tests/priced_observation_digests.rs"
  integration: "code/rust/checks/checks_g09/tests/priced_observation_digests.rs"
  e2e: "code/rust/checks/checks_g09/tests/priced_observation_digests.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-340: Finite priced observation

- **Statement** Over finite state space `Fin n` and instrument shelf `Fin k` with free report and deterministic paid measurements, a fixed suite solves the question iff it hits the separating set of every equal-report, different-answer pair (`sufficient_iff_hits`, `fixedOpt_spec`). Report-first adaptive Bellman value `V` characterizes worst-case finite decision-tree cost (`V_bellman`, `optimalTree_spec`, `adaptiveOpt_spec`), satisfies `adaptiveOpt <= fixedOpt`, and both optima are finite iff no pair remains unseparated by the full shelf (`feasibility_iff`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S2_symmetric_closure` (`OWE-01`, `OWE-03`), with decidable equality on reports, answers, and outcomes, natural price numerators (`same_rational_prices` under positive denominator rescaling), and deterministic state-independent reads. Task: exact question decoding inside each report fiber; comparison class: non-adaptive instrument subsets (`fixedOpt`) and deterministic adaptive read trees including repeated reads (`adaptiveOpt`); cost measure: total suite price vs worst-case path price (`V` / `fixedOpt` = `7` vs `4` on the 4-state witness, infinite on unresolved pairs).

- **Discharges / Extends** Formalizes the finite priced-observation model (`99` checked Lean theorems) together with external OBL-04 correspondence (`376,306` exact comparisons) and mutation tests; feeds `DER-339`.

- **Counterexamples / Excluded Scope** Whenever two states share the free report, differ in target answer, and agree on every instrument in `Fin k`, both `fixedOpt` and `adaptiveOpt` equal `inf` (`feasibility_iff`; submitted negative fixture). Approximate decoding, report monotonicity, and arbitrary LP/packing relaxations stay outside the claim.

- **Lean / Rust / Receipt Pointers** [PricedObservation Lean](../../../fm/lean/Math/InformationTheory/PricedObservation.lean) · [Lean receipt](lean_receipts/priced_observation_verification.json) · [Digest test](../../../code/rust/checks/checks_g09/tests/priced_observation_digests.rs) · [Mutation tests](../../../code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs) · [Primitive check CLI](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs)

countermodel: The submitted infeasible fixture exhibits two states `s1 != s2` with equal free reports, distinct target answers, and identical values across all shelf instruments, yielding no hitting suite (`feasibility_iff`) and infinite fixed/adaptive optimum (`V_eq_inf_iff`).

obstructs: No finite fixed suite or adaptive read tree can decode a target question when an equal-report pair agrees across the entire available instrument shelf.

## §1. Mathematical Statement

The historical `atlas/atlas_claim_ledger.md#der-340` claim
corresponds to `DER-340` in the [DAG JSON](../../derivation_dag.json).
This derivation registers the exact finite part of GEN-WDP-47, §14.6 of the
historical WDP archive (`atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md`)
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

The [Lean source](../../../fm/lean/Math/InformationTheory/PricedObservation.lean) and its
[source-bound receipt](lean_receipts/priced_observation_verification.json)
cover 99 theorems. The receipt records 17 with no axioms, 29 using only
`propext`, and 53 using `propext` and `Quot.sound`. DER-339 uses this
generic decision-tree model via its repair-correctness equivalence.

## §3. Computational Complexity / Mechanics

- `checks_g02` [`check_primitive_difference`](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs)
  verifies the source binding and theorem axiom inventory for the module.
- `checks_g09` `priced_observation_digests` binary (`code/rust/checks/checks_g09/src/bin/priced_observation_digests.rs` historical path)
  uses the digest implementation (`code/rust/checks/checks_g09/src/priced_observation_digests.rs` historical path)
  to recompute the [statement digest table](der_340/evidence/priced_observation_statement_digests.json)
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

These Rust targets verify the Lean artifacts. The registered mathematical
claim covers exact decoding with the declared instruments and costs. Report
monotonicity, LP and packing bounds, and approximate decoding remain outside
the registered claim.

### External OBL-04 execution record

The [record archived in PR #97](der_340/evidence/anomalon/observation_cost_pilot.obl04_record.json) is a byte-for-byte copy of
Anomalon's [original execution record](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/evidence/observation_cost_pilot.obl04_record.json)
at commit `063b897e8bd41368c808b0ea7af3033c87079144`. The Git blob is
`68208a43374f4b8aaf5dc14ce17734a5529f4580`. The SHA-256 is
`16979282d63afafc3a6cb8297029c2415be8e6959a0a81ecbaaebfb5854b4778`.
The run binds Codex commit `0f545f28ccdea87e610730303d3cd711d9c8a3c7`.
The bound [Lean source](../../../fm/lean/Math/InformationTheory/PricedObservation.lean) and
[statement digest table](der_340/evidence/priced_observation_statement_digests.json)
match their SHA-256 values in the archived record.

The [correspondence producer](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/crates_rs/omega_wdp/src/bin/obl04_correspondence.rs)
uses the executed Lean evaluator and independently enumerates the inputs to
the [Rust solver](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/crates_rs/omega_wdp/src/observation_cost.rs).
The [evidence specification](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_spec.json#L89)
records its command, toolchain, pinned inputs and output path. The
[evidence manifest](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json#L137)
binds the record in Anomalon.

| Family | Compared instances | Coverage |
| --- | ---: | --- |
| F | 368,464 | Up to three states and three instruments, binary outcomes, integer prices 1–3 and all report and answer equality patterns |
| H | 7,839 | Up to two states and three instruments, with prices 1/2, 1 and 3/2 |
| W, Fano | 1 | Fixed suites only |
| W, four-state | 1 | Fixed and adaptive tables |
| W, submitted infeasible | 1 | Fixed and adaptive tables, unresolved-pair witness |

The record reports 376,306 comparisons, zero disagreements and no extra Lean
output rows. It records fixed-suite and infeasibility checks, adaptive rows
where evaluated, and Rust verifier acceptance of certificates built from the
Lean rows.

The pinned Anomalon report records four failed solver mutations inside F.
Changing the tie-break caused 153,938 disagreements, replacing max by min
at the worst child caused 139,322, replacing max by min at the global
value caused 158,143, and an off-by-one in unresolved pairs caused
134,305. The restored solver passed with zero disagreements.
[Pinned Anomalon mutation report](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/crates_rs/omega_contracts/evidence/obl04_correspondence.md#mutations-each-inside-f-each-failed-by-name-and-passed-when-reverted)

The execution record and mutation results discharge OBL-04 for the declared
families and witnesses. The Fano witness covers fixed suites only. Agreement
outside those cases and rejection of arbitrary incorrect certificates remain
open. The local Rust evidence classification describes the Codex artifact checks.

## §4. Falsification Criteria / Negative Controls

The submitted negative fixture contains an unresolved pair under the full
shelf and has infinite fixed and adaptive cost. The Rust mutation suite
checks rejection of specified changes to the Lean statements and decision
logic.
