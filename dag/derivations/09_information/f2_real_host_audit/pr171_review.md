# PR #171 review

Reviewed head: `d787b55dd37557d5537956dbb223f9d5e0c90521`.
Base: `ca22edd199c39ca67c115de2c6784e44e8b9b8ec`.
Review and checks performed by the implementation agent; this is not an
independent human or second-agent review.

## Findings and repair

No defect found in the two coordinate equivalences or the conditional native
product-rule/interior-condition proofs. Both directions preserve the puncture,
positive radius and interval bounds. The native predicates remain explicit
adapter premises on the same carrier; the example inhabits only the rational
host. The guarded errors test the current import closure, not impossibility of
future constructions. The source search remains a bounded negative finding.

The original `evidence/validation.json` integration note overstates source provenance:
"all other inputs match the initial audit base" includes two newly authored
fixtures. The README now clarifies that only reused sources are meant; the two
fixture hashes bind the PR versions. Historical source manifests, validation
records, output files and archive bytes are unchanged. No proof repair was needed.

## Fresh verification

All commands in the audit README were rerun at the reviewed head:

| Check | Result |
| --- | --- |
| Full pinned `lake build` | PASS, 434 jobs |
| `CompatibilityProbe.lean` | PASS; five axiom reports exactly match the committed output |
| `../../../../lean4/DerivationSources/09_information/f2_real_host_audit/RejectedHosts.lean` | PASS; all three expected errors matched |
| LocalCalculus and ActivationScore receipts | Both PASS with `--verify-receipt` |
| Rust `test_f2_calculus`, `OMEGA_TEST_LEAN_MUTATIONS=1` | 5 passed, 0 failed, 0 ignored; 10 rejected Lean mutants, 48 agreed rows, 16 rejected corrupt tables |
| DAG validator | PASS: 580 nodes, 372 registered modules, 10,048 registered theorems; validator itself executes no Rust suites |
| Atlas checker | PASS: all 580 nodes and change-log links |
| Source/evidence custody | All 20 repository and 3 pinned-core inputs matched both raw and LF-normalized hashes; both committed output hashes matched |

`point_iff_increment` and `coordinateAdapter` use `propext`;
`max_iff_increment` uses no axioms; `native_product_rule` and
`native_interior_condition` use `propext, Quot.sound`. Fresh output contains no
`Classical.choice` or `sorryAx` for these statements.

The archived Mathlib import, pinned revision and Lean 4.35.0 toolchain were
rechecked directly. Enclosure and dyadic-thread source boundaries agree with
the report. No dependency was downloaded or legacy project rebuilt.

Only review documentation changes after this replay. No full Rust workspace
build/test sweep or product/firmware gates were run: their watched source paths
are unchanged. Hosted Actions are not configured. The scope does not justify
real-host compatibility, completeness, optimum existence or F3. Both
`complete_f2_import` and `lggr_deletion_eligible` remain false.
