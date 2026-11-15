# PR 36 merge integration (2026-11-10)

AuthorityEffect: None. This records integration checks performed under Jeremy's
instruction to repair the merge conflicts and merge PR 36. It does not admit a
new reconstruction slice or upgrade mathematical or physical claims.

## Source and conflict resolution

- Original Wave B head: `ec09f6ec2097f98cd6d47f1c2f1be2624663cc7c`.
- Integrated main, including legacy wave 3 (PR 37):
  `f2e7db478964e6c1771e780a011efe3bfb99c39e`.
- While Codex validated an independent conflict resolution, the author pushed
  equivalent integration commit `ecd5f534470e8ebd3fa9bf8081f50706ea33faae`.
  Codex retained that commit rather than creating a competing merge.

Legacy wave 3 retains DER-122 through DER-149. The fifteen Wave B nodes move
from DER-122 through DER-136 to DER-150 through DER-164, respectively (add 28
to each old suffix). Their identities, dependencies, evidence links and critique
registrations move together. B12, B14 and B15 still attach to existing TFQ nodes.
Both waves' Lean roots, build targets, receipt registries and mutation-test steps
are present. DAG counts and both generated catalogs describe the combined tree.

The combined census is 363 nodes (337 DERIVED, 16 OWED, 10 IMAGINED), 1,166
edges, 509 requires_admission edges, 234 inventoried Lean modules, 5,795
inventoried theorems, 235 registered checker modules and 113 referenced Python
checks. The inventory and checker module counts are separate quantities.

All 32 Lean-source and receipt/document files changed by the original Wave B
head are byte-identical in the author's integration commit. The original Wave B
report remains available in Git at that original head. The author subsequently
pushed report-only commit `d4c7ccd68b2b59942cc605f00ace615d235a5537`, updating
`WAVEB_REPORT.md` with the final IDs and their complete local workflow results.
That commit preserves Codex repair `357d552` and was retained. Anchored historical
evidence and receipts were not rewritten. No legacy repository was modified.

## Additional repair

Raise the `primitive-difference` workflow timeout from 25 to 90 minutes. The
author reports 33m54s for the combined local Lean-job verification steps with a
cached build in `WAVEB_REPORT.md`. The previous limit undershot that measurement.
This supplies execution headroom; it is not a measured hosted-run duration or a
performance guarantee. No checks or mutation cases are removed.

## Validation

Run with the repository's Python environment and pinned Lean 4.33.0:

| Check | Observed result |
| --- | --- |
| `lake build` | Passed, 287 build jobs |
| `scripts/verify_genesis_record.py` | Passed, 76 anchored files; historical evidence preserved |
| `python -m unittest discover -s tests -v` | 769 tests, OK with 172 existing gated skips |
| `python -m pytest code/python/tests` | 484 passed, 5 existing skips |
| Strict Lean artifact integration tests with `OMEGA_REQUIRE_LEAN_ARTIFACTS=1` | 8 passed, no skips |
| Full registered receipt census using `check_primitive_difference.check` and `verify_receipt` | 235/235 verified; observed axiom union: `propext`, `Quot.sound` |
| Wave B CI block with `OMEGA_TEST_LEAN_MUTATIONS=1` | All 17 commands passed, 111 unittest cases, no skips; 312 statement mutants rejected and unmodified controls compiled |
| Remaining enabled CI unittest blocks (receipt mutations, earlier waves, wave 3 and certificate-refusal tests) | 68 commands passed, 160 test cases, no skips |
| Declaration digests and admission replay | 154 declaration digests match; replay: 365 bounded cases, 5 claim mutations and 6 Lean negative controls rejected |
| `scripts/validate_derivation_dag.py --run-checks` | Passed, 113 referenced checks executed |
| Rust `cargo test` in debug and release | Both passed |
| CI's deliberate Python assertion and collection-error probes | Correctly distinguished failing assertion from collection error |

The build, complete unittest suite, Python suite and strict artifact tests were
rerun after adopting the author's integration commit. Earlier successful receipt
and mutation runs used the independently resolved tree with the same theorem
sources, receipts, mutation scripts and registries. Differences reconciled onto
the author's commit were build-list order, catalog timestamp, and an unrelated
test fixture restored to its original value. The remaining 68 enabled CI
unittest commands ran on `357d5523e3856ee373d778c6100398c1267f965b`, three independent
subprocesses at a time. The author's subsequent commit changes only the report;
Codex's final follow-up updates this evidence note.

The 172 discovery skips are gated Lean mutation tests. All 85 enabled CI
unittest commands (271 test cases) passed without skips. Comparing test identities
in the logs confirms that every one of the 172 skipped discovery cases ran in
these enabled blocks. `--run-checks` alone counts command execution and is not
treated as evidence that optional tests ran without skips. Platform-specific
runner checkout and toolchain-bootstrap steps were supplied by the local
environment, not re-executed as hosted Actions.

Hosted Actions on the original PR head failed before runner steps were assigned;
no hosted run was listed for `ecd5f53` when checked. Local results are not a
hosted-CI pass. These checks establish the stated integration and finite/formal
test results, not correctness of every prose claim or a physical interpretation.
