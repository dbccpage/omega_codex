# Strict CI repair, 2026-11-09

This branch repairs main inputs and consumers while leaving the protected evaluators, gate catalog, lint baselines and numerical allowances unchanged. The shared checkout and its uncommitted Workbench changes are outside this branch.

- The Lean inventory follows the actual level-engine archive location and retains its frozen scope and Lean 4.33 pin.
- Paper axiom-policy regressions use exact committed LGGR owner sources, with ZIP, member, Git-blob and code-license hashes. These are classifier regressions; they do not validate a current upstream checkout or elaborate Lean.
- Native package roots conform to the existing layout tests. Integration-test target names are retained; catalogs remain embedded. The lightweight WDP action host remains a separate three-dependency package, now a workspace member. Build outputs belong outside the source tree.
- `native_layout_relocations.json` records exact old/new locations and hashes, including the unchanged v8 evidence package now under Operations. Historical evidence bytes and archive inventories are preserved.
- `pfp_current_byte_inventory.json` records previous and current map metadata. New map rows remain explicitly unreviewed. Refreshing current byte/AST inventory does not renew historical semantic classifications or establish native parity.
- Unsupported canonical-JSON descriptions now name bounded sorted-key behavior. Wire labels and serialized protocol values are retained.

Measured before final review: 1,096 native tests passed across the nine affected packages, with zero failures or ignored tests; 43 policy/layout regressions passed; 80 canonical-claim regression tests passed; and the real native action caller passed 12 integration tests. The focused council-canon suite passed six tests. Further consumer and exact-head review outcomes belong in the PR checks and review report, rather than being presumed here. No paid model calls were made.

## Additional MUB test-compilation repair

The broader fixture-consumer check exposed inherited test compilation failures: five missing retired-Atlas parity inputs, a stale certificate type name, and test-only matrix/sign/coefficient helper types that no longer matched the runtime interfaces. The inputs are retained exactly from Anomalon commit `305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d` under `omega_mub/src/fixtures/legacy_mub6_artifacts/`, with Git-blob and SHA-256 provenance. Helpers use the existing runtime types and the same finite case ranges. Mathematical functions, tolerances and existing ignored-test policy are unchanged. These inputs and tests are finite parity/regression evidence, not a MUB nonexistence proof.

## Protected-source conflict remains

Recursive rustfmt requires formatting two existing assertions in `omega_symbol_game/src/invoke/wire.rs`. The canonical-claim evaluator independently pins that complete source file to SHA-256 `af325d2e7d25f3745ee28ef9df04ece684febed1c6d39752ea6c03bb20740ee1`. Formatting alone would make the strict digest check refuse.

`wire_context_maintenance.proposed.patch` is an unapplied proposal: it formats only those assertions and updates the single corresponding reviewed-source hash to `921af4ad9a3cd42b8c9bdaa0f012fc802de3cd95b4a3a111fd5e0c1cb415e700`. It retains the exact raw finding count, explanation, baselines and matching rules. The protected evaluator itself has not been changed in this branch. That maintenance needs an explicitly reviewed trusted-base update; the current branch must not be represented as canonically green until the conflict is resolved.

## Subsequent checks and remaining admission block

The additional native checks passed: eight retained research-pack tests, five MUB fixture tests, seventeen Szöllősi parity tests, five quadratic-lift tests, and the repaired certificate-helper test. The frontend suite, including seven mocked public-pricing controls, passed all 67 tests. Public pricing I/O now uses the existing Woland provider-owned TypeScript boundary; the model selection, exact decimal quote strings, timeout, source URL and refusal behavior remain the same. No real provider calls were used for these controls.

Fast CI passed on commit `72220f8ff3a9e49372d03c97f3f5058ce267c19f`. The subsequent test-only MUB and provider-owner follow-up needs its own final-head checks. Canonical review at that commit passed exact-head locus and recipe checks but refused after required-gate failures and then a Python/native intake mismatch: the complete evaluator request was 108,519 bytes, while the Python bridge admits 65,536 by default. Rust already declares 8 MiB + 4 KiB specifically for `local_ci_gate_evaluate`; the inner policy screen has its separate 4 MiB bound.

Automatic approval review rejected changing the Python intake allowance, interpreting the increase as a security-boundary expansion contrary to the request to keep checks strict. No adapter limit was changed. `local_ci_intake_alignment.proposed.patch` is an unapplied, action-specific proposal for review. The generic 64 KiB allowance and unrelated actions remain unchanged in that proposal. Any approved change must also have exact UTF-8 complete-envelope and one-byte-overflow controls, native/Python agreement checks, and unrelated-action refusal controls. A receipt from an older head is not a receipt for the final follow-up head; the draft remains unmerged and must not be called canonically green.
