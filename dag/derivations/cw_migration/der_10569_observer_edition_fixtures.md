# DER-10569 · M18 fixture custody and finite checks

Code: `CW-M18-FIXTURES`  
Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`  
Research map: `N15`  
Terms: `S0_lean_core_host`  
Status: `DERIVED` / `LEAN4_AND_RUST_VERIFIED`

## Scope

The Rust inventory has 17 paths: one Bell receipt, one coverage note, two
institution files, six observer-edition files, one presentation file, five
proof-knowledge files, and one restoration receipt. Each pin applies to the
file bytes, including whitespace. The supplied byte lengths and the copy
register `source_receipts.md` (file_id `file-1qakCXfcH3nFwye6uTH4vS`) are
inputs to the check.

Lean reasons about flags, counts, integer pairs and custody records. It does
not read the fixture files. Rust reads the files and checks selected fields
and relations. It does not run any archived evaluator.

## Lean declarations

Module: `CognitiveWarfare.Source.ObserverEditionFixtures`  
Declaration namespace: `ObserverEditionFixtures`

| Declaration | Statement scope |
| --- | --- |
| `bell_partition` | The four supplied counts (`8 + 5 + 5 + 2`) total 20; 18 rows omit choice and 2 include it. |
| `mismatch_append` | The count of defined mismatch flags is additive across the live and omitted lists. |
| `omitted_mismatch` | The live list `[false]` has count zero; adjoining `[true]` changes that count. |
| `finalist_total` | Four reported counts, 22, 12, 9 and 10, sum to 53. |
| `edition_boundary` | The edition record has no authority effect and its DAG-modified bit is false. These are separate fields. |
| `tally_denominators` | All three comparison arms account for 11 cases. |
| `tally_scores` | Checklist and executable each match 11 pairs. Promotion matches 2, with 8 unsupported supports and 1 other error. The missed refutation is inside the 8. |
| `reserve_collision` | Two states in the total-100 fibre give opposite answers to individual nonnegativity. |
| `reserve_nonempty` | The fibre contains `(80,20)`. |
| `restoration_fields` | The custody projection records no authority effect and a file count of 208. |
| `custody_does_not_entail_rerun` | An audit with those custody fields may have its separate rerun bit unset. This says nothing about whether a historical run occurred. |

The edition counts are the four rows of `observer_context_2026_11_15/README.md`
(file_id `file-VNRY25d2qN3cMbmYX18Hvf`). They are not a new census of four
compiled modules. In the coverage statement, a missing view is not a false flag.

## Rust tests

Target: `code/rust/cognitive_warfare/tests/observer_edition_fixtures.rs`

| Test | Check |
| --- | --- |
| `frozen_m18` | All 17 byte lengths and SHA-256 pins; Bell report strings and symbols; coverage equation; ticket IDs, expected Lean content and edition counts; institution model, prices, reserve domain and case IDs; directional presentation comparison; request-to-receipt digest; case joins and recounted metrics; PR51 fields. |
| `reject_bell_rebucket` | A valid report string assigned to the wrong dependency bucket changes the histogram. |
| `reject_restoration_edits` | Changing the count alone or the authority field alone is rejected. |
| `reject_changed_request_bytes` | Adding JSON whitespace preserves the parsed request but breaks its receipt binding. |
| `reject_changed_metrics` | Changing one numerator in any of the three arms disagrees with the result rows. |

The full expectation join is between the proof-knowledge case map and result
rows. The institution suite has its own IDs. A one-bit negative observation
and an exact negative balance can yield the same verdict without being the
same request. The rejection-case comparison checks non-support, not identical
failure handling. Neither comparison equates a verdict with permission to act.

In PR51, the enclosing receipt has a SHA-256 pin. The 208 values under
`restored_git_blob_sha256` are checked as 64-character lowercase hexadecimal
SHA-256 digests. The test does not fetch or hash the 208 referenced objects.

## Claim Hygiene

1. **What it supports:** finite count identities, an explicit fibre collision,
   and a test of byte custody and selected relations on the named files.
2. **What it does not support:** a new Bell replay, a new four-module edition
   build, verification of restored research, or any grant of authority.
3. **The narrowest defensible claim:** the Lean statements concern the stated
   model; the Rust run binds the listed host facts to these 17 pinned files.
   The Python-to-Rust replay ports for Bell next-20 and papers 009–011 remain
   at `OWE-8033`. The fibre criterion remains at `DER-117`.
4. **The next test needed:** keep `OWE-8033` open for the Python-to-Rust replay
   ports and run `validate_derivation_dag` with `--run-checks` to exercise
   the registered Rust test target directly from the DAG validator.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ObserverEditionFixtures --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/observer_edition_fixtures_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test observer_edition_fixtures
```
