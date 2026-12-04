---
id: "DER-365"
code: "LGGR-I-B2-BYTE-PRESERVED-SOURCE-LEAF"
title: "LGGR I source leaf: retained Boolean witness and exact five-trace count proofs"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIFiveTraceSource"
lean_file: "fm/lean/ProofChecks/WitnessedDifference/LggrIFiveTraceSource.lean"
receipt: "dag/derivations/09_information/der_364/evidence/lean_source.json"
parents:
  - "OWE-01"
children:
  - "DER-364"
rust_checks:
  - "code/rust/checks/checks_g09/tests/test_lggr_five_trace.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-365: preserved LGGR I proof leaf

## Mathematical statement and source

This support node registers all seven declarations in the standalone source
`01_local_green_counterexample.lean`, preserved byte for byte at
`fm/lean/ProofChecks/WitnessedDifference/LggrIFiveTraceSource.lean`. Its source revision is
LGGR `5a132051a6ca5f44eed0d3e72c964d524b04208f`. Source SHA-256 is
`33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb`.

The existing namespace is `PaperAE004`. The two shared Boolean declarations
are `local_green_global_red_counterexample` and `deltaEval_range`. The five
B2 declarations are `phone_local_sum`, `phone_global_sum`, `phone_delta_sum`,
`phone_identity_global_minus_local`, and `phone_negative_defect_count`.
They state respectively local count 3, global count 1, defect sum -2,
global-minus-local equals the defect sum, and NGD count 2 on the five
supplied rows. The duplicate `(true,true,false)` occurs twice.

## Derivation and correspondence

These are the original proof terms: no reconstruction or new proof argument
is substituted. All seven declarations compile under pinned Lean 4.33.0 with
empty axiom sets. [The receipt](der_364/evidence/lean_source.json) binds those
statements' source bytes and dependency sets. The enclosing legacy project's
additional imports are unnecessary for this standalone leaf.

[DER-364](der_364_lggr_i_b2_five_trace.md) applies the five count proofs through
checked adapters to Omega's list counters and exact rational values. It owns
the independent numerical Rust calculation and direct Lean/Rust comparison.
This support node's Rust checks are source/receipt and mutation checks; they
are not advertised as a second independent numerical implementation.

## Admissions, checks and preservation

OWE-01 records the Lean host admission. Bool, Int, Nat and the supplied fixture
are inputs. There is no inference about an empirical population or arbitrary
weighted paths. Reproduce the census with
`cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIFiveTraceSource --verify-receipt`.

The [custody manifest](der_364/evidence/source_custody.json) and
[source license](der_364/evidence/SOURCE_LICENSE) preserve provenance. Both
the copied leaf and the historical archived leaf are hash-checked. Every
LGGR file remains in place. This source node alone is not a complete B2
import or a complete Volume I migration.
