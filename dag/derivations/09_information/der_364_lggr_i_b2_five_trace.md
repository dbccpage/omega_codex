---
id: "DER-364"
code: "LGGR-I-B2-EXACT-FIVE-TRACE-IMPORT"
title: "LGGR I B2: exact five-trace fixture with reused source proofs and rational rates"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIFiveTrace"
lean_file: "fm/lean/ProofChecks/WitnessedDifference/LggrIFiveTrace.lean"
receipt: "dag/derivations/09_information/der_364/evidence/lean_adapter.json"
parents:
  - "OWE-01"
  - "DER-162"
  - "DER-365"
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_five_trace.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-364: LGGR Volume I B2

## §1. Mathematical Statement

Exactly the five supplied rows are carried, in order and with multiplicity:

| Trace | E1 | E2 | Local product | Eg | Defect | Kind |
|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 | 0 | ZDR |
| 2 | 1 | 1 | 1 | 0 | -1 | NGD |
| 3 | 1 | 1 | 1 | 0 | -1 | NGD |
| 4 | 1 | 0 | 0 | 0 | 0 | ZDR |
| 5 | 0 | 1 | 0 | 0 | 0 | ZDR |

The local count is 3, global count 1, signed defect sum -2 and NGD count 2.
The sample length is the nonzero denominator 5. Exact rational rates are
LPR = 3/5, GPR = 1/5, mean defect = -2/5 and NGD = 2/5.
This is the B2 computed fixture, not a population estimate.

## §2. Derivation

DER-365 registers the retained source declarations. The existing standalone source leaf is copied byte for byte into
`fm/lean/ProofChecks/WitnessedDifference/LggrIFiveTraceSource.lean`. It contains the original
five proofs, plus the two small B1 declarations sharing that leaf. No source
proof was rewritten. The five published root aliases are preserved as a
[bounded source excerpt](der_364/evidence/published_B2_aliases.lean.txt).

The adapter supplies the manuscript list and checks its length and four
identities between Omega's recursive counts and the legacy scalar definitions.
B2/B2b–e then apply the existing source proofs. The rational-rate theorems apply
Rat.ext to those checked numerator equalities and the fixed denominator.
Each rate is a reduced Rat record with a nonzero-denominator and coprimality
proof. The target values are canonical records for 3/5, 1/5, -2/5 and 2/5; no
general rational division theorem or floating-point interpretation is needed. The
conjunction `B2_exact_rates` states all four fractions together.

## §3. Lean Correspondence

| Published binding | Reused source proof | Active adapter |
|---|---|---|
| B2_phone_identity | PaperAE004.phone_identity_global_minus_local | B2_phone_identity |
| B2b_phone_local_passes | PaperAE004.phone_local_sum | B2b_phone_local_passes |
| B2c_phone_global_passes | PaperAE004.phone_global_sum | B2c_phone_global_passes |
| B2d_phone_delta_sum | PaperAE004.phone_delta_sum | B2d_phone_delta_sum |
| B2e_phone_ngd_count | PaperAE004.phone_negative_defect_count | B2e_phone_ngd_count |

Active names have namespace `WitnessedDifference.LggrIFiveTrace`.
The source census has seven declarations and the adapter has fifteen. Every
one has an empty axiom set, including all four rational rates and their
conjunction. The source project's broad root imports are not needed.

[Source receipt](der_364/evidence/lean_source.json) and
[adapter receipt](der_364/evidence/lean_adapter.json) bind source and import
hashes, pinned Lean 4.33.0 and the actual per-theorem axiom sets.
The [full declaration types and axiom output](der_364/evidence/theorem_types.txt)
make the imported statements inspectable without this chat.
The [validation record](der_364/evidence/validation.json) records executed checks
and the integration baseline.

## §4. Rust Correspondence and Checks

The independent Rust oracle counts a two-by-two contingency table of local and
global verdicts. It derives the counts from the four cells rather than copying
Lean's recursive counters or the source's literal sums. ExactRat normalizes the
four fractions. All row values, count totals and rational numerators/denominators
agree with executable Lean output in [the comparison](der_364/evidence/b2_comparison.tsv).

Four ordinary Rust tests cover the exact fixture, all 15 single-bit source
mutations, duplicate retention, empty-sample refusal, wrong sign, treating every
global failure as NGD, and the wrong denominator. Reordering is distinguished
from an aggregate-rate change. The explicit real-Lean comparison is an ignored
opt-in test, run with `--include-ignored`. The separate mutation suite checks
seven false statements/fixtures: all are rejected after the original compiles.
These are bounded fixture checks; no new arbitrary-sample result is asserted.

## §5. Admissions and Neighbours

DER-162 supplies EvalTriple, verdict functions, recursive counts and sumDelta.
OWE-01 records the host admission. Bool, List, Int, Rat, the five supplied verdicts,
Lean's logic and Rust exact arithmetic are declared inputs. All source and adapter declarations have empty axiom sets. There is no premise
from C1/C2 or an inference from field observations. Host logic and supplied
fixture data remain explicit admissions.

## §6. Source Provenance and Preservation

Source: [LGGR I at 5a132051a6ca](https://github.com/dbccpage/local_green_global_red_lggr/tree/5a132051a6ca5f44eed0d3e72c964d524b04208f/atlas/archive/papers/lggr_i_evaluated_path_kernels),
Section 2.2, claim-ledger B2 and the five root aliases. The
[custody map](der_364/evidence/source_custody.json) checks the complete
standalone Lean leaf, source license, already preserved identical manuscript
and claim ledger, and the bounded alias excerpt. No old archive or receipt is
rewritten. The seven differences elsewhere in the Volume I publication package
remain unresolved and are outside this import.

Reproduction uses only this Omega checkout and installed pinned toolchains;
there is no local path to LGGR and no reliance on this chat.

## §7. Reproduce

From the Omega repository root:

```powershell
lake build WitnessedDifference.LggrIFiveTrace
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIFiveTraceSource --verify-receipt
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIFiveTrace --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information b2_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_five_trace -- --nocapture
```

## §8. Limits and Migration State

B2 only is imported. All five supplied rows and all four rates are covered.
C1/C2, weighted kernels, empirical evaluation, the E16 wording discrepancy and
other Volume I claims remain outside this slice. The complete paper package
has not been migrated, and no LGGR file is eligible for deletion. Remote
branch verification does not certify integration into the destination's main
branch. The published LGGR paper remains unchanged.
