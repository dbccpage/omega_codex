---
id: "DER-9109"
code: "LGGR-I-E5-ARITHMETIC-BOOLEAN-NORMAL-FORMS"
title: "LGGR I E5: exact arithmetic and Boolean defect normal forms"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrINormalForms"
lean_file: "fm/lean/WitnessedDifference/LggrINormalForms.lean"
receipt: "dag/derivations/09_information/der_9109/evidence/lean.json"
parents: ["OWE-01", "DER-162", "DER-9105", "DER-9106"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_normal_forms.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9109: LGGR Volume I E5

## §1. Complete source statement

For Boolean e1, e2 and eg, the source has three iff statements:

- NGD is true iff localProduct(e1,e2)=1 and b2i(eg)=0.
- PGD is true iff localProduct(e1,e2)=0 and b2i(eg)=1.
- ZDR is true iff b2i(eg)=localProduct(e1,e2).

The complete five-proof block from 09_defect_class_normal_forms.lean is retained
unchanged after LF normalization, including the reverse local-green/global-red
iff and the conjunction of all three equivalences. The complete root E5
statement and delegation are retained too. The source arithmetic definitions
are the exact definitions already matched in E1/E2. The
[custody test](../../../code/rust/checks/checks_g09/tests/test_lggr_normal_forms.rs)
compares both complete proof blocks and all source/hash bindings.

The archived source leaf already matches LGGR revision
5a132051a6ca5f44eed0d3e72c964d524b04208f byte for byte: SHA-256
cb5cb9a100f12b78ec204e2e60991da2d7496a524513616dc2f89a31ca81544f. Eight bound source files, the manuscript and ledger among them,
and the distinct older Omega root retain their bytes. Nothing is overwritten.

## §2. Derivation from current Omega

Omega main 0fe1da579f0bb67baf650fe6ee79447f995c61bc already defines NGD as
loc && !eg, PGD as !loc && eg, and ZDR as loc==eg. Its source hash is recorded
in the [manifest](der_9109/evidence/source_custody.json). The earlier gap was
identifying these Boolean predicates with the source's integer comparisons.

omega_boolean_normal_forms exposes the semantic iff statements of those
current definitions. source_rhs_normal_forms checks the source integer
embeddings against the target verdicts. source_normal_forms_from_omega then
transports all three iff statements through the existing E1 source_ngd,
source_pgd and source_zdr proofs. This is a second complete derivation of the
published statement through Omega; it does not depend on the copied source
normal-form proof.

omega_signed_class_iffs explicitly reuses current Omega's
exactly_one_defect_class and delta_eq_zero_iff_zdr. The three signed equivalences
are transported to source predicates through E1 and E2's source_delta adapter.
The retained source proof and the current-Omega derivation are separately
visible, rather than treating compatible predicate names as a completed match.

The [eleven full types](der_9109/evidence/theorem_types.txt) and
[axiom census](der_9109/evidence/lean.json) show seven empty axiom sets, including
all retained source proofs and the root statement. The four other theorems use
only propext. The module budget excludes Quot.sound and Classical.choice;
there is no sorry or native_decide. These are current elaborations, not a claim
that historical compiled artifacts had this dependency census.

E1/E2 source adapters are pinned to parent E4 PR #142 commit
a7909714c7f4923d80c69d254a3aac405ace1d63. The DAG lists their mathematical dependencies explicitly; the E4
quotient theorem is not required by E5.

## §3. Rust and actual Lean checks

Rust takes three typed Boolean verdicts. It independently multiplies their
integer embeddings and subtracts the local product from the global bit to obtain
the arithmetic class. A separate Boolean calculation produces the semantic
class. The [eight-row table](der_9109/evidence/comparison.tsv) enumerates the
entire input domain, retaining all input bits, local product, signed value,
three arithmetic flags and three semantic flags. A hand-specified truth table
and class totals (one NGD, three PGD, four ZDR) check the result.

The actual [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9109/Evidence/E5Oracle.lean) compares the registered
source and current Omega predicates, signed classes and both semantic forms
with fresh Rust output. It checks each row's identity/order and complete
coverage. Fresh output must also equal the committed table. Three numerical
tests pass, with the Lean test explicitly enabled.

Boundary cases prevent replacing conjunction by disjunction, NGD by all global
failures, PGD by only the both-locals-false case, or ZDR by only the all-green
case. Eight corrupted tables change these outputs, signed values, coverage or
identity and are rejected with their expected diagnostics. Eight false Lean
variants alter the NGD, PGD or ZDR conditions, reverse classification, the root
PGD clause, target NGD semantics or the signed NGD value. The original compiles;
all variants fail, across four custody/mutation tests.

## §4. Evidence and limits

[Validation](der_9109/evidence/validation.json),
[numerical execution](der_9109/evidence/numerical_execution.json) and
[author review](der_9109/evidence/author_review.md) record actual checks and
limits. Separate E5 S3/S4 receipts preserve earlier evidence. The required
local-gate commands run directly; no physical measurements are performed.

This exhausts the specified Boolean input domain. It does not extend the
result to arbitrary integer or probabilistic evaluators, weighted kernels,
operational evaluator adequacy, or complete publication migration. E4 PR #142
is the unmerged stacked base. Remote branch verification remains separate from
main integration; no LGGR deletion is eligible.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrINormalForms
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrINormalForms --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information e5_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_normal_forms -- --nocapture
~~~
