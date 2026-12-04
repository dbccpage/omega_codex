---
id: "DER-9110"
code: "LGGR-I-E6-ARBITRARY-LIST-ZERO-GATE"
title: "LGGR I E6: exact arbitrary-list EGD zero gate"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIZeroGate"
lean_file: "fm/lean/WitnessedDifference/LggrIZeroGate.lean"
receipt: "dag/derivations/09_information/der_9110/evidence/lean.json"
parents: ["OWE-01", "DER-162", "DER-9105", "DER-9106"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_zero_gate.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9110: LGGR Volume I E6

## §1. Exact claim and preservation

For every list of source evaluation triples, egdCount(samples)=0 iff
allZDR(samples), where allZDR means every member's ZDR predicate is true.
There is no length bound or nonempty premise. Repeated traces remain repeated
occurrences in the count; the empty list has zero count and a true universal
condition. The source EGD predicate is NGD OR PGD, not a signed sum.

The complete source definitions, four matching leaf proofs, and the root E6
statement/delegation are retained unchanged after LF normalization. The five
conjuncts of the source cancellation example remain intact: signed sum zero,
EGD count two, one NGD, one PGD and zero ZDR. All five original leaf proofs
remain in the byte-preserved archive, including the one explicitly adapted
for active use below. Nine source files, the published manuscript/ledger among
them, and the distinct older Omega root retain their bytes. Source revision:
5a132051a6ca5f44eed0d3e72c964d524b04208f. The original leaf SHA-256 is
0d33e82130b7397823f065253f38eb4833053bb1b69ff6aab9834b28949abbf2.

## §2. Exact reuse and the classical source proof

Current remote Omega main 0fe1da579f0bb67baf650fe6ee79447f995c61bc already has
EvaluatorGluingDefect.egd_zero_iff_all_zdr for arbitrary lists. The new
source_nonzero and source_egd_count adapters identify the source's OR-of-classes
counter with Omega's nonzero-defect counter. source_all_zdr transports the
universal membership condition in both directions through the list map.
source_zero_gate_from_omega then applies the existing Omega theorem.

The exact original source induction compiles but depends on propext,
Classical.choice and Quot.sound. It therefore cannot enter the active
constructive registry unchanged. Its archived bytes and full proof text are
preserved in [source custody](der_9110/evidence/source_custody.json). The
[audit-only replay](../../../lean4/DerivationSources/N09Information/Der9110/Evidence/LegacyProofAudit.lean) and its
[actual output](der_9110/evidence/legacy_proof_audit.txt) make that distinction
reproducible. This replay is outside the active registry and is not an active
E6 proof dependency.

Only the active proof term of egd_count_zero_iff_all_zdr is replaced: it delegates
to source_zero_gate_from_omega, with the source statement unchanged. The root
E6 declaration still delegates exactly as published. The custody test checks
both original/replacement statements, preserves the original proof text, and
checks the four reused leaf proofs and root declaration. This is explicit
constructive proof reuse, not an extra assumption or a weakened statement.

The [13 full types](der_9110/evidence/theorem_types.txt) and
[current axiom census](der_9110/evidence/lean.json) show seven axiom-free
statements and six using only propext and Quot.sound. No active theorem depends
on Classical.choice or sorryAx. all_zdr_bool_iff relates the executable list.all
check to the quantified source condition. empty_list_gate and
cancellation_is_not_all_zdr expose the two important boundaries directly.

E1/E2 adapters and the existing Rust signed-defect implementation are pinned to
E5 PR #143 at d9e30658ed4e95e1f9037745b79b7f091d1197dc. E5 is the stacked
base; its normal-form theorem is not a mathematical dependency of E6.

## §3. Rust and actual Lean execution

Rust reuses E2's exact signed-defect calculation, counts nonzero occurrences,
and independently checks global==(left AND right) for every trace. Its typed
input is an arbitrary slice of Boolean triples. Signed arithmetic uses the
existing checked implementation. A hand-specified singleton table, the empty
list, repeated NGD traces, all four zero-defect triples, and the complete
source cancellation example check the boundaries.

The [comparison table](der_9110/evidence/comparison.tsv) contains all 37,449
ordered lists of lengths zero through five, retaining identity, EGD count,
universal result, three class counts, signed sum and every occurrence's nonzero
flag. An independently generated fresh Rust table must match those bytes.
The [actual Lean oracle](../../../lean4/DerivationSources/N09Information/Der9110/Evidence/E6Oracle.lean) recomputes source and
Omega values and checks every field, row identity and coverage. The all-zero
counts by length are 1, 4, 16, 64, 256 and 1024. Reversal, concatenation and
doubling test occurrence semantics separately.

Four numerical tests pass with the actual Lean comparison enabled. Eleven
corrupted tables are rejected: wrong empty universality, ignored PGD/NGD,
signed cancellation treated as clean, deduplication, all-green classified
incorrectly, wrong class count, signed value, occurrence flags, missing row
and reordered identity. Twelve false Lean variants change OR to AND, count
ZDR instead of EGD, reverse pointwise equivalences, alter the zero guard or
root statement, negate membership or executable universality, reject empty
vacuity, erase cancellation count, or replace universal membership by an
existential condition. The original active module compiles and all variants
fail, across four custody/mutation tests.

## §4. Evidence and scope

[Validation](der_9110/evidence/validation.json),
[numerical execution](der_9110/evidence/numerical_execution.json) and
[author review](der_9110/evidence/author_review.md) record actual checks,
commands and limits. Separate E6 S3/S4 receipts preserve earlier evidence.
The required local-gate commands run directly; no physical measurements occur.

The Lean claim quantifies over every finite list. The numerical census covers
lengths zero through five and does not replace that theorem. Supplied Boolean
verdicts do not establish operational evaluator adequacy, nonbinary evaluator
behavior or weighted-kernel results. Complete publication migration and
remote-main integration remain separate. E5 PR #143 is an unmerged stacked
base. No LGGR deletion is eligible.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrIZeroGate
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIZeroGate --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information e6_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_zero_gate -- --nocapture
lake env lean fm/lean/ProofChecks/DerivationSources/N09Information/Der9110/Evidence/LegacyProofAudit.lean
~~~
