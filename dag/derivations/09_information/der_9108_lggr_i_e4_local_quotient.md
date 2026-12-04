---
id: "DER-9108"
code: "LGGR-I-E4-EXACT-LOCAL-QUOTIENT-OBSTRUCTION"
title: "LGGR I E4: the local-only quotient cannot carry global verdict or signed defect"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrILocalQuotient"
lean_file: "fm/lean/WitnessedDifference/LggrILocalQuotient.lean"
receipt: "dag/derivations/09_information/der_9108/evidence/lean.json"
parents: ["OWE-01", "DER-05", "DER-162", "DER-9105", "DER-9106"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_local_quotient.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9108: LGGR Volume I E4

## §1. Exact source statement and retained proofs

The source local key is the Boolean reading of localProduct=e1*e2 being one.
Its difference value is equality of these Boolean readings; its Zero predicate
is equality to true. Thus zero-related triples have the same local conjunction.
The named allGreenTriple=(true,true,true) and lggrTriple=(true,true,false) are
zero-related, but have global verdicts true/false and signed defects 0/-1.

The complete E4 root statement has three conjuncts: the exact zero relation,
failure of global-readout invariance, and failure of defect-readout invariance.
The source leaf additionally supplies both existential non-factorization results
for functions out of the residual quotient. All five leaf proofs, their fixture
and kernel definitions, and the complete root delegation are retained unchanged
after LF normalization. Four selected blocks of primitive_difference.lean retain
the exact kernel structure, zero relation, setoid, quotient, class map, invariant
predicate and six supporting proof declarations. No new generic kernel replaces
the source structure. Local nesting avoids claiming the whole legacy library was
imported. The [custody manifest](der_9108/evidence/source_custody.json) contains
all six exact reused blocks and their source/hash bindings.

Both source files already match LGGR revision
5a132051a6ca5f44eed0d3e72c964d524b04208f byte for byte in Omega's archive. Nine
preserved files and the distinct older Omega root retain their original bytes.
The published manuscript, ledger and both root editions are untouched.

## §2. Current Omega derivation and quotient adapter

Current Omega main 0fe1da579f0bb67baf650fe6ee79447f995c61bc has DER-05's
generic unary_no_factor_of_witness, unary_descends_iff and unaryFactor. The
missing step was identification of the actual source quotient. DER-162's count
collision alone did not supply this identification.

The existing E1 source-to-Omega carrier map now has an explicit inverse. The
zero_relation_correspondence theorem equates the exact legacy ZeroRel with
equality of Omega's local verdict on mapped triples. Quotient lifts in both
directions respect that relation; quotient_left_inverse and quotient_right_inverse
cover every quotient value. descent_correspondence equates existence of a source
quotient factor with existence of the corresponding Omega factor, for any supplied
Type-valued source readout. The global and signed readouts agree via E2's existing
adapters. Both current Omega failures directly instantiate unary_no_factor_of_witness
on the exact published pair. The original source non-factorization proofs also
remain active.

The local readout is a positive control: it descends. classForLocal and
omegaLocalReadout are explicit inverse maps between Bool and the target quotient;
false and true give distinct classes. This is a two-class statement about this
specified relation, not a claim that every presentation has only two states.
The eight original triples and their distinct verdict coordinates remain available.

The [31 full theorem types](der_9108/evidence/theorem_types.txt) and
[axiom census](der_9108/evidence/lean.json) are recorded. Fifteen theorem axiom
sets are empty, including the complete root E4 statement. The remaining sets are
within propext and Quot.sound. There is no Classical.choice, sorry or native_decide.
The E1/E2 adapters are pinned to the unmerged E3 parent commit
bd3795eff3899b12819bdbcc69ad4a772e4464f9; the mathematical parents are explicit
in the DAG. This slice needs only the generic quotient portion of DER-05, not
its indexed-context applications.

## §3. Rust and actual Lean correspondence

Rust reuses DER-05's FinKernel, Rel, unary_congruent and unary_factor and D4's
signed-defect function. The source relation independently computes equality of
integer local products; the target relation compares Boolean conjunctions.
Source carrier indices run 000 through 111, while target indices run in reverse.
The source class labels are 0 and 6, and target labels are 2 and 0. These labels
are finite implementation coordinates, not privileged generic representatives.
Both class maps reject noncanonical labels and indices outside the carrier.
Round trips and all 64 relation pairs are checked. Full triple identity is a
negative boundary control: it has eight classes and permits the global readout,
so silently replacing the specified local-only quotient would change the claim.

The [6889-row comparison](der_9108/evidence/comparison.tsv) contains eight
carrier rows, 64 pair rows, all 256 Boolean functions on eight inputs and all
6561 ternary functions. Four Boolean and nine ternary functions descend. Signed
values -1,0,1 use the injective code delta+1 for the existing unsigned finite
factor implementation; the actual signed values are checked separately. The
[Lean oracle](../../../lean4/DerivationSources/N09Information/Der9108/Evidence/E4Oracle.lean) executes the registered quotient
maps and both local quotient readouts, checks source/Omega global and signed
values, and separately tests relation constancy and representative-factor
reconstruction for every function. It validates row identity, order and coverage
against fresh Rust output, which must also equal the committed table.

Nine corrupted tables alter source/target class labels, a round trip, global or
signed output, a relation, a factor decision, coverage or identity. Each is
rejected with its expected diagnostic. Nine false Lean variants change either
fixture, substitute a global key, lose a carrier coordinate, deny a round trip,
falsely deny local or constant descent, or erase the true quotient class.
The original compiles and all false variants fail. Four numerical and four
custody/mutation tests pass. These are exhaustive for the specified finite
carriers/readout alphabets; the formal non-factor results concern every factor
function of the stated types.

## §4. Evidence and boundaries

[Validation](der_9108/evidence/validation.json),
[numerical execution](der_9108/evidence/numerical_execution.json) and
[author review](der_9108/evidence/author_review.md) record actual runs and limits.
Separate E4 S3/S4 regression receipts retain previous receipts unchanged. The
local-gate commands run directly; no physical measurement is performed.

The local conjunction and supplied verdicts define the claim. No real evaluator
adequacy, weighted kernel result, richer-dashboard impossibility or complete
publication migration is inferred. E3 PR #141 is the unmerged stacked base.
Remote branch verification is separate from main integration; LGGR deletion
eligibility remains false.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrILocalQuotient
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrILocalQuotient --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information e4_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_local_quotient -- --nocapture
~~~
