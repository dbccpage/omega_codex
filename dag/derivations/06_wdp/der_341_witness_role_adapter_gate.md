---
id: "DER-341"
code: "WDP-SEVEN-TAG-ADAPTER-GATE"
stage: "06_wdp"
status: "DERIVED"
parents:
  - "OWE-01"
ledger_rows:
  - "WDP-CH02-P01"
lean_module: "WitnessedDifference.WitnessRoleAdapter"
lean_theorems:
  - "same_role_passes_gate"
  - "cross_role_passes_gate_iff_declared"
  - "undeclared_cross_role_refuses"
rust_oracle: "code/rust/src/wdp/chapters/ch02_residuals_witness.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-341 · Adapter gate for the seven Rust witness tags

The [Atlas claim](../../../atlas/atlas_claim_ledger.md#der-341)
corresponds to DER-341 in the [DAG JSON](../../derivation_dag.json).
Its source is WDP-CH02-P01 in the
[archived ledger](../../../atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md)
and [Chapter 2, §2.2](../../../atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/witnessed_difference_programme.md#chapter-02)
at Omega Codex revision `a3bf192c1471f4ac98f5b65a3b144a76bce3c269`.
The archive supplies the nominal adapter rule. The reconstruction fixes the
carrier to the Rust tags. TFQ-0539 retains its existing retention and refusal
artifacts.

## §1. Mathematical Statement

The source and target are each one of Registration, Distinction, Residual,
Observation, Evaluation, Reaccess, and Receipt. Declarations are a list of
ordered pairs. The gate returns pass on equal tags. On unequal tags it
returns pass exactly when their ordered pair is present, and scope violation
when the pair is absent. The decision uses only tag equality and membership
in the supplied declaration list.

## §2. Formal Proof Correspondence

The [Lean module](../../../lean4/WitnessedDifference/WitnessRoleAdapter.lean)
defines the seven constructors and the two gate outcomes. The equal-tag
branch establishes `same_role_passes_gate`. For unequal tags the equality
branch is bypassed, and a case split on list membership establishes
`cross_role_passes_gate_iff_declared` and `undeclared_cross_role_refuses`.
The statements quantify over every declaration list. The
[source-bound receipt](../../../dag/derivations/06_wdp/lean_receipts/WitnessRoleAdapter.verification.json)
records `propext` for all three theorems.

## §3. Computational Complexity / Mechanics

The [Rust gate](../../../code/rust/src/wdp/chapters/ch02_residuals_witness.rs)
returns the original token for an equal target. For unequal tags it searches
the declared names by exact string equality. Each of the seven uppercase tag
names is distinct and contains no underscores. The prefix and the `_TO_`
separator therefore identify the ordered pair unambiguously. A Rust
declaration list corresponds to the list of pairs obtained by reading its
recognized names. An unrecognized string contributes no pair.

The [Chapter 2 test](../../../code/rust/tests/port/wdp/chapters.rs) supplies
expected spellings independently of the implementation's name formatter.
It checks seven same-role requests and each of the 42 distinct-role pairs
under three declaration conditions, for 133 gate calls. Accepted
cross-role fixtures also check the target tag and adapter provenance fields.
The exact-match branch proceeds to payload construction and hashing, which
can fail independently of the gate. The correspondence concerns the gate
decision.

```powershell
lake build +WitnessedDifference.WitnessRoleAdapter
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WitnessRoleAdapter --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_wdp
```

## §4. Falsification Criteria / Negative Controls

For each distinct pair the test checks `ScopeViolation` for both an empty
list and a list containing only the reverse adapter. The exact declaration
allows the same request to continue. The
[forged-role control](../../../code/rust/tests/port/wdp/mutations.rs) checks
that a mismatched adapter is refused. Declaration membership supplies no
judgment about the truth of a hypothesis or semantic equivalence of roles.
