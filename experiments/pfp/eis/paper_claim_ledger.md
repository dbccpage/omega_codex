# Finite EIS rule-maintenance claims

AuthorityEffect: None. GenesisEffect: None.
The IDs below are local experiment IDs; they allocate no canonical DAG IDs.

## EIS-RM-01: Finite syntax refusal and match record

**Statement:** Under the declared finite inputs, invalid regex syntax produces
`KillConditionRefusal`, a benign fixture match produces `KillConditionReceipt`,
and a non-match produces no record. Neither candidate is mutated or retired.

**Holds On (Terms):** Python 3.12 `re.IGNORECASE`; caller-labeled controlled
fixtures; exact candidate types, matching parent identity and a nonempty panel.
A refusal's code must be read separately from the Boolean match flag.

**Discharges / Extends:** Reconstructs the finite behavior behind source
`ATL-P006-009` / `AUDIT-P006-009` at the pin in
[source_crosswalk.json](docs/source_crosswalk.json). No Omega DAG discharge.

**Counterexamples / Excluded Scope:** countermodel: a detector can miss every
supplied fixture yet match another benign string. obstructs: inferring a
population zero false-positive rate from a finite panel. Record emission does
not perform repertoire retirement. Regex resource bounds remain excluded.

**Lean / Rust / Receipt Pointers:** Python
`code/pfp_eis/clonal_selection.py::check_kill_condition`,
`code/tests/test_clonal_selection.py::TestFiniteRuleMaintenance` and
[acceptance.json](docs/acceptance.json). No new Lean or Rust execution.

## EIS-RM-02: Checked input and receipt byte custody

**Statement:** Entry content, panel seals and receipt fields are checked;
changes to the projected candidate, parent or panel invalidate the original
receipt's input binding. Deterministic replay is checked on two clean trees.

**Holds On (Terms):** Exact JSON-serializable fields and UTF-8 bytes, canonical
sorted compact JSON, SHA-256 and the tested Python source hashes.

**Discharges / Extends:** Strengthens the target's custody interface beyond the
source's permissive entry sequence. Target hashes intentionally differ from
source hashes; original evidence remains recoverable at its exact pin.

**Counterexamples / Excluded Scope:** countermodel: a caller can recompute a
hash over a false record. obstructs: treating a matching hash as authentication
or semantic truth. `matches_inputs` checks bindings only.

**Lean / Rust / Receipt Pointers:** Python `SelfPanelEntry`, `SelfPanel`,
`KillConditionReceipt.__post_init__` and `KillConditionReceipt.matches_inputs`;
one-byte mutation/serialization controls and [acceptance.json](docs/acceptance.json).

## EIS-RM-03: Separate narrower native evidence

**Statement:** The source Python relation remains `states_same_claim_as` and
`NATIVE-EIS-001` remains `narrows` for `ATL-P006-009`.

**Holds On (Terms):** Exact pinned source ledger, match table, native note and
Rust module identities in [source_crosswalk.json](docs/source_crosswalk.json).

**Discharges / Extends:** Adds source-to-target navigation without altering the
source evidence, registering a canonical DAG node or promoting native evidence.

**Counterexamples / Excluded Scope:** countermodel: a Rust source file can
contain expected verdict names while its executable behaves differently.
obstructs: treating a source-string assertion as an executed native parity test.
The old note's stale link stays recorded; the source ledger resolves the claim.

**Lean / Rust / Receipt Pointers:** Source `ThymusGate::screen` is reference
only; `test_crosswalk_keeps_native_narrows_and_stale_link` checks the relation.
No Rust binary or Lean theorem is certified by this Python slice.
