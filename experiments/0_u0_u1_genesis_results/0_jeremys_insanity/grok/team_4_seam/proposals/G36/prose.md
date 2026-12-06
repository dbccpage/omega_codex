# G36 — verified replay, terminal still open

AuthorityEffect: None. This file is a side draft under `grok/team_4_seam`. It does not edit a DAG row, and it does not discharge `OWE-4264`.

Packet kind: kill of the discharge reading. A verified replay whose terminal flag is `open` is not a discharge.

## Five fields

1. **Source.** The recorded formal replay prints three strings together: `verification_status` `verified`, `formal_replay` `pass`, and `terminal` `open` (`atlas/archive/007_computation_and_information/000_from_u0_to_computation/witnessed_difference_erasure/evidence/auth_incompleteness_formal_replay.json`, lines 43–49). The audit that saved that record says `OWE-4264` stays `OPEN_PROOF_OBLIGATION` (`dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`, lines 27–36). The live node is still `OWED` / `OPEN_PROOF_OBLIGATION` (`dag/v2/nodes/ea/owe-4264.json`, lines 28 and 50). Its title and statement name a SHA-256 packet with 23 unit cases and 21 rejected mutations (lines 48 and 87). `outgoing_edge_ids` is empty (line 42).
2. **Assumptions.** The parties share those three strings and the node's open status. Terms are the shared rows: a replay flag, a terminal flag, and the absence of a discharge edge on the node that was opened. There is no outside viewer. The list of terms may stay open. A prose sentence here does not supply `propext`, `Classical.choice`, or `Quot.sound`.
3. **Intended result.** Exhibit the obstruction to discharge. The check the parties can perform is: both the verification flag and the terminal flag are present, and they are not the same bit.
4. **Checks.** The developer’s Python asserts the two flags on one finite record. This reader does not write that file. No Lake build and no Cargo run is part of this packet. The historical 32/32 suite and the formal-replay executable are not re-run here.
5. **Unresolved.** `OWE-4264` stays open. This draft does not add an `extends_to` edge, does not rewrite the node statement, and does not treat a non-empty `rust_modules` list as discharge. The audit’s own reason remains the gate it states at lines 34–36 of the audit note: discharge wants an incoming `extends_to` edge from a `DERIVED` node carrying verified Lean theorems, and the audit refuses to call `DER-190` a check of the concrete SHA-256 bytes.

## What the parties can check

They can check a three-field record of the same shape as the saved replay object:

| field | shared value |
| --- | --- |
| verification | `verified` |
| formal replay | `pass` |
| terminal | `open` |

The conjunction is the whole positive exhibit. `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 28 and 47–49, already separates that exhibit from discharge: the recorded packet verifies and the terminal remains `open`. `documentation/grok_passes/slice_1_tfq_0581_covering_bound.md`, lines 1–5, says those pass deposits are not claim cards and do not discharge a register row. This packet is the same kind of refusal, on a smaller record.

## What the check does not support

- It does not discharge `OWE-4264`, `GEN-WDP-O01` through `O05`, `DER-9304`, `OWE-05`, or any execution mandate named in `grok/CHARTER.md`, lines 39–46.
- It does not rerun 23 cases or 21 mutations, and it does not claim those counts for this three-field toy.
- It does not say that every terminalizer returns `open`. That stronger sentence is a different packet (`G37`).
- It does not turn `authority_effect: None` on the saved JSON (lines 1 and 20 of the same file) into institutional standing, a cosmological handover, or a function that runs CODA, Prime, or DDC.
- It does not repair the drift inside the node text. The statement still says no Rust in `code/rust` states the claim, while the same node lists replay files (`grok_passes_5_plus_results.md`, lines 28 and 89). Recording that drift is not a status-word edit.

The killed reading is: “verified and replay-pass, therefore the obligation is closed.” The opened record is the countermodel. Both flags hold, and the obligation’s own status word stays open.
