# Authorization replay on four configurations

The packet verifies four transitions against a fixed manifest and leaves its terminal open. A halted blank cell and a halted marked cell both report `stay`, although their marked-cell verdicts differ. Reporting the full configuration distinguishes them. The result assumes the manifest is fixed outside the proposal and that SHA-256 binds the named bytes. Independent custody and semantic correspondence between the executable and the Lean model remain open. [Packet manifest](../../../../atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/code/replay_packet/packet_manifest.json)

## What moved

TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a` supplies the replay library, CLI, two integration suites, their build-time contract checker, and its policy and baseline. The replay has its own Cargo workspace and lockfile. Its source-bound governance crate remains a path build dependency. This keeps the shared workspace manifest and lockfile used by the firmware image byte-stable. The Atlas files retain their source paths so the original manifest, its separate binding record and the four-candidate evidence lookup can run unchanged. The historical PowerShell files are inputs to the digest check. The Cargo dependency graph for these packages has no Anomalon path dependency. [TFQM Rust sources](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/src/auth_incompleteness) · [TFQM recovery notes](../../../../atlas/archive/papers/foundations/authorization_incompleteness/RECOVERY_NOTES.md)

## Inherited scoring evidence

The build hook checks the companion schema, source digests, and score floor.
The score documents also cite historical evidence outside the eight-artifact
packet. The archived evidence index is copied byte for byte from the pinned
TFQM source. The pinned rubric has the SHA-256 named by the companions and
remains a source reference. [Evidence index](../../../../atlas/archive/papers/foundations/authorization_incompleteness/evidence/README.md) · [Pinned TFQM rubric](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/SCORING.md)

The older `papers/foundations/authorization_incompleteness/evidence/README.md`
spelling in some companions names the same digest as the archived index.
TFQM relocated the mutation receipt to `dag/derivations/evidence/` after
recording the companions. The [preserved mutation receipt](../../evidence/auth_incompleteness/mutation_receipt.json)
has the cited SHA-256 and records 30 killed mutants at the source. The packet
verification and its eight artifact digests concern a separate manifest.
The five unresolved carrier paths remain as reported by the CLI.

## Relation to Stage 04

TFQ-0331 asks whether a replay can attach evidence to a named terminal while preserving that terminal. This packet exhibits one such policy. The CLI recomputes the transition results, ignores the proposal's self-reported pass flag and returns `authority_effect = None`. The candidate record leaves AIT-DTM0, AIT-PACKET4, PO-022 and PO-023 unselected. The two PO prose sources, their two Lean scaffolds and the GenX lakefile remain unresolved at the original paths.

The other Wave 1 authorization records have distinct obligations. TFQ-0327 and TFQ-0328 require a proposal space, a reporting alphabet and a separate supplied validity bit. TFQ-0329 concerns the external-host and seven-flag claims. TFQ-0330 specifies five terminal outcomes. TFQ-0332 requires the supplied Paper 0 factorization. TFQ-0506 governs the three PFP acts, and TFQ-0508 requires exact cochain residuals. The four-transition replay supplies no general discharge for these obligations. [Stage 04 source records](../../04_authorization)

## Replay

All 32 replay and carrier tests and all 67 governance tests passed with enforcement enabled. The same Rust binary produced identical reports against the source and destination data. Both bound Lean files also compiled on 4.33.0 and 4.35.0. The receipt records each pinned source blob, the Cargo manifest adaptation and the complete replay result. [Migration verification](authorization_replay_verification.json)

Run the following from the repository root with the named Lean toolchains installed. The upstream integration suite invokes 4.35.0 when Elan is present. The explicit CLI command checks the two bound Lean files with Omega's 4.33.0. The historical manifest records 4.32.2.

```powershell
$env:TFQM_GOVERNANCE = 'enforce'
cargo test --offline --locked --manifest-path code/rust/src/auth_incompleteness/Cargo.toml -p governance -p tfqm_auth_incompleteness
cargo run --offline --locked --manifest-path code/rust/src/auth_incompleteness/Cargo.toml -p tfqm_auth_incompleteness --bin auth_incompleteness_replay -- --root . --formal-replay leanprover/lean4:v4.33.0
lake build +Computation.AuthorizationMachines
lake -d dag/derivations/integration/tfqm/authorization build
```

The second Lake build imports the two manifest-bound files and the Omega module into the same environment. The configuration maps are inverse in both directions. On every source configuration they preserve the successor, control outcome, clean-terminal verdict and marked-cell verdict. Lean 4.33 reports no axioms for these four correspondence theorems. Changing the control map to send `stay` to `halt` caused the transition proof to fail. Restoring the map restored the successful build. [Correspondence proofs](../../../../lean4/DerivationSources/Integration/Tfqm/Authorization/TransitionCorrespondence.lean)

In `OmegaCodex.Computation.AuthorizationMachines`, Lean reports no axiom dependencies for the following statements. [Omega proof module](../../../../fm/lean/math/Computation/AuthorizationMachines.lean)

| Declaration | Statement |
|---|---|
| `TapeTransition.transition_preserves_clean_terminal_contract` | A transition preserves the clean-terminal predicate. |
| `TapeTransition.shared_stay_control_blocks_control_only_contract_decider` | No function of the control report decides the marked-cell contract on every configuration. |
| `TapeTransition.full_configuration_report_adequate_for_marked_cell_contract` | The marked-cell contract is constant on fibers of the full configuration report. |
| `Replay.terminal_policy_is_not_selected_by_verification` | The same verified result yields an authorized terminal under one supplied policy and an open terminal under another. |
