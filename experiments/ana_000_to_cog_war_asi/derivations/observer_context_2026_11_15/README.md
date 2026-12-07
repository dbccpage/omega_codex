# Observer-context editions

Four finalists from the 2026-11-15 ranking. Codex Astra (`gpt-6-astra`, Flex, effort high) ranked the 150 drafts. Response `resp_09ba0c06f0dc4f18006afa6000296887d18dd23f89bd63132c`. Fable 5.2 was not submitted. The selection is `U-DEC-01`, `U-DEC-10`, `N-OBS-02`, and `N-OBS-10`.

| Finalist | Package | Lean module | Theorems |
| --- | --- | --- | --- |
| `N-OBS-02` | [Paper 013](../../../atlas/archive/013_same_assertion_benchmark/README.md) | [SameAssertion.lean](../../../atlas/archive/013_same_assertion_benchmark/lean4/SameAssertion.lean) | 22 |
| `N-OBS-10` | [Paper 014](../../../atlas/archive/014_evaluation_authority_separation/README.md) | [EvaluationSeparation.lean](../../../atlas/archive/014_evaluation_authority_separation/lean4/EvaluationSeparation.lean) | 12 |
| `U-DEC-01` | [Paper 009 edition 0.2](../../../atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/README.md) | [ProcessWitnessEdition.lean](../../../atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/lean4/ProcessWitnessEdition.lean) | 9 |
| `U-DEC-10` | [Paper 011 edition 0.2](../../../atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/README.md) | [SuppressionEdition.lean](../../../atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/lean4/SuppressionEdition.lean) | 10 |

Tickets: [N-OBS-02](tickets/N-OBS-02.json), [N-OBS-10](tickets/N-OBS-10.json), [U-DEC-01](tickets/U-DEC-01.json), [U-DEC-10](tickets/U-DEC-10.json). The change-set note is [change_set.json](change_set.json).

Replay from the repository root:

```text
python -B dag/derivations/observer_context_2026_11_15/replay_observer_context.py
```

The script compiles each module with `lean +leanprover/lean4:v4.35.0`, rejects `sorry`, `native_decide`, and `Classical.choice`, checks the axiom receipts and the declared expectations in all eight fixture files, regenerates the Python receipts, and requires the Rust bin `replay_observer_context` to print the same JSON. Draft 0.1 replays stay at 22, 14, and 9 theorems for Papers 009, 010, and 011.

## Omega Engine crosswalk

No private Omega Engine tree is copied. Paper 009 already names the checked interfaces at `omega_codex@3cc9f8506745639cdca9cd4ab83eba1522485b3e`: presentation and the ledger in chapters 04, 05, and 10. The correspondence used here is by predicate, not by import.

- A compressed report warrants a question only when equal reports force equal answers. That is `FiberConstant` and `HasReportDecoder` in [WarrantAndDeception.lean](../../../atlas/archive/009_compressed_assertions_and_epistemic_integrity/lean/WarrantAndDeception.lean). Case A of Paper 013 keeps the admitted mask fixed, so the report's warrant does not change when salience changes.
- `processStrategicWitness` separates a strategic flip from an encoding fault when a trace is present. Edition 0.2 adds the limit Paper 009 already required: the intent mark is not an authentication, and `authorityEffect` stays false.
- `grantedAuthority` is true only with a mandate. Paper 014 is that gate, split into report, finding, and authorization. Salience and confidence are not the mandate field.
- `suppression_prevents_reopen` and `retained_dissent_enables_reopen` in [InstitutionalCorrection.lean](../../../atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean) are the draft 0.1 forms of the logged-versus-dropped distinction in edition 0.2.

## Outstanding

A HoTT or higher-category lift of the triangle cover is not formalized. The two-point kiss cover has vanishing first cohomology; the global-section failure is stated directly. Three hundred twenty unread archive digests remain in the reading ledger. They are gaps. Papers 009–011, which these editions extend, were in the read set.
