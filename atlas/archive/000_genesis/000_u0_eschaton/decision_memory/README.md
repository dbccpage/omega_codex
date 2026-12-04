# Preserving decisions through delegation and revision

<!-- markdownlint-configure-file { "MD013": false } -->

Liv withdraws her keep. Does Tom still stand? A joint “no” covers both answers. If Liv keeps again, her new filing restores joint endorsement only on the sheet where Tom still stands.

Try the [two filing sheets](../../../../../education/000_u0_eschaton/levels/10_does_tom_still_stand.md) with a partner. The [pre-move edition](https://github.com/dbccpage/omega_codex/tree/6333eeaf0f61d1075ed23422ed010dc93c76659b/experiments/u0_decision_memory) preserves the original paths.

## U0 result

### Statement

For any take and use, equal retained memories give the same joint endorsement after every finite sequence of the modeled filings. The memory also decides whether each proposed filing is allowed.

### Holds On (Terms)

Entries arrive in filing order. Each question names a person, take and use. A keep receives the current sheet length as its ID. A withdrawal must cite that question’s current keep. Every successful filing, including a withdrawal, consumes one ID. A refused filing leaves the sheet as it was. The retained memory contains the next ID and the current keep ID, if any, per question. Lean uses unbounded natural numbers.

### Discharges / Extends

`accepts_iff_allowed` equates the two filing tests. `retain_advance` proves that retaining the updated full history gives the same memory as updating the retained history. `equal_memory_preserves_future` instantiates the archived finite-word theorem with those operations. The proof covers all questions in a filing sequence, including filings outside the selected take and use. [DecisionMemory](../../../../../fm/lean/U0/DecisionMemory.lean) · [Filing rules](../../../../../fm/lean/U0/KeepEndorsement.lean) · [EmbeddedLimits](../../../004_cognitive_warfare_and_limits_of_knowing/010_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean)

### Counterexamples / Excluded Scope

countermodel: File Liv’s keep and then Tom’s on one sheet. Reverse their order on another. Both people stand on both sheets and the next ID is 2. Liv’s withdrawal citing 0 succeeds only on the first sheet.

obstructs: Even the pair of stance bits plus the filing counter cannot process cited withdrawals. The proof supplies a sufficient memory. Its size can grow with the questions and IDs. Dates, past wording, who actually sent a filing, and whether an effect occurred have their own evidence requirements.

### Lean / Rust / Receipt Pointers

Root target `lake build U0Studies` passed on Lean 4.33.0. `joint_loses_next_decision` and `stance_bits_lose_citation` have empty axiom lists. `accepts_iff_allowed` and `independent_budget_checks_insufficient` use `propext`. `retain_advance` and `equal_memory_preserves_future` use `propext` and `Quot.sound`. The budget result applies LGGR VIII’s shared signed-delta counterexample. Two requests for 2 each fit 3 separately and exceed it together. [LGGR VIII](../../../../../fm/lean/LGGR/LggrVIII.lean)

## Woland study and receipt

The existing Woland researcher pack asks whether a critic evaluated the current candidate. The executable question here is narrower. Does its supplied stage-six schema require every objection row to name `candidate_sha256`? The checker reads the schema, the policy’s required fields and the submitted candidate. The revision also asks for `repair_test`.

The study driver supplies serial participant events to the native planner and uses the ordinary `ResearchLoopUseCase` to submit seven fixture responses and run stage-five evaluation per round. Each route rereads the candidate, source and checker-policy bytes. The driver resolves the case-specific test grant, both current endorsements, the retained finding and the shared allowance before writing one record in a temporary checkout. The study supplies these connections. Running Woland on its own would still require an application to deliver the events and current bindings. [Replay driver](replay.py) · [Native host](https://github.com/dbccpage/anomalon/blob/ac4370501c60a8c1dc61d41063eaecc88799a4b1/omega_engine_woland/infrastructure/researcher/native_research_host.py) · [Use case](https://github.com/dbccpage/anomalon/blob/ac4370501c60a8c1dc61d41063eaecc88799a4b1/omega_engine_woland/use_cases/researcher/researcher_swarm.py)

| History | Observed result |
| --- | --- |
| Current case | Native finding `Verified`. The executor wrote the permitted record. |
| Liv withdraws, or both withdraw | Both histories withheld. Liv alone invalidated only `liv` and `decision` in the native dependency plan. |
| Liv keeps again in each history | The test action ran only where Tom’s keep still stood. |
| Candidate bytes change | Native route `InvalidateAndRecheck`. A second round verified the revised candidate. Its new binding still required its own endorsements and grant. |
| Schema loses the required field | Native route `InvalidateAndRecheck`. A second round read the changed schema and returned `OpenObstruction`. |
| Checker policy changes | Native planner required explicit revision. The old round also detected a stale policy digest. |
| Grant withdrawn, wrong target, or two requests for 2 against 3 | Three verified findings. All three actions withheld. |
| Acknowledgment lost | The executor wrote once. Read-only reconciliation found the expected bytes. A different expected effect remained unresolved. |
| Referenced finding replaced | The controller retained a verified finding. The executor withheld when it read the referenced bytes. |
| Check cites the schema instead of the finding | Woland returned `Verified`. The correct finding was still present, but the stage-five check cited `source`. The executor withheld the write. |
| Liv proposes a question, then the same proposal with a matching fixture revision grant | Both branches retained her statement. The first continued on the original terms. The second required explicit revision and verified the new obligation in a new mission while preserving the original finding. |

The original run covered 15 histories in four native rounds with 28 fixture submissions. The review replay reproduced every recorded outcome and added the mismatched-reference history in a fifth round, for 35 submissions and zero live model calls. Four histories wrote a test record, including the lost acknowledgment. [Original outcomes and executable identity](receipt.json) · [Reference review receipt](reference_review.json)

The driver also checked reversed filing order, a superseded keep, a different target, a Boolean citation and the native full-recompute route for an unknown dependency. The fixed execution target, serial delivery and disposable file define the tested scope. Authenticating a speaker, concurrent grant expiry, network retries and production effects remain open.

The first positive run returned `NeedsExternalOracle`. Woland looks up host checks by the mission’s done-predicate ID. Binding the check and that predicate to `OBJECTION_FIELDS` made the positive case executable.

To replay, use a Python environment that imports the reviewed Anomalon checkout and PyYAML. Set `PYTHONPATH` to that checkout and `OMEGA_SYMBOL_GAME_HOST` to its existing native executable. From the Omega Codex root run the following command with the path to the research pack.

```sh
python -B atlas/archive/000_genesis/000_u0_eschaton/decision_memory/replay.py /path/to/anomalon/omega_engine_woland/tests/fixtures/research_pack_v1
```

The Omega Codex base was `f414db1a5c1cb9ba416cc8825ea5e37ebcdf0387`. The U0, U1 and Genesis archive paths matched the linked main revision `92b3b6e6cfcbfcc04d3e3ea3293dd6b042fb4c11`. The replay used Anomalon Python sources at `ac4370501c60a8c1dc61d41063eaecc88799a4b1` and the installed executable with SHA-256 `4fc7969a2acb934e67f97c2a09aab44d5b76aa48c091f0bf9a45394d2073627e`. The run establishes the executable’s observed behavior. Its build revision was unavailable. The attachment’s earlier references were Omega Codex `80a49ad5` and Anomalon `ea049b0a`. The local 3,000-token Atlas packet covered DER-370 and OWE-05 at `f954cfdc72c9ccd90927f53108b546a25da3f9a2`. DER-370 concerns replay selection and OWE-05 remains open.

## U1 review

The scoped U1 replay built 66 Lake jobs and verified 60 public theorem types and axiom sets, 46 independent controls, four supplemental controls and both import orders. Run `python fm/lean/U1/replay.py` from the repository root to reproduce it.

1. **The compiled question has a precise domain.** For two registered positions in a supplied finite regime, `same_from_genesis` equates equality of returned readings with contextual collapse. For reciprocal witnessing, `reciprocal_from_genesis_iff` requires alignment and both acts throughout every history indistinguishable to **either** party. A replay that only Tom detects can still defeat Liv’s warrant. Extending the set of contexts or claiming the named peer performed an act requires additional terms. The recorded axiom sets for both theorems are `propext` and `Quot.sound`. The five joined-program sources matched their reviewed hashes after applying the registered import renames. [ContextProgram](../../../../../fm/lean/U1/ContextProgram.lean) · [Program receipt](../../../../../fm/lean/U1/program_verification.json)
2. **The contact result depends on its wiring terms.** At the selected live trial, a supplementary reading must distinguish live from servo within the same original grip class. A Boolean flag suffices for that local warrant under the supplied coverage, source, timing and release terms. A stored quiet flag or a motor on the selected strand can reproduce the observed cues outside those terms. `minimum_at_live` and `replay_and_servo` each use `propext`. [BypassContact](../../../../../fm/lean/U1/BypassContact.lean)
3. **The standard U1 replay now checks the contact counts.** During the original review we ran the bypass enumeration separately. The replay now checks the embedded program against its reviewed digest, runs it, and compares its complete output with the counts in the receipt. Across eight queries it examined 2,017,200 rows, found 13,128 satisfying the wiring terms, and accepted 16. Every accepted row contained the queried contribution. The bypass module and four declared dependency hashes also matched. The inventory checker reported 558 sources, 10 reviewed and 9 with U0/U1 landings. [Replay](../../../../../fm/lean/U1/replay.py) · [Bypass receipt](../../../../../fm/lean/U1/bypass_contact_verification.json) · [Inventory](../../../../../fm/lean/U1/source_inventory.yaml)

## Model review

Astra 6.2 at `max` and Fugu Ultra V2 at `xhigh` each received the same standalone question. Both identified the stale-citation collision and the distinction between a grant and an effect. The Lean filing rule supplies an important correction to their pseudocode: a **successful withdrawal also advances the next ID**.

In Fugu’s example starting at 17, a keep, withdrawal and replacement keep receive 17, 18 and 19. Each provider’s first attempt reached 6,500 output tokens without an answer. Each second attempt completed with a 20,000-token cap. The receipt preserves the prompt, response IDs, answer text and byte digests. [Consultation receipt](consultations.json)
