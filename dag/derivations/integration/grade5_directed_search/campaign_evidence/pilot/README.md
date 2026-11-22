# OWE-05 finite transfer pilot

The host evaluates one claim. An indexed receipt on `Fin bits.length` may be transferred to the intended X when the receipt accepts, the index covers X and the actual reports agree at every indexed position. A failed application can coexist with a true conclusion on X and a valid general theorem. Each answer must distinguish all three judgments. [Lean owner](../../../../../../lean4/WitnessedDifference/OccurrenceCoverage.lean) · [Source and replay](../../../../owe_05_occurrence_license/campaign.md)

| Stage | Artifact and checked outcome |
| --- | --- |
| PFP-A · Bind | Contract `05-C/finite-transfer/1` binds the rows, exact oracle-source digest and Lean source digest before model selection. Calibration answers additionally bind the case digest. The source and fixture file hashes are frozen in the [manifest](SHA256SUMS). |
| PFP-B · Challenge | Independently hand-scored certificates for all three calibration rows passed. Nine semantic or case-binding mutants and two JSON type/parser mutants were rejected. A reply with the correct verdict but the wrong failed term or witness fails the oracle. |
| PFP-C · Reduce | Start with report [false,true,false,true], bits [false,true] and index [0,1]. Holding those index images and entries fixed, delete the trailing unseen occupant. The host rechecked failed coverage and failed global uniqueness at sizes 4 and 3. At size 2 both hold. Size 3 is locally irreducible for this deletion operation. |
| PFP-D · Formalize | `accepted_index_transfers_license` proves the implication on arbitrary X. It lifts each occupant using the supplied coverage proof and applies indexed uniqueness through the report binding. Lean 4.33.0 reports `propext` and `Quot.sound`. The finite grader evaluates the supplied rows. |
| PFP-E · Guard | The candidate guard asks for concrete witnesses and preserves the valid conditional claim. The originating failure is the B mutant that licenses transfer with an unseen occupant. The clean B certificate retains the conditional theorem and refuses that application. |
| PFP-F · Trial | The live harness compares the frozen guard against baseline on two reserved case panels. A separate fixture author received the arithmetic contract, then supplied the final panels and hand-calculated expectations without seeing the guard or inspecting the pilot files. Only the selected case and assigned arm enter a fresh model request. The positive, fully licensed two-occupant case is structurally forced by the terms. The negative cases test failures beyond relabellings of the calibration examples. |

The portable adapter maps a source-bound case to a prompt-family root, an actual provider configuration to its reader, and raw prompt/reply digests to one attempt. The named host verdict concerns this domain; a turn-executor schema pass alone covers only the envelope. A native PFP `Repaired` state still requires external acceptance and an exact residual. Unknown usage stays unknown, and entering it into a required numeric fitness field needs a separate mapping. Applying the proposed guard to WF26 or installing it in a shared rule registry would require that workflow’s own checks. [Pinned prompt-family types](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/7f3eb7d14e7a02b032844f34680acd3e8ba2655a/ops/adversary/domain/prompt_family.py) · [Six scoped pilot receipts and replay](registration/README.md) · [Pinned turn executor](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/7f3eb7d14e7a02b032844f34680acd3e8ba2655a/pfp/infrastructure/pfp_operad.py)

## Replay the host checks

From this directory run:

```sh
sha256sum -c SHA256SUMS
python -m unittest -v test_pilot test_live
python pilot.py prompt A
```

All **thirteen tests passed** on Python 3.12.14. The mocked transport test confirmed four unique reservations, one recorded charge per answer, replay after interruption without another POST, the shared dollar cap, and the conservative price for missing cache-write details. The host rejected a syntactically valid wrong claim. Recovery retained the original reservation through a 429 and required the same response ID, metadata, model and completed status before recording a charge. Repricing preserved the semantic verdict. A changed stored verdict failed offline replay. The independent finite oracle recomputes indexed acceptance, missing occupants, disagreeing input positions and actual fiber counts. It checks the complete returned JSON including the explanation witnesses. `python pilot.py grade A reply.json` exits 0 for the exact result, 1 for a semantic mismatch and 2 for malformed JSON or an unreadable file. [Oracle](pilot.py) · [Frozen calibration certificates](calibration_answers.json)

## Live acquisition and scoring

The four recorded Sol xhigh calls completed. Baseline scored **2/2** and the guard scored **2/2** on the independent reserved panels. All four host verdicts were `FINITE_CHECKED`, and the exact provider-recorded input matched the assigned prompt in every arm. The guard produced **zero additional correct packets** in this pilot. The private journal recorded 32,974 micro-USD across the four calls. These two panels supply no estimate of a broader gain.

Use the existing private campaign journal for the four Sol xhigh calls. The standard service tier, output cap of 2,048 and fresh standalone requests match across arms. The order alternates which arm goes first by case. Start acquisition after the main coordinator releases the exclusive lock. The state directory and credential path belong to the operator.

```sh
python live.py acquire --state-dir "$CAMPAIGN_STATE" --env-file "$CAMPAIGN_ENV"
python live.py score --state-dir "$CAMPAIGN_STATE"
```

The launcher verifies frozen sources and reserves each request in the existing OpenAI spend ledger. The acquisition command requires its authoritative storage and shares the coordinator’s dispatch lock. Raw request/response bytes stay in that private journal. Each arm can POST once. An ambiguous attempt keeps its reservation, and repeat acquisition attempts can retrieve missing server input records without replaying that POST. An HTTP 429 on an arm or on its input retrieval sets the cooldown for both OpenAI routes. A retrieved completed response can be attached to its exact interrupted attempt with the coordinator’s `recover` command. The separate offline scoring command binds the model, requested effort, reported effort when available, returned usage, case, input, raw answer and host verdict. It records whether the exact prompt matches the provider's persisted input items. The host recomputes the saved verdict from raw evidence when reporting status. Price changes affect the journal meter independently. An unconfirmed load, incomplete reply, or model change limits interpretation. A finite score certifies that packet's judgments on those rows. A comparison between two panels can report particular outcomes and measured spend. [Launcher](live.py)
