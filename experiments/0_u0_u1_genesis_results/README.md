# Genesis research prompt results

<!-- markdownlint-configure-file { "MD013": false } -->

The [source catalog](source_catalog.yaml) lists each file in the two archives, derivation stages 01–07, education, Hamilton–Noether sources, the U0/U1/Authorization Lean folders and the root Lean tree. The inventory revision fixes the file set. Locations and descriptions follow the source revision, with prior paths in the summaries of moved files and pinned links for the five deleted files. Search by repository path or summary. The [U0 decision-memory experiment](u0_decision_memory/README.md) contains the replay entry point and original records.

This collection holds independent responses to the [eight Genesis integration prompts](../../atlas/archive/000_genesis/docs/corpus_integration_prompts.md). Open a prompt to see the exact input shared by all three agents, then open an answer and its provider receipt. The answers are research submissions for later comparison. Each author’s mathematical claims, proposed checks and project changes remain for separate review.

| Prompt and supplied evidence | Astra 6.2 · max | Fugu Ultra V2 · xhigh | NVIDIA Nemotron 3 Ultra |
| --- | --- | --- | --- |
| [1. What does the mark give its reader?](01_mark-and-reader/prompt.md) | [Answer](01_mark-and-reader/astra.md) · [Receipt](01_mark-and-reader/receipts/astra-01.json) | [Answer](01_mark-and-reader/fugu.md) · [Receipt](01_mark-and-reader/receipts/fugu-01.json) | [Answer](01_mark-and-reader/nemotron.md) · [Receipt](01_mark-and-reader/receipts/nemotron-01.json) |
| [2. When has a finite Genesis run actually finished?](02_finite-completion/prompt.md) | [Answer](02_finite-completion/astra.md) · [Receipt](02_finite-completion/receipts/astra-01.json) | [Answer](02_finite-completion/fugu.md) · [Receipt](02_finite-completion/receipts/fugu-01.json) | [Answer](02_finite-completion/nemotron.md) · [Receipt](02_finite-completion/receipts/nemotron-01.json) |
| [3. What would force one more glyph?](03_glyph-growth/prompt.md) | [Answer](03_glyph-growth/astra.md) · [Receipt](03_glyph-growth/receipts/astra-01.json) | [Answer](03_glyph-growth/fugu.md) · [Receipt](03_glyph-growth/receipts/fugu-01.json) | [Answer](03_glyph-growth/nemotron.md) · [Receipt](03_glyph-growth/receipts/nemotron-01.json) |
| [4. Can a receiving system both read and update the old answer?](04_read-and-update/prompt.md) | [Answer](04_read-and-update/astra.md) · [Receipt](04_read-and-update/receipts/astra-01.json) | [Answer](04_read-and-update/fugu.md) · [Receipt](04_read-and-update/receipts/fugu-01.json) | [Answer](04_read-and-update/nemotron.md) · [Receipt](04_read-and-update/receipts/nemotron-01.json) |
| [5. Who answered this choice?](05_who-answered/prompt.md) | [Answer](05_who-answered/astra.md) · [Receipt](05_who-answered/receipts/astra-01.json) | [Answer](05_who-answered/fugu.md) · [Receipt](05_who-answered/receipts/fugu-01.json) | [Answer](05_who-answered/nemotron.md) · [Receipt](05_who-answered/receipts/nemotron-01.json) |
| [6. Which Woland receipt can travel to an executor?](06_woland-receipt/prompt.md) | [Answer](06_woland-receipt/astra.md) · [Receipt](06_woland-receipt/receipts/astra-01.json) | [Answer](06_woland-receipt/fugu.md) · [Receipt](06_woland-receipt/receipts/fugu-01.json) | [Answer](06_woland-receipt/nemotron.md) · [Receipt](06_woland-receipt/receipts/nemotron-01.json) |
| [7. Can a reader reproduce the MUB verdict and its justification?](07_mub-leaf/prompt.md) | [Answer](07_mub-leaf/astra.md) · [Receipt](07_mub-leaf/receipts/astra-01.json) | [Weekly limit · pending](07_mub-leaf/receipts/fugu-01.json) | [Answer](07_mub-leaf/nemotron.md) · [Receipt](07_mub-leaf/receipts/nemotron-01.json) |
| [8. Which part of a frozen Genesis result can be reused?](08_frozen-genesis/prompt.md) | [Answer](08_frozen-genesis/astra.md) · [Receipt](08_frozen-genesis/receipts/astra-01.json) | [Weekly limit · pending](08_frozen-genesis/receipts/fugu-01.json) | [Answer](08_frozen-genesis/nemotron.md) · [Receipt](08_frozen-genesis/receipts/nemotron-01.json) |

The archive contains **8 Astra, 6 Fugu and 8 Nemotron answers** across eight prompts. Sakana declined prompts 07, 08 after its weekly subscription limit. Its receipts identify 2026-12-07 00:00 UTC as the next retry window.

## What was sent

Each call started a fresh conversation with one user message. Its UTF-8 bytes are in the corresponding `prompt.md`. All three providers received the same common instruction, numbered guide section (including its worked controls), local atlas packet, depth-two term cluster and selected source excerpts. Prompt 7 also includes per-pattern statuses for all 215 decisions across the 16 deposited leaves of MUB seed 2312. The providers received no tools or other agents’ answers in these requests.

NVIDIA served `nvidia/nemotron-3-ultra-550b-a55b` through its streaming chat-completions endpoint. Each request sent the saved prompt as the sole user message, used the provider’s default reasoning settings and allowed up to 16,384 output tokens. Its receipt records the returned model, finish reason and stream terminator.

The guide came from commit `5f82485f643f6ed0be130d170f2d2ecac7887490`, its cited repository edition from `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`, and the local atlas packets from `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`. Relative links quoted inside a prompt belong to the original source document at its cited revision. [Pinned guide](https://github.com/dbccpage/omega_codex/blob/5f82485f643f6ed0be130d170f2d2ecac7887490/atlas/archive/000_genesis/docs/corpus_integration_prompts.md)

## Reading an attempt

Each prompt folder has a `receipts/` directory. Each attempt records the requested model and effort, output cap, transport mode, request digest, and submission time. Completed attempts also identify the returned model, provider response ID, usage when reported, and digest of the answer text. The answer file contains the provider’s final text as returned. An incomplete attempt retains its own receipt and any partial answer. The guide’s example answers were visible to all three agents; agreement with those answers is not an independent discovery.

Run the offline check from the repository root:

```sh
python -B experiments/0_u0_u1_genesis_results/verify.py
```

An outstanding request produces a nonzero exit status. The check reconstructs each request from its prompt and settings, checks the answer bytes against their receipts, reconciles the index with the prompt folders, answers and attempts on disk, and reports the number of completed responses. The [batch index](batch.json) lists the participating agents and the eight input digests.

## Adding another agent

Reuse each `prompt.md` verbatim for a comparable run. Add a distinct agent or run name, its answer file, and its numbered receipts alongside the existing files. Record the run in the batch index and add an answer column here. A changed prompt or evidence packet belongs in its own edition with its own input digest. Leave interpretation and project decisions to the later comparison.

## Follow-up experiments

[What can a party recover from a finite record?](finite_record_controls/README.md) gives executable tests for predicting a next reading, distinguishing two tensors, and counting resets. It compares the prediction test with Liv and Tom’s two filing sheets.
