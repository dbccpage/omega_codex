# Institutional knowledge transfer

Can an institution use an answer that its source can always retrieve? This investigation follows the answer through its permitted channel to the actor who must interpret it, check it, teach it or act on it. The source stays correct in the successful and the failed encounters.

**Open the [interactive map](visualization/map.html) or read the [research report](research_report.md).** The [archive reader](audit/archive_index.html) gives all 238 historical LGGR source spans from the eight supplied papers. Each maps back to its paper and ledger. The [proof with the three-symbol example](audit/protocol/Bound.md) is a short route into the mathematics.

| Find | Files |
|---|---|
| Sourced claims and exact terms | [Markdown claim ledger](paper_claim_ledger.md) · [Machine claim ledger](claims.yaml) · [CSV crosswalk](claim_map.csv) · [Terms](terms_ledger.yaml) · [Open obligations](obligations.yaml) |
| Map and underlying data | [Offline map](visualization/map.html) · [Overview SVG](visualization/map.svg) · [PNG](visualization/map.png) · [Complete SVG](visualization/all.svg) · [Graph data](knowledge_graph.json) · [Schema](graph.schema.json) |
| Foundation and scope | [Five candidate claims](audit/protocol/Attribution.md) · [Formal audit](audit/formal/README.md) · [Eight-paper source audit](audit/lggr/sources.json) · [Companion manuscripts](audit/applications/inventory.json) |
| Performed checks | [Encounter models](audit/encounters/Model.md) · [Independent adversarial audit](audit/adversary/README.md) · [Formal proof receipt](receipts/formal_new.json) · [Validation report](validation_report.json) |
| Provenance | [Source manifest](source_manifest.json) · [Working and named editions](receipts/editions.json) · [Historical LGGR references and cycles](audit/lggr/raw_dependencies.json) |
| Synthesis | [Maintained synthesis report](synthesis_report.md) |

## Reading the evidence

A **proved** row states its terms and distinguishes a written argument, a source-inspected proof, a historical kernel receipt and fresh elaboration. A **checked** row identifies the exhaustively enumerated cases or the particular stored fixture. A **refuted** row keeps the source wording and a witness against it. Empirical proposals, chosen terms and open bridges have their own standings. Numbers in the graph's IK-CLM namespace belong to this investigation. Historical LGGR registrations and Omega DER/OWE identifiers retain their separate meanings. The ledgers with a `.yaml` suffix use JSON syntax, a YAML 1.2 subset readable without additional packages.

Horizontal position in the map measures dependency depth. The vertical bands distinguish primitive constructions, records, transmission, receiver performance and institutions. Registry links, source citations, empirical interpretations and proposed bridges confer no mathematical support. The complete machine graph retains the raw typed relations. Historical source-graph cycles and their inspection domain are recorded separately. Static exports use the same data as the interactive view.

## Replay

The corpus auditor checked the eight LGGR packages and built the graph views. A separate auditor inspected the primitive and Lean dependencies. The encounter researcher built the oracle, learner and network models. A second wave independently attacked the network and teaching bounds and validated the source-to-graph mappings and displays. The research report integrates the results with the communication, RSI, Bell and institutional manuscripts.

The published validation report binds the study tools as well as the outputs and corpus. To verify that report from a later checkout, run the validator in a detached worktree at the published head. Run the maintained eight-volume auditor from the current checkout against the same source worktree. Its path order reproduces the published inventory on Linux and Windows.

```sh
git -c core.autocrlf=false worktree add --detach ../omega-transfer-425 4562c2996d3d0ce892257a4d26b6da116e545540
python -B ../omega-transfer-425/experiments/institutional_knowledge_transfer/python/validate.py
python -B atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_knowledge_transfer/audit/lggr/python/audit_sources.py --check --source-checkout ../omega-transfer-425
```

From this checkout, without adding a worktree, the same tools take an explicit mode. `published` reads the bundle at `4562c2996d3d0ce892257a4d26b6da116e545540` and the working sources at `245a3c538d1235f2f9640addec3c96afbcb653d3`. Each path is resolved in the Git tree that supplied its digest. A same-byte move passes. A changed digest, a missing object, and a stale import do not. At `245a3c53` the retention receipt is `dag/derivations/integration/lean_receipts/retention_and_refusal_verification.json`, before the `evidence/` relocation. `current` audits a named revision and reports changed bytes, moved paths, stale spans, and unsupported claims. It writes no edition report. The workspace default of `validate.py` and `audit_sources.py --check` still reproduces the three failures recorded by the 2026-11-26 review.

```powershell
$study = 'atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_knowledge_transfer'
python -B "$study/python/validate.py" --mode published
python -B "$study/python/validate.py" --mode current
python -B "$study/python/test_edition_resolve.py"
python -B "$study/audit/lggr/python/audit_sources.py" --mode published
python -B "$study/audit/formal/python/replay.py" --mode current
python -B "$study/audit/formal/python/replay.py"
```

The last command is the maintained formal driver on the historical inputs. It uses the pinned Lean 4.33.0 toolchain. `--record` is rejected in `current` mode and is not part of a drift audit.

For the individual checks below, run from the published worktree. Use the eight-volume command above for the inventory check. Use Python 3.10+ with Pillow for rendering, Node for the independent adversarial replay, and `rustc` for the small brute-force cross-check. Opening the HTML requires only a browser. The original working edition is `245a3c538d1235f2f9640addec3c96afbcb653d3`; the named source checkout compared here is `18104e53a94f4f4bd585a6f6f81a24b3aa73230e`. Both Git objects are required to regenerate the edition comparison.

```powershell
$study = 'atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_knowledge_transfer'
python -B "$study/python/encounters.py" --verify
python -B -O "$study/python/encounters.py" --verify
python -B "$study/python/check_bound.py"
node "$study/audit/adversary/js/replay.mjs"
python -B "$study/python/render_map.py" --check
python -B "$study/python/validate.py"
```

The [independent network replay](audit/adversary/README.md) reconstructs the scheduled runs from explicit budgets and endpoints. The [formal replay guide](audit/formal/README.md) gives the scoped Lean command and stale-library regression. Lean 4.33.0 builds its private project library from the audited Git source bytes and reports the types and axioms of the actual imported declarations. The historical 4.35.0 paper editions and the missing Bell dependency have separate receipts. The Rust cross-check compiles a disposable binary.

The portable `render_map.py --check` checks the four SVG views, the interactive HTML and the overview PNG against the graph. It uses Python's standard library. It verifies node and edge identities, labels, ranks, geometry, page links and raster samples. To check a new rendering on another platform, render with `--output <directory>` and then run `--check --output <directory>`. A byte-for-byte rebuild uses `--check-bytes`. The reference environment uses Pillow 13.0.0, FreeType 2.14.3, zlib 1.3.1.zlib-ng and BASIC text layout with Segoe UI, Segoe UI Bold, Consolas and Georgia. The [renderer](python/render_map.py) checks the individual font SHA-256 digests.

To record a successful Lean or Rust replay, add `--record` to its command. The `source_revision` identifies the historical corpus. The `execution_revision` identifies the checkout that executed the replay, and `execution_inputs` binds the experiment sources and recording scripts to that commit. Use a checkout with those inputs committed and the audit revisions available. Recording refreshes the affected receipt hashes in the study manifest and runs the full study validator before accepting the new validation report. A subsequent `python -B "$study/python/validate.py"` checks the recorded bundle without writing.

The [browser receipt](visualization/browser_receipt.json) records the local desktop and mobile tests. With Playwright available to Node and an installed Chromium browser, run `node atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_knowledge_transfer/visualization/browser_check.cjs`. The [ancestry view](visualization/ancestry.svg) and [open-bridge view](visualization/bridges.svg) are also available as standalone figures.

To rebuild the human-facing ledgers and visuals after an intentional change to the underlying evidence, use the following order. The source-audit and encounter scripts provide their own explicit recording switches. Regenerating the presentation alone does not execute a mathematical proof.

```powershell
python -B "$study/python/corpus.py"
python -B "$study/python/theses.py"
python -B "$study/python/application_receipts.py"
python -B "$study/python/build_graph.py"
python -B "$study/python/provenance.py"
python -B "$study/python/archive_index.py"
python -B "$study/python/render_map.py"
python -B "$study/python/validate.py" --record
```

The experiment uses local-order finite fixtures. None of the receipts is a human-subject outcome, a general intelligence score or a formal derivation of experience. All investigation files are local to this folder.

The [handoff studies](../README.md) extend the named encounter model. [Teaching after loss](../228_teaching_after_record_loss/teaching_after_record_loss.md) prices missing worked examples. [Establishing referents](../225_how_many_referents_must_be_shared/how_many_referents_must_be_shared.md) prices aligned meanings. [Coding for a writer](../227_coding_for_a_writer/coding_for_a_writer.md) changes the receiver’s target to an authorized disposition.

## Papers by question

- [What one message can convey](audit/protocol/paper.md)
- [What a recipient can decide on a fixed network](audit/encounters/paper.md)
- [What four paid examples teach after disconnection](audit/adversary/paper.md)
- [What the eight-volume source audit establishes](audit/lggr/paper.md)

## Editions and navigation

The graph, evidence receipts and recorded figures identify the files as they stood when the study ran. The published edition and its tool inputs can be inspected together at the [published revision](https://github.com/dbccpage/omega_codex/tree/4562c2996d3d0ce892257a4d26b6da116e545540/experiments/institutional_knowledge_transfer).

The saved HTML views preserve the source links and browser receipt of their edition. Open them in the [pre-move checkout](https://github.com/dbccpage/omega_codex/tree/2700125bced143ffa796689151bad69553e2f606/experiments/institutional_knowledge_transfer) to follow their edition-specific links. The four papers above link to the evidence at its archive paths. The source-index generator uses the archive layout when rebuilding the index.

The direct JavaScript replay reports a source-digest difference for the network implementation relative to the stored receipt. Running the replay in a disposable copy reproduces its schedules, routes, teaching counts and controls. The Node version and the digest of the network source differ. The original receipt is retained for comparison.
