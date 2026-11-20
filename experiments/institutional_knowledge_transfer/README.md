# Institutional knowledge transfer

Can an institution use an answer that its source can always retrieve? This investigation follows the answer through its permitted channel to the actor who must interpret it, check it, teach it or act on it. The source stays correct in the successful and the failed encounters.

**Open the [interactive map](visualization/map.html) or read the [research report](research_report.md).** The [archive reader](audit/archive_index.html) gives all 238 historical LGGR source spans from the eight supplied papers. Each maps back to its paper and ledger. The [proof with the three-symbol example](audit/protocol/Bound.md) is a short route into the mathematics.

| Find | Files |
|---|---|
| Sourced claims and exact terms | [Claim ledger](claims.yaml) · [CSV crosswalk](claim_map.csv) · [Terms](terms_ledger.yaml) · [Open obligations](obligations.yaml) |
| Map and underlying data | [Offline map](visualization/map.html) · [Overview SVG](visualization/map.svg) · [PNG](visualization/map.png) · [Complete SVG](visualization/all.svg) · [Graph data](knowledge_graph.json) · [Schema](graph.schema.json) |
| Foundation and scope | [Five candidate claims](audit/protocol/Attribution.md) · [Formal audit](audit/formal/README.md) · [Eight-paper source audit](audit/lggr/sources.json) · [Companion manuscripts](audit/applications/inventory.json) |
| Performed checks | [Encounter models](audit/encounters/Model.md) · [Independent adversarial audit](audit/adversary/README.md) · [Formal proof receipt](receipts/formal_new.json) · [Validation report](validation_report.json) |
| Provenance | [Source manifest](source_manifest.json) · [Working and named editions](receipts/editions.json) · [Historical LGGR references and cycles](audit/lggr/raw_dependencies.json) |

## Reading the evidence

A **proved** row states its terms and distinguishes a written argument, a source-inspected proof, a historical kernel receipt and fresh elaboration. A **checked** row identifies the exhaustively enumerated cases or the particular stored fixture. A **refuted** row keeps the source wording and a witness against it. Empirical proposals, chosen terms and open bridges have their own standings. Numbers in the graph's IK-CLM namespace belong to this investigation. Historical LGGR registrations and Omega DER/OWE identifiers retain their separate meanings. The ledgers with a `.yaml` suffix use JSON syntax, a YAML 1.2 subset readable without additional packages.

Horizontal position in the map measures dependency depth. The vertical bands distinguish primitive constructions, records, transmission, receiver performance and institutions. Registry links, source citations, empirical interpretations and proposed bridges confer no mathematical support. The complete machine graph retains the raw typed relations. Historical source-graph cycles and their inspection domain are recorded separately. Static exports use the same data as the interactive view.

## Replay

The corpus auditor checked the eight LGGR packages and built the graph views. A separate auditor inspected the primitive and Lean dependencies. The encounter researcher built the oracle, learner and network models. A second wave independently attacked the network and teaching bounds and validated the source-to-graph mappings and displays. The research report integrates the results with the communication, RSI, Bell and institutional manuscripts.

Run from the root of the Omega checkout. Use Python 3.10+ with Pillow for rendering, Node for the independent adversarial replay, and `rustc` for the small brute-force cross-check. Opening the HTML requires only a browser. The original working edition is `245a3c538d1235f2f9640addec3c96afbcb653d3`; the named source checkout compared here is `18104e53a94f4f4bd585a6f6f81a24b3aa73230e`. Both Git objects are required to regenerate the edition comparison.

```powershell
$study = 'experiments/institutional_knowledge_transfer'
python -B "$study/python/encounters.py" --verify
python -B -O "$study/python/encounters.py" --verify
python -B "$study/python/check_bound.py"
python -B "$study/audit/lggr/python/audit_sources.py" --check
node "$study/audit/adversary/js/replay.mjs"
python -B "$study/python/render_map.py" --check
python -B "$study/python/validate.py"
```

The [independent network replay](audit/adversary/README.md) reconstructs the scheduled runs from explicit budgets and endpoints. The [formal replay guide](audit/formal/README.md) gives the exact narrow Lean command and the optional cache path. It checks the pinned 4.33.0 compiler, source closure and axiom output before reusing compiled modules. The historical 4.35.0 paper estates and missing Bell dependency have separate edition receipts. Follow the repository's active-build and cache rules before invoking the kernel check. The scoped Rust binary uses a disposable temporary path.

The [browser receipt](visualization/browser_receipt.json) records the local desktop and mobile tests. With Playwright available to Node and an installed Chromium browser, run `node experiments/institutional_knowledge_transfer/visualization/browser_check.cjs`. The [ancestry view](visualization/ancestry.svg) and [open-bridge view](visualization/bridges.svg) are also available as standalone figures.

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
