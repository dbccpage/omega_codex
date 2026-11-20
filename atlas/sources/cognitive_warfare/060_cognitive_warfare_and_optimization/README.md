# Cognitive warfare and optimization: preserve the ability to learn

**Research paper — draft 0.1, 2026-11-02.** Jeremy H. Carroll.

Paper 005 in the [papers index](../README.md). This is the first local
application-research DAG, not a replacement for the Genesis-to-Reality derivation
ledgers. It extends the existing [research programme](../../../documentation/programme/README.md):
can intelligence stick and grow? The bundle was moved here from the retired
`research/2026-11-02_cogwar_optimization/` directory; its data files are unchanged
except one self-referencing evidence path in `dag.json`.

## Thesis

The proposed tools should help an actor or institution preserve correct, usable
distinctions, discover when its sources or rules fail, and recover without silently
promoting agreement, a checked proof, or a restored file into truth or authority.
Cognitive warfare names deliberate interference with that process. The same observed
failure can arise accidentally; the datasets do not establish hostile intent.

The goal is **correct capability that survives time, handoffs, revision and failure,
and extends to new questions**. Optimize only after stating which capability, whose
resources and which constraints. No universal vulnerability, immunity, intelligence
or wisdom score is proposed.

## Findings of the review

The [review](review.md) audits a user-supplied Gemini Notebook report against the
three imported catalogues. Decision: retain the useful failure hypotheses and
organize experiments; do not bulk-append the report's labels or numerical fields as
established science.

- **What the dataset lacks is not names but evidence.** The three named exploits the
  report proposed are already present, as are several others; the remaining topics
  occur as mentions inside embedded documents. What is missing is claim-level
  provenance, evidence status, explicit mechanisms, competing explanations,
  calibrated measurements and executable controls.
- **Duplicated identities are reported, not resolved.** The catalogues hold 12,398,
  395 and 868 rows with 5,847, 133 and 370 distinct UIDs; 125, 1 and 0 UIDs carry
  differing bodies. Differing bodies require review; they are not all proven errors.
- **Six mathematical corrections** are required before any of the report's
  geometric vocabulary is used: an adjunction is not an inverse or a reality test;
  Maxwell counting is not a cognitive degree-of-freedom measurement; triangle
  agreement is not truth; nonzero circulation is not automatically a conservation
  failure; no universal 61-bit simplex exists; mismatch is not automatically
  cohomology.
- **Native ownership.** Anomalon already has a cognitive-warfare gate and a
  disposition counter, pinned by exact Git blob in
  [native_source_pins.json](native_source_pins.json). Reuse them instead of creating
  a second production gate. They were inspected, not executed.

## Research DAG and first experiment

The [15-node JSON DAG](dag.json) is authoritative for this local research schedule;
[dag.md](dag.md) explains it. Edges schedule prerequisites; they do not assert
causation, theorem implication or completed integration.

The first implementation after this definition is **blind source-error discovery
and repair**, reusing the [longitudinal experiment](../../../documentation/experiments/longitudinal.md).
A competent checklist is an equal competitor. Truth labels stay hidden from policies;
false suspicion is scored as well as missed faults; equal performance is an
informative result. This protocol is defined; the experiment has **not** run.
Pedagogy, actor research, code review, mutation testing and recovery then
instantiate tested mechanisms in their own domains, with their own acceptance tests.

The [case contract](case_contract.md) defines the fields every curated
mechanism/control pair must carry before admission to a benchmark, starting with six
synthetic pairs: borrowed authority, impressive but vacuous checks, correlated
testimony, order-sensitive updates, budget exhaustion, and recovery of obsolete state.

## Files

| File | Role |
|---|---|
| [review.md](review.md) | Review of the Gemini report: dataset gaps, keep/narrow/defer, mathematical corrections, native owner |
| [dag.md](dag.md) | DAG narrative, first experiment protocol, domain adapters, cross-repository ownership |
| [dag.json](dag.json) | Machine-checked research DAG (`cogwar-research-dag/1`) |
| [case_contract.md](case_contract.md) | Proposed curated case contract |
| [catalogue_audit.json](catalogue_audit.json) | Reviewed snapshot of the reproducible lexical coverage and integrity audit |
| [gemini_source.txt](gemini_source.txt) | Original supplied report, byte for byte |
| [source_manifest.json](source_manifest.json) | Size, SHA-256 and attribution of the original report |
| [native_source_pins.json](native_source_pins.json) | Inspected Anomalon source blobs |

The original report is model-generated assertion, not verified findings. The user's
accompanying summary is reviewed alongside it in [review.md](review.md); it is not
silently treated as the same source text.

## Reproduce

From the repository root:

```powershell
python -B tools/audit_cogwar.py --check
python -B -m unittest discover -s tests -p test_cogwar_dag.py -v
```

`tools/audit_cogwar.py` reads this folder (`BUNDLE`). The audit reads three imported
catalogues, rejects malformed input, and checks the reviewed snapshot and DAG
structure. It does not curate conflicting identities, verify psychological
mechanisms, or run the Anomalon gate. The original datasets are unchanged. To
regenerate the audit after an explicit source review, run the default command and
save its JSON output as UTF-8; `--check` never rewrites it.
