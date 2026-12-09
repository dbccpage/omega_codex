# Severe republication review

The `republication-gate` command enumerates 52 obligations derived from the nine
evidence channels in the [canonical review prompt](../../../.agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md).
The versioned catalog is `CATALOG` in `checklist.py`. It is a new explicit
enumeration; the previous wrapper only ran preflight and had no 52-item catalog.

```powershell
python -m anomalon.omega_engine.research_papers.use_cases.paper_review.cli republication-gate `
  --paper-path path/to/package/monograph.md `
  --output _intelligence/review/gate.json
```

Use an explicit monograph path when several Markdown files occupy the root.
Write the JSON receipt outside the package so the audit cannot alter its own
inputs. The command is read-only and does not run package code, tests, notebook
kernels or publication actions.
Existing output files are refused, including aliases of evidence inputs; choose
a fresh receipt filename for each run.

## Results

Each obligation includes its channel, requirement, method, source and result:

- `PASS`: its named static predicate was recomputed from the current bytes.
- `FAIL`: a concrete predicate failed.
- `NOT_VERIFIED`: execution, semantic review, authorization or a missing tool
  prevents this command from establishing the obligation.
- `NOT_APPLICABLE`: the artifact channel is absent and no corresponding
  explicit claim was found. Claimed but missing channels remain blocked.

Any required `FAIL` or `NOT_VERIFIED`, invalid evidence bundle or unsupported
result prevents `PASS`, produces `NOT READY FOR ZENODO REPUBLICATION`, and exits
nonzero. All 52 results remain in the receipt, including when inventory fails.
The snapshot identity covers sorted paths, byte sizes and SHA256 digests; an
additional snapshot after inspection detects ordinary concurrent changes.

Static success does not establish proof validity, authentic execution, visual
quality or permission to publish. The generic command deliberately leaves those
obligations for independent assessment. An overall automated publication PASS
is therefore unavailable until those obligations have independent verification
implementations. This boundary prevents an absent reviewer from silently being
replaced by a successful filesystem check.

## Reusing existing evidence

`--evidence bundle.json` can attach existing reports and raw logs without rerunning
expensive checks. The bundle schema is:

```json
{
  "schema": "omega.paper_review.evidence.v1",
  "snapshot_sha256": "digest from the gate receipt for these exact release bytes",
  "records": [
    {
      "check_id": "C05",
      "path": "visual_inspection.json",
      "sha256": "SHA256 of that evidence file"
    }
  ]
}
```

Paths are relative to the bundle directory. Traversal, symlinks, reparse points,
unknown identifiers, duplicate records and changed digests are rejected. Files
are bounded to 64 MiB each; package snapshots are bounded to 256 MiB total.
Generated caches and egg-info are excluded, with their directory entries still
checked for symlinks before pruning.

Evidence is labeled `RECORDED_PROVENANCE_ONLY`. Its `PASS` fields are never used
to change a check result. Binding an old report to today's snapshot does not
prove that the report was produced from today's files. Independent assessment
must establish that relationship and judge the actual claims. Author approval
is a separate obligation and cannot be inferred from a report or an empty list
of findings.

## Focused regression check

```powershell
python -m pytest -q anomalon/omega_engine/research_papers/tests/paper_review/test_republication_gate.py
```

The regressions include clean-preflight false passes, changed and missing
payloads, malformed manifests, special and duplicate ZIP members, forged evidence
flags, stale evidence bindings, missing claimed Lean projects, ambiguous
manuscripts, concurrent changes and CLI output containment.

## Paper containers and the adversarial loop

`domain/models/paper_review.py` adds an immutable `Paper` review type alongside
the existing `PaperSpecification` publication metadata. A root paper contains
internal papers by stable ID; it remains one publication. Containment has one
parent per internal paper and no cycles. Claims belong to exactly one paper and
form a separate acyclic dependency graph. Cross-references do not duplicate
ownership. Declare the source files, claim premises, evidence grade, reviewed
scope and remaining unreviewed scope explicitly for every component.

The [small executable fixture](fixtures/adversarial_loop/campaign.json) gives
the complete input schema. It demonstrates workflow behavior, not a review of
WDP, PO-000 or FinQM. From the repository root, using a fresh output path:

```bash
python -m anomalon.omega_engine.research_papers.use_cases.paper_review.adversarial_cli replay \
  --manifest anomalon/omega_engine/research_papers/use_cases/paper_review/fixtures/adversarial_loop/campaign.json \
  --repo-root . --output /tmp/adversarial-loop-receipt.json \
  --database /tmp/adversarial-loop.sqlite --run-id fixture-round-1
```

Use the same CLI's `snapshot --manifest campaign.json` command when constructing
a campaign. The snapshot hashes the complete declared paper tree, claims,
premises, dependency IDs and source bindings, excluding review events. For a
new campaign, start with empty event arrays. Each source uses a canonical
repository-relative path and its SHA-256. Source references may include Rust,
Python and Lean files outside the paper's deposit. Include every dependency
whose changes should invalidate a review; undeclared dependencies are not
discovered automatically. No claim of complete inventory follows from replay.

The coordinator assigns explicit claim scopes to separate QM, WDP and Projection
Obstruction adversaries. A Python/Rust/SQL developer owns the requested repairs;
a tester executes the named, source-bound checks. An independent reviewer then
adjudicates the response and cannot approve their own repair. A further failed
attack returns the claim to the coordinator for another repair/recheck round.
The actual three-paper campaign used IDE-delegated agents for these roles. This
CLI validates and replays their records; it does not invoke an LLM, perform
semantic peer review, select a provider, or authorize model spending.

For each round:

1. Freeze the candidate sources and compute the snapshot. Record challenges
   against explicit claim IDs, retaining the counterexample or failed check.
2. Respond with `concede` (repair or narrow the claim) or `rebut` (supply the
   deciding argument). Preserve old events in the historical campaign. Recompute
   source hashes and the snapshot after a repair, then explicitly restate the
   challenge's applicability to the current revision under a new challenge ID.
   A stale challenge blocks closure even with a fresh response and recheck;
   merely refreshing source hashes does not refresh any review event.
3. Obtain a recheck from someone other than the responder and every declared
   author. The challenger may recheck an author's response. Record both its
   outcome and the deciding evidence; `not_verified` does not resolve an issue.
4. Supply independent coverage for every component. Coverage must name exactly
   that component's declared claim IDs and repeat its `review_scope`. Evidence
   must explicitly name each supported claim ID and its matching grade. An
   exact finite computation cannot substitute for a general written argument
   or a Lean check. Each execution record includes command, tool versions,
   exit code, scope and hashed artifacts.
5. Replay the final bytes. Missing coverage, outstanding blocking challenges,
   unreviewed scope and stale or missing artifacts block readiness. Response
   and recheck arrays declare chronological order: the latest response and its
   latest recheck determine each challenge's status. A newer unresolved recheck
   reopens a previously resolved issue.

The result can be `READY_FOR_HUMAN_REVIEW`, `BLOCKED`, or invalid input (CLI
exit codes 0, 1, and 2 respectively). Readiness concerns the declared review
scope. Human reviewers' identities and conclusions remain **attestations**:
hashes neither authenticate an actor nor prove mathematics nor establish that a
reported command ran. Replay executes no supplied command. All receipts keep
`publication_authorized: false`; the separate republication gate and author
approval remain necessary. An empty collection of claims cannot produce a
passing leaf paper.

SQLite is an optional, append-only run projection for querying components and
challenges across iterations. Every insert is transactional; a reused run ID is
refused. Reading recomputes adjudication from the stored bundle and its recorded
custody errors, checks the digests, and compares every relational row with the
receipt. Missing, NULL and mismatched records fail closed. SQL readback reports
a **historical** snapshot; only a fresh replay rechecks current filesystem bytes.
Neither the database nor any older review wrapper is publication authority.

Focused controls:

```bash
python -m pytest -q \
  anomalon/omega_engine/research_papers/tests/paper_review/test_adversarial_review.py \
  anomalon/omega_engine/research_papers/tests/paper_review/test_adversarial_review_sqlite.py
```
