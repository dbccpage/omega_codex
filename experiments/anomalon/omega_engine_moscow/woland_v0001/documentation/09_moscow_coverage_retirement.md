# Moscow source coverage and retirement disposition

**AuthorityEffect:** None
**authorized_by:** null

**Terms:** This disposition `holds_on` the v013 implementation base
recorded in the v013 receipt and on the roadmap in
`07_roadmap_v013_v025.md`. It records, for each Moscow source group,
the disposition, the maintained owner or milestone, and the evidence
status. **Retirement itself is a separate, reviewable change** after
the replacement is available at a stable revision. Nothing is deleted
by this document.

**Coverage honesty:** `woland_v0000/` is grouped by subtree below,
with a file count per group (403 tracked paths in total at the v013 base, matching the inspected baseline). Coverage is grouped, not per-file: the
per-file record remains `01_coverage_ledger.md` in this directory
(exact LF-normalized path/byte match, checked by
`../tests/test_woland_documentation_set.py`). The seven named
documents are listed individually. Blob ids are recorded at deletion
time against the pinned pre-deletion commit; this disposition records
paths, sizes, and owners.

## Allowed retirement scope (exact)

1. The subtree `experiments/anomalon/omega_engine_moscow/woland_v0000/`.
2. The seven files:
   - `experiments/anomalon/omega_engine_moscow/0_woland_retinue_solver.md`
   - `experiments/anomalon/omega_engine_moscow/woland_crate_boundary_review.md`
   - `experiments/anomalon/omega_engine_moscow/woland_retinue_v01_outline.md`
   - `experiments/anomalon/omega_engine_moscow/woland_v001_design_and_build_review_prompt.md`
   - `experiments/anomalon/omega_engine_moscow/woland_v0001/V001_REVIEW_PACKET.md`
   - `experiments/anomalon/omega_engine_moscow/woland_v0001/roadmap_v002_v010.md`
   - `experiments/anomalon/omega_engine_moscow/woland_v0001/grok.md`

Kept, not retired: `woland_v0001/design.md`, the `documentation/`
directory (including this file), the `archive/` sibling
(`archive/woland_v001_design_and_build_review_prompt.md`, 38,402 B),
the prototype `experiments/pfp/operads/code/pfp_operads/subcolours.rs`,
and the historical Rust versions `src/rust/omega_engine/woland_v001`
through `woland_v012`. A name or basename match outside this
allowlist is outside the retirement.

## `woland_v0000/` groups

| Group | Files | Disposition | Maintained owner / milestone | Evidence status |
|---|---|---|---|---|
| `woland_v0000/woland_swarm/` | 45 | Retire after replacement checks. Decision and losing-ideas ledgers read together with the scoped Python/Lean tests. Preserved: host-side blind proposal isolation, checked handoffs, independent two-signal evidence, exact budget/arithmetic, tape guards, scalar vs set-valued tower distinction, `IsolationUnavailable` scope. | v013 (tape, budget, quarantine, tower contracts); v018 blind handoff; v021 evidence-bound screening | Design material + scoped tests; executable behavior now in v013 profiles, parity-checked |
| `woland_v0000/005_oewoland/` | 55 | Retire after replacement checks. Kept as contracts: declared human projection with loss ledger, graph tasks, gate receipts binding DDC bytes, independent checker replay in the deterministic miner. Curriculum/cast/provider descriptions are reference material. | v020 projection/graph repair; v022 deterministic mining; unresolved verification/custody terms carried into v020 | Design material; unresolved terms recorded, not closed |
| `woland_v0000/04_woland_workflows.md` + `woland_v0000/swarm/` | 11 (10 + the root file) | Retire after replacement checks. Preserved: proposer/evaluator/authorizer separation, one-license/one-change test-only result via existing `code/rust/three_role_gate`, bounded gluing and stasis counterexamples with their terms. | v023 checked gluing; v024 one-change authority boundary | Design material; finite evidence distinct from licensed action |
| `woland_v0000/architecture_review/` + `woland_v0000/swarm3_pilots/` | 292 (255 + 37) | Retire after replacement checks. Kept as scoped fixtures: frozen claims, independent falsification, rechecking after byte changes, TFQ-2520 local-to-global counterexample, DER-10568 catalogue/unit/link distinctions, WF52 custody drift, WF53 no-delivery-delta controls. Deterministic fixture handoffs preferred to old live runner wrappers. | v019 scoped evidence replay | Recorded pilot evidence; historical receipts stay reachable by immutable reference |
| `woland_v0000/` root files | 0 additional (the one root file is `04_woland_workflows.md`, counted above) | Retire with the subtree. | Per-file owner recorded in `01_coverage_ledger.md` | Grouped coverage; see ledger |

## The seven named documents

| Source | Size | Disposition | Owner / milestone | Evidence status |
|---|---|---|---|---|
| `0_woland_retinue_solver.md` | 26,696 B | Retire after its finite pieces land. Retained contracts: explicit demand/report/witness/terms, exact arithmetic, repair-before-lift, refusal and `OracleNeeded`, loss/transport receipts, acyclic solution record. Imports and evidence classes (verifier-produced, model-proposed, fixture) documented separately. | v016, v020, v023 | Specification; no executable implementation claimed |
| `woland_crate_boundary_review.md` | 21,757 B | Retire after WCB-01–08 and WCB-R1–R6 are tracked individually to closure or to a milestone ticket. Carried: thin dependency graph, opaque envelope, byte transport vs seat orchestration, budget hold, canonical float policy, immune port ownership. Live crate edges re-inspected at v013 base. | v013, v014, v017, v025 | Review record; HTTP/reviewer outputs keep their evidence limits |
| `woland_retinue_v01_outline.md` | 28,995 B | Retire after the receipt decision lands. Preserved: five blind roles, stage/input matrix, continuation on the pending candidate, stop rules, receipt sealing, source-bound dry-run cases. The JSON-null receipt gap vs v001 `receipt` is a versioned decision under v015. | v015, v018 | Design outline; compared against Python host and Rust v001 |
| `woland_v001_design_and_build_review_prompt.md` | 431 B | Retired pointer already: archived handoff and scorecard preserved at `archive/woland_v001_design_and_build_review_prompt.md`. Redirect still-used readers to the consolidated design or the immutable archived source after recording link disposition. | v025 (link check) | Pointer only; archive kept |
| `woland_v0001/V001_REVIEW_PACKET.md` | 5,331 B | Retire after receipt construction/replay lands. Preserved as historical record: canned five-seat dry-run, five mined groups, zero kept/dropped antibodies, zero calls, integer zero cost, recorded command results, MUB outcome "no progress". Not combined with the three-ID NEXT-W-1 replay. | v013, v015 | Historical observation, not a performed replay |
| `woland_v0001/roadmap_v002_v010.md` | 10,300 B | Retire after the version crosswalk is recorded here and in `07_roadmap_v013_v025.md`. Each capability/demo/falsifier/open item preserved in the crosswalk; v008 records the superseded five-seat draft and the executable 22-seat Teamwork binding. | v013 (contracts), v014–v025 (continuation) | Roadmap record; superseded by 07_ |
| `woland_v0001/grok.md` | 15,483 B | Retire after its instructions are routed. Retained: mock-free Rust-to-Python dry-run, file ownership, sealed evidence, small-slice review. Old timebox/provider run is historical; the new handoff uses offline evidence. | v015 (intake/replay gaps), v017 (durable transport recording) | Historical instructions |

Kept: `woland_v0001/design.md` (23,672 B) remains the active
architecture entry point; its current decisions are updated with
source and receipt links, older descriptions preserved as dated
observations.

## Retirement gates (all must pass before any deletion)

1. **Prose-only files:** a built owner with evidence, or a durable
   v014–v025 ticket carrying the useful contract, its
   counterexample, provenance, and open terms. A plan carries the
   decision and the future test; implementation is reported
   separately.
2. **Executable sources / test data:** checked parity in a maintained
   target, or a recorded disposition that the source is historical
   and no live reader relies on it. Exact old evidence stays
   reachable by immutable source and blob references. Byte/schema
   requirements for fixtures used by live runners are recorded.
   Archived links in active docs are resolved; immutable historical
   receipts stay intact.
3. **Reference search:** tracked text, Markdown links, symlinks,
   manifests, scripts, CI, tests, embedded files, and generated
   indexes searched for each full path, relative alias, and filename.
   Known readers include `woland_v009/NOTE.md`,
   `woland_v005/runs/NEXT-W-1/PRODUCT_PLAN.md`, and
   `documentation/03_team_woland_v0001.md` through
   `06_opponent_open.md`, plus the active old roadmap and
   retired-pointer links.
4. **Documentation-set checker:**
   `woland_v0001/tests/test_woland_documentation_set.py` currently
   requires two `woland_v0000` roots on disk and an exact
   LF-normalized path/byte match to `01_coverage_ledger.md`. Before
   deletion, replace the historical root walk with verification
   against a pinned Git snapshot or an equivalently verified
   immutable source inventory. Current documentation and references
   are checked separately. Substantive vocabulary and
   source-coverage checks stay, in both passing and
   omitted/mismatched-entry cases.
5. **Dry-run then delete:** dry-run the exact deletion in a clean
   checkout; run v013's locked offline suites, the retained-source
   and OP-18 parity tests, the documentation check, and the CI gates
   covering changed paths. Then remove the allowlisted tracked paths
   in the final cleanup change, re-run the same checks on the
   resulting tree, and record the diff, replacement owners, receipts,
   open items, and rollback commit in this directory. Deletion stays
   pending for any uncovered path.

## Open obligations carried forward

`RQ-WOL-04` (scheduler merge), `DX1` (production signing), `OBS-04`
(tape drift), `OBS-11` (two-signal live path), `CHAL-12`, and
`NEXT-W-1` remain OPEN. No disposition above closes one.
