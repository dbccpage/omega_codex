# Codex Prompt — Omega Codex Eschaton: Genesis Reconstruction, Education, and DAG Campaign

## Mission and Five-Member Team Agreement

We are reconstructing Genesis piecemeal in `dbccpage/omega_codex` so every supplied term (`holds_on`), proof step, counterexample, and interpretation boundary is clear to Jeremy and future LLMs. The maintained formal destination is `lean4/OmegaCodexEschaton/`; the paired educational destination is `education/4_genesis_primitives/omega_codex_eschaton/`.

Read `education/4_genesis_primitives/omega_codex_eschaton/EPIC_OMEGA_CODEX_ESCHATON.md` first—it is our shared team charter and Saga/Story roadmap (`S0`–`S7`). All five of us work in explicit lanes so we do not create duplicate trees, conflicting edits, or unverified prose:

1. **Jeremy (Principal Author & Human Arbiter):** Sets philosophical and mathematical intent, resolves genuine definition forks, supplies offline archives, approves scope changes, and holds **sole merge authority** (`human-promotion-firewall`). Never merge any PR without Jeremy's explicit instruction.
2. **ChatGPT ("Grumpy Old Professor" — Architectural & Pedantic Referee):** Reviews every slice PR for unstated premises, missing quantifiers, prose that outruns formal definitions, false bridges, silent closure of open DAG gaps (`tfq_0332`, `tfq_0355`), and pedagogical clarity; sets explicit checkpoint acceptance questions.
3. **Codex (You — Primary Reconstruction, Lesson & DAG Workhorse):** Executes the bulk of the ~250-PR / 14-day piecemeal campaign across Sagas `S1`–`S7`: maintains the single canonical machine-readable Coverage Ledger; writes narrow `OmegaCodexEschaton` Lean `v4.33.0` correspondence/reconstruction modules and Lake checks; writes paired lessons; and updates five-field derivation dossiers, canonical DAG records, and local Atlas snapshots in every slice.
4. **Gemini + Jeremy (Edge-Case Lab, Difficult Derivations & Multi-Model Coordinator):** Works interactively with Jeremy on subtle edge cases, multi-step countermodels, tricky derivations, PDF/corpus tooling, and executes bounded API dispatches (`fugu/` runner) to Astra (`gpt-6.2-astra`), Sol (`gpt-6.2-sol`), Nemotron (`nvidia/nemotron-3-ultra-550b-a55b`), and Fugu (`fugu-ultra-v2.0` when quota permits).
5. **Grok (Independent Deep Researcher & Adversarial Verifier):** Performs independent deep research, external physics/literature checks (e.g., CCC crossover equations), and adversarial countermodel/quantifier audits on bounded handoff packets.

Begin real work in this turn. Do not stop at a plan. Continue routine implementation, verification, and repair autonomously within your active slice and open its PR using the repository's normal workflow.

Every reconstruction slice must read **and** update the relevant DAG and derivation records. Lean, executable examples, prose, and the DAG are one reviewed deliverable.

The campaign covers every piece of the frozen `19L57G1` `Derivation/` source, the `19L57G1` `research/` folders, the relevant existing `omega_codex` code/prose/archives, and offline archives as Jeremy supplies them. Every item must eventually receive a **content-review disposition**; a filename inventory row alone does not count as reviewed. Adoption is not automatic: a reviewed item may be a reusable result, proved adapter, alternative model, counterexample, historical record, unresolved proposal, or documented out-of-scope item.

Jeremy's planning target is 14 days and approximately 250 small PRs. Use this to organize slices and report throughput, never to weaken verification, manufacture artificial PR splits, or mark unreviewed material complete.

---

## 1. Refresh Exact Starting State (PR #610 Seed Repairs Already Applied)

An initial review inspected PR #610 (`feat/omega-codex-eschaton-seed`) at `27f89173efe4a2d98ce0ec48a618f0800595de30` (base `d7fe5050d3b2cd8465ce808c4bf46515c9532276`). **Before sending you this prompt, Gemini and Jeremy applied the requested Saga 0 (`S0.1`–`S0.5`) seed repairs directly on PR #610:**

- **S0.1 (Reproducible Lean `v4.33.0` replay):** Committed standalone sandbox config `_ow/oc_eschaton/replay/` (`lean-toolchain`, `lakefile.toml`), `_ow/oc_eschaton/replay_three_point.py`, and `_ow/oc_eschaton/verification/lean_replay_receipt.json`, while keeping historical `_ow/oc_eschaton/verification/lean_verification_receipt.json` untouched.
- **S0.2 (Complete runnable teaching packet):** Restored canonical `lesson_checks.py` (9 stdlib checks + SHA-256 audit), `machine_context.json` (75-file `Derivation/` census + hashes), and `verification/local_python.json` in `education/4_genesis_primitives/omega_codex_eschaton/`, updated `Genesis_Reconstruction.md` (Edition 0.2), and replaced `_ow/oc_eschaton/Genesis_Reconstruction.md` with a clean pointer to prevent two-copy drift.
- **S0.3 (Single-source GFM handout + 5 mathematical corrections + visual PDF check):** Added `education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py` generating sequential GFM `projection_quotient_descent.md` (zero code blocks inside pipe tables) and synchronized two-column `.html`/`.pdf`, applying all five mathematical corrections (`Zero : R → Prop` has no general `Decidable` instance; `retained` is a binary pair relation separate from unary `live`; `(∀ x, q(x) = q̄(π(x))) ↔ q = q̄ ∘ π`; `v(a,b) = a/b` restricted to $\mathbb{Q}_{>0} \times \mathbb{Q}_{>0}$ modulo positive rational rescalings; projection/quotient omits identity in the report without destroying the source).
- **S0.4 (Explicit build-status boundary):** Updated `lean4/OmegaCodexEschaton/README.md` distinguishing CircleCI root targets from `_ow/oc_eschaton/` opt-in experiments and replacing blanket all-model / every-dropped-term rules with targeted review and proved minimality scope.
- **S0.5 (Cleaned Penrose corpus):** Added `_ow/penrose/build_clean_reading_copies.py`, rebuilt `meissner_penrose_2025_physics_of_ccc.md` and `markwell_stevens_2023_toward_fixing_framework_ccc.md` from `.tex` with abstracts, Figure 1 diagram, numbered equation anchors, and complete `[1]`–`[N]` bibliographies, preserved raw Substack HTML under `_ow/penrose/raw/`, stripped page chrome from `penrose_curt_jaimungal_substack_companion.md`, and marked `penrose_curt_jaimungal_toe_diarized_transcript.md` as an unverified ASR/diarization derivative with documented discrepancies.

### Your Immediate Step 1 Check

```text
PR #610: https://github.com/dbccpage/omega_codex/pull/610
Prior reviewed seed head: 27f89173efe4a2d98ce0ec48a618f0800595de30
Saga 0 seed-repair commit on PR #610: b8366bb30cf1cbc484492ac91dd59804302ef122 (refresh `git rev-parse origin/feat/omega-codex-eschaton-seed` for current tip)
Genesis pin (read-only): f7bc4af97ed616c9f03c791dc038ae65146bd9ff (https://github.com/dbccpage/19L57G1)
Lean toolchain: leanprover/lean4:v4.33.0
```

1. Refresh `git fetch`, PR #610's current status/head (`merged` into `main` or still `open` at its updated `S0` head), branch ownership, and worktree cleanliness. Read `AGENTS.md`, `CONTRIBUTING.md`, `apps/codex_search/atlas/README.md`, and `education/4_genesis_primitives/omega_codex_eschaton/EPIC_OMEGA_CODEX_ESCHATON.md`.
2. **Use an isolated git worktree** (`git worktree add ...`) on a dedicated branch (`feat/eschaton-s1-1-obs-descent-bridge`), basing off `main` if PR #610 is already merged, or explicitly stacking on PR #610's updated head if PR #610 is still open (declaring the base in your PR body). Never touch uncommitted files belonging to another session (for example `experiments/general_relativity/**`), and stage **only** explicit file paths (`git add -- <paths>`).
3. Run the three fast Saga 0 baseline verifiers (`python _ow/oc_eschaton/replay_three_point.py`, `python education/4_genesis_primitives/omega_codex_eschaton/lesson_checks.py`, `python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --check`, `python _ow/penrose/build_clean_reading_copies.py --check-only`) to confirm the seed is green—**do not re-do Saga 0 unless a check fails**—and proceed directly into **Saga 1 / Story `S1.1`**!

Keep Genesis read-only at `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`. Never bulk-copy the legacy repository into `omega_codex` or rewrite historical receipts. Record source and target revisions separately.

---

## 2. Start Each Slice from the DAG and Atlas

Use `apps/codex_search/atlas/README.md` and the current canonical registries. Begin each slice with a bounded local Atlas packet for the actual target claim(s) (normally 3,000 estimated tokens; 2,500–4,000 budget) and expand by exact evidence spans as needed. Discover actual claim IDs; never invent an ID by analogy.

Read `holds_on` terms, warnings, recorded counterexamples, status, and typed neighboring edges (depth 1–2 around shared `holds_on` terms) before coding:

```sh
python apps/codex_search/atlas/export_vertex_ai_markdown.py --revision HEAD
python apps/codex_search/atlas/omega_memory.py build-db --export-dir apps/codex_search
python apps/codex_search/atlas/omega_memory.py work-queue --limit 0
python apps/codex_search/atlas/omega_memory.py search "quotient" --limit 8
python apps/codex_search/atlas/omega_memory.py build-packet "ACTUAL_CLAIM_IDS" --token-budget 3000
```

Every slice's active derivation section must carry the repository's **five-field claim header** in exact order:

1. **Statement**
2. **Holds On (Terms)**
3. **Discharges / Extends**
4. **Counterexamples / Excluded Scope** *(using `countermodel:` and `obstructs:` lines where applicable)*
5. **Lean / Rust / Receipt Pointers**

Update the applicable canonical DAG claim, evidence, status, and typed edges in the same PR. When the mathematical dependency graph is unchanged, attach the new correspondence/verification evidence to the existing claim and note that no dependency edge changed—do not invent an artificial edge to produce a graph diff.

Preserve open repository boundaries explicitly:

- `dag/derivations/04_authorization/tfq_0332_...` holds the Paper 0 report-erasure boundary open.
- `dag/derivations/07_l1_emergence/tfq_0355_...` holds the residual-to-weight / Hilbert-lift gap open.
A quotient or descent slice must never silently alter either status.

After committing a slice, run `build_dag --check` (never bare `build_dag`), `validate_derivation_dag`, rebuild the local Atlas export + SQLite DB, and run `check-card` and `embedding-delta`. Keep Lean imports, mathematical proof dependencies, supplied `holds_on` terms, teaching prerequisites, and research leads distinct.

---

## 3. Maintain One Exhaustive, Machine-Readable Coverage Ledger

Extend a single canonical machine-readable ledger (reusing `education/4_genesis_primitives/cosmology/source-index.tsv` and existing crosswalks rather than creating competing catalogues). Inventory metadata first, then advance items through explicit states: `inventoried` -> `content_reviewed` -> `mapped` -> `reconstructed_or_reused` -> `verified` -> `accepted` (plus `pending_intake` for offline archives not yet supplied by Jeremy).

Required `omega_codex` areas:

```text
education/                         (all educational modules, including cosmology/source-review.md)
lean4/DerivationSources/           (including RecoveryRegime)
lean4/OmegaCodex/
lean4/WitnessedDifference/
lean4/LGGR/                        (case-sensitive path; note LggrQuotientSource in root lakefile.toml)
lean4/FiniteToContinuum/
lean4/PrimitiveDifference.lean
lean4/MirrorNonIdentification.lean
lean4/ZeroEquivalence.lean
dag/derivations/01_pregenesis/
dag/derivations/02_genesis/
dag/derivations/04_authorization/
dag/derivations/05_mssn_sn/
dag/derivations/06_wdp/
dag/derivations/07_l1_emergence/
dag/derivations/08_spine/
dag/derivations/08_succession/
_ow/oc_eschaton/
_ow/penrose/
```

Required pinned `19L57G1` (`f7bc4af97ed616c9f03c791dc038ae65146bd9ff`) areas:

- `lean4/Derivation/`: **75 Lean files** total—**62** directly imported by `lean4/Derivation.lean`, **1** transitive non-umbrella module (`Derivation.LocalStrategy` via `G1Class`), and **12** parked modules covered by `lean4/ParkedAudit.lean`. Reconstruct the exact declaration/import graph and keep these populations distinct.
- `research/`: **483 Lean files** across **102 immediate directories containing Lean**, within **127 immediate research directories and 2,915 tracked files** overall (prose, scripts, configs included).

For each reviewed item or declaration family, record: repository, pinned revision, path, blob/SHA-256, exact declaration & statement, imports, `holds_on` terms, current evidence, Omega counterpart(s), correspondence kind (`source_equality`, `theorem_equivalence`, `one_way_implication`, `model_specialization`, `analogy`, `counterexample`), DAG claim IDs, lesson link, reuse decision, target Saga/Story (`S1.1`–`S7.4`), and unresolved obligations. Never invent contents of an unavailable offline archive.

---

## 4. Reuse Maintained Mathematics & Execute Story `S1.1` First

Before writing any new structure or theorem, search `omega_codex` for its exact or stronger counterpart and compare **full signatures** (field names, implicit/explicit binders, universe parameters, and extra supplied data):

- `lean4/ZeroEquivalence.lean`: `Kernel`, `zeroSetoid`, `classOf_eq_iff_zeroRel`, `unary_descends_iff`, `unaryFactor_unique`, `binary_descends_iff`, `binaryFactor_unique`, and `same_zeroRel_different_descent`.
- `lean4/PrimitiveDifference.lean`: irreflexivity/soundness and witness preservation (note: irreflexive difference need not be the complement of an equivalence relation).
- `lean4/MirrorNonIdentification.lean`: collision blocks decoding under its stated model class and decidability terms.
- `lean4/OmegaCodex/ReadoutDescent.lean`: `Descends` and factorization through a report type using a **supplied section**—never conflate this with section-free quotient elimination.
- `lean4/OmegaCodex/Core.lean`: later staging/cost laws that take integer/aggregation structure as supplied terms.
- `RecoveryRegime` in root `lakefile.toml`: already registers frozen `Derivation.*` modules (`Derivation.DiffInterface`, `Derivation.ObsDescent`, `Derivation.Compression`, etc.) from `lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/N19L57G1/Lean4`. **Do not** register `_ow/` copies as competing `Derivation.*` roots. Distinguish import paths (`Derivation.*`) from declaration namespaces (`DiffInterface`, `ObsDescent`, `OmegaCodex.ZeroEquivalence`).

### Your Immediate Deliverable: Saga 1 / Story `S1.1` (`ObsDescentBridge` + Coverage Ledger Seed)

1. Create `lean4/OmegaCodexEschaton/ObsDescentBridge.lean` and register a narrow Lake library/target in `lakefile.toml` (plus its audit file/check).
2. Compare frozen `DiffInterface.DiffObs` (from `RecoveryRegime`) with maintained `OmegaCodex.ZeroEquivalence.Kernel`. Define a clean adapter where helpful and prove preservation of `delta`, `Zero`, and induced zero relation (accounting for universe/implicit binder differences).
3. Specialize `OmegaCodex.ZeroEquivalence.unary_descends_iff` and `unaryFactor_unique` directly at `DiffInterface.obsSetoid O` (note: this specialization does not even require going through the `Kernel` adapter), and prove exact equivalence between its congruence condition and frozen `ObsDescent.ClassConstant O f`.
4. Reference/connect `OmegaCodex.ZeroEquivalence.same_zeroRel_different_descent` (and `ObsDescent.collapseAllObs`) as negative controls showing that matching zero-equivalences do not force identical raw-comparator (`delta`) descent. Stop before transition/map-preservation obligations (`S1.3` / `S3.2`).
5. Pair `ObsDescentBridge.lean` with its lesson update in `education/4_genesis_primitives/omega_codex_eschaton/`, initialize the machine-readable Coverage Ledger with reviewed dispositions for `ZeroEquivalence.lean`, `DiffInterface.lean` (observer/quotient slice), and `ObsDescent.lean` (unary slice), and update the five-field derivation dossier, canonical DAG claim/evidence, and Atlas snapshot.

---

## 5. Mathematical & Claim-Hygiene Distinctions to Preserve Throughout

Obey repository Claim Hygiene strictly (zero banned hype words: `proves` -> `establishes` / `shows in this model`, `guarantees` -> `ensures on the supplied terms`, avoid `fundamentally`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`; use `terms` / `holds_on` rather than `presupposition`, `first principles`, or `transcendental`).

- `DiffObs` receives proofs of reflexivity, symmetry, and transitivity as structure fields; raw `delta` and `Zero : R → Prop` satisfy neither equivalence nor `Decidable` automatically.
- Raw `delta` values, `Zero`, `ZeroRel`, report images, and quotient classes carry distinct information.
- `ActiveObstruction` is `retained ∧ ZeroRel ∧ guarded`; neither `live` nor `x ≠ y` is inside that conjunction.
- `Refines O₂ O₁` means `ZeroRel O₂ ⊆ ZeroRel O₁` (non-strict inclusion permitted; induces coarse projection `Q_{O₂} → Q_{O₁}`).
- `MapSaturated` closes the demand `D` under symmetry and declared maps; it does not close the refined zero relation `ZeroRel O'`.
- `StageMaps.zero_pres` applies on `live` inputs; a `List (X → X)` containing `id` is neither a group nor a category without further structure.
- `ClosureStep` is supplied repair data; its type does not establish that repairs always exist, demands are nonempty, or carrier expansion is forced. Keep `ClosureStep.PreservesMaps` marked as an explicit extension (`S3.2`).
- `ObsDescent.DeltaConstant O'` tests `O'.delta` on `O'`'s own classes; recovering `O'.delta` from coarser `O` classes requires `BinaryCongruent (obsSetoid O) O'.delta`.
- Write explicit quantifiers before discussing compression (`∀ D` vs. fixed `D : List Nat`), and state task, comparison class, cost measure, and witness on every lower bound or minimum.

---

## 6. Educational, Verification & PR Checkpoint Standards

Each slice lesson must include: (1) concrete plain-English question & example before symbols, (2) symbol/type & `holds_on` table (including empty/degenerate cases when relevant), (3) exact mathematical statement & Lean identifier map, (4) concise proof walkthrough tied to named terms, (5) positive example + countermodel (`countermodel:` / `obstructs:`), (6) stdlib-only finite Python check (keeping canonical repository checks in Rust), (7) interpretation boundary & next question, and (8) links to derivation, DAG ID, pinned source, maintained Lean module, and receipt. Keep GFM Markdown valid and HTML/PDF synchronized via generator scripts whenever visual handouts change.

Before running `lake` or `cargo`, check active processes across worktrees (`AGENTS.md`: max one heavy build at a time; reuse matching verified builds). Compile changed narrow targets under `leanprover/lean4:v4.33.0`, inspect full theorem signatures and `#print axioms` (`propext`, `Quot.sound`, choice reported honestly; zero `sorryAx` or custom axioms), run applicable Rust checks (`check_primitive_difference`, `validate_derivation_dag`, `build_dag --check`), and record exact commands, exit codes, and unchecked scope.

Aim for one coherent claim family per PR (~300–600 handwritten lines as a reviewability guide). In your PR description and completion report, answer ChatGPT's eight checkpoint questions explicitly:

1. Which maintained definition/theorem is the canonical owner, and what exact correspondence connects it to frozen `19L57G1`?
2. Which DAG claim IDs and typed edges were read and updated, and which obligations remain open?
3. Does the result factor through a quotient, a realized report image, or a full report codomain with a supplied section?
4. Which fields/terms are supplied (`holds_on`), which consequences are proved, and what exact axioms does `#print axioms` report?
5. Which build target and receipt cover the added module at this exact commit?
6. Can a reader run the lesson checks and follow every link from a clean checkout?
7. Which `19L57G1` / `omega_codex` / archive items received a genuine content-review disposition in this slice?
8. What concrete unresolved question (if any) warrants a bounded Grok or Gemini-mediated model review?

---

## 7. Bounded Handoff Protocol for Grok and Gemini-Mediated Model Reviews

Prepare a bounded handoff packet when a slice surfaces a genuine countermodel search, subtle quantifier question, or external physics/literature check—including **one bounded Grok adversarial-review handoff for the earliest suitable slice (`S1.3` or `S1.1` if a concrete edge case arises)**. Do not require all-model sign-off on routine slices, and never launch unattended paid API loops.

Note on `.env` routing: `OPENAI_API_KEY` (`gpt-6.2-astra`, `gpt-6.2-sol`), `NVIDIA_API_KEY` (`nvidia/nemotron-3-ultra-550b-a55b`), `OPENROUTER_API_KEY`, and `FUGU_API_KEY` are present locally, while no standalone `XAI_API_KEY` is currently set—so Grok packets are executed either by Jeremy in Grok DeepSearch/Heavy or by Gemini via a verified OpenRouter/xAI route (never invent an API model string). Use this exact packet template:

```text
Slice/PR and exact revision:
Target company/model and verified route:
Role: constructor / adversary / pedagogy reviewer / physics-literature verifier
One precise question:
Pinned sources and exact declarations:
Supplied terms (holds_on) and known exclusions:
Current proof or finite model:
What answer or countermodel would change our conclusion:
Requested output: argument or counterexample; dependencies; minimal patch;
                  remaining uncertainty; checks actually performed
Budget/stop conditions: single bounded turn within authorized workflow limits
```

Return the opened PR URL, exact commit SHA, changed DAG claim IDs, proved correspondence & `holds_on` terms, verification commands/exit codes/axioms, Coverage Ledger updates, answers to the eight checkpoint questions, and the next smallest slice (`S1.2`).
