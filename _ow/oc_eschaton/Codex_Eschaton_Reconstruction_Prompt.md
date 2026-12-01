# Codex Prompt — Omega Codex Eschaton: Genesis Reconstruction, Education, and DAG Campaign

## Mission and Five-Member Team Agreement

We are reconstructing Genesis piecemeal in `dbccpage/omega_codex`, making every supplied term (`holds_on`), proof step, counterexample, and interpretation boundary understandable to Jeremy and future LLMs. The maintained formal destination is `lean4/OmegaCodexEschaton/`; the paired educational destination is `education/4_genesis_primitives/omega_codex_eschaton/`.

Read `education/4_genesis_primitives/omega_codex_eschaton/EPIC_OMEGA_CODEX_ESCHATON.md` first—it is our shared team charter and Saga/Story roadmap (`S0`–`S7`). All five participants work in explicit lanes so we do not create duplicate source trees, conflicting edits, or unverified prose:

1. **Jeremy (Principal Author & Human Arbiter):** Sets mathematical and philosophical intent, resolves genuine definition forks, supplies offline archives, approves scope changes, and holds **sole merge authority** (`human-promotion-firewall`). Never merge any PR without Jeremy's explicit instruction.
2. **ChatGPT ("Grumpy Old Professor" — Architectural & Pedantic Referee):** Reviews every slice PR for unstated premises, missing quantifiers, prose that outruns formal definitions, false bridges, silent alteration of open DAG gaps (`tfq_0332`, `tfq_0355`), and pedagogical precision; sets explicit checkpoint acceptance questions.
3. **Codex (You — Primary Reconstruction, Lesson & DAG Workhorse):** Executes the bulk of the ~250-PR / 14-day piecemeal campaign across Sagas `S1`–`S7`: maintains the single canonical machine-readable Coverage Ledger; writes narrow `OmegaCodexEschaton` Lean `v4.33.0` correspondence/reconstruction modules and Lake checks; writes paired lessons; and updates five-field derivation dossiers, canonical DAG records, and local Atlas snapshots in every slice.
4. **Gemini + Jeremy (Edge-Case Lab, Difficult Derivations & Multi-Model Coordinator):** Works interactively with Jeremy on subtle edge cases, multi-step countermodels, difficult proof obligations, corpus/PDF tooling, and executes bounded API dispatches (`fugu/` runner) to Astra (`gpt-6.2-astra`), Sol (`gpt-6.2-sol`), Nemotron (`nvidia/nemotron-3-ultra-550b-a55b`), and Fugu (`fugu-ultra-v2.0` when quota returns).
5. **Grok (Independent Deep Researcher & Adversarial Verifier):** Performs independent deep research, external physics/literature verification (e.g., CCC crossover equations, Yamabe/Starobinsky boundary data, conformal weights), and adversarial countermodel/quantifier audits on bounded handoff packets.

Begin real work in this turn. Produce a small, reviewable first formal slice (`S1.1`) and open its PR using the repository's normal workflow. Do not stop at a plan. Continue routine implementation, verification, and repair autonomously within the agreed slice.

Every reconstruction slice must read **and** update the relevant DAG and derivation records. Lean, executable examples, prose, and the DAG are one reviewed deliverable.

The campaign covers every piece of the frozen `19L57G1` `Derivation/` source, the `19L57G1` `research/` folders, the relevant existing `omega_codex` code/prose/archives, and offline archives as Jeremy supplies them. Every item must eventually receive a **content-review disposition**; an inventory row alone does not count as reviewed. Adoption is not automatic: a reviewed item can be a reusable result, proved adapter, alternative model, counterexample, historical record, unresolved proposal, or documented out-of-scope item.

Jeremy's planning target is 14 days and approximately 250 small PRs. Use this to organize work and report throughput, not to weaken verification, manufacture artificial PR splits, or declare unreviewed material complete.

---

## 1. Refresh the Exact Starting State (PR #610 Finalized & Merged)

Two review passes inspected PR #610 (`feat/omega-codex-eschaton-seed`, base `d7fe5050d3b2cd8465ce808c4bf46515c9532276`, prior heads `27f89173e` and `0e6a8ed55`) before Jeremy authorized merging the completed Saga 0 baseline into `main`:

- **S0.1 (Reproducible Lean `v4.33.0` replay + optional-mode guards):** Committed standalone sandbox configuration `_ow/oc_eschaton/replay/` (`lean-toolchain`, `lakefile.toml`); that sandbox directory was later removed. The worktree-aware replay script `_ow/oc_eschaton/replay_three_point.py` remains and still names those two files, so it does not complete from the current tree. Also retained: deterministic comparison receipt `_ow/oc_eschaton/verification/lean_replay_receipt.json` and host compiler execution evidence `_ow/oc_eschaton/verification/lean_replay_execution_evidence.json` (while preserving historical `_ow/oc_eschaton/verification/lean_verification_receipt.json` byte-for-byte untouched). The replay script refuses repo/protected/non-owned `--stage-dir` targets before writes, separates `--write-receipt` from `--verify-receipt`, and parses `lean --version` strictly.
- **S0.2 (Complete runnable teaching packet):** Restored canonical `lesson_checks.py` (9 Python 3 stdlib checks + SHA-256 packet audit + modest `derivation_census_counts_consistent` scope), `machine_context.json` (75-file `Derivation/` census + LF digests), and `verification/local_python.json` in `education/4_genesis_primitives/omega_codex_eschaton/`, updated `Genesis_Reconstruction.md` (Edition 0.2), and replaced `_ow/oc_eschaton/Genesis_Reconstruction.md` with a pointer.
- **S0.3 (Single-source GFM handout + receipt + 5 math fixes + visual PDF check):** Added `education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py` generating sequential GFM `projection_quotient_descent.md` and synchronized two-column `.html`/`.pdf` with portable HTTPS links and `verification/handout_receipt.json` (binding generator/Markdown/HTML/PDF SHA-256 digests, `%PDF-`/`%%EOF` + PyMuPDF parse, 3-page count, and zero local `file://` links, while keeping visual layout inspection separate).
- **S0.4 (Explicit build-status boundary):** Updated `lean4/OmegaCodexEschaton/README.md` distinguishing CircleCI root Lean targets (`PrimitiveDifference`, `MirrorNonIdentification`, `ZeroEquivalence`) from `_ow/oc_eschaton/` opt-in reproducible experiments.
- **S0.5 (Cleaned Penrose CCC corpus + source-faithful extraction):** Added `_ow/penrose/build_clean_reading_copies.py`, regenerated GFM-clean `meissner_penrose_2025_physics_of_ccc.md` and `markwell_stevens_2023_toward_fixing_framework_ccc.md` from `.tex`, mechanically extracted Curt Jaimungal's raw Substack post body into `penrose_curt_jaimungal_substack_companion.md` with zero added editorial commentary (preserving `_ow/penrose/raw/` untouched), and used neutral acquisition/comparison provenance notices in both transcript files.

### Your Immediate Step 1 Check

```text
Seed PR #610: https://github.com/dbccpage/omega_codex/pull/610 (MERGED into `main` via `--merge`)
Refresh `origin/main` first via `git fetch origin` and `gh pr view 610 --json state,mergeCommit`
Genesis pin (read-only): f7bc4af97ed616c9f03c791dc038ae65146bd9ff (https://github.com/dbccpage/19L57G1)
Lean toolchain: leanprover/lean4:v4.33.0
```

1. Fetch `origin`, verify PR #610 is merged into `main`, and read `AGENTS.md`, `CONTRIBUTING.md`, `apps/codex_search/atlas/README.md`, and `education/4_genesis_primitives/omega_codex_eschaton/EPIC_OMEGA_CODEX_ESCHATON.md`.
2. **Use an isolated git worktree** (`git worktree add ...`) on a dedicated branch (`feat/eschaton-s1-1-obs-descent-bridge`) based directly off `origin/main`. Do not touch any uncommitted files in another checkout/worktree, and stage **only** explicit file paths (`git add -- <paths>`).
3. Run the three Saga 0 baseline verifiers that still apply (`python education/4_genesis_primitives/omega_codex_eschaton/lesson_checks.py`, `python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --check`, `python _ow/penrose/build_clean_reading_copies.py --check-only`). `python _ow/oc_eschaton/replay_three_point.py` still expects the removed `_ow/oc_eschaton/replay/` sandbox files and does not complete. Do not re-do Saga 0 unless one of the three remaining checks fails, and proceed directly into **Saga 1 / Story `S1.1`**.

Keep Genesis read-only at the explicit pin `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`; a moving `main` link is navigation, not a reproducible source identity. Do not bulk-copy the legacy repository into `omega_codex` or rewrite historical receipts. Record source and target revisions separately; existing receipts may bind a different host, source layout, toolchain, or line-ending convention.

---

## 2. Start Each Slice from the DAG and Atlas

Use `apps/codex_search/atlas/README.md` and the current canonical registries. Begin each slice with a bounded local Atlas packet for the actual target claim(s), normally 3,000 estimated tokens (2,500–4,000 slice budget), and expand by exact evidence spans (`fetch-source`) as needed. Discover actual claim IDs; never invent an ID by analogy.

Read `holds_on` terms, warnings, counterexamples, status, and typed neighboring edges before coding. Use depth one or two around shared `holds_on` terms where useful:

```sh
python apps/codex_search/atlas/export_vertex_ai_markdown.py --revision HEAD
python apps/codex_search/atlas/omega_memory.py build-db --export-dir apps/codex_search
python apps/codex_search/atlas/omega_memory.py work-queue --limit 0
python apps/codex_search/atlas/omega_memory.py search "quotient" --limit 8
python apps/codex_search/atlas/omega_memory.py get-dependencies ACTUAL_CLAIM_ID --depth 2 --term-cluster
python apps/codex_search/atlas/omega_memory.py build-packet "ACTUAL_CLAIM_IDS" --token-budget 3000
python apps/codex_search/atlas/omega_memory.py fetch-source PATH --revision COMMIT --start-line FIRST --end-line LAST
```

Use current `--help` output if command flags evolve, and replace placeholders with resolved IDs.

Every slice's active derivation dossier must carry the repository's **five-field claim header** in exact order:

1. **Statement**
2. **Holds On (Terms)**
3. **Discharges / Extends**
4. **Counterexamples / Excluded Scope** *(with `countermodel:` and `obstructs:` lines where applicable)*
5. **Lean / Rust / Receipt Pointers**

Update the applicable canonical DAG claim, evidence, status, and typed edges in the same PR. If the mathematical dependency graph is unchanged, attach the new review/correspondence/verification evidence to the existing claim and explain the unchanged dependency structure—do not manufacture a theorem dependency just to produce a graph diff.

Follow the actual registry/generator workflow. Check generated views, link resolution, identifiers, and cycles (`build_dag --check`, `validate_derivation_dag`, `migrate_dag_to_rust_checks --check`). Avoid hand-editing generated artifacts inconsistently with their owners, and keep Python classroom checks out of canonical DAG check fields (which name Rust checks only). Preserve open boundaries across `04_authorization` (`tfq_0332`), `07_l1_emergence` (`tfq_0355`), `08_spine`, `08_succession`, and `lean4/FiniteToContinuum/`. After committing a slice, refresh the local Atlas export and SQLite database, and run `check-card` and `embedding-delta`.

Keep these distinct: Lean imports, mathematical proof dependencies, supplied `holds_on` terms, teaching prerequisites, and research leads. Model reviews belong in review evidence, not in place of a proof.

---

## 3. Build an Exhaustive, Usable Coverage Ledger

Reuse existing source inventories and crosswalks (`education/4_genesis_primitives/cosmology/source-index.tsv`, `cosmology/source-review.md`, `cosmology/research-projects.md`). Extend **one** canonical machine-readable ledger rather than creating competing catalogues. Inventory requested areas at metadata level first, then review contents in bounded slices without waiting for every archival file to be read before shipping `S1.1`.

Required `omega_codex` areas:

```text
education/                         (all educational modules, including cosmology/source-review.md)
lean4/DerivationSources/           (including RecoveryRegime)
lean4/OmegaCodex/
lean4/WitnessedDifference/
lean4/LGGR/                        (actual case-sensitive path; note LggrQuotientSource in root lakefile.toml)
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

Follow relevant pointers into other archives and derivation areas, reading actual contents rather than titles alone and recording historical status without promoting unverified material to current claims.

Required pinned `19L57G1` (`f7bc4af97ed616c9f03c791dc038ae65146bd9ff`) areas:

- `lean4/Derivation/`: **75 Lean files** total—**62** directly imported by `lean4/Derivation.lean`, **1** transitive non-umbrella import (`Derivation.LocalStrategy` via `G1Class`), and **12** parked modules listed in `lean4/ParkedAudit.lean`. Reconstruct the complete actual import/declaration graph and keep these populations distinct.
- `research/`: **483 Lean files** in **102 immediate directories containing Lean**, within **127 immediate research directories and 2,915 tracked files** overall (including prose, scripts, and configs). Reconcile against existing inventory files before recording campaign totals.

For each reviewed item or declaration family, record: repository, pinned revision, path, blob/SHA-256, original declaration and exact statement, imports, supplied `holds_on` terms, current evidence, related Omega owners, DAG IDs, teaching prerequisites, reuse decision, review disposition (`inventoried`, `content_reviewed`, `mapped`, `reconstructed_or_reused`, `verified`, `accepted`, plus `pending_intake` for offline archives not yet supplied by Jeremy), correspondence kind (`source_equality`, `theorem_equivalence`, `one_way_implication`, `model_specialization`, `analogy`, `counterexample`), target Saga/Story (`S1.1`–`S7.4`), and unresolved obligations. Never invent contents of an unavailable offline archive.

---

## 4. Reuse Maintained Mathematics & Execute Story `S1.1` First

Before creating any definition or proof, search `omega_codex` for its exact or stronger counterpart and compare **full signatures** (field names, implicit/explicit binders, universes, and extra supplied data):

- `lean4/ZeroEquivalence.lean`: `Kernel`, `zeroSetoid`, `classOf_eq_iff_zeroRel`, `unary_descends_iff`, `unaryFactor_unique`, `binary_descends_iff`, `binaryFactor_unique`, and `same_zeroRel_different_descent`.
- `lean4/PrimitiveDifference.lean`: irreflexivity/soundness and collision results (a witnessed irreflexive relation need not be the complement of an equivalence relation).
- `lean4/MirrorNonIdentification.lean`: report collision blocks decoding under its finite model class and decidability terms.
- `lean4/OmegaCodex/ReadoutDescent.lean`: `Descends` and factorization through a report type using a **supplied section**—never conflate with section-free quotient elimination.
- `lean4/OmegaCodex/Core.lean`: later staging/cost laws that already take arithmetic and aggregation structure as supplied terms.
- `RecoveryRegime` in root `lakefile.toml`: already registers frozen `Derivation.*` sources from `lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/N19L57G1/Lean4`. Do **not** register `_ow/` copies as competing `Derivation.*` roots. Distinguish import paths (`Derivation.*`) from declaration namespaces (`DiffInterface`, `ObsDescent`, `OmegaCodex.ZeroEquivalence`).
- `lean4/LGGR/`: retains a standalone package and a distinct primitive-difference implementation while root `lakefile.toml` registers selected `LGGR.*` modules via `LggrQuotientSource` (`lean4/LGGR/README.md`'s blanket non-integration note is stale).

Use `lean4/OmegaCodexEschaton/` for new maintained modules. Prefer a clear adapter, specialization, or proved correspondence over an independent duplicate proof; label aliases and adapters honestly as reuse rather than newly derived theorems.

### Immediate Deliverable: Saga 1 / Story `S1.1` (`ObsDescentBridge` + Coverage Ledger Seed)

1. Implement `lean4/OmegaCodexEschaton/ObsDescentBridge.lean` and register its narrow Lake target and axiom-audit check.
2. Compare frozen `DiffInterface.DiffObs` (imported via `RecoveryRegime`) with maintained `OmegaCodex.ZeroEquivalence.Kernel`. Where helpful for teaching, define a small adapter and establish preservation of `delta`, `Zero`, and induced zero relation across differing field names, binders, and universes.
3. Specialize `OmegaCodex.ZeroEquivalence.unary_descends_iff` and `unaryFactor_unique` directly at `DiffInterface.obsSetoid O` (the generic specialization does not require going through the `Kernel` adapter), and establish exact agreement with frozen `ObsDescent.ClassConstant O f`. Do not rebuild all of `DiffInterface` or `ObsDescent` in `S1.1`.
4. Reference or reuse `OmegaCodex.ZeroEquivalence.same_zeroRel_different_descent` as a control showing that the zero-equivalence alone does not determine raw-comparator (`delta`) descent. Stop before adding transition/map-preservation obligations (`S1.3` / `S3.2`).
5. Include the paired lesson in `education/4_genesis_primitives/omega_codex_eschaton/`, initialize Coverage Ledger dispositions for the touched modules, and commit the five-field derivation dossier, canonical DAG update, and refreshed Atlas snapshot.

---

## 5. Mathematical & Claim-Hygiene Distinctions to Preserve Throughout

Follow `AGENTS.md` ("Terms" and "Verification and communication") and the repository Claim Hygiene Rule across all code comments, docstrings, lessons, derivations, and PR descriptions: use `terms` / `holds_on` for supplied conditions (avoiding certainty/knowledge vocabulary), prefer narrow scoped verbs (*"establishes in Lean"*, *"shows in this finite model"*, *"supports"*, *"ensures on the supplied terms"*), and separate formal distinctions, structural obstructions, operational specifications, and performed witnessing.

- `DiffObs` receives proofs of reflexivity, symmetry, and transitivity as fields; those laws do not hold for arbitrary comparisons, and `Zero : R → Prop` supplies no general `Decidable` procedure.
- Raw `delta` values, the `Zero` predicate, `ZeroRel`, realized report images, and quotient classes carry different information.
- `ActiveObstruction` is `retained ∧ ZeroRel ∧ guarded`; neither `live` nor `x ≠ y` appears inside that conjunction.
- `Refines O₂ O₁` means `ZeroRel O₂ ⊆ ZeroRel O₁`; inclusion need not be strict.
- `MapSaturated` closes the demand `D` under symmetry and declared maps; it does not close the refined zero relation `ZeroRel O'`.
- `StageMaps.zero_pres` is restricted to `live` inputs; a list of maps is not automatically a group or a category.
- `ClosureStep` is supplied repair data; its type does not show that repairs always exist, demands are nonempty, or carrier/grammar expansion is forced. Keep `ClosureStep.PreservesMaps` marked as an explicit proposed strengthening (`S3.2`), where the three-point example keeps the underlying function `g` while blocking its induced quotient action.
- `ObsDescent.DeltaConstant O'` tests `O'.delta` on `O'`'s own classes; for an arbitrary comparator through a coarser quotient, use `BinaryCongruent (obsSetoid O) O'.delta`.
- Write explicit quantifiers before discussing compression (`∀ D` vs. fixed `D : List Nat`); a finite dictionary test is weaker than an all-list theorem.
- Every lower bound or minimum must state its task, comparison class, cost measure, and attained witness when attainment is claimed.
- Preserve distinctions among equality, logical equivalence of propositions, a realized image, an arbitrary codomain, and a supplied section.
- Physical or philosophical proposals may be recorded as precise questions naming the required translation from the formal model to the proposed phenomenon; never treat a quotient theorem, an axiom-checked proof, a finite test, or model convergence as a completed cosmological bridge.

---

## 6. Educational Deliverable for Each Slice

Each lesson should let Jeremy rebuild the argument in his own words while giving another LLM enough exact context to avoid inventing an unstated premise. Include:

1. One concrete question and a small example in plain language before notation.
2. A symbol/type table and all supplied `holds_on` terms, including degenerate or empty cases when material.
3. The exact mathematical statement and Lean declaration mapping.
4. A concise proof walkthrough connecting each step to a named term or prior theorem.
5. A positive example and a meaningful obstruction/counterexample (`countermodel:` / `obstructs:`). Test a dropped term when necessity is at issue; do not claim every term is independent without a countermodel.
6. An executable stdlib-only Python illustration where helpful, stating expected output and finite scope (keeping canonical repository checks in their Rust owners).
7. A concise interpretation boundary, open questions, and the next teaching prerequisite.
8. Working links to the derivation record, DAG claim, pinned source, maintained Lean module, and verification receipt.

Reuse running examples across consecutive lessons where helpful, maintain a concise glossary and teach-back questions, avoid patronizing filler, and place poems/analogies only after the exact statement is clear. Keep GFM Markdown valid, keep HTML/PDF synchronized through a documented generator (visually inspecting rendered PDF pages whenever visual guides change), and do not regenerate unrelated educational modules in each PR.

---

## 7. Verification, PR Cadence & Review Checkpoints

Before running Lake or Cargo, check active processes across worktrees (`AGENTS.md`: at most one heavy local build at a time; reuse passing results only when source, imports, toolchain, target, and flags match). For each formal slice:

- Compile the new/changed narrow target and required imports under `leanprover/lean4:v4.33.0` (core Lean only).
- Inspect full theorem signatures and `#print axioms` for exported claims: reject `sorryAx` and undisclosed custom axioms; report `propext`, `Quot.sound`, and any choice dependency explicitly.
- Exercise the actual semantic risk (wrong quotient relation, missing premise, reversed refinement direction, false bridge, or countermodel) and run any applicable Rust checker (`check_primitive_difference`, `validate_derivation_dag`, `build_dag --check`, `migrate_dag_to_rust_checks --check`).
- Record exact commands, exit statuses, source/import/config identities, toolchain, `#print axioms` output, and unchecked scope.

Aim for one coherent claim family per PR (~300–600 handwritten lines as a reviewability guide, not a rigid quota). Open a draft early enough to expose boundaries and questions; finalize after local verification; declare dependencies explicitly on stacked PRs; limit speculative deep stacks while preparing independent research-intake or lesson slices in parallel.

After review, resolve comments with source-level evidence, update the same claim/lesson/DAG records, and record rejected interpretations or falsified bridges (with their counterexamples) so later models do not resurrect them. Track reviewed files/declarations, accepted claim families, checked correspondences, repaired educational gaps, and open obligations alongside PR count.

In your `S1.1` PR body and completion report, answer ChatGPT's four core `S1.1` review questions upfront together with the eight-point checklist below:

- **Core `S1.1` Questions:**
  1. **Exact correspondence & terms:** Show full signatures (including universes, binders, and supplied `holds_on` terms) for frozen `DiffInterface.DiffObs` / `ObsDescent.ClassConstant` and maintained `OmegaCodex.ZeroEquivalence.Kernel` / `unary_descends_iff`, and state any strengthening or restriction introduced by an adapter.
  2. **Factorization uniqueness:** Explain why uniqueness holds on every class of the quotient (`Quot (DiffInterface.obsSetoid O).r`), and contrast that with a decoder on a larger report codomain (whose off-image values stay unconstrained) or `ReadoutDescent` with a supplied section.
  3. **Compiled declarations & CI coverage:** Name the exact Lake target, show full `#print axioms` output for exported declarations, and state whether CircleCI root targets or a separate recorded check covers it.
  4. **DAG change & open boundaries:** State the exact DAG claim ID that gained evidence, whether any dependency edge changed, and which neighboring obligations (`tfq_0332`, `tfq_0355`, `S1.3`/`S3.2` continuation, `FiniteToContinuum`) remain open.

1. Which definition and theorem are the canonical maintained owners, and what exact correspondence connects them to frozen `19L57G1`?
2. Which claim IDs and typed DAG edges did this slice read and update, and what remains open?
3. Is the result about an arbitrary quotient, a realized report image, or an entire codomain with a supplied section?
4. Which source fields/terms are supplied (`holds_on`), which statements are established from them, and what axioms does `#print axioms` report for each exported theorem?
5. Which exact build target and evidence receipt cover the newly added source at the submitted commit?
6. Can the lesson be run and read from a clean checkout, with matching Markdown/HTML/PDF and complete companions?
7. Which `19L57G1`, `omega_codex`, or archive items received a content-review disposition in this slice, and what awaits intake?
8. Is there a concrete unresolved question worth an independent Grok or Gemini-mediated model review, and what answer or countermodel would change the implementation?

---

## 8. Bounded Handoff Protocol for Grok and Gemini-Mediated Model Work

Prepare a bounded handoff packet when a concrete proof obstacle, countermodel search, quantifier check, or external physics/literature question warrants another model—including **one bounded Grok adversarial-review handoff for the earliest suitable slice (`S1.3`, or earlier if `S1.1`/`S1.2` surfaces a genuine edge case)**. Do not require all-model sign-off on every slice, and never start an unattended paid API loop.

Recorded routes and workspace `.env` availability:

| Company | Recorded model / route | Suitable task | Local `.env` note |
|---|---|---|---|
| OpenAI | `gpt-6.2-astra` | Difficult structural review, source fidelity, bridge scrutiny | `OPENAI_API_KEY` present |
| OpenAI | `gpt-6.2-sol` | Bounded Lean construction, executable checks, simplifications | `OPENAI_API_KEY` present |
| NVIDIA | `nvidia/nemotron-3-ultra-550b-a55b` | Independent counterexample search or adversarial audit | `NVIDIA_API_KEY` present |
| xAI | Currently configured Grok model (never invent an endpoint/ID) | Independent deep research, physics cross-check, adversarial reading | No standalone `XAI_API_KEY` in `.env` (`OPENROUTER_API_KEY` present); run by Jeremy in Grok DeepSearch/Heavy or by Gemini via verified route |
| Sakana | `fugu-ultra-v2.0` (only when quota returns) | Optional additional review (prior `429` quota log preserved honestly) | `FUGU_API_KEY` present |

Every handoff packet must contain:

```text
Slice/PR and exact revision:
Target company/model and verified configuration:
Role: constructor / adversary / pedagogy reviewer / physics-literature verifier
One precise question:
Pinned sources and exact declarations:
Supplied terms (holds_on) and known exclusions:
Current proof or finite model:
What would change our conclusion:
Requested output: argument or counterexample; dependencies; minimal patch;
                  remaining uncertainty; checks actually performed
Budget/stop conditions: single bounded turn within authorized workflow limits
```

Send independent initial reviews before cross-sharing answers when testing convergence. Preserve raw prompts/responses/receipts under `_ow/oc_eschaton/prompt_NNNN/`, keep the adjudicated conclusion in a separate maintained note, and resolve disagreements against exact statements, countermodels, and checked Lean terms rather than model votes. Penrose, Aaronson, Deutsch, Bell, and Wheeler may inspire review questions—label those explicitly as **our questions**, never as invented quotations or simulated endorsements, and use verified primary passages when attributing a position.

---

## 9. Immediate Deliverable and Subsequent Sequence

Start now by refreshing the branch in an isolated worktree, running the four Saga 0 baseline checks, reading the first Atlas/DAG packet, and implementing Story `S1.1` (`ObsDescentBridge` + Coverage Ledger seed + Lesson + Derivation + DAG/Atlas update). Reconcile the teaching sequence (comparison and zero relation -> quotient and specified descent -> retained/guarded obstruction -> refinement and closure -> map/continuation preservation and the three-point counterexample -> compression and quantifiers) with the actual formal dependency graph while keeping the Regime, Primitive Difference, `ParkedAudit`, and `research/` families active in the exhaustive `S2`–`S7` queue.

Return the opened PR URL, exact commit SHA, changed claim IDs, result and `holds_on` terms, verification commands/exit codes/axiom reports, Coverage Ledger updates, answers to the eight checkpoint questions, any bounded Grok/Gemini handoff packet, and the next smallest slice (`S1.2`).
