# Project Anomalon — Foundation Status

**AuthorityEffect:** None.
**What this document is:** the single current-status paper for Project Anomalon. It consolidates the papers in `experiments/.0_project_anomalon_codename_woland/` and states, per component, what exists in the repository, what it establishes, and what it does not establish. It makes no new claims. Every status statement carries its evidence class:

- **[verified in-repo]** — read directly from the repository at the census pin below.
- **[ledger-stated]** — stated in the component's own paper, ledger, README, or in a prior verified pass recorded by the project; not re-derived in this census.
- **[UNVERIFIED]** — not established by anything read in this census.

**Census pin:** live `main` at `05c4a3a25b28511bbd20517b58ef384ac800e309` ("experiments to papers (#1773)", 2026-12-28). Component paths below are censused at that pin; the per-path pins in the provenance section are the revisions at which the components were handed to this consolidation.

---

## 1. What Project Anomalon is

The framing is Jeremy's, from the foundation papers consolidated here (see §5). Nothing in this section is new.

**The fundamental question.** *How can a system learn, from its own failures, which distinctions a demand forces it to make and which distinctions its present way of asking the question has imposed?*

Anomalon starts with a demand and whatever presentation is actually available. A report is what a particular reading of that presentation makes available for use. The terms record what the parties allow to count and what each can check. Assuming a reader, a persistent object, a comparison, a shared clock, or a common space can silently supply part of the answer; whenever one does, the system owes an account of where it came from.

The working vocabulary, as the foundation papers use it:

- A **projection obstruction**: one pair, one demand, and one continuation with incompatible answers identify exactly what a report erased. Processing the same report again cannot recover the missing distinction; a repair must get it from somewhere.
- A **bridge**: a proposed correspondence between two local accounts. Who supplied it, which alternatives remain possible, and what the checker can establish are separate questions. A supplied bridge may already contain the hard part of a problem.
- **Lift / Forget**: enrich a representation from a named source when it lacks a distinction; remove structure when replay shows the remaining representation suffices, recording the loss on any partial return.
- **Learning**, in four separate achievements: recall, accumulation, repair, transfer. The decisive capability is **transfer** — a failure in one body of mathematics teaching the system a change of representation that makes a different body of mathematics easier to reconstruct. Transfer is the project's open question, not a delivered capability (§2, §4).

The intended architecture, as the foundation paper's responsibility table states it:

| Part | Responsibility in the intended system |
|---|---|
| Aleph and Witnessed Difference | State what has been supplied, what can be distinguished, and what justifies identifying two occurrences. |
| Symbol Game and rewriting | Give the system a language for changing its own presentations; expose the meaning of each change through protected questions and possible future operations. |
| AlephIR | Retain the shared construction, the terms under which it works, its exceptions, provenance, credit, and the means of reconstruction. |
| Lift and Forget | Enrich or strip a representation under the round-trip discipline above. |
| Discrete Deformation Calculus (DDC) | Describe what changed, what the change cost, what it repaired, and which residuals remain. |
| Operads and antibodies | Compose operations whose inputs and outputs match; turn failures into conditions on reuse, linked to the prompt, context, and evidence that produced them. |
| Woland and the Retinue | Hella screens the request; Begemot proposes three candidates; Koroviev seeks merged cases with incompatible obligations and challenges the source of each repair; Woland weighs the challenge and routes the result to review. |
| Omega Engine | Execute the process, bind evidence to the original demand and candidate, preserve the history, and submit changes to its own rules to the same scrutiny. |

The target for the Lean corpus work is **reconstruction** — a smaller body of mathematics from which the demanded results can be rebuilt, together with a precise account of what remains independent — ranked above decomposition and classification. Aleph is the foundational layer beneath Lean ("Lean minus one, minus two"): Lean supplies types, functions, equality, and logic to express the models, and the Aleph ambition is to make every such commitment visible at the point where the mathematics needs it.

The final system name is the **Anhypostatic Calculus** — no underlying substance, carrier, relation, or persistent identity presupposed. Whether the surviving construction earns the word "Calculus" is an open question the foundation papers leave open (persistence refused / not established in the anhypostatic rounds recorded under ANA-000).

---

## 2. Component status

### 2.1 Aleph

**Atlas paper — ANA-000-ALEPH.** [verified in-repo] The consolidated foundational manuscript: `paper.md` 482,817 bytes, `paper_claim_ledger.md` 176,597 bytes, `paper_lean_reference_map.yaml` 146,399 bytes, `paper_rust_reference_map.yaml` 57,473 bytes, plus `foundational_dag.md`, `consolidation_ledger.md`, `migration_ledger.md`, `counterclaim_audit.md`, `differential_audit.md`, and the anhypostatic crosswalk. [ledger-stated] The README names this folder the consolidated home for AlephCore, Aleph, AlephIR, and the WDP nucleus, at toolchain Lean v4.35.0 with zero Mathlib, and records the ANA-004-WDP archive consolidation of 2026-12-27.

**Lean home — `fm/lean/Aleph`.** [verified in-repo] 871 entries at the top level alone, from the foundational sequence (`0.0.0.0.0.PreMark`, `0.0.0.0.0.Mark`, `0.0.0.0.0.MinusOne`, `0.0.0.0.1.Relation`, `0.0.0.0.3.Obstruction`, …) through the numbered development tree; the canonical `Aleph/Core/` sublibrary is present. Code search counts 1,112 `.lean` files under the path and 40 under `Aleph/Core/` — code-search figures, which undercount files above the index size limit and are reported as counts of indexed files, not as a build result. The token `sorry` appears in 53 indexed files under `fm/lean/Aleph`; that is a text search result, **not** an axiom audit, and no per-file posture is asserted here.

**Rust home — `src/aleph`.** [verified in-repo] A crate (`aleph` 0.1.0, MIT OR Apache-2.0) describing itself as the "finite executable mirror of the Aleph core (PreMark/Mark, MinusOne, Relation/WIR, Obstruction/O, Refinement/Joint, AuthIncompleteness, Fence, Dual, and finite controls) with AuthorityEffect::None", with `src/` (26 entries), `tests/`, and `fixtures/`.

**What Aleph does not yet establish.** No aggregate `fm/lean` build receipt was read in this census, so the build status of the full Aleph tree at the census pin is [UNVERIFIED] here (individual modules carry their own verified receipts elsewhere in the estate's record). The anhypostatic programme's own open point stands: persistence is not established, and "Calculus" is not yet earned. Aleph does not supply a bottom beneath Lean — the recorded verdict of the bottom inquiry is that there is no bottom in Lean; AlephIR sits beneath Lean as an IR, which is a different claim (§2.2).

### 2.2 AlephIR

**Lean home — `fm/lean/AlephIR`.** [verified in-repo] Seven top-level modules — `ExportIR.lean`, `KernelCongruence.lean`, `SubstDemand.lean`, `DemandCheck.lean`, `WdpReasoning.lean`, `ReconstructIR.lean`, `A4Cases.lean` — plus `DeclarationTools/` (two audit probes with their own lakefile), `Pilot/` (`Bridge.lean`, `Checked.lean`), and `Fixtures/` (nine negative fixtures: altered literal, changed hypothesis, empty domain, reordered arguments, reversed implication, same-name-different-meaning, toolchain mismatch, universe difference, wrapper-obscured). Code search counts 20 `.lean` files under the path; the token `sorry` appears in 4 indexed files (text search, not an audit).

**Python home — `omega_engine/alephir`.** [verified in-repo] The `aleph_ir` package (code search: 140 `.py` files) in Clean Architecture layers (entrypoints / infrastructure / use_cases / domain), with `a4/` and `tests/`. [ledger-stated] Its README fixes the authority split: Lean is the proof authority, the Rust engine is the computational engine, Python orchestrates, inventories sources, detects candidate laws, and verifies candidate pairs by Lean replay. Its `corpus.py` supplies `factor` / `restore` / `mine`: at pin `b04d2b59` the .0 review ran `factor`/`restore` in isolation and confirmed one shared structural pattern across the `Nat.add` / `Nat.max` / `Nat.mul` trees with exact restoration of all three — and no implication of equal truth (Lean proves the zero-left law for add and max, refutes it for mul at 1).

**Rust home — `src/alephir`.** [verified in-repo] A crate (`aleph-ir` 0.1.0) — "outcome contracts, component-boundary check, expression DAG hash-consing, and partial AbsorbedExpr view" — with `application/` / `domain/` / `infrastructure/` layout and an opt-in `aleph-ir-subst-verify` binary for the substitution-compression archive format.

**Delivered evidence programme.** [ledger-stated] EPIC000 stages A1–A5 are delivered: A1 Lean-verified WDP certificate translation, A2 Lean export receipts reconciled in Python, A3 end-to-end execution without a swarm, A4 an independently verified unseen problem (the `A4Cases.lean` module above is its in-tree trace), A5 migration of one real consumer (PR #1768). The substitution-compression experiment is a recorded **negative result**: the candidate representation was 14.55× worse than the incumbent DAG+strings encoding on held-out records, and the incumbent was retained.

**What AlephIR does not yet establish.** [verified in-repo, from the foundation paper's repository check] No export-to-kernel pipeline and no corpus mining run is claimed by the existing code: `ReconstructIR.audit` requires the original declaration in the environment, so a blind replay — fresh environment, exact target statement, declared support set excluding the original proof — is not what the current audit performs. Discovering the sufficient premise from a failed proof attempt (rather than receiving it by hand) is open; the worked example in the foundation paper supplies the law and the transformer by hand. Reconstruction at the scale of the ~200,000-file corpus has not been run. The objective-shift Stage C residuals (R/F field integration into the existing record; full-tree classification rerun) remain open in the project record [ledger-stated].

### 2.3 Omega Engine — core and runtime

**Rust v0 — `src/omega_engine_v0`.** [verified in-repo] A crate (`_v0` 0.1.0) with `src/` modules including `finite.rs`, `kan.rs`, `measure.rs`, `signed.rs`, `symbol_wire.rs`, `experiments.rs`, the `white_barn/` and `uros_tower/` subtrees, `app/` and `domain/`; code search counts 56 `.rs` files. In-tree documents: `ACCOUNT.md`, `SYMBOL_GAME.md`, `MOSCOW_OPERADS_DETERMINATION.md`, `NVIDIA_SALVAGE.md`, and a single Lean file `lean/_V0Sign.lean`.

**Runtime — `src/omega_engine_v0_runtime`.** [verified in-repo] A separate crate (code search: 6 `.rs` files) with `config/`, `runs/`, `templates/`, `tests/` — the runtime shell around the v0 core.

**Moscow tree — `omega_engine/moscow`.** [verified in-repo] Seven subdirectories — `cogops/`, `eis/`, `govt/`, `operads/`, `pciv/`, `symbol_game/`, `woland/` — of which `operads/` and `woland/` contain only a 0-byte `README.md`. As a code home this tree is scaffolding; the substance lives in the Lean home (below) and in ANA-051's contract corpus (§2.5).

**Lean home — `fm/lean/OmegaEngine/`.** [verified in-repo] `Moscow/Operads/` holds six modules (`Planar.lean` 62,630 B, `WolandSwarm.lean` 56,336 B, `Subcolours.lean`, `Polarized.lean`, `Colours.lean`, `AxiomAudit.lean`) behind the `Operads.lean` barrel; `Moscow/Woland/` holds five small modules (`RetinueRun`, `AdditiveRepair`, `DirectedSystem`, `ProjectionCertificate`, `GradedFactorization`); `OS/` contains only a 0-byte `README.md`. Code search counts 13 `.lean` files under `fm/lean/OmegaEngine/Moscow`.

**OEOS event chain.** [ledger-stated] The OS layer's one bounded delivered mechanism is the SHA-256 event-chain binding in `omega_engine/os/` (PR #1709): a running checker accepts the valid chain and refuses tampered, reordered, truncated, and wrong-genesis variants, with collision-freeness and encoding injectivity carried as explicit hypotheses, not proofs. Encrypted CAS, DPAPI, process isolation, PostgreSQL, and the daemon/API surface remain fail-closed and unimplemented.

**What the Omega Engine does not yet establish.** No integrated deployment of the full system is claimed anywhere in the censused material: the foundation paper states the papers describe a bounded native action planner and a separate checker and "leave deployment of the full system open". The 22-seat Retinue composing as one engine is a target state, not a running system; per-seat model assignments are configuration recorded in the project record, not verified behaviour. The OS Lean home is empty scaffolding.

### 2.4 Symbol Game — ANA-053-SYMBOLGAME

[verified in-repo] The atlas folder holds the large Lean developments directly: `lean/SymbolGame.lean` (467,812 B), `lean/OmegaEngine.lean` (469,762 B), `lean/PFP.lean` (428,792 B), `lean/Supplement.lean` (644,687 B), `lean/DiscreteCochainRetractionAndInvolutions.lean`, and the consolidated `lean/Rewriting.lean`. The rewriting techniques are embodied in `Rewriting.lean` (transferred byte-identically in body from the retired `GrammarRewriting.lean`, PR #1738); the `lean/rewriting/` folder holds prose/YAML specifications only, zero Lean declarations.

[ledger-stated, from the paper itself] `paper.md` is draft scaffolding v0.0.0.1 whose only substantive section is §3, the rewriting consolidation: a catalogue of techniques T1–T12 mapped declaration-for-declaration, the consolidated module compiling standalone under Lean v4.35.0 with a 31-theorem axiom audit — 13 axiom-free, 15 on `[propext]`, 1 on `[propext, Quot.sound]`, and 2 on `[propext, Classical.choice, Quot.sound]` (`diagonal_refused_under_irreflexive`, `suffixes_sound`), fenced in the paper: the module is explicitly **not** choice-free.

**What ANA-053 does not yet establish.** Its `paper_claim_ledger.md` is still the initial scaffolding stub (352 bytes); §3 promotes no ledger claims. The specification's 13-gate Woland verification matrix has no Lean counterpart (the Lean `Gate` is an 8-stage type). The S(n)/MSS-N companion documents named by the specification do not exist in the repository; their links dangle.

### 2.5 OEOS, Moscow, Woland papers — ANA-050 / ANA-051 / ANA-052

[verified in-repo] All three atlas papers are 0-byte scaffolding: in each folder `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, and `README.md` are all 0 bytes. The difference between the three is what sits underneath:

- **ANA-050-OEOS** — `docs/` holds 808 contract files (YAML contract / Python contract pairs: CAS store, capability guard, carrier memory, daemon, database adapter, composition root, …). The specification corpus exists; the paper does not.
- **ANA-051-MOSCOW** — `docs/` holds 48 entries of base contracts (constitution, execution, governance, host, lift, math, obstruction, OS, packet, state, swarm, validator rules, …) plus contract subtrees. Again: corpus present, paper absent.
- **ANA-052-WOLAND** — four files, all 0 bytes, and no `docs/` folder. The emptiest of the three; Woland's substance is recorded in the ANA-000 manuscript, the `fm/lean/OmegaEngine/Moscow/Woland/` modules, and the Retinue material in `src/omega_engine_v0`, not in its own paper.

**What these three do not yet establish.** There is no paper-level claim set for OEOS, Moscow, or Woland to audit: no claims, no ledger, no status of their own. Any statement about their state must currently be sourced from ANA-000, from code, or from the contract corpora — which is precisely the gap this consolidation exists to make visible rather than paper over.

### 2.6 Operads — ANA-054-OPERADS

[verified in-repo] A complete package at the census pin: `paper.md` (26,314 B) with a 36-claim ledger (`ANA054-C01`…`C36`), `CROSSWALK.md` with per-source dispositions, a Tree-1 appendix covering all 4,066 files of `omega_engine_operads/`, a Trees 2–3 + `code/rust/omega_engine/` appendix, four Lean modules in `lean/` (`PlanarGraftSystem`, `SymmetricOperadSpec`, `Crosswalk`, `AxiomAudit`), and a Rust crate in `rust/` with NOTICE. [ledger-stated] The paper's convention ruling: the estate's foundational operad is the **planar coloured kernel** kernel-checked at `fm/lean/OmegaEngine/Moscow/Operads/` (332 column-0 declarations per the package README); the symmetric contract definition is staged spec-only and uninstantiated, because no owner provides symmetric operads, total γ, or Sₙ-actions.

[ledger-stated] Delivery state: the package is PR #1767; the 11 deletions whose declaration-level coverage was proven are executed in PR #1771 (8 in `src/omega_engine/operad_canon/`, 1 in `src/omega_engine/pfp_operads/`, 2 in `code/rust/omega_engine/moscow/operads/`).

**What ANA-054 does not yet establish.** Trees 2–3 (`operad_canon`, `pfp_operads`) were inventory-censused only — their content was never established (a GitHub 429 stopped the census), so no declaration-level coverage exists for them beyond the 11 executed files. Tree 1's 4,066 files are held in full: 177 external Python importers and no rewire target. `woland_swarm_operad.rs` and its test are held: their "already-owned" basis is a responsibility-level determination, not declaration-level coverage, and named components (DDC trace/motif validation, `SwarmSpecialization::narrow_to`) are expressly not integrated in `src/omega_engine_v0`. The staged Lean layer was verified in a scratch Lake build against the owners, not inside the repo's own `fm/lean` lakefile.

### 2.7 DDC — ANA-080-DDC

[verified in-repo] `paper.md` is a published living document, Discrete Deformation Calculus v1.0.3 (63,674 B), with a 35,746-byte claim ledger, `lean4/` (code search: 14 `.lean` files), `code/`, `levels/`, and `scripts/`. DDC's role in the architecture is the change record: what changed, what it cost, what it repaired, which residuals remain.

**What ANA-080 does not yet establish** (in this census): the build and axiom posture of its `lean4/` tree was not audited here — [UNVERIFIED]. No claim in its ledger was re-checked by this consolidation.

### 2.8 Prime Algos — ANA-081-PRIME-ALGOS

[verified in-repo] `paper.md` v1.0.0 (24,155 B), the Algorithm Prime Triad monograph (Candidate Intake, Adapter Descent, Continuation Control), with **two** ledgers — `paper_claim_ledger.md` (7,398 B) and `paper_claim_ledger.yaml` (7,357 B) — plus `lean4/`, `code/`, `levels/`, `docs/`.

**What ANA-081 does not yet establish** (in this census): which of the two ledger files is the governing one is not stated in anything read here — [UNVERIFIED]; its Lean build posture is likewise [UNVERIFIED] in this census.

### 2.9 LGGR — ANA-090 … ANA-098

[verified in-repo] Nine atlas papers, LGGR-I through LGGR-IX. Each carries a substantive `paper.md` (12,335–37,134 B), a claim ledger (2,740–23,176 B), and a change log. Parts I–VIII also carry `code/` and `lean4/` (ANA-090-LGGR-I: code search counts 29 `.lean` files under `lean4/`); Part IX (ANA-098) is paper-only, with a README. The LggrVIII identification from the compression experiment stands in the project record: the refused module is `Aleph.«1.1.0.0.201.LggrVIII»`, refused whole for corpus-export purposes under the size cap — the 427 MB figure was the ExportIR export output, not the source file [ledger-stated].

**What LGGR does not yet establish** (in this census): per-part build status and axiom posture were not audited — [UNVERIFIED]. This consolidation read the LGGR folders' structure, not their claims.

### 2.10 CODA — ANA-100 … ANA-110

[verified in-repo] Eleven atlas folders: ANA-100-CODA and the lettered/derived parts A, Q, CS-Q, CS, OR, MUR, FDA, FOC, GTLA, and PRIM-AXIOMATICS. Each carries a claim ledger (6,700–38,059 B) and a paper or monograph (14,982–50,808 B; ANA-110's `paper.md` is 146,112 B; ANA-109-GTLA carries `coda_gtla_monograph.md`, 30,660 B, in place of a `paper.md`). Parts ANA-102 through ANA-109 carry a deposit apparatus: LICENSE / LICENSE-CODE, `MANIFEST.sha256`, `SHA256SUMS`, `verify_deposit.py`, and `zenodo_metadata.json`. ANA-100's `lean4/` counts 8 `.lean` files by code search; `lean4/` is present in ANA-100–109 and absent in ANA-110 (code/ and docs/ only).

**What CODA does not yet establish** (in this census): per-part build status, axiom posture, and deposit verification were not audited — [UNVERIFIED]. This consolidation read the CODA folders' structure, not their claims.

---

## 3. What the .0 review established — and its limits

The `review_000/` pass (the claim review, the transfer Lean file, and the two Python checks, with recorded output in `verification-output.txt`) is the most recent independent check of the foundation itself. Its verified content, at its own pins:

- [verified in-repo, recorded output] `AnomalonTransfer.lean` compiles under Lean 4.35.0 (`import Init` only): the common-answer condition (`uniform_iff_common`), the tagged-bridge condition (`tagged_iff`), the three-case counterexample (pairwise agreement, no common answer), and the blind first-move obstruction. The recorded axiom footprints are not uniform: `uniform_iff_common` depends on `Classical.choice`; `tagged_iff` on `[propext, Classical.choice, Quot.sound]`; several others are axiom-free. The general existence direction is a specification result — it uses choice to pick a common answer and supplies no procedure for obtaining one.
- [verified in-repo, recorded output] `anomalon_checks.py` independently enumerates the six CM1 bridges (four good, two bad), confirms no blind decoder over the four good bridges and that one binary tag suffices, and checks the Symbol Game pattern-summary claims on bounded words. `anomalon_corpus_check.py` confirms the AlephIR `factor`/`restore` behaviour of §2.2.
- [ledger-stated, claim review's own verdict] The strongest idea in the fourteen reviewed sources is that a system can learn which differences to retain by discovering how a future use defeats a present summary. The largest gap is deciding when that lesson applies somewhere else: a supplied correspondence may already contain the hard part, and a system that learns must recover the part of the correspondence it needs, or give a reason why it cannot.

Its limits, stated by the review itself: it supplies no end-to-end measurement of Omega, no proof of a universally minimal IR, and no evidence that every demand admits a shorter computation. The follow-on question — whether the system can learn how to *obtain* the missing evidence under a change of presentation — is posed in `Anomalon-frontier-prompt.md` and is unanswered.

---

## 4. Consolidated open residuals

Across all components, the open items that gate the project's claims:

1. **Transfer is undemonstrated end-to-end.** Capability accumulation is evidenced inside fixed models (the three-bit retention experiments; the bounded planner/checker papers); autonomous discovery of a useful premise or repair in an unfamiliar presentation, and reuse of it under changed names/order/formalism, has no completed demonstration. This is the foundation papers' own verdict, not a new one.
2. **AlephIR has no export-to-kernel pipeline and no corpus run.** The current audit is not a blind replay (§2.2). Reconstruction of the ~200,000-file corpus through Aleph has not been run; Stage C residuals (R/F fields, full-tree rerun) remain open.
3. **Premise discovery is open.** The worked repair examples supply the sufficient law by hand. Finding useful hypotheses weaker than a restatement of the target — from a failed proof attempt, under a declared premise class with circular retrieval excluded — is unsolved.
4. **Three atlas papers are unwritten.** ANA-050-OEOS, ANA-051-MOSCOW, ANA-052-WOLAND are 0-byte scaffolding; OEOS and Moscow have contract corpora underneath (808 and 48 files), Woland has nothing underneath. Their claims currently live in ANA-000 and in code.
5. **ANA-053's ledger is a stub** and its 13-gate Woland matrix is specification prose only; the S(n)/MSS-N companion links dangle.
6. **ANA-054's deletion programme is mostly held.** Trees 2–3 content unestablished (census stopped at 429); Tree 1 (4,066 files) blocked on 177 external Python importers; the woland_swarm pair's ownership is determination-level only.
7. **The Moscow Python tree is scaffolding** (`omega_engine/moscow/operads`, `…/woland`: 0-byte READMEs); the Lean home carries the substance, and the OS Lean home is a 0-byte README.
8. **Full-system deployment is open.** The bounded native planner and separate checker are paper-described; deployment of the integrated Omega Engine / 22-seat Retinue system is not established anywhere in the censused material.
9. **Aggregate build status at the census pin is not evidenced in-repo for this consolidation.** Individual verified receipts exist across the estate's record, but no single aggregate `fm/lean` build receipt was read here; per-component build/axiom posture for ANA-080, ANA-081, LGGR, and CODA is [UNVERIFIED] in this census, and code-search `sorry`-token hits (53 files under `fm/lean/Aleph`, 4 under `fm/lean/AlephIR`) are text results, not audits.
10. **COGOPS 005's closing movement is missing from the repository** (the foundation paper's ledger rows M1–M6): §§7–9 and the P-numbered ledger text behind several citations are absent from both trees and were not reconstructed.
11. **Anhypostatic persistence is not established**; the name "Anhypostatic Calculus" is fixed, the earning of "Calculus" is open (§2.1).

---

## 5. Provenance

**This paper consolidates, from `experiments/.0_project_anomalon_codename_woland/`** (census pin `05c4a3a25b28511bbd20517b58ef384ac800e309`):

| Source | Bytes | What it contributes |
|---|---:|---|
| `the_anomalon_project_foundation_question.md` | 54,671 | The current foundation statement: fundamental question, observer/presentation discipline, projection obstruction, bridge analysis, learning taxonomy, AlephIR corpus programme, COGOPS evidence table, technical notes 1–11. Primary source for §1 and §3. |
| `review_000/the_anomalon_project_foundation_question.md` | 33,392 | The earlier transfer-review revision of the same paper (preserved at pin `12fc7bd2`); superseded by the top-level revision. |
| `review_000/the_anomalon_project_foundation_question_v1.md` | 19,258 | The earliest version; superseded twice. |
| `review_000/Anomalon-claim-review.md` | 25,621 | Claim-by-claim review of the fourteen source documents (SHA-256 manifest in `source-manifest.txt`): keep/tighten/repair verdicts, the CM1 counterexample and repair, the repository comparison at pin `b04d2b59`. Source for §3's verdict. |
| `review_000/Anomalon-frontier-prompt.md` | 13,151 | The open follow-on question: learning to obtain missing evidence under a change of presentation. Source for residual 1/3 framing. |
| `review_000/AnomalonTransfer.lean` | 4,165 | The checked specification lemmas of §3. |
| `review_000/anomalon_checks.py` | 5,768 | Independent finite checks (bridges, pattern summaries). |
| `review_000/anomalon_corpus_check.py` | 1,642 | The isolated AlephIR `factor`/`restore` check at pin `b04d2b59`. |
| `review_000/verification-output.txt` | 1,885 | Recorded Lean 4.35.0 axiom output and Python PASS lines for the three checks above. |
| `review_000/source-manifest.txt` | 1,131 | SHA-256 manifest of the fourteen reviewed source documents. |

**Atlas papers and code homes consolidated** (paths censused at the census pin; the second pin is the revision at which each was handed to this consolidation): ANA-000-ALEPH (`7778b50f`), `fm/lean/Aleph` (`d2d5a28e`), `src/aleph` and `src/alephir` (`168d79a1`), `fm/lean/AlephIR` (`6e5aee07`), `omega_engine/alephir` (`fba39b20`), `src/omega_engine_v0` (`bddd1724`), `src/omega_engine_v0_runtime` (`661a3f5b`), `omega_engine/moscow` (`c3444d05`), ANA-050-OEOS / ANA-051-MOSCOW / ANA-052-WOLAND / ANA-080-DDC / ANA-081-PRIME-ALGOS (`b4944486`), ANA-053-SYMBOLGAME (`fd659100`), ANA-054-OPERADS (`2aae8a86`), ANA-090…ANA-098-LGGR and ANA-100…ANA-110-CODA (located and censused by this pass at the census pin). The foundation paper's COGOPS evidence table (ANA-006-COGOPS 000–008, at pin `f0d7eb89`) is carried into §1/§3 by reference, not re-censused.

**Supersession.** This paper is the single status source for Project Anomalon from the census pin forward. The .0 papers above remain the evidence and argument record; they are not deleted by this consolidation, and their full text governs wherever this summary and a source disagree.
