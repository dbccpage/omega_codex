# Omega Engine — Swarm Deep-Dive Report

**Date:** 2026-05-31
**Method:** 4 parallel read-only audit agents (Phases 1–4) + orchestrator synthesis (Phase 5).
**Yardstick:** the *canonical math spine* (`omega_engine/research/omega_engine_theory/math_spines/canonical_omega_math_spine.md`, v1.4.1) and the *implemented code*, NOT the task prompt's paraphrase. Every agent was licensed to report "the stated target is not what the repo implements" with evidence.
**Branch:** `sprint-102-0` (this report is written but NOT committed — there is an open PR on this branch).

> **Naming note:** filename honors the explicit request (`OMEGA_SWARM_DEEP_DIVE_REPORT.md`); it deviates from the repo's lowercase-filename convention (CLAUDE.md). Rename to `omega_swarm_deep_dive_report.md` if convention should win.

---

## 0. Executive Verdict

The Omega Engine's **mathematical core is sound and internally consistent**, its **authority firewall is genuinely mechanized in Rust** (not forgeable), and its **published corpus is unusually scope-disciplined** (no overclaims against the spine's own boundary). The gaps are **drift and wiring**, not rot:

1. **The one-sentence target is faithful to the spine — with two precise caveats** (§1).
2. **One active code bug at the heart of the operator taxonomy:** the Rust classifier checks classes in *normal-form* order (`E→I→C→R→M`) where the canonical *classification priority* is `M→R→C→E→I` (§2). This is the single highest-value correctness finding.
3. **Taxonomy duplication/drift:** 4 `OperatorClass` and 3 `AuthorityEffect` definitions across crates; a competing `AuthorityCeiling`; `Ξ` bound to its *retired* definition (§4).
4. **Product layer:** the **Kaggle** product (`victory/`) is an exemplary firewall (independent replay kernel). **Symbol Game** has the GTFOC primitives but its GTFDA terminalization is **unwired** (consistent with the known deferred integration saga). **anomalon_ai**'s built engine self-mints "certificates" from heuristics (§5).

**Confidence:** High on code findings (file:line verified, forge-tests inspected). Medium on doc/theorem-status findings (read latest versions; did not re-run Lean). Coverage gaps are listed per phase and in §7.

---

## 1. Target ↔ Spine Reconciliation (the actual deliverable)

**Prompt's one-sentence target:** *"Omega Engine turns arbitrary proposal generation into typed obstruction flow, classifies every admissible resolution into E/I/C/R, refuses mutation as M, and learns by accumulating replayable operators indexed by obstruction signatures."*

| Clause | Spine / code status | Evidence |
|--------|---------------------|----------|
| "arbitrary proposal generation" | ✅ FAITHFUL. Pipeline `Π♯` opens with Routing `ρ♯` treating all proposals as raw `𝒫`; LLM/solver/human are equal uncertified inputs. | spine §I.3 `:314-330`; papers 011/034/role_non_impersonation; Kaggle `proposal_trace_gate.py` |
| "typed obstruction flow" | ✅ FAITHFUL. `C⁰→d0→C¹→d1→C²`, `d1∘d0=0` (GTFOC). | spine §I.2 `:288-310`; `symbol_game/src/validators/mss_level.rs:82-96` (real `d1·d0=0` check) |
| "classifies every admissible resolution into E/I/C/R" | ⚠️ FAITHFUL IN INTENT, **mis-ordered in code**. `{E,I,C,R}` are the 4 composable classes; but the Rust *classification order* is wrong (§2). | `operator_class.rs:11`; `classifier.rs:30` |
| "refuses mutation as M" | ✅ FAITHFUL, but **two distinct M's** (see caveat A). `M`=MutationRefusal is non-composable. | `operator_class.rs:21,27`; `composition.rs:29-31` |
| "learns by accumulating replayable operators indexed by obstruction signatures" | 🟡 PARTIAL. `omega_operator_candidates` + `omega_replay` exist; operator-growth is doc-rich (`symbol_game_operator_growth.md`) but the "indexed by obstruction signature" accumulation loop is not demonstrably wired end-to-end. | `omega_operator_candidates/lib.rs`; `omega_replay/lib.rs` |

**Caveat A — the M-name collision (must be stated in any doctrine doc).** The spine's `M` is the **refusal monad** `M(X)=X+𝔽` (spine §I.1 `:266-272`). The operator algebra's `M` is **MutationRefusal**, one operator class (`operator_class.rs:21`). These are *different objects* sharing a letter. The prompt's "refuses mutation as M" means the *operator-class* M and is correct, but the collision is a documentation hazard.

**Caveat B — priority direction.** The prompt's `M→R→C→E→I` is **correct** as the canonical *classification decision order* (most-specific-first). It is NOT the *composition normal-form* order (`E∘I∘C∘R`). The code conflates them (§2).

**Bottom line:** the one-sentence target is a legitimate compression of the spine. It does not diverge from the canonical design; the divergence is between the canonical design and one Rust implementation detail.

---

## 2. THE LINCHPIN — Operator Classification Order (P0 correctness bug)

**Two legitimate orderings exist in the canonical spec** (`omega_engine/research/omega_engine_theory/THE SYMBOL GAME/symbol_game_operator_growth.md`, which embeds the canonical text):

- **Classification priority** (decision-tree check order), §3.1 / §10.2: **`M → R → C → E → I`** (check most-specific/most-constrained first).
- **Normal-form / composition** order, §5.5: **`E ∘ I ∘ C ∘ R`** (M not composable).

**What the Rust implements** (`omega_engine/crates/omega_operator_algebra/`):
- `operator_class.rs:33-41` — `priority()` = `E=0,I=1,C=2,R=3,M=4` ("lower = higher priority") → order **`E,I,C,R,M`**.
- `classifier.rs:30-45` — `classify()` decision tree checks **E first, then I, C, R, M** (the *normal-form* order).
- `classifier.rs:29` — doc-comment **mis-states** "The priority order is E > I > C > R > M" (contradicts canonical §10.2).
- `composition.rs:28-36` — correctly enforces normal-form via `left.priority() > right.priority()` → `OrderViolation`, and rejects `M` (`MClassNotComposable`). ✅ This use of `priority()` is correct.

**The bug:** `classify()` uses the *normal-form* order as if it were the *classification priority*. Proven reachable, not stylistic: the classifier test (`omega_operator_algebra/tests/mod.rs:17-23`) constructs inputs over all combinations of witness-presence flags, so an action carrying **both** an exact-repair witness **and** a residual certificate returns **E** (`classifier.rs:31`), whereas canonical priority returns **R** (R is checked before E). Severity is bounded by whether those witnesses legitimately co-occur on live data (not traced to production — see §7).

**Compounding:** the cited spec file **`operator_family_shared_law.md` does not exist** anywhere in the repo (dangling reference in `operator_class.rs` doc-comment). The real spec is `symbol_game_operator_growth.md §10.2`.

**Fix (P0):** see §6.1.

---

## 3. Tower & Mathematical-Core Integrity (Phase 1)

**Verdict: structurally CONSISTENT on the canonical 6-layer chain** `Ω∂/GTFOC(L6) → Ω𝔸/GTFDA(L5) → Ωχ/GTMUR(L4) → Ω𝔒/GTOR(L3) → Ωκ/GTTC(L2) → Ω_ΛΩ/GTTA(L1)`, with GTLA as the authority-logic frame and GTQ/GTQM a *realization spine* (not a 7th layer). The five primitive shapes (Difference/Repair/Quotient/Closure/Authority) are defined consistently across the spine and every layer dir. `M` confirmed = refusal monad. Authority non-creation (Thm II.5) restated by every upper layer; no layer creates authority outside terminalized descent.

**Two real discrepancies:**

| # | Discrepancy | Evidence | Severity |
|---|-------------|----------|----------|
| D1 | **L-number inversion/collision.** Spine numbers foundational GTFOC = **L6**; the GTLA theorem_ledger numbers GTFOC = **L1** and adds a 7th "meta" level, reusing the spine's L4/L5/L6 tokens for *different* layers. A reader cross-referencing "L4" gets GTMUR (spine) vs GTOR (ledger). | spine `:483-490` vs `GTLA/v1.2/.../theorem_ledger.md:59-131` | Medium (doc collision) |
| D2 | **GTMUR-T07 Lean status drift.** Spine v1.4.1 + the Lean source + project memory say "Lean build-verified 2026-05-31"; the GTMUR **v1.0** theorem_ledger still says "Lean-compile pending" (stale). | spine `:8,1356,1961`; `lean4/OmegaCore/GTMUR_T02_T07_instances.lean:25-60` vs `GTMUR/v1.0/.../theorem_ledger.md:1198,1207-1212` | Low (version drift) |

**Proof-status reality:** most GTLA/GTFDA/GTFOC theorems are `[PROVED]` *prose-only* (not mechanized), per the spine's own §0.7 discipline. Mechanized/machine-checked: GTMUR-T02 & T07 (Lean), `phi1::verify_exact_certificate`, `trichotomy::classify_exact` (`[PROVED; MACHINE-CHECKED]`). `Φ₁` primal-dual identity is `[PROVED; MECHANIZATION-NEEDED]`.

---

## 4. Alignment Gaps: Spine ↔ Papers ↔ Code (Phases 2+3)

### 4.1 Published corpus (Phase 2)
- 27 papers; **Φ₁ primal-dual core = papers 006, 016, 007**; foundational set = 000–004, 006, 007, 011, 012, 016, 020, 023, 034, role_non_impersonation.
- **No §0.6 overclaims** — the corpus self-fences exactly along the spine's boundary (no lossless-finite-reduction, no security-from-ε claims). 005/010/013 explicitly quarantine the quantum/Born material.
- **Corpus is bottom-heavy:** GTFOC + GTFDA densely covered; **GTMUR/GTOR/GTTC/GTTA each rest on ≤1 published paper**, and the cited **Paper 022 (GTOR) and Paper 024 (GTTA) are ABSENT** from `research/published/`.
- **Conditions papers require software to enforce:** weighted-ℓ¹ gauge with `ωₑ>0`; finite-dim ⇒ LP max attained + dual witness required; exact-rational arithmetic for trichotomy; declared observer `O=(𝒜,ℳ,𝒥)` + admissible repair class; `C²`+`d1` declared for closure; continuum object conditional on declared topology/cofinality/error budget; proposal ≠ authority.

### 4.2 Spine ↔ code drift (Phase 3)

| Gap | Spine says | Code does | Evidence |
|-----|-----------|-----------|----------|
| **Ξ definition** | Ξ = residual-residual tie-break `½‖ρ(h₁*)−ρ(h₂*)‖_tr`; primal-dual alignment is "NOT Ξ" | Binds the **RETIRED** primal-dual form `½‖ρ(h₁*)−ρ(φ*)‖_tr` | spine `:1205-1207` vs `omega_functional/src/xi.rs:8-10`, `xi_diagnostic.rs:3`, `lib.rs:24-27` |
| **OperatorClass duplication** | One taxonomy | **4 definitions:** `omega_operator_algebra/operator_class.rs:11` (mechanized), `omega_contracts/traits/fixed_layer.rs:5`, `omega_contracts/schema.rs:25`, `omega_functional/contract_descriptors.rs:63` (long-name) | Phase 3 |
| **AuthorityEffect duplication** | One canonical | **3 same-named enums:** `omega_types::authority`, `omega_contracts::kinds`, `omega_certifiers/checked_packet.rs:30-34` | Phase 3 |
| **EvidenceCeiling singleness** | Collapse all ceilings into one `EvidenceCeiling` (Thm II.12) | Canonical in `omega_types/ceiling.rs:18`, BUT competing `AuthorityCeiling{DiagnosticOnly,TieBreakerOnly,FullCertifier}` in `omega_functional/xi_diagnostic.rs:32` (advisory, unvalidated, not wired to authority) — plus the known deferred `symbol_game` local `AuthorityCeiling` | Phase 3; Sprint 102-0 saga |
| **Dangling doc refs** | — | `operator_family_shared_law.md` and `evidence_ceiling_reconciliation_proof.md` are cited in code/`ceiling.rs:5` but **do not exist** | Phase 3 |

### 4.3 What is genuinely solid in code (no gap)
- **Authority non-construction (Thm II.7) is REAL and not forgeable.** `CertifiedAuthority`/`DescentWitness` (`omega_types/authority.rs:91,166`) have private fields, sole constructors (`from_verified_replay`/`certify`), and serde `#[serde(try_from=...)]` gates; forge tests pass (`authority.rs:398,417,446`). Trust base is *located* at `from_verified_replay` (the documented C4 verifier-soundness axiom), not eliminated.
- **Descent-packet 5-field necessity (Thm II.4)** enforced; first-missing-field-in-canonical-order refusal (`descent_packet.rs:65-76`).
- **No-LLM-raise (Thm II.13):** the no-widening direction is wired (`omega_representation/fidelity.rs:455`, tests `:677,693`); `raise_with`/`join` are dormant (no production caller).

---

## 5. Proposal-Generator-Boundary Violations (Phase 4)

| Product | Finding | file:line | Severity |
|---------|---------|-----------|----------|
| **Kaggle** (`victory/`) | **EXEMPLARY — no violation.** Independent `ReplayKernel` re-extracts from the prompt and recomputes the answer (numpy OLS refit for gravity, etc.); evaluator treats solver output as *evidence only* (`ReplayRequiredForEvidence`); terminalizer requires non-empty evidence; `proposal_trace_gate.py` is a strong anti-laundering schema gate; `AuthorityEffect` has a single `NoAuthority` value. | `victory/replay_kernel.py:18-22,219-280`; `evaluator_canonical.py:37-164`; `proposal_trace_gate.py:99-181` | — |
| **Symbol Game** | Terminal status read from **LLM keyword substring** (`contains("refused")`), not the proven `τ_Γ` table | `symbol_game/src/proof/proof_pipeline.rs:286-302` | High |
| **Symbol Game** | `F2` ("mechanically checked") conferred by **stage index reached**, with no mechanical check performed | `proof/proof_pipeline.rs:195-211` | High |
| **Symbol Game** | "Mechanical" stage is a **passthrough** (prepends header); `MssMuEvaluator` has **no impl**; real `MssLevel::validate` has **no caller** | `proof/proof_pipeline.rs:274-283`; `types/mss_mu.rs:192`; `validators/mss_level.rs:82` | High |
| **Symbol Game** | Promotion contracts are `NotImplemented` stubs; trichotomy in practice is a float heuristic | `validators/promote.rs:140,190,207,236`; `validators/mod.rs:22-25` | Medium |
| **anomalon_ai** | Built engine **self-mints `anomalon-cert-v0.1`** from heuristic text-metric scores; `Φ/Γ/Ξ` are heuristics in spine notation, no descent/replay/oracle. (Does NOT call an LLM — input is raw text.) Rust descent engine exists only as unbuilt `.docs/src_proposal/`. | `web/lib/engine/obstruction.ts:138-291`; `certificate.ts:88-130` | Medium |
| **projection_obstruction_benchmarks** | Honest finite-obstruction toy; deterministic terminalization; uses a **binary-mass proxy**, not the full weighted-ℓ¹/observer-dual L1 conditions — explicitly self-declared as a CPTP upgrade path. RE1–RE5 not implemented (different cut). | `surface_code_toy.py:40,124-170` | Low (scoped) |

**On the claim "Symbol Game is the first finite packet realization at the GTFOC/GTFDA boundary":** SUPPORTED at the **GTFOC** layer (real cochain + `d1∘d0=0`), **ASPIRATIONAL** at the **GTFDA** layer (terminalization/promotion unwired). Contestably, **Kaggle currently holds the more complete GTFDA mechanism.** This matches the known multi-sprint Symbol-Game→Omega-Engine integration saga (Sprint 102-0 deferral).

**Important target-correction:** the task's Kaggle paths (`evaluators/evaluator.py`, `held_out_evaluator.py`) **do not exist outside `.archive/`** — the canonical evaluator is `victory/evaluator_canonical.py`.

---

## 6. Prioritized Refactoring Steps (to enforce the One-Sentence Target)

### 6.1 P0 — Fix operator classification order (correctness)
- **File:** `omega_engine/crates/omega_operator_algebra/src/classifier.rs:29-45`.
- **Action:** make `classify()` check classes in the canonical *classification priority* `M→R→C→E→I` (most-specific-first), distinct from `OperatorClass::priority()` which is the *composition normal-form* order used (correctly) by `composition.rs`. Add a separate `classification_rank()` if both orders are needed; do not reuse `priority()` for classification.
- **File:** `classifier.rs:29` — correct the doc-comment (it currently mis-states the order).
- **Spec:** create `operator_family_shared_law.md` (currently dangling) OR repoint `operator_class.rs` doc-comment to `symbol_game_operator_growth.md §10.2`.
- **Test:** add a case where exact-repair + residual witnesses co-occur and assert the result is `R` (not `E`).

### 6.2 P1 — Collapse taxonomy duplication (drift → single source of truth)
- Promote one canonical `OperatorClass` (in `omega_types` or `omega_operator_algebra`) and have `omega_contracts/traits/fixed_layer.rs:5`, `omega_contracts/schema.rs:25`, `omega_functional/contract_descriptors.rs:63` re-export it. (Mirror the Sprint-102 `EvidenceCeiling` consolidation pattern.)
- Collapse the 3 `AuthorityEffect` enums (`omega_types::authority`, `omega_contracts::kinds`, `omega_certifiers/checked_packet.rs:30`) onto the `omega_types` canonical.
- Fold/relabel `omega_functional/xi_diagnostic.rs:32` `AuthorityCeiling` — it is an orthogonal advisory axis, not the capability ceiling; either remove or rename (per Thm II.14 axis-independence).

### 6.3 P1 — Reconcile Ξ
- Decide canonical meaning, then align: either (a) rename `omega_functional/src/xi.rs` content to a `phi1_saturation_witness` module and implement the canonical residual-residual Ξ, or (b) update the spine if the primal-dual form is in fact wanted. Update `xi.rs:8-10`, `xi_diagnostic.rs:3`, `lib.rs:24-27` together.

### 6.4 P1 — Symbol Game GTFDA wiring (the integration saga)
- Wire `MssLevel::validate` into `proof/proof_pipeline.rs` mechanical stage; implement `MssMuEvaluator` (`types/mss_mu.rs:192`); stop assigning `F2` by stage index (`proof_pipeline.rs:195-211`); replace substring `check_terminal` (`:286-302`) with the proven `τ_Γ` policy table; implement the `promote.rs` stubs. (Tracked as the Symbol-Game→Omega-Engine saga; do not attempt piecemeal.)

### 6.5 P2 — anomalon_ai certificate honesty
- Either gate `anomalon-cert-v0.1` (`web/lib/engine/certificate.ts:88-130`) behind a real descent/replay path, or relabel it as a non-authoritative advisory score and strip the spine notation (`Φ/Γ/Ξ`) from the heuristic functions to avoid overclaim.

### 6.6 P3 — Documentation hygiene
- Create the two dangling docs (`operator_family_shared_law.md`, `evidence_ceiling_reconciliation_proof.md`) or repoint all references.
- Update GTMUR **v1.0** theorem_ledger to "Lean build-verified" (D2).
- Annotate the GTLA ledger's `Ln` tokens as proof-depth indices, not tower-geometry indices (D1).
- Author or explicitly mark-absent the missing Paper 022 (GTOR) and Paper 024 (GTTA).

---

## 7. Coverage Gaps (honesty ledger — what the swarm did NOT verify)

- **Lean not re-run.** GTMUR-T02/T07 "build-verified" is source-header + project-memory corroboration, not a `lake build` in this session.
- **Engine internals not line-read.** `omega_engines` submodule bodies (`operator_algebra_engine.rs`, `obstruction_runtime.rs`, `quantum`, `everett`), `omega_governance` deliberation internals, and the `omega_replay` `T3Verifier`/replay-hash recomputation (the *located trust base* for Thm II.7) were grep-mapped, not body-audited. A deeply-buried authority construction cannot be 100% excluded by grep alone.
- **Classify-order divergence reachability** proven constructible in tests, **not traced to live `symbol_game` validator inputs** — production impact unquantified.
- **Papers:** proof bodies skimmed, not line-verified; PDFs skipped (MD versions read); one media file and `anomalon_ai_agents_epk/`, `simplex_cosmos/` not examined.
- **No code compiled/run** (read-only audit). Sprint-102 crates were independently green earlier this session (`cargo test -j 1` on `omega_types`/`omega_representation`/`omega_certifiers`/`omega_functional`), but the full workspace was not built here.

---

## 8. One-Paragraph Summary

The Omega tower, its authority firewall, and its published mathematics are coherent and mutually consistent; the engine genuinely refuses to construct authority outside terminalized finite descent, and refuses to let a model raise its own evidence ceiling. The work to do is **convergence, not invention**: fix one mis-ordered classifier (P0), collapse a handful of duplicated taxonomies and one mis-bound `Ξ` (P1), finish wiring the Symbol Game's GTFDA layer to the GTFOC primitives it already owns (P1, the known saga), and tidy documentation (P3). The Kaggle product already demonstrates the target end-to-end and is the reference implementation for the rest of the engine to match.
