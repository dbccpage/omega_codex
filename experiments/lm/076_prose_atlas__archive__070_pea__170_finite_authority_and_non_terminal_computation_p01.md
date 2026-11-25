# prose bundle for atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation

Part 1. Unique sources: 19.

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_change_log.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_change_log.md`
- sha256: `ca9ac2fbccce9b35aa920ff30fa528ba38a4f4e90f4ee05aac443486b7d8effc`
- words: 715

```markdown
# Change Log: Finite Authority and Non-Terminal Computation (Paper 028)

## Version 2.0.3 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Preserved the pre-preparation package outside the new deposit. No upload or new DOI is asserted.

All notable changes to this research package are documented in this file.

The format is based on Keep a Changelog, and this project adheres to Semantic Versioning.

---

## Repair record (2026-10-09)

Marked D1, D5, D6, and the class-increase identity D16 `[PROVED]` on theorems in `lean4/FiniteAuthority.lean`, with the existing Python tests calling `mod_finite_authority_core.py`. Those four rows name `test_lggr_quotient_obstruction_exhaustive_carrier_and_counterexample`, `test_minimal_verdict_refinement_derivation`, `test_halting_does_not_imply_authority_and_checklist_scoping`, and `test_counterfeit_descent_detection_and_missing_evidence_safeguards`. Marked C1, C1a, C2, the detection-completeness half of C3, D2, D7, and D8 `[NEGATIVE BOUNDARY]`: the cited prose and `PaperAF003` names are not in this deposit. Halt and counterfeit theorems are finite status equalities, not theorems about Turing machines and not $\mathsf{Authority}_D$. Version 2.0.2 and publication date 2026-10-08 are unchanged.

## [2.0.2] - 2026-10-08

### Added
- **Constructive Minimal Verdict-Preserving Refinement (§4.4):**
  - Proved that $X/{\sim_*}$ (where $x \sim_* y \iff q(x)=q(y) \land G(x)=G(y)$) is the coarsest quotient refinement preserving $Q$ through which $G$ descends.
  - Implemented exact class increase formula $|X/{\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1)$ and explicit split witness generation in `compute_minimal_verdict_refinement`.
- **Evaluated Path Kernel (EPK) Dual Formulations (§4):**
  - Implemented canonical continuous exponential discount kernel ($e^{-\lambda C - \mu R}$) alongside exact rational Pade surrogate ($1 / (1 + \lambda C + \mu R)$ in $\mathbb{Q}$), matching reviewer fixture probes.
  - Added strict non-negativity and exact rational type checking for cost, residual risk, and proposal probabilities.
- **Evidence-Bearing Authority vs Scoped Checklist (§6):**
  - Added `TerminalStatus.CHECKLIST_CERTIFIED` and `TerminalWitness` dataclass.
  - Passing C1–C8 checklist yields `CHECKLIST_CERTIFIED`, refusing sufficiency to operational `AUTHORITY` without a verified terminal object and $IsAuth$ witness.
  - `detect_counterfeit_descent(trace, 0)` now fail-closes to `PROPOSAL_ONLY` on unhalted traces and `NON_AUTHORITY_HALT` without verified gates.

### Changed
- **Reconciled Gate Stack Schema & Boolean Enforcement (§6):**
  - Reconciled `GateStack` fields with Section 6 Table (C1: proposal, C2: parseable output, C3: canonicalization, C4: verifier, C5: unique answer fiber, C6: replay, C7: leakage/provenance, C8: terminal gate).
  - Enforced strict boolean validation in `GateStack.__post_init__`, rejecting string truthiness (`GateStack(*["False"]*8)` raises `TypeError`).
- **Exhaustive Carrier LGGR Verification (§4.3):**
  - Updated `LGGRObstruction` to evaluate equivalence classes over declared finite carriers, preventing false-positive factorization from sampled pairs when equivalent states exhibit conflicting local values.
- **Licensing & Mathematical Typography Alignment:**
  - Replaced PolyForm Noncommercial with standard Apache-2.0 in `LICENSE-CODE`, harmonizing with README and pyproject.toml.
  - Corrected literal `##` artifacts in EPK equation (§4) and evaluator gluing defect equation (§11).
  - Explicitly scoped earlier Lean formalization sketches (`PaperAF003`) as unbundled external design sketches; standalone package verification certified locally by Python suite.

---

## [2.0.1] - 2026-10-07

### Changed
- `detect_counterfeit_descent` refuses every trace with non-zero residual defect mass before looking at surface signs or the gate stack (`VERIFIER_REJECTED` without surface signs, `COUNTERFEIT_PACKET` with them), and rejects inexact or negative residual mass; `code/tests` gains the corresponding checks.
- `verify_deposit.py` no longer requires a `*_claim_ledger.md` (aligned with the paper template); `scripts/regen_sha256sums.py` is the template version and shares the deposit walker and exclusion sets with `verify_deposit.py` and `tools/rebuild_release.py`; `tools/rebuild_release.py` registers `deposit_paths` in `sys.modules` before executing it.
- Import blocks sorted and unused imports removed (ruff F401/F841/I).

## [2.0.0] - 2026-10-07

### Added
- Standardized academic research package layout conforming to local local-first verification standards.
- Sovereign reference implementation `code/mod_finite_authority_core.py` modeling proposal laws, Evaluated Path Kernel (EPK), C1–C8 gate stack, typed refusals, and LGGR obstruction in exact rational arithmetic.
- Full unit test suite `code/tests/test_finite_authority.py` covering gate stack evaluation, halting vs authority, counterfeit descent rejection, and quotient non-factorization.
- Comprehensive 8-section Unicode documentation standard `docs/descriptions.md`.
- Formatted bibliography in `docs/references.md`.
- Automated manifest generator `scripts/regen_sha256sums.py`, release builder `tools/rebuild_release.py`, and fail-closed deposit verifier `verify_deposit.py`.

### Changed
- Promoted manuscript to publication-grade monograph `finite_authority_and_non_terminal_computation_monograph.md`.
- Purged internal house jargon and replaced with canonical terminology (Layered Authority Framework, Finite Descent Verification, Obstruction Evidence Lane).
- Enforced strict claim hygiene (`RULE[user_global]`): eliminated forbidden promotional language.
- Clarified distinction between syntactic halting / token generation and terminalized operational authority.

## [1.0.0] - 2026-07-24

### Added
- Initial pre-print registration and Lean 4 kernel verification for LGGR quotient obstruction and finite authority gates.

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_claim_ledger.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_claim_ledger.md`
- sha256: `f435ab1cd789bc8c7db0b47c25fd66c118f4854a78d26e26813b79ed2d06f488`
- words: 2534

```markdown
---
title: "Claim Ledger — Paper 028"
subtitle: "Finite Authority and Non-Terminal Computation"
author: "Jeremy H. Carroll"
date: "2026-10-23"
---

**Paper Key:** `001_finite_obstruction_calculus/028_finite_authority_and_non_terminal_computation`  
**Retired Paper Identity:** `AF-003`  <!-- Retired 2026-08-18. Stamped from lean_identity_map.yaml, which describes the pre-rename tree, and restamped to the Paper Key above. Kept so an old citation to this code meets an explanation rather than nothing. -->

Prepared edition 2.0.3 (2026-10-23). Companion to this paper's inline Appendix D Claim-Type Ledger. Where this file and the paper differ, the paper is canonical.

Claim types (Finite Obstruction Calculus/Layered Authority Framework permitted set): `[DEFINITION]`, `[DECLARED AXIOM]`, `[IMPLEMENTATION CONTRACT]`, `[POLICY RULE]`, `[VERIFIED]`, `[PROVEN, CONDITIONAL + H1…Hn]`, `[STANDARD + citation]`, `[MECHANIZED]`, `[MECHANIZED-PARTIAL]`, `[WORKED EXAMPLE]`, `[INTERPRETIVE]`, `[CONJECTURE]`, `[OPEN]`, `[OBSTRUCTION]`, `[SCOPE FENCE]`, `[REFUSED]`, `[FRAMEWORK]`. A Finite Obstruction Calculus/Layered Authority Framework compliance pass (2026-07-17) mapped this ledger's previously free-form values (`[MECHANIZED WITNESS]`, `[DEFINITION + MECHANIZED BOOLEAN KERNEL]`, `[DEFINITION / OPERATIONAL RULE]`, `[EMPIRICAL / OPERATIONAL EVIDENCE]`) onto this set.

**Public status:** prepared republication edition 2.0.3; consolidation/companion paper, not a new public deposit. Drafted against Layered Authority Framework v1.2; controlling preprint now `999_Layered Authority Framework/v1.3_preprint.md` (see paper §0 lineage note). The Lean in this deposit is [FiniteAuthority](lean4/FiniteAuthority.lean). `omega_engine/lean4/PaperAF003` is not in this deposit.

**Authority status:** **This paper mints no authority.** It is an authority-*theory* paper, not an authority *source*. Scoped per paper §0.2: `ContractAuthority` and `VerifierScopedAuthority` available only relative to a declared packet $D$ and named verifier $V$; **`SemanticAuthority` UNAVAILABLE** — no semantic adapter is declared. Ownership (paper §0): **Finite Descent Verification** owns the Authority type and $\mathsf{IsAuth}$; **Layered Authority Framework** owns terminalization discipline and non-promotion rules; **Finite Obstruction Calculus** mints nothing. This paper owns none of the three.

**Verification Grounding & Mechanization Scope:** Rows marked `[PROVED]` are the finite statements in [FiniteAuthority](lean4/FiniteAuthority.lean) (Lean 4.35.0, no `sorry`) together with the Python checks that call `code/mod_finite_authority_core.py`. A 2026-07-17 receipt for `lake build PaperAF003` names files that are not in this deposit. Those names are `[NEGATIVE BOUNDARY]`, not proofs of this package. The proved Lean statements are flag and fiber facts. They are not $\mathsf{Authority}_D$, and they are not theorems about Turing machines.

---

Canonical FA-prefixed IDs are additive publication identifiers; every legacy label is retained unchanged for existing cross-references.

A. Framing and fences
---------------------

| Claim ID | Legacy label | Claim (location) | Type | Basis |
|---|---|---|---|---|
| FA-A1 | A1 | Claim discipline list 1–6 (§1) | `[SCOPE FENCE]` + `[DEFINITION]` | The paper's theses, scoped; each is grounded in an imported object or inherited theorem below |
| FA-A2 | A2 | Proposal-system framing of LLMs/programs/institutions (§2) | `[INTERPRETIVE]` — explicitly "structural analogy, not an ontological equivalence" (§2) | Honest as stated |
| FA-A3 | A3 | Verifier soundness is the trust root (§0.1) | `[SCOPE FENCE]` | Load-bearing assumption, declared |
| FA-A4 | A4 | Non-claims 1–12 (§20); consciousness fence (§19) | `[SCOPE FENCE]` | Cross-checked; no section asserts a fenced item |

B. Imported formal machinery
----------------------------

| Claim ID | Legacy label | Claim | Type | Home |
|---|---|---|---|---|
| FA-B1 | B1 | Authority object $\mathsf{Authority}_S(x)$ / $\mathsf{Authority}_D(x,a)$ and the $\mathsf{IsAuth}$ guard (§0) | `[DEFINITION]` | **Finite Descent Verification** — corrected 2026-07-17. Under the tower ownership split the Authority type, `IsAuth`, and descent-packet data are Finite Descent Verification-owned; this row previously named Layered Authority Framework, which owns terminalization discipline and non-promotion rules but not the type |
| FA-B1A | B1a | Kernel chain $\text{Difference}\to\text{Repair}\to\text{Quotient}\to\text{Closure}\to\text{Authority}$; packet $D=(K,E,V,\tau,\Lambda)$ (§0, §3) | `[DEFINITION]` | Layered Authority Framework (`999_Layered Authority Framework/v1.3_preprint.md`, `math_spine.md`). Root fence added at paper §0: the chain is a pipeline of declared packet stages, **not** a genesis order; `Difference` = the non-sameness aspect of an admitted cut, co-admitted with exhibited-retention Structure, neither prior to the other |
| FA-B2 | B2 | EPK $Z_\theta^{\lambda,\mu}(y\mid x)$ (§4) | `[DEFINITION]` | Papers 020/025; §4.2 fences what it is not |
| FA-B3 | B3 | $\Delta_E$ gluing defect; local-green/global-red (§11) | `[DEFINITION]` + non-composition inherited. The finite split proved here is D1 | Paper 020 (G1–G4 locus), Paper 023 (organizational case). `PaperAF003.LGGR` is not in this deposit |
| FA-B4 | B4 | $\mathsf{Computation}_{Layered Authority Framework}$ refinement table (§13) | `[DEFINITION]` | Layered Authority Framework refinement; no claim against computability theory |

C. Inherited theorems (LLM spine T1–T15)
----------------------------------------

| Claim ID | Legacy label | Claim | Type | Home + status note |
|---|---|---|---|---|
| FA-C1 | C1 | §5 compressed theorem map T1–T15; the consequences used in §§2.1, 7, 8, 9, 10 | `[NEGATIVE BOUNDARY]` | The cited homes are encyclopedia prose outside this deposit (`Status: PROVED-PROSE`). They are not theorems of [FiniteAuthority](lean4/FiniteAuthority.lean). **PL-027-2 stays OPEN** |
| FA-C1A | C1a | T1 Proposal Non-Authority (§2.1) — the paper's central claim | `[NEGATIVE BOUNDARY]` | Home file `08` is prose, not a proof in this deposit. H1 and H2 are not discharged here |
| FA-C2 | C2 | Dominance $\epsilon_T < \epsilon_G$ (§18, T15) | `[NEGATIVE BOUNDARY]` | Home file `37` is prose. **FFC** is a modelling assumption, not a theorem of this deposit. §18 already says the comparison is conditional and empirical |
| FA-C3 | C3 | Counterfeit contradiction test (§14) | `[DEFINITION]` (typed contradiction). Detection-completeness is `[NEGATIVE BOUNDARY]` | The $\Phi$ separation used for detection-completeness is an open gate at its home. It is not checked by this deposit |

D. Own claims of this paper
---------------------------

| Claim ID | Legacy label | Claim | Type | Basis |
|---|---|---|---|---|
| FA-D1 | D1 | On a finite index set, if the local color is constant on the declared relation and the joint local/global color is not, then some related pair shares a local color and differs in verdict (§4.3) | `[PROVED]` | Lean `lggr_has_global_split`, `two_point_lggr`, `three_point_not_lggr`. Python `LGGRObstruction.verify_lggr_obstruction` in `test_lggr_quotient_obstruction_exhaustive_carrier_and_counterexample`. `PaperAF003` is not in this deposit |
| FA-D2 | D2 | Quotient-modulo LGGR generalization (§4.3) | `[NEGATIVE BOUNDARY]` | The congruence-modulo statement is not a theorem of this deposit. `PaperAF003.lggr_mod_nonpromotion` is absent |
| FA-D3 | D3 | $\mathsf{CertifiedAuthority}_D \iff \bigwedge_{i=1}^{8} C_i$ (§6) | `[DEFINITION]` | Definitional, as §6 states. `PaperAF003.certified_iff_all_gates_true` is not in this deposit (see D3a). The prior label `[DEFINITION + MECHANIZED BOOLEAN KERNEL]` is withdrawn |
| FA-D3A | D3a | **Gate-vector correspondence** (§6) | `[OPEN]` | **Found 2026-07-17.** The paper's C1–C8 (proposal, parse, canonicalization, verifier, answer fiber, replay, leakage, terminal) and Lean's `DescentGateVector` (`hasRepresentation`, `hasEvaluator`, `hasVerifier`, `hasReplay`, `hasLeakageBoundary`, `hasResidualLedger`, `hasTerminalizer`, `terminalAccepts`) are **different eight-tuples**; only 4 of 8 correspond. Both have arity 8, which hid the mismatch. §6's $\bigwedge_{i=1}^{8} C_i$ is therefore **not mechanized**; §6 and Appendix E now say so. Reconciling the two vectors is an open obligation |
| FA-D3B | D3b | $\mathsf{Authority}_D \Rightarrow \bigwedge_i C_i$ (gate necessity, §6) | `[POLICY RULE]` | **Declared, not proved.** What a compliant packet $D$ is required to enforce. Earlier revisions wrote $\neg C_i \Rightarrow \neg\mathsf{Authority}_D$ as though it followed from the definitional $\iff$, which is stated for $\mathsf{CertifiedAuthority}_D$ — a different predicate. Corrected this pass |
| FA-D3C | D3c | $\bigwedge_i C_i \Rightarrow \mathsf{Authority}_D$ (gate sufficiency, §6) | `[REFUSED]` | **Refused this pass.** $\mathsf{Authority}_D$ is the Finite Descent Verification dependent object: a terminal $t$ with $\Pi_D^\sharp(x,a)=\mathsf{inl}(t)$ *and* a proof of $\mathsf{IsAuth}_D(t)$. A conjunction of eight Booleans does not construct that pair, and nothing in the paper or its Lean module does. Granting to a conjunction of predicates what §§2.1/7/8/13 deny to generation, self-critique, scaling and halting is the category error this paper exists to refuse. Recorded as an `OBSTRUCTION` block at §6 |
| FA-D4 | D4 | Gate minimality: removing any $C_i$ admits a known counterfeit/failure mode (§6) | `[OPEN]` | Failure terminals are named per gate, but no per-gate removal-witness catalog exists in this paper — **PL-027-1** |
| FA-D5 | D5 | A halted flag with no gate stack is `nonAuthorityHalt`; gates without a witness are `checklistCertified`; both flags true is `authority` (§2.2, §13) | `[PROVED]` + `[SCOPE FENCE]` | Lean `halt_alone_not_authority`, `gates_without_witness_not_authority`, `gates_and_witness_authority`, `witness_mismatch_refuses`, `unhalted_is_proposal`. Python `evaluate_halted_trace` in `test_halting_does_not_imply_authority_and_checklist_scoping`. These are equalities of `HaltStatus`. They are not a theorem about Turing machines, and `HaltStatus.authority` is not $\mathsf{Authority}_D$ |
| FA-D6 | D6 | Positive residual with surface signs is `counterfeitRefusal`; positive residual without them is `verifierRefusal`; zero residual and no gates is `nonAuthorityHalt` (§14) | `[PROVED]` + `[SCOPE FENCE]` | Lean `residual_surface_counterfeit`, `residual_plain_refuses`, `zero_residual_no_gates`, `zero_residual_gates_checklist`, `zero_residual_witness_authority`, `unhalted_counterfeit_is_proposal`. Python `detect_counterfeit_descent` in `test_counterfeit_descent_detection_and_missing_evidence_safeguards`. This is a flag machine, not a theorem that surface signs never imply $\mathsf{Authority}_D$ |
| FA-D7 | D7 | Evaluator sovereignty witness (§15) | `[NEGATIVE BOUNDARY]` | `PaperAF003.self_owned_evaluator_boundary_witness` is not in this deposit. No checker here verifies that witness |
| FA-D8 | D8 | EPK lift candidates require evidence fields (§4.3, Appendix E) | `[NEGATIVE BOUNDARY]` | `PaperAF003.licensed_epk_lift_requires_all_fields` and `PaperAF003.carrier_change_alone_refuses_epk_lift` are not in this deposit |
| FA-D9 | D9 | Benchmark transfer schema $\chi$, $s_T \ge s_B - \delta(\chi)$ (§9) | `[POLICY RULE]` | Declares what a transfer claim must supply; no transfer theorem is asserted. The `SpecificationIdentity` it would require is unsupplied (paper §0.3) |
| FA-D10 | D10 | $r_G > r_V \Rightarrow$ unresolved backlog grows (§14.1) | `[INTERPRETIVE]` | Elementary rate comparison; no queueing model claimed. Paper already hedges: "a pressure model, not a full queueing theorem" |
| FA-D11 | D11 | Worked example (§6.1) | `[WORKED EXAMPLE]` | Concrete packet; gate vectors; geometric retry-decay numbers. **Import note added this pass:** the decay numbers import probability semantics + retry independence; no probability adapter is declared |
| FA-D12 | D12 | Kaggle/sweeper evidence reading (§18.1) | `[INTERPRETIVE]` | A reading of evidence review files under `omega_engine/products/omega_engine_kaggle/evidence`; local green firewall/replay state does not imply global deployability. Not a result |
| FA-D13 | D13 | Engineering protocol / runtime logs (§17, §18, Appendix B) | `[IMPLEMENTATION CONTRACT]` | Interface contracts, not theorems |
| FA-D14 | D14 | Probability semantics (§6.1, §8, §18) | `[SCOPE FENCE]` — **IMPORTED** | Recorded this pass. A probability measure over samples, independence across retries, a limit over a model sequence (§8), and measured error rates (§18) are **imported representation structure**, not constructed at this paper's degree. **No probability adapter is declared.** The structural conclusions do not depend on the probabilistic reading; the numbers do. Paper §4's gloss of $P_\theta(\gamma\mid x)$ as "proposal mass" is the correct doctrinal reading and is now applied consistently |
| FA-D16 | D16 | For nonempty verdict fibers, the refined count equals the fiber count plus $\sum(|G(q^{-1}(u))|-1)$ (§4.4) | `[PROVED]` | Lean `increase_formula`, `demo_increase`, `demo_refined`, `demo_formula`, `demo_split_verdicts`. Python `compute_minimal_verdict_refinement` in `test_minimal_verdict_refinement_derivation`. The coarsest refinement sentence in §4.4 is argued in prose and is not a theorem of [FiniteAuthority](lean4/FiniteAuthority.lean) |
| FA-D15 | D15 | Authority scope typing (§0.2) | `[DEFINITION]` + `[SCOPE FENCE]` | Added this pass. `ContractAuthority` / `VerifierScopedAuthority` available relative to declared $D$ and $V$; **`SemanticAuthority` UNAVAILABLE** — no semantic adapter declared. The paper previously described verifier-relativity in prose (§0.1, §16) without ever typing it |

E. Open / obligations (cross-ref global proof ledger)
-----------------------------------------------------

| Obligation | Strengthens | Status | Global ledger ID |
|---|---|---|---|
| Per-gate minimality witness catalog: for each $C_i$, a concrete counterfeit or failure mode admitted when only $C_i$ is removed | Upgrades **D4** from `[OPEN]` to `[VERIFIED]` (by witness exhibition). *(This row previously read "D2", which is the quotient-modulo LGGR row — cross-reference corrected 2026-07-17.)* | OPEN | **PL-027-1** |
| Verify and migrate the LLM-spine T1–T15 home files into the **indexed** canonical encyclopedia with statuses | Grounds every inherited typing in section C | OPEN | **PL-027-2** — *reframed 2026-07-17.* The cited source path `archive/encyclopedia_anomalon/` does not exist; the files are at `encyclopedia/archived_research/encyclopedia_anomalon/`. The obligation survives the correction: `archived_research/` is a harvest folder, not the indexed spine, and every home reads `Status: PROVED-PROSE` |

**Opened by the Finite Obstruction Calculus/Layered Authority Framework compliance pass (2026-07-17). Not yet registered with global ledger IDs** — these are recorded here so they are not lost, and require a global-ledger entry to become tracked obligations:

| Obligation | Strengthens | Status |
|---|---|---|
| Reconcile the §6 C1–C8 gate stack with Lean's `DescentGateVector`, or mechanize C1–C8 as stated | Closes **D3a**; would make §6's $\bigwedge_{i=1}^{8}C_i$ genuinely mechanized rather than arity-coincident | OPEN |
| `DetectorAdequacy` certificate for each gate detector (protected distinctions, adversarial cases, blind spots) | Closes the §0.3 gap. Live, not theoretical: §16 books "Parser insufficiency" and "Canonicalizer collapse" as serious, and `minimal_lggr_witness` is itself a maximally collapsed detector ($\delta \equiv$ `true`, constant local verdict) | OPEN |
| `ExhaustionWitness` for gate C5, or a declared $V$-uniqueness property | Makes C5 finitely checkable. $A_x$ quantifies over **all** traces, so $\lvert A_x \rvert = 1$ cannot be read off a run (§12.1) | OPEN |
| Probability adapter for §6.1 / §8 / §18, or restatement as unit-sum weight profiles | Discharges the D14 import | OPEN |
| `SpecificationIdentity` object for the §9 transport map $\chi$ | Turns D9 from a `[POLICY RULE]` into a usable transfer route | OPEN |
| Establish $\mathsf{Authority}_D \Rightarrow \bigwedge_i C_i$ at its Finite Descent Verification/Layered Authority Framework home, or keep it a declared packet rule | Closes **D3b**; currently the only thing making a failed gate refuse the §0 authority object rather than solely this paper's certificate | OPEN |

Inherited conditionals tracked at home, not re-registered: Layered Authority Framework v1.3 Known Gate / Open Check #1 (Φ positive-definiteness); G1–G4 (Paper 020); organizational closure (Paper 023).

**Out of this pass's write boundary — reported, not fixed.** [index:index:FiniteAuthority.lean](omega_engine/research/_indexes/_master_index.yaml):18` carries the docstring "The eight gate fields named in Paper 027's finite descent stack". That is false of the paper's C1–C8 stack (see D3a); the structure's fields are the §3 packet vector. Recorded for the Lean owner.

F. Lean in this deposit
-----------------------

[FiniteAuthority](lean4/FiniteAuthority.lean) elaborates with Lean 4.35.0. The census axioms on the proved theorems are only `propext` and `Quot.sound`. There is no `sorry`. The names `PaperAF003.*` are not files in this deposit, so each of those names is `[NEGATIVE BOUNDARY]`.

| Theme | Lean theorem(s) in this deposit | Status |
|---|---|---|
| finite LGGR split | `lggr_has_global_split`, `two_point_lggr`, `three_point_not_lggr`. Pytest `test_lggr_quotient_obstruction_exhaustive_carrier_and_counterexample` calls `LGGRObstruction`. | `[PROVED]` (D1) |
| class-increase identity | `increase_formula`, `demo_increase`, `demo_refined`, `demo_formula`, `demo_split_verdicts`. Pytest `test_minimal_verdict_refinement_derivation` calls `compute_minimal_verdict_refinement`. | `[PROVED]` (D16). Not the coarsest refinement quantifier |
| halt-status separation | `halt_alone_not_authority`, `gates_without_witness_not_authority`, `gates_and_witness_authority`, `witness_mismatch_refuses`, `unhalted_is_proposal`. Pytest `test_halting_does_not_imply_authority_and_checklist_scoping` calls `evaluate_halted_trace`. | `[PROVED]` (D5). Not a Turing theorem |
| counterfeit-status separation | `residual_surface_counterfeit`, `residual_plain_refuses`, `zero_residual_no_gates`, `zero_residual_gates_checklist`, `zero_residual_witness_authority`, `unhalted_counterfeit_is_proposal`. Pytest `test_counterfeit_descent_detection_and_missing_evidence_safeguards` calls `detect_counterfeit_descent`. | `[PROVED]` (D6). Not $\mathsf{Authority}_D$ |
| quotient-modulo LGGR, gate-vector `Iff.rfl`, evaluator sovereignty, EPK lift lemmas | absent `PaperAF003` names | `[NEGATIVE BOUNDARY]` |

**Standing caveat.** `HaltStatus.authority` and `CounterfeitStatus.authority` are constructors of finite enumerations. They are not $\mathsf{Authority}_D$. The module contains no `IsAuth` and no descent packet. It discharges no Finite Descent Verification obligation.

<!-- claim-id-body-only-sync:begin -->

Body-only ID sync (packaging)
-----------------------------

**AuthorityEffect:** None. Packaging hygiene; no OPEN→PROVED.

| ID | Claim | Type | Status |
|---|---|---|---|
| Layered Authority Framework-T15 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | packaging |

<!-- claim-id-body-only-sync:end -->

## Named regression entry points

These checks exercise the bundled finite models; they do not close the ledger's OPEN or external obligations.

- `code/tests/test_finite_authority.py::test_lggr_quotient_obstruction_exhaustive_carrier_and_counterexample`
- `code/tests/test_finite_authority.py::test_minimal_verdict_refinement_derivation`

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_math_spine.json`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_math_spine.json`
- sha256: `44d211c9f260f754422ce474dc182a675a88ba3d1feb2a8c3e115e1bca244482`
- words: 1

```json
{"manuscript":"finite_authority_and_non_terminal_computation_monograph.md","occurrences":[{"ast_path":"/blocks/7/c/0","equation_key":"E0001","math_type":"DisplayMath"},{"ast_path":"/blocks/9/c/0","equation_key":"E0002","math_type":"DisplayMath"},{"ast_path":"/blocks/10/c/0","equation_key":"E0003","math_type":"DisplayMath"},{"ast_path":"/blocks/14/c/14/c/6","equation_key":"E0004","math_type":"InlineMath"},{"ast_path":"/blocks/14/c/113","equation_key":"E0004","math_type":"InlineMath"},{"ast_path":"/blocks/15/c/330","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/17/c/0","equation_key":"E0006","math_type":"DisplayMath"},{"ast_path":"/blocks/22/c/0","equation_key":"E0007","math_type":"DisplayMath"},{"ast_path":"/blocks/24/c/0","equation_key":"E0008","math_type":"DisplayMath"},{"ast_path":"/blocks/25/c/2","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/28/c/92","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/32/c/26","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/32/c/29","equation_key":"E0011","math_type":"InlineMath"},{"ast_path":"/blocks/33/c/4/0/3/0/1/1/4/0/c/0/c/8","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/33/c/4/0/3/1/1/1/4/0/c/0/c/10","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/33/c/4/0/3/1/1/2/4/0/c/16","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/33/c/4/0/3/1/1/2/4/0/c/29","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/34/c/0","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/37/c/4/0/3/0/1/1/4/0/c/8","equation_key":"E0013","math_type":"InlineMath"},{"ast_path":"/blocks/37/c/4/0/3/5/1/0/4/0/c/8","equation_key":"E0014","math_type":"InlineMath"},{"ast_path":"/blocks/43/c/0","equation_key":"E0015","math_type":"DisplayMath"},{"ast_path":"/blocks/48/c/1/3/0/c/59","equation_key":"E0016","math_type":"InlineMath"},{"ast_path":"/blocks/52/c/2","equation_key":"E0017","math_type":"InlineMath"},{"ast_path":"/blocks/52/c/14","equation_key":"E0018","math_type":"InlineMath"},{"ast_path":"/blocks/52/c/21","equation_key":"E0019","math_type":"InlineMath"},{"ast_path":"/blocks/53/c/0","equation_key":"E0020","math_type":"DisplayMath"},{"ast_path":"/blocks/54/c/2","equation_key":"E0021","math_type":"InlineMath"},{"ast_path":"/blocks/55/c/0","equation_key":"E0022","math_type":"DisplayMath"},{"ast_path":"/blocks/57/c/0","equation_key":"E0023","math_type":"DisplayMath"},{"ast_path":"/blocks/60/c/0","equation_key":"E0024","math_type":"DisplayMath"},{"ast_path":"/blocks/62/c/0","equation_key":"E0025","math_type":"DisplayMath"},{"ast_path":"/blocks/66/c/0","equation_key":"E0026","math_type":"DisplayMath"},{"ast_path":"/blocks/67/c/4/0/3/0/1/0/4/0/c/0","equation_key":"E0027","math_type":"InlineMath"},{"ast_path":"/blocks/67/c/4/0/3/1/1/0/4/0/c/0","equation_key":"E0028","math_type":"InlineMath"},{"ast_path":"/blocks/67/c/4/0/3/2/1/0/4/0/c/0","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/67/c/4/0/3/3/1/0/4/0/c/0","equation_key":"E0014","math_type":"InlineMath"},{"ast_path":"/blocks/67/c/4/0/3/4/1/0/4/0/c/0","equation_key":"E0029","math_type":"InlineMath"},{"ast_path":"/blocks/71/c/0","equation_key":"E0030","math_type":"DisplayMath"},{"ast_path":"/blocks/74/c/0","equation_key":"E0031","math_type":"DisplayMath"},{"ast_path":"/blocks/76/c/4/0/3/0/1/0/4/0/c/0","equation_key":"E0032","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/0/1/1/4/0/c/8","equation_key":"E0019","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/0/1/1/4/0/c/16","equation_key":"E0033","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/1/1/0/4/0/c/0","equation_key":"E0034","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/2/1/0/4/0/c/0","equation_key":"E0035","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/2/1/1/4/0/c/6","equation_key":"E0036","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/3/1/0/4/0/c/0","equation_key":"E0037","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/4/1/0/4/0/c/0","equation_key":"E0038","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/5/1/0/4/0/c/0","equation_key":"E0039","math_type":"InlineMath"},{"ast_path":"/blocks/76/c/4/0/3/6/1/0/4/0/c/0","equation_key":"E0040","math_type":"InlineMath"},{"ast_path":"/blocks/77/c/12","equation_key":"E0041","math_type":"InlineMath"},{"ast_path":"/blocks/77/c/39","equation_key":"E0042","math_type":"DisplayMath"},{"ast_path":"/blocks/77/c/55","equation_key":"E0043","math_type":"InlineMath"},{"ast_path":"/blocks/77/c/63","equation_key":"E0044","math_type":"InlineMath"},{"ast_path":"/blocks/77/c/82","equation_key":"E0045","math_type":"InlineMath"},{"ast_path":"/blocks/83/c/52","equation_key":"E0028","math_type":"InlineMath"},{"ast_path":"/blocks/83/c/58","equation_key":"E0046","math_type":"InlineMath"},{"ast_path":"/blocks/84/c/0","equation_key":"E0047","math_type":"DisplayMath"},{"ast_path":"/blocks/86/c/2","equation_key":"E0048","math_type":"InlineMath"},{"ast_path":"/blocks/86/c/24","equation_key":"E0049","math_type":"InlineMath"},{"ast_path":"/blocks/86/c/32","equation_key":"E0050","math_type":"InlineMath"},{"ast_path":"/blocks/87/c/0","equation_key":"E0051","math_type":"DisplayMath"},{"ast_path":"/blocks/88/c/18","equation_key":"E0052","math_type":"InlineMath"},{"ast_path":"/blocks/89/c/0","equation_key":"E0053","math_type":"DisplayMath"},{"ast_path":"/blocks/91/c/0","equation_key":"E0054","math_type":"DisplayMath"},{"ast_path":"/blocks/93/c/0","equation_key":"E0055","math_type":"DisplayMath"},{"ast_path":"/blocks/95/c/0","equation_key":"E0056","math_type":"DisplayMath"},{"ast_path":"/blocks/100/c/20","equation_key":"E0057","math_type":"InlineMath"},{"ast_path":"/blocks/100/c/36","equation_key":"E0058","math_type":"InlineMath"},{"ast_path":"/blocks/100/c/65","equation_key":"E0059","math_type":"InlineMath"},{"ast_path":"/blocks/100/c/71","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/101/c/4","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/101/c/16","equation_key":"E0057","math_type":"InlineMath"},{"ast_path":"/blocks/101/c/26","equation_key":"E0058","math_type":"InlineMath"},{"ast_path":"/blocks/101/c/42","equation_key":"E0062","math_type":"InlineMath"},{"ast_path":"/blocks/101/c/46","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/101/c/50","equation_key":"E0063","math_type":"DisplayMath"},{"ast_path":"/blocks/102/c/8","equation_key":"E0064","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/19","equation_key":"E0065","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/24","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/36","equation_key":"E0066","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/41","equation_key":"E0064","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/63","equation_key":"E0067","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/67","equation_key":"E0068","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/71","equation_key":"E0060","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/77","equation_key":"E0069","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/82","equation_key":"E0070","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/111","equation_key":"E0071","math_type":"DisplayMath"},{"ast_path":"/blocks/102/c/135","equation_key":"E0072","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/141","equation_key":"E0073","math_type":"InlineMath"},{"ast_path":"/blocks/102/c/145","equation_key":"E0074","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/6","equation_key":"E0075","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/11","equation_key":"E0073","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/27","equation_key":"E0062","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/31","equation_key":"E0059","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/36","equation_key":"E0076","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/45","equation_key":"E0077","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/59","equation_key":"E0067","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/71","equation_key":"E0061","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/77","equation_key":"E0078","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/81","equation_key":"E0079","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/86","equation_key":"E0080","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/91","equation_key":"E0070","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/100","equation_key":"E0062","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/118","equation_key":"E0081","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/125","equation_key":"E0082","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/133","equation_key":"E0062","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/151","equation_key":"E0083","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/168","equation_key":"E0084","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/177","equation_key":"E0081","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/180","equation_key":"E0085","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/185","equation_key":"E0086","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/189","equation_key":"E0087","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/196","equation_key":"E0088","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/213","equation_key":"E0089","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/220","equation_key":"E0090","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/224","equation_key":"E0091","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/232","equation_key":"E0092","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/236","equation_key":"E0093","math_type":"InlineMath"},{"ast_path":"/blocks/103/c/239","equation_key":"E0094","math_type":"InlineMath"},{"ast_path":"/blocks/111/c/8","equation_key":"E0095","math_type":"InlineMath"},{"ast_path":"/blocks/111/c/14","equation_key":"E0019","math_type":"InlineMath"},{"ast_path":"/blocks/111/c/31","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/112/c/0","equation_key":"E0096","math_type":"DisplayMath"},{"ast_path":"/blocks/116/c/0","equation_key":"E0097","math_type":"DisplayMath"},{"ast_path":"/blocks/117/c/60","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/117/c/64","equation_key":"E0011","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/0/0/c/2","equation_key":"E0098","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/0/0/c/23","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/1/0/c/2","equation_key":"E0099","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/1/0/c/8","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/1/0/c/36","equation_key":"E0100","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/1/0/c/40","equation_key":"E0101","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/1/0/c/50","equation_key":"E0102","math_type":"InlineMath"},{"ast_path":"/blocks/118/c/1/0/c/101","equation_key":"E0103","math_type":"InlineMath"},{"ast_path":"/blocks/119/c/0/c/38","equation_key":"E0104","math_type":"InlineMath"},{"ast_path":"/blocks/119/c/0/c/42","equation_key":"E0105","math_type":"InlineMath"},{"ast_path":"/blocks/119/c/0/c/77","equation_key":"E0100","math_type":"InlineMath"},{"ast_path":"/blocks/119/c/0/c/82","equation_key":"E0102","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/4","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/12","equation_key":"E0019","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/16/c/1/2","equation_key":"E0106","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/19","equation_key":"E0027","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/49","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/58","equation_key":"E0107","math_type":"InlineMath"},{"ast_path":"/blocks/122/c/109","equation_key":"E0014","math_type":"InlineMath"},{"ast_path":"/blocks/123/c/22","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/123/c/28","equation_key":"E0108","math_type":"InlineMath"},{"ast_path":"/blocks/123/c/31","equation_key":"E0109","math_type":"InlineMath"},{"ast_path":"/blocks/123/c/50","equation_key":"E0110","math_type":"InlineMath"},{"ast_path":"/blocks/123/c/54","equation_key":"E0111","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/20","equation_key":"E0112","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/22","equation_key":"E0113","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/26","equation_key":"E0114","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/31","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/34","equation_key":"E0115","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/46","equation_key":"E0116","math_type":"InlineMath"},{"ast_path":"/blocks/124/c/61","equation_key":"E0016","math_type":"InlineMath"},{"ast_path":"/blocks/125/c/30","equation_key":"E0117","math_type":"InlineMath"},{"ast_path":"/blocks/125/c/45","equation_key":"E0118","math_type":"InlineMath"},{"ast_path":"/blocks/125/c/62","equation_key":"E0119","math_type":"InlineMath"},{"ast_path":"/blocks/125/c/71","equation_key":"E0120","math_type":"InlineMath"},{"ast_path":"/blocks/125/c/80","equation_key":"E0121","math_type":"InlineMath"},{"ast_path":"/blocks/125/c/89","equation_key":"E0122","math_type":"InlineMath"},{"ast_path":"/blocks/126/c/59","equation_key":"E0123","math_type":"InlineMath"},{"ast_path":"/blocks/126/c/91","equation_key":"E0119","math_type":"InlineMath"},{"ast_path":"/blocks/126/c/175","equation_key":"E0124","math_type":"InlineMath"},{"ast_path":"/blocks/126/c/187","equation_key":"E0125","math_type":"InlineMath"},{"ast_path":"/blocks/129/c/0","equation_key":"E0126","math_type":"DisplayMath"},{"ast_path":"/blocks/131/c/0","equation_key":"E0127","math_type":"DisplayMath"},{"ast_path":"/blocks/134/c/4","equation_key":"E0128","math_type":"InlineMath"},{"ast_path":"/blocks/134/c/47","equation_key":"E0028","math_type":"InlineMath"},{"ast_path":"/blocks/134/c/52","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/134/c/57","equation_key":"E0014","math_type":"InlineMath"},{"ast_path":"/blocks/135/c/0","equation_key":"E0129","math_type":"DisplayMath"},{"ast_path":"/blocks/137/c/0","equation_key":"E0130","math_type":"DisplayMath"},{"ast_path":"/blocks/144/c/0","equation_key":"E0131","math_type":"DisplayMath"},{"ast_path":"/blocks/145/c/42","equation_key":"E0132","math_type":"InlineMath"},{"ast_path":"/blocks/147/c/0","equation_key":"E0133","math_type":"DisplayMath"},{"ast_path":"/blocks/148/c/8","equation_key":"E0134","math_type":"InlineMath"},{"ast_path":"/blocks/149/c/0","equation_key":"E0135","math_type":"DisplayMath"},{"ast_path":"/blocks/150/c/6","equation_key":"E0013","math_type":"InlineMath"},{"ast_path":"/blocks/150/c/16","equation_key":"E0136","math_type":"InlineMath"},{"ast_path":"/blocks/151/c/2","equation_key":"E0013","math_type":"InlineMath"},{"ast_path":"/blocks/152/c/0","equation_key":"E0137","math_type":"DisplayMath"},{"ast_path":"/blocks/156/c/0","equation_key":"E0138","math_type":"DisplayMath"},{"ast_path":"/blocks/160/c/0","equation_key":"E0139","math_type":"DisplayMath"},{"ast_path":"/blocks/164/c/0","equation_key":"E0140","math_type":"DisplayMath"},{"ast_path":"/blocks/167/c/0","equation_key":"E0141","math_type":"DisplayMath"},{"ast_path":"/blocks/170/c/0","equation_key":"E0142","math_type":"DisplayMath"},{"ast_path":"/blocks/172/c/1/0/0/c/18","equation_key":"E0143","math_type":"InlineMath"},{"ast_path":"/blocks/172/c/1/1/0/c/0","equation_key":"E0143","math_type":"InlineMath"},{"ast_path":"/blocks/174/c/0","equation_key":"E0144","math_type":"DisplayMath"},{"ast_path":"/blocks/176/c/0","equation_key":"E0145","math_type":"DisplayMath"},{"ast_path":"/blocks/178/c/0","equation_key":"E0146","math_type":"DisplayMath"},{"ast_path":"/blocks/180/c/0","equation_key":"E0147","math_type":"DisplayMath"},{"ast_path":"/blocks/184/c/2","equation_key":"E0148","math_type":"InlineMath"},{"ast_path":"/blocks/185/c/0","equation_key":"E0149","math_type":"DisplayMath"},{"ast_path":"/blocks/186/c/4","equation_key":"E0150","math_type":"InlineMath"},{"ast_path":"/blocks/187/c/10","equation_key":"E0151","math_type":"InlineMath"},{"ast_path":"/blocks/187/c/17","equation_key":"E0152","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/16","equation_key":"E0021","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/21","equation_key":"E0150","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/49","equation_key":"E0128","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/119","equation_key":"E0153","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/132","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/154","equation_key":"E0150","math_type":"InlineMath"},{"ast_path":"/blocks/188/c/162","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/191/c/0","equation_key":"E0154","math_type":"DisplayMath"},{"ast_path":"/blocks/198/c/14","equation_key":"E0155","math_type":"InlineMath"},{"ast_path":"/blocks/198/c/47","equation_key":"E0155","math_type":"InlineMath"},{"ast_path":"/blocks/200/c/0","equation_key":"E0156","math_type":"DisplayMath"},{"ast_path":"/blocks/203/c/0","equation_key":"E0157","math_type":"DisplayMath"},{"ast_path":"/blocks/204/c/76","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/209/c/78","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/212/c/0","equation_key":"E0158","math_type":"DisplayMath"},{"ast_path":"/blocks/214/c/31","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/214/c/54","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/214/c/84","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/214/c/107","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/216/c/56","equation_key":"E0159","math_type":"InlineMath"},{"ast_path":"/blocks/216/c/72","equation_key":"E0160","math_type":"InlineMath"},{"ast_path":"/blocks/217/c/0","equation_key":"E0161","math_type":"DisplayMath"},{"ast_path":"/blocks/221/c/0","equation_key":"E0162","math_type":"DisplayMath"},{"ast_path":"/blocks/227/c/0","equation_key":"E0163","math_type":"DisplayMath"},{"ast_path":"/blocks/236/c/32","equation_key":"E0164","math_type":"InlineMath"},{"ast_path":"/blocks/239/c/0","equation_key":"E0165","math_type":"DisplayMath"},{"ast_path":"/blocks/253/c/0","equation_key":"E0166","math_type":"DisplayMath"},{"ast_path":"/blocks/254/c/2","equation_key":"E0167","math_type":"InlineMath"},{"ast_path":"/blocks/254/c/6","equation_key":"E0168","math_type":"InlineMath"},{"ast_path":"/blocks/267/c/0","equation_key":"E0169","math_type":"DisplayMath"},{"ast_path":"/blocks/272/c/0","equation_key":"E0170","math_type":"DisplayMath"},{"ast_path":"/blocks/273/c/0","equation_key":"E0171","math_type":"DisplayMath"},{"ast_path":"/blocks/274/c/0","equation_key":"E0172","math_type":"DisplayMath"},{"ast_path":"/blocks/277/c/40","equation_key":"E0173","math_type":"InlineMath"},{"ast_path":"/blocks/277/c/48","equation_key":"E0050","math_type":"InlineMath"},{"ast_path":"/blocks/277/c/76","equation_key":"E0174","math_type":"InlineMath"},{"ast_path":"/blocks/277/c/81","equation_key":"E0175","math_type":"InlineMath"},{"ast_path":"/blocks/277/c/88","equation_key":"E0176","math_type":"InlineMath"},{"ast_path":"/blocks/278/c/14","equation_key":"E0177","math_type":"InlineMath"},{"ast_path":"/blocks/278/c/16","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/278/c/22","equation_key":"E0004","math_type":"InlineMath"},{"ast_path":"/blocks/278/c/52","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/279/c/18","equation_key":"E0178","math_type":"InlineMath"},{"ast_path":"/blocks/280/c/61","equation_key":"E0004","math_type":"InlineMath"},{"ast_path":"/blocks/280/c/78","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/281/c/89","equation_key":"E0009","math_type":"InlineMath"},{"ast_path":"/blocks/281/c/99","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/281/c/112","equation_key":"E0012","math_type":"InlineMath"},{"ast_path":"/blocks/282/c/91","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/283/c/56","equation_key":"E0179","math_type":"InlineMath"},{"ast_path":"/blocks/286/c/84","equation_key":"E0180","math_type":"InlineMath"},{"ast_path":"/blocks/286/c/159","equation_key":"E0013","math_type":"InlineMath"},{"ast_path":"/blocks/287/c/74","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/288/c/112/c/0","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/303/c/0","equation_key":"E0181","math_type":"DisplayMath"},{"ast_path":"/blocks/306/c/4/0/3/0/1/1/4/0/c/12","equation_key":"E0182","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/0/1/2/4/0/c/18","equation_key":"E0004","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/1/1/1/4/0/c/0","equation_key":"E0183","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/2/1/2/4/0/c/40","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/3/1/1/4/0/c/2","equation_key":"E0040","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/5/1/1/4/0/c/0","equation_key":"E0184","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/5/1/2/4/0/c/30","equation_key":"E0185","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/5/1/2/4/0/c/38","equation_key":"E0186","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/6/1/1/4/0/c/10","equation_key":"E0164","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/8/1/1/4/0/c/6","equation_key":"E0013","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/8/1/1/4/0/c/9","equation_key":"E0187","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/9/1/1/4/0/c/0","equation_key":"E0188","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/10/1/2/4/0/c/23","equation_key":"E0010","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/11/1/1/4/0/c/6","equation_key":"E0189","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/11/1/2/4/0/c/17","equation_key":"E0005","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/13/1/1/4/0/c/0","equation_key":"E0190","math_type":"InlineMath"},{"ast_path":"/blocks/306/c/4/0/3/14/1/1/4/0/c/2","equation_key":"E0191","math_type":"InlineMath"}],"paper_id":"44da2d7a-9f04-4abc-b183-3491a0745fd7","schema":"omega.math-spine.v1","truth_status":"not_assessed_by_conversion"}

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_math_spine.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_math_spine.md`
- sha256: `2e2ddab64ca0b6d487cab39e09658aec7b563c8648ae189ac4c3994c11a84bcd`
- words: 1888

```markdown
# Canonical math spine

Finite Authority and Non-Terminal Computation

Each entry is an expression, not a standalone truth assertion. Domains, assumptions, and quantified statements belong to its linked manuscript context and claim ledger. The build requires every occurrence to agree with this spine before conversion. Equation IDs persist when an entry is edited; content hashes and edition bindings change.

Formalization status: not inferred from LaTeX. Existing Lean results cover only the statements identified in the manuscript and claim ledger. No generated proof is asserted.

## E0001 {#f19e767f-217f-585c-944e-b947bccc7ecd}

$$
\boxed{
\text{Fluency proposes. Descent authorizes.}
}
$$

## E0002 {#e7a10f3d-1011-5011-b792-321c4f1a08c5}

$$
\boxed{
\text{Reasoning authority is not generated. It is terminalized.}
}
$$

## E0003 {#a87a5c13-1ce6-5c57-822b-312e2a046188}

$$
\boxed{
\text{General symbol manipulation is not autonomous authority.}
}
$$

## E0004 {#a87e4e64-24c7-5083-ae5d-e33a7f2a71ab}

$$
\mathsf{IsAuth}
$$

## E0005 {#90006f9a-037d-5eba-b645-75255d6fe87c}

$$
\Phi
$$

## E0006 {#b27552ec-e28b-5a45-9e5b-b7b884b4be79}

$$
\boxed{
\text{Difference}\to\text{Repair}\to\text{Quotient}\to\text{Closure}\to\text{Authority}.
}
$$

## E0007 {#5925ed3e-12e3-5ddd-a711-997c1e64b14c}

$$
\boxed{
\mathsf{Authority}_S(x)
:=
\Sigma(t:\mathbb T_S)
\bigl(
\Pi_S^\sharp(x)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_S(t)
\bigr).
}
$$

## E0008 {#19a7b060-6791-5806-a956-6bf6ee841a6b}

$$
\mathsf{Authority}_D(x,a)
:=
\Sigma(t:\mathbb T_D)
\bigl(
\Pi_D^\sharp(x,a)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_D(t)
\bigr).
$$

## E0009 {#206e3276-2a2b-5d9c-8aee-3c6c5696925e}

$$
D
$$

## E0010 {#d21e8caf-bd1b-5508-9753-6ebedf690f86}

$$
\mathsf{Authority}_D
$$

## E0011 {#06acead5-f6d2-519e-9069-6aa6e74e76e3}

$$
\mathsf{CertifiedAuthority}_D
$$

## E0012 {#dadb7e82-1662-5983-8ad9-2850bbd964c7}

$$
V
$$

## E0013 {#e72407fe-cda0-56f8-8c24-f4ea77c29d07}

$$
\chi
$$

## E0014 {#08f09a86-855b-5b5b-aaee-7f18de889515}

$$
\tau
$$

## E0015 {#967cfc95-7e2d-53cb-a91e-d784f30f0931}

$$
\boxed{
\begin{gathered}\text{A generated claim is not authority until it survives finite descent}\\
\text{through a declared evaluator.}\end{gathered}
}
$$

## E0016 {#ae124f67-43a1-523e-925b-f060ba2acf36}

$$
P_\theta \circ P_\theta
$$

## E0017 {#d9dcb158-7223-5a62-9c26-378aae82368d}

$$
M
$$

## E0018 {#2d2c5be3-255a-5252-a736-c438d8fd34f1}

$$
\theta
$$

## E0019 {#dbbcc4c3-e691-5229-99eb-13c121f3a0ee}

$$
x
$$

## E0020 {#d9e816c9-6127-5835-8d37-b92433323a1a}

$$
P_\theta(\gamma\mid x),
$$

## E0021 {#c5f2f2c0-40a0-5902-a7ec-716c0401c241}

$$
\gamma
$$

## E0022 {#e5e1aaff-b156-5e59-b738-cb0a4a666e53}

$$
a=\operatorname{extract}(\gamma).
$$

## E0023 {#9428fed3-d78c-5f01-bdca-f15e128365b4}

$$
\boxed{
P_\theta(\gamma\mid x)>0
\not\Rightarrow
\mathsf{Authority}_D(x,a).
}
$$

## E0024 {#13548804-392c-5b69-84fb-2e82ffa5decc}

$$
\boxed{
\begin{gathered}\text{Does the halted output carry terminal evidence under a declared}\\
\text{authority packet?}\end{gathered}
}
$$

## E0025 {#b1fb6408-72d5-5b37-bec2-5efcf28960ec}

$$
\boxed{
\mathsf{Turing\ Halting}
\not\Rightarrow
\mathsf{Authority}.
}
$$

## E0026 {#ae160f71-5e96-561c-90da-a59a7a9cc678}

$$
D=(K,E,V,\tau,\Lambda).
$$

## E0027 {#c978a4a7-5e4b-5fec-b818-f135306dc964}

$$
K
$$

## E0028 {#5770bc08-7f00-57d5-8f78-4e893a75ee39}

$$
E
$$

## E0029 {#59e9f671-6d5c-596a-b214-c77fe6615a5b}

$$
\Lambda
$$

## E0030 {#ce54da12-8968-530e-8bea-0b7890412905}

$$
\boxed{
\begin{gathered}\text{A proposal is not an authority. To bridge the gap, one must supply the}\\
\text{packet.}\end{gathered}
}
$$

## E0031 {#2d0117a5-751a-5693-bc66-9736001deda1}

$$
\boxed{
Z_\theta^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
e^{-\lambda C[\gamma]-\mu R[\gamma]}.
}
$$

## E0032 {#06d94013-b40f-5296-9968-5b97b9c55774}

$$
\Gamma_{x\to y}
$$

## E0033 {#68bfb4a1-5d98-5f2f-9214-cea350abfd51}

$$
y
$$

## E0034 {#2b534540-3729-5d0e-a5ea-045571602623}

$$
P_\theta(\gamma\mid x)
$$

## E0035 {#381f2266-e081-57fd-9215-941f67ef16f6}

$$
E(\gamma)
$$

## E0036 {#78d6871c-8cf1-5345-8f28-43b407bf2d9b}

$$
0/1
$$

## E0037 {#3b23abee-89a0-5605-88c4-fb95f41f9905}

$$
C[\gamma]
$$

## E0038 {#4ff858ac-8f43-54c6-88f7-f8b944f55a1b}

$$
R[\gamma]
$$

## E0039 {#c46ff6d8-56e4-5167-8cbe-36ca44333cf7}

$$
\lambda,\mu\ge0
$$

## E0040 {#b79283c0-699e-5c26-a369-625d8f5ff75b}

$$
Z_\theta^{\lambda,\mu}
$$

## E0041 {#91c18e31-83a4-541d-83b7-18d019eb9ec6}

$$
\mathbb{Q}
$$

## E0042 {#9ee76a9f-497a-5792-bc13-118d3c4fc735}

$$
Z_{\theta,\text{rat}}^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
\frac{1}{1 + \lambda C[\gamma] + \mu R[\gamma]}.
$$

## E0043 {#681018c9-3a9f-501a-9b1e-740383c6547f}

$$
C
$$

## E0044 {#3c9b5b11-1272-5d09-9d28-92146091bf80}

$$
R
$$

## E0045 {#0f2aa8f4-f4ce-5fa9-ab9b-259d619dc5f4}

$$
C, R \to \infty
$$

## E0046 {#3022c307-20c3-50c3-b3b9-ca358c4d62f1}

$$
Z_\theta
$$

## E0047 {#de4de00f-88d3-5d20-9317-d24331517d34}

$$
\boxed{
\begin{gathered}\text{High accepted proposal mass under a bad evaluator is still bad}\\
\text{authority.}\end{gathered}
}
$$

## E0048 {#3bcc8012-f576-593f-8875-9ea3e2e6624b}

$$
P
$$

## E0049 {#2bdbd508-f228-5c66-ace4-b6df9ed0a891}

$$
x\sim_P y
$$

## E0050 {#32bb1506-703b-5aa0-b5c9-a7c5946af834}

$$
Q_P
$$

## E0051 {#36483d00-0cb3-5ea5-ab04-f07bfb657f07}

$$
L:X\to\mathcal L,\qquad G:X\to\mathcal G
$$

## E0052 {#2292129d-c119-5a1e-be4d-d9bed58df224}

$$
L
$$

## E0053 {#da0bf14a-3ad8-54b0-9201-4ac327baab4b}

$$
x\sim_P y,\qquad G(x)\ne G(y),
$$

## E0054 {#45b39694-e044-5a66-9a9b-0961df0f8f3a}

$$
\exists \bar L:Q_P\to\mathcal L,\quad
\bar L([z])=L(z),
$$

## E0055 {#f3a329de-45c8-5f67-b4c0-e8198f352b72}

$$
\neg\exists H:Q_P\to\mathcal L\times\mathcal G,\quad
H([z])=(L(z),G(z)).
$$

## E0056 {#36b6d09d-81cf-52da-b8fa-cf510f1440e9}

$$
\boxed{
\text{Local Green } \ne \text{ Global Red}.
}
$$

## E0057 {#e97e1694-c9ab-5fa8-82c5-176e05f5175c}

$$
q: X \twoheadrightarrow Q
$$

## E0058 {#fc4f4660-89fd-55e1-b2c5-69c5c3342f80}

$$
G: X \to Y
$$

## E0059 {#392f0a56-0d8b-5d1c-9723-d014c11d6e9b}

$$
Q
$$

## E0060 {#8017655a-eb6b-5559-9d06-c44771369ac9}

$$
G
$$

## E0061 {#0845a56f-2c18-5d2e-ad81-278dc5b0ca8a}

$$
X
$$

## E0062 {#a82788bd-dc00-5a66-8b80-1aa8a0a9e77f}

$$
\sim_*
$$

## E0063 {#0534ed4e-06bc-5f9d-90c4-7fc35f5637c4}

$$
x \sim_* y \iff q(x) = q(y) \land G(x) = G(y).
$$

## E0064 {#fb01eab9-14b7-5de1-97ab-58f87a0360b0}

$$
X / {\sim_*}
$$

## E0065 {#945e6f02-5666-5ee1-b633-f2a3747e1ff5}

$$
x \sim_* y \implies q(x) = q(y)
$$

## E0066 {#9f1e0bf8-a13c-51e5-a8a3-ba22c226898c}

$$
G_* : X / {\sim_*} \to Y
$$

## E0067 {#3266fb22-ce77-5e6d-bfdd-f14579adab78}

$$
\sim'
$$

## E0068 {#72e74572-3c95-546f-9a5b-66a57f3fcf6a}

$$
q
$$

## E0069 {#3f591431-7e5b-52d7-b3a5-6d893b22f4a8}

$$
X / {\sim'}
$$

## E0070 {#72ad3899-0287-547a-99f1-e8c91766a0b6}

$$
\sim' \subseteq \sim_*
$$

## E0071 {#fd2f3cee-6ef6-5428-ab2c-f5c98d607322}

$$
|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1).
$$

## E0072 {#eb8b4890-5d55-572c-b2b3-9d6b0afe5ece}

$$
(x, y) \in q^{-1}(u)
$$

## E0073 {#34ee42d9-4296-55e9-969f-37a8c49ff548}

$$
q(x) = q(y)
$$

## E0074 {#8233037d-fd10-5937-8763-a2cc9002d71a}

$$
G(x) \neq G(y)
$$

## E0075 {#a65ef76b-d1fa-5d17-9c2d-7d14e459fab6}

$$
x \sim_* y
$$

## E0076 {#b7920fd9-507f-57ed-9691-40389443d4fe}

$$
x \sim_* y \implies G(x) = G(y)
$$

## E0077 {#6f9641f6-b1fc-5f8e-aefd-6f94372a7270}

$$
G_*([x]_{\sim_*}) := G(x)
$$

## E0078 {#7dfe192b-c3b8-58df-9b7b-6dc9657787d1}

$$
x \sim' y \implies q(x) = q(y)
$$

## E0079 {#4e1fd76b-3cbf-5937-8bd3-1e10edb8da85}

$$
x \sim' y \implies G(x) = G(y)
$$

## E0080 {#011912ff-bf5a-5a2d-a0be-0f531bd778e2}

$$
x \sim' y \implies (q(x) = q(y) \land G(x) = G(y)) \implies x \sim_* y
$$

## E0081 {#f1305c6d-3f29-5e38-8857-d3abda85bef6}

$$
u \in Q
$$

## E0082 {#44438027-0001-55f7-9529-de20a7636f53}

$$
q^{-1}(u) \subseteq X
$$

## E0083 {#f82b3184-ef60-5c60-ab96-b6b7b4b6b5dc}

$$
G(q^{-1}(u))
$$

## E0084 {#b0f93d3f-cebd-58e7-9da0-eb5a8c67e76b}

$$
|G(q^{-1}(u))|
$$

## E0085 {#c4ccdccf-0caa-56bf-b65f-d853f307cf24}

$$
|X / {\sim_*}| = \sum_{u \in Q} |G(q^{-1}(u))|
$$

## E0086 {#2ab127c1-12a2-5d61-9fa0-1bc18ec51afe}

$$
|Q| = \sum_{u \in Q} 1
$$

## E0087 {#5e1544f7-3a26-5157-b709-f894785d5286}

$$
|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1)
$$

## E0088 {#eb9b2793-5cd9-5843-8d01-326337126571}

$$
|G(q^{-1}(u))| > 1
$$

## E0089 {#c0f9d9bd-ebae-5fae-9335-47facd2b9145}

$$
v_a \neq v_b \in G(q^{-1}(u))
$$

## E0090 {#6bd061bf-28ff-5db6-b00a-59f0b93b8eae}

$$
x \in q^{-1}(u) \cap G^{-1}(v_a)
$$

## E0091 {#59574953-73d2-54c8-8507-9a061a999e14}

$$
y \in q^{-1}(u) \cap G^{-1}(v_b)
$$

## E0092 {#827c8af3-9780-54cc-a89a-0b3b22622a57}

$$
q(x) = q(y) = u
$$

## E0093 {#744b267d-3b4e-515d-b6f1-72eeb2e0aa9c}

$$
G(x) = v_a \neq v_b = G(y)
$$

## E0094 {#3f21054d-c9c2-5afa-bc59-5c442edee5b8}

$$
\square
$$

## E0095 {#db29657b-76ed-5b32-95f8-bde3f40f3755}

$$
a
$$

## E0096 {#d1101e1d-844b-5ba3-a871-574d395d797e}

$$
\boxed{
\mathsf{CertifiedAuthority}_D(x,a)
\iff
\bigwedge_{i=1}^{8} C_i.
}
$$

## E0097 {#a4b8c477-b484-57a5-a11e-5d482a4d863f}

$$
\exists i\in\{1,\dots,8\}:\neg C_i
\Rightarrow
\neg\mathsf{CertifiedAuthority}_D(x,a).
$$

## E0098 {#5526141f-e1d1-58fa-a219-d8e0d24f0fa9}

$$
\mathsf{Authority}_D(x,a)\Rightarrow\bigwedge_{i=1}^{8}C_i
$$

## E0099 {#782ffbd2-eb11-587b-a940-59df7f54a223}

$$
\bigwedge_{i=1}^{8}C_i\Rightarrow\mathsf{Authority}_D(x,a)
$$

## E0100 {#89a842ad-4860-54ca-b96b-8d981db10333}

$$
t
$$

## E0101 {#940fb5d6-10c5-5608-89d8-3fa84d4ba6fa}

$$
\Pi_D^\sharp(x,a)=\mathsf{inl}(t)
$$

## E0102 {#c123dd77-ef68-5c39-b177-9bf526f3558a}

$$
\mathsf{IsAuth}_D(t)
$$

## E0103 {#4dff1ec9-39f9-53b5-8db1-c7b4bf5ffdea}

$$
\mathsf{CertifiedAuthority}
$$

## E0104 {#8a76a56e-5a0f-5cf4-a9dc-4313d6163f46}

$$
\bigwedge_i C_i
$$

## E0105 {#3613b1bd-eb2d-54aa-a584-31138e413446}

$$
\mathsf{Authority}_D(x,a)
$$

## E0106 {#e8b50a65-e3b5-51f2-9634-37965e06acc6}

$$
17 \times 23
$$

## E0107 {#a7b74468-f4bc-5213-ba8a-09d1566f4673}

$$
17 \times 23 = 391
$$

## E0108 {#e9759b02-c286-5eff-8cf9-b07bdb46e883}

$$
\mathcal F_x = \{391\}
$$

## E0109 {#bd554520-68bd-520b-9840-7f61cf99e7ee}

$$
|\mathcal F_x| = 1
$$

## E0110 {#912f8ff5-d957-5d0c-acaa-944b87f0902b}

$$
(C_1,\dots,C_8) = (1,1,1,1,1,1,1,1)
$$

## E0111 {#087ed138-be70-59c0-a0a6-4284785975ce}

$$
\mathsf{CertifiedAuthority}_D(x, 391)
$$

## E0112 {#362166ab-7374-50d2-b59b-f48c8ce5bd10}

$$
C_1
$$

## E0113 {#dc5282ec-f36b-5d6b-8c72-d0feb0751a36}

$$
C_3
$$

## E0114 {#26b3a596-9f95-5dd2-8898-97ab0e940e5c}

$$
C_4
$$

## E0115 {#2efab072-e4d5-50d2-96da-6129fba404c9}

$$
17 \times 23 = 391 \neq 397
$$

## E0116 {#2e9f1ab3-215f-5eaf-8b97-d916e4191eca}

$$
(1,1,1,0,-,-,-,-)
$$

## E0117 {#66a414e3-c6cf-50b7-b8d5-a3376f31d13e}

$$
p = 0.3
$$

## E0118 {#c7a2c9dd-bbdd-5412-8ad6-51531eed0e61}

$$
(n{+}1)
$$

## E0119 {#fea04741-0fb2-57ce-ad47-7f3c3952defe}

$$
(1-p)^n p
$$

## E0120 {#a296e83c-cd03-519c-a528-c7b47a79c2cc}

$$
0.3
$$

## E0121 {#ebaeb1cd-d8d3-5811-994e-eea2dea99f77}

$$
\approx 0.103
$$

## E0122 {#a5135f16-07b0-5742-846d-55678befb241}

$$
\approx 0.012
$$

## E0123 {#f750fc7a-9339-51f6-a05f-b2a414411e1e}

$$
p
$$

## E0124 {#ef9ca171-854f-5f9d-a773-c28c4069f1bd}

$$
\Pr[\,\cdot\,]\to 1
$$

## E0125 {#42f4dac3-0d05-5686-8153-a8720c816a9b}

$$
\epsilon_T,\epsilon_G
$$

## E0126 {#dca3e2c4-1352-5170-9c01-f469e039ab99}

$$
\gamma_2\sim P_\theta(\cdot\mid x,\gamma_1).
$$

## E0127 {#46acf89e-4454-5620-a08b-8b9923561252}

$$
\boxed{
\text{Self-critique is }P_\theta\circ P_\theta.\text{ It does not escape the proposal type.}
}
$$

## E0128 {#5c015b76-58b9-5251-9948-ff0951acff4a}

$$
P_\theta
$$

## E0129 {#69f24afe-ceb5-582d-9dd9-dc6e98d65c98}

$$
\boxed{
\text{Scaling moves proposal mass. It does not create authority.}
}
$$

## E0130 {#0ed3d1ed-502e-5305-abf7-ad1554ca4125}

$$
\Pr_{\gamma\sim P_{\theta_n}(\cdot\mid x)}
[V(\operatorname{extract}(\gamma))=\mathsf{Accept}]
\to 1,
$$

## E0131 {#97bb8c40-d48f-5e17-8062-b9c5088fe708}

$$
D_B=(X_B,E_B,V_B,\tau_B,\Lambda_B).
$$

## E0132 {#1c705d32-f675-5111-a706-51f4ffcb33be}

$$
D_T
$$

## E0133 {#72aaaa26-ee38-5079-a4e7-75c6226a21dc}

$$
\chi:D_B\to D_T
$$

## E0134 {#1e9199ef-0809-5bfb-8ffd-fa58390ca24d}

$$
\delta(\chi)
$$

## E0135 {#25545c9c-f93b-5981-8046-db49b71e710e}

$$
s_T(\theta)\ge s_B(\theta)-\delta(\chi).
$$

## E0136 {#e6671260-b897-57de-bedd-1712b79357c1}

$$
\delta
$$

## E0137 {#da07845b-9962-55e9-b27e-dafc1e880198}

$$
\boxed{
\begin{gathered}\text{A benchmark score is packet-local. Transfer without a declared}\\
\text{transport map is counterfeit authority.}\end{gathered}
}
$$

## E0138 {#0cfdc5b3-2f7a-5ba1-aea5-216c8a2ce705}

$$
P_\theta(\gamma\mid x)\to P_\theta(\gamma\mid x,p).
$$

## E0139 {#90313e25-ae40-5a84-a1af-9f9a4e7ecfd2}

$$
\Gamma\to\Gamma_{\mathrm{tool}}.
$$

## E0140 {#ee083b75-5b12-5d53-ab6f-560accfb5872}

$$
\boxed{
\begin{gathered}\text{Retry is justified only when it is information-bearing or}\\
\text{packet-changing.}\end{gathered}
}
$$

## E0141 {#2023b725-fd0f-5b7a-bc93-3937343c40d9}

$$
E_A(\gamma_A)=1,\quad E_B(\gamma_B)=1
\not\Rightarrow
E_G(\gamma_B\star\gamma_A)=1.
$$

## E0142 {#03526742-455b-5282-a369-0bdcda35f9a9}

$$
b=\pi(\gamma_A)
$$

## E0143 {#12d70f13-8553-503c-80f6-32ffeecabdcb}

$$
b
$$

## E0144 {#c3d77635-9c1d-5392-9806-107a8ff7c93d}

$$
\Delta_E(\gamma) = E_G(\gamma_B\star\gamma_A) - E_A(\gamma_A)E_B(\gamma_B).
$$

## E0145 {#7fb3846d-8cf7-55e3-956d-b47dcbb6b0ce}

$$
E_A=1,\quad E_B=1,\quad E_G=0,
$$

## E0146 {#37e7ea6e-0efc-5cd5-bc5b-962db8728097}

$$
\Delta_E=-1.
$$

## E0147 {#07fd68e9-f2df-57bb-95d9-da9316e819f3}

$$
\boxed{
\text{Local green is not global authority unless the projections glue.}
}
$$

## E0148 {#1fe96692-de7b-557b-988e-b4f28dd20347}

$$
A_x
$$

## E0149 {#908abc61-8098-5d66-8f2b-bff7a85a50f8}

$$
A_x = \{ \operatorname{canon}(\operatorname{extract}(\gamma)) : V(\operatorname{canon}(\operatorname{extract}(\gamma))) = \mathsf{Accept} \}.
$$

## E0150 {#5fd54d26-9c3e-5603-bd89-938edb365e6b}

$$
|A_x| = 1
$$

## E0151 {#182caf63-fb1f-50ff-bd41-b35aae1a3b58}

$$
a \in A_x
$$

## E0152 {#0fed906e-1a80-5e47-9c09-30ad4467216d}

$$
\mathcal F_x(a)
$$

## E0153 {#de907158-c610-5b79-9664-969f9b267010}

$$
\Gamma_x
$$

## E0154 {#66b46514-097f-5e11-8506-473665dfd733}

$$
x\to\gamma\to a\to V(a)\to\tau(D(x,a)).
$$

## E0155 {#2693b069-f41e-5191-ad5a-7722619a9f66}

$$
o
$$

## E0156 {#6d691fb2-b0cf-504b-8bee-defd368b0c59}

$$
\boxed{
\mathsf{Computation}_{Layered Authority Framework}
(\mathsf{Process},\mathsf{Bound},\mathsf{Verifier},\mathsf{Evidence},\mathsf{Terminal}).
}
$$

## E0157 {#cec6f108-1ceb-5363-b4cf-1175d0d912b0}

$$
\boxed{
\mathsf{Formal\ Computability}
\not\Rightarrow
\mathsf{Authority}.
}
$$

## E0158 {#726093fa-3ed5-512d-8e75-7e8fbb9ce0f4}

$$
\boxed{
\mathsf{ClaimedTerminal}=\mathsf{Exact}
\quad\wedge\quad
\Phi([\delta_C])>0.
}
$$

## E0159 {#6611facf-070a-59b9-9966-82738d296948}

$$
r_G
$$

## E0160 {#ddbaaae4-46a8-574f-9b9c-36369b8f9e2e}

$$
r_V
$$

## E0161 {#9ec330f1-cd34-514e-b354-6e840262381a}

$$
r_G>r_V,
$$

## E0162 {#b4d0c694-51d1-5d04-b703-00c2622b5137}

$$
\boxed{
\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}
}
$$

## E0163 {#968327e2-cf46-5371-8e18-e8592ab2ec72}

$$
\boxed{
\begin{gathered}\text{The evaluator and terminalizer must be declared outside the proposal}\\
\text{authority being evaluated.}\end{gathered}
}
$$

## E0164 {#f81e46e7-a100-5c1e-8b4b-e50d8bf30986}

$$
C_i
$$

## E0165 {#3aa9b749-030a-594c-ba54-0dcc760c55a1}

$$
\boxed{
\begin{gathered}\text{We do not eliminate the authority problem. We reduce it to visible}\\
\text{finite descent and expose every place where descent can fail.}\end{gathered}
}
$$

## E0166 {#51a058da-e228-5c32-9c36-4853a50a48b6}

$$
\epsilon_T<\epsilon_G,
$$

## E0167 {#8a9ff1f4-2d8b-5263-95be-5080d1ffe2cd}

$$
\epsilon_T
$$

## E0168 {#683d8520-7602-5885-a007-5199e898593e}

$$
\epsilon_G
$$

## E0169 {#f035d56f-3d58-5cde-8c15-bd4ef59d43ff}

$$
\boxed{
\begin{gathered}\text{No generated output, formal trace, benchmark score, or halted}\\
\text{computation has authority without declared finite terminal descent.}\end{gathered}
}
$$

## E0170 {#70e5c3ca-3f68-594c-aa78-117904cfaee7}

$$
\boxed{
\text{A proposal is not authority.}
}
$$

## E0171 {#10d3571c-ec19-564c-b5de-d19d34d10b1e}

$$
\boxed{
\text{A halt is not authority.}
}
$$

## E0172 {#2b55a01a-d643-5f68-bb6e-260851d3e0a9}

$$
\boxed{
\text{When authority signs can be forged, only replayable descent remains.}
}
$$

## E0173 {#3c87e800-83fb-5783-aefb-79437d2d18a2}

$$
\sim_P
$$

## E0174 {#7ee27be4-a0dc-525a-bf5f-23022536fd0a}

$$
C^k
$$

## E0175 {#b1f92cc6-d0eb-516d-bf5a-642b76009bab}

$$
d_k
$$

## E0176 {#4c8f1e85-6ec6-5353-b261-87a069dfb85e}

$$
d_{k+1}\circ d_k=0
$$

## E0177 {#9b949700-0431-53d5-9f3d-1b7f51327490}

$$
\mathsf{Authority}_S
$$

## E0178 {#0729066b-9700-5f1f-a270-5f65a9a031fb}

$$
D=(K,E,V,\tau,\Lambda)
$$

## E0179 {#ca3fd426-0ec8-5c78-80ae-a323b739af11}

$$
e^{-\lambda C-\mu R}
$$

## E0180 {#319686e9-607f-5099-8aaa-ddda82ed4490}

$$
\mathsf{Authority}_D\Rightarrow\bigwedge_i C_i
$$

## E0181 {#a7f64639-219e-534c-b105-6c68e258f8ac}

$$
\boxed{
\begin{aligned}
&\text{Formal systems, LLMs, and agents produce traces.}\\
&\text{Traces are proposals until terminalized.}\\
&\text{Terminalization requires declared finite descent.}\\
&\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}\\
&\text{Authority signs are now forgeable.}\\
&\text{Therefore authority must be replayable, typed, and packet-bound.}
\end{aligned}
}
$$

## E0182 {#e1e0cbea-5140-5194-8014-26e34adc7aa3}

$$
D = (K,E,V,\tau,\Lambda)
$$

## E0183 {#642ff786-3005-59b4-b139-4f624d3ac5dd}

$$
P_\theta(\gamma \mid x) > 0 \not\Rightarrow \mathsf{Authority}_D(x,a)
$$

## E0184 {#4bc3f10a-8a36-51ac-ab70-be7cc2d8f82a}

$$
\mathsf{CertifiedAuthority}_D \iff \bigwedge C_i
$$

## E0185 {#373732c6-287d-59e3-8c79-87c85aff401f}

$$
\mathsf{CertifiedAuthority}_D \Rightarrow \mathsf{Authority}_D
$$

## E0186 {#69755cba-4194-58df-9859-4f0e3cf8091e}

$$
\mathsf{Authority}_D \Rightarrow \bigwedge C_i
$$

## E0187 {#d2e000cf-a3bc-54b6-9dc6-1429972cecd1}

$$
s_T \ge s_B - \delta(\chi)
$$

## E0188 {#59ace3a1-8858-5925-a73d-63f8e062aaee}

$$
\Delta_E
$$

## E0189 {#9dc2ca52-5426-5027-81b2-0b709cee5520}

$$
\mathsf{ClaimedTerminal} = \mathsf{Exact} \wedge \Phi([\delta_C]) > 0
$$

## E0190 {#6f18a215-09ce-527d-9b91-13edb025ae40}

$$
r_G > r_V \Rightarrow
$$

## E0191 {#bc511276-e292-528d-bd9a-4f38944b28e9}

$$
\epsilon_T < \epsilon_G
$$


```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_monograph.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_monograph.md`
- sha256: `a7af57ec39e56b87c1a9c4a8b4a44d52219931055bb0874c67947e92d6c9bd2b`
- words: 10132

```markdown
<div align="center"># Finite Authority and Non-Terminal Computation</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.0.3</div>

## Abstract

Large Language Models, agentic AI systems, formal programs, and general symbolic machines generate traces. They emit strings, code, plans, proofs, critiques, tool calls, simulations, and candidate answers. None of those traces acquire authority by generation alone. Authority requires finite descent through declared representation, evaluation, verification, replay, obstruction accounting, leakage control, and terminalization.

This paper consolidates four overlapping drafts into one publication-facing companion to the current Layered Authority Framework v1.3 controlling preprint. Earlier drafts were written against Layered Authority Framework v1.2; v1.3 now controls the authority spine and theorem ledger. It does **not** reproduce the Layered Authority Framework authority spine, proof ledger, or higher-categorical machinery. Those documents control the formal definitions. This paper imports their authority object and compressed kernel, then applies them to LLM reasoning and formal computation.

The central claim is structural. A model output, benchmark score, tool trace, self-critique, program halt, or multi-agent local validation is a proposal unless it descends through a declared finite packet and reaches an authority-bearing terminal. Scaling, prompting, self-critique, benchmarks, tool use, retry, and agent orchestration can improve proposal quality or coverage. None replaces the terminalizer.

The paper develops five consequences: self-critique is not verification; scaling moves proposal mass but does not transfer authority; benchmark scores are packet-local; local agent validation does not compose without boundary sufficiency; and retry saturates unless it changes the evaluated packet. It then connects those results to the older computation boundary: Turing computation supplies the definitive abstraction of formal symbol motion, but halting is a syntactic terminal, not automatically an evidence terminal.

The final sections address the modern security risk: counterfeit descent. Generative systems reduce the cost of imitating authority signs—citations, proof style, JSON certificates, audit logs, institutional language, and review tone—faster than human institutions can scale verification. The defense is not trust in model fluency. The defense is terminalized finite descent: independent verifiers, replayable packets, typed refusals, obstruction signatures, and sovereign terminal gates.

In primitive-difference form, **Local Green != Global Red** means: a local dashboard may factor through the residual quotient while the paired local/global dashboard does not. This deposit verifies the finite split, the two-point witness, the three-point refusal, the class-increase identity, the halt-status separation, and the counterfeit-status separation in `lean4/FiniteAuthority.lean`. The quotient-modulo generalization and the evaluator-sovereignty witness are not theorems of this deposit. `omega_engine/lean4/PaperAF003` is not bundled here.

$$
\boxed{
\text{Fluency proposes. Descent authorizes.}
}
$$

## Context

$$
\boxed{
\text{Reasoning authority is not generated. It is terminalized.}
}
$$

$$
\boxed{
\text{General symbol manipulation is not autonomous authority.}
}
$$

0. Relation to Layered Authority Framework

This paper is a **companion application**, not a replacement for Layered Authority Framework.

Layered Authority Framework is the controlling authority spine. It defines the Omega Tower, the typed terminal taxonomy, the Kleisli authority normal form, the soundness axioms, the role tower, and the proof ledger. This paper imports those results rather than reprinting them.

**Ownership split (Finite Descent Verification / Layered Authority Framework / Finite Obstruction Calculus).** Under the tower ownership split, the **Authority type, the $\mathsf{IsAuth}$ guard, and descent-packet data are owned by Finite Descent Verification**; **Layered Authority Framework** owns the governance capstone, terminalization discipline, and the authority non-promotion rules; **Finite Obstruction Calculus** routes and diagnoses obstruction packets and mints no authority. Earlier drafts of this paper attributed the dependent authority object to Layered Authority Framework. That attribution is corrected here: this paper imports the authority object and $\mathsf{IsAuth}$ from **Finite Descent Verification**, and imports terminalization and non-promotion discipline from **Layered Authority Framework**. It owns neither, and it mints neither.

**Reference lineage (v1.1 note).** This paper was drafted against Layered Authority Framework v1.2. The controlling preprint is now `999_Layered Authority Framework/v1.3_preprint.md` (which contains the Layered Authority Framework theorem ledger tables; `999_Layered Authority Framework/` carries no separate ledger file), together with `999_Layered Authority Framework/math_spine.md`. The LLM-spine theorem files for T1–T15 (§5) live at `omega_engine/research/encyclopedia/archived_research/encyclopedia_anomalon/` (files `08`–`37`). **Path correction (this pass).** Earlier revisions cited these files at `research/archive/encyclopedia_anomalon/`; that path does not exist in the repository (nor does `omega_engine/research/archive/`). The files themselves are present at the corrected path above and were read in this pass. **Status of those homes (verified, not assumed).** They carry `Status: PROVED-PROSE` — prose proofs, not mechanized — and `archived_research/` is a harvest folder, not the indexed canonical encyclopedia (`encyclopedia/indexes/by_layer.md`, `indexes/ledgers/`). Verifying and migrating them remains open as **PL-027-2**. **Namespace note:** this paper's T1–T15 are the *LLM-spine* theorems; they are distinct from the `Layered Authority Framework-T*` identifiers used inside the Layered Authority Framework v1.3 ledger (e.g., Layered Authority Framework-T15 is a different result from this paper's T15). One v1.3 change is load-bearing here: v1.3 declares a **Known Gate** — the gauge $\Phi$ is *assumed*, not proved, positive-definite on nonzero quotient classes — which conditions the counterfeit-detection test of §14 (see the hedge there).

The imported compressed kernel is:

$$
\boxed{
\text{Difference}\to\text{Repair}\to\text{Quotient}\to\text{Closure}\to\text{Authority}.
}
$$

**Root fence.** This arrow chain is a pipeline of declared packet stages. It is **not** a genesis order and **not** a derivation of the system from a single primitive. `Difference` here names the **non-sameness aspect of an admitted cut**, co-admitted with that cut's exhibited-retention aspect; neither aspect precedes, contains, creates, produces, or explains the other. This paper does not claim that difference alone derives the system, that difference creates structure, or that either requires the other as a prior carrier. The chain is imported; its root pricing is tracked at its home, not re-derived here.

For this paper:

| Layered Authority Framework primitive | LLM/computation reading |
|---|---|
| Difference | parser deltas, verifier failures, local/global mismatch, trace defects |
| Repair | declared transformations preserving the task boundary |
| Quotient | residual distinction modulo admissible repair |
| Closure | failure or success of local residuals to glue globally |
| Authority | finite terminalization under a declared verifier and terminalizer |

The controlling authority object — **Finite Descent Verification-owned, imported here, defined by neither this paper nor Layered Authority Framework** — is:

$$
\boxed{
\mathsf{Authority}_S(x)
:=
\Sigma(t:\mathbb T_S)
\bigl(
\Pi_S^\sharp(x)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_S(t)
\bigr).
}
$$

This paper uses the same object in the LLM-specific form:

$$
\mathsf{Authority}_D(x,a)
:=
\Sigma(t:\mathbb T_D)
\bigl(
\Pi_D^\sharp(x,a)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_D(t)
\bigr).
$$

Here $D$ is the declared descent packet for a task, model output, program trace, or benchmark claim.

**Non-duplication rule.** This paper does not restate the full Layered Authority Framework theorem ledger. It summarizes only the LLM/computation consequences needed for a reader to apply the finite-authority discipline.

This paper owns the consolidation, terminology, and LLM/computation-facing exposition. It does not own the Finite Descent Verification authority object, the Layered Authority Framework terminalization discipline, the EPK theorem, or the T1–T15 theorem proofs.

**Scope of Mechanization & Verification Grounding.** `lean4/FiniteAuthority.lean` mechanizes the finite statements named in the claim ledger (D1, D5, D6, D16). `code/tests/test_finite_authority.py` calls the shipped checkers in `code/mod_finite_authority_core.py` on those same finite cases. `PaperAF003` is not in this deposit. The halt and counterfeit theorems are equalities of finite enumerations. They are not $\mathsf{Authority}_D$, they do not use the §6 C1–C8 stack as a Lean structure, and they discharge no Finite Descent Verification obligation.

0.1 Verifier Soundness Is the Trust Root

All authority in this paper is verifier-relative. Layered Authority Framework does not declare V sound by fiat. It exposes V as the trust root and prevents proposal systems from silently replacing it.

0.2 Authority Scope Typing

"Verifier-relative" is a scope, and this paper now names it. Every occurrence of $\mathsf{Authority}_D$, $\mathsf{CertifiedAuthority}_D$, "certified", and "terminalized" in this paper is to be read at exactly one of these scopes:

| Scope | Available here? | Meaning |
|---|---|---|
| `ContractAuthority` | **yes, where a packet $D$ is declared** | the claim satisfies a declared, replayable contract — the packet fields of §3, discharged and logged per §17 |
| `VerifierScopedAuthority` | **yes, relative to a declared $V$** | the claim survives descent under a *named* verifier $V$, and inherits every unsoundness of $V$ (§0.1, §16 fatal row) |
| `SemanticAuthority` | **NO — UNAVAILABLE** | that the claim is *true*. This paper declares **no semantic adapter**, so this scope is not available at any degree of this paper and is not claimed anywhere in it |

$\mathsf{Authority}_D$ is therefore always `ContractAuthority` ∧ `VerifierScopedAuthority`, never `SemanticAuthority`. §20's closing claim, §6's gate stack, and §21's conclusion are all to be read at that scope. The paper's own §15 already says this in prose — "we moved trust from an opaque generative system … to a declared, inspectable, replayable finite predicate over a specific packet" — and §16's "Verifier regress" row prices the residue. **An exact repair, a green gate vector, or a signed terminal does not imply semantic truth.**

0.3 What Authority-Bearing Use Requires

This paper is an authority paper, so it must state its own price. Nothing in this paper mints authority. Any *authority-bearing* use of its results — anything that would let a terminal act on a claim — requires all of the following, and this paper supplies only the ones marked:

| Requirement | Supplied here? |
|---|---|
| `SpecificationIdentity` — which spec is being certified, fixed and named | **no.** §9's transport map $\chi$ is the same concern, left as a declared obligation, not a typed object |
| `DetectorAdequacy` — the detectors protect the distinctions the claim needs | **no.** See the warning below; this is the sharpest gap in the paper |
| `ExhaustionWitness` — the accepted set was actually exhausted, not sampled | **no.** Required by gate C5 / §12.1; see the note there |
| `EvidenceCeiling` — the declared bound past which evidence stops | **partial.** Named as a terminal (§13) and as `BudgetUnknown` (Appendix B); not required as a packet field |
| `ReplayWitness` — the descent path reruns and reproduces the terminal | **yes.** §12.2, gate C6, §17 log fields |
| `Terminalizer` — a declared $\tau$ mapping verified states to typed status | **yes.** §3, gate C8, §17 |
| `IsAuth` — the Finite Descent Verification guard on the terminal | **no.** Imported and displayed in §0; never constructed in this paper, and absent from its Lean module (see the formalization firewall) |

**Detector adequacy warning.** A replayable detector/profile is not automatically adequate for a claim. **A collapsing detector can make every profile exact.** Any authority-bearing Layered Authority Framework use requires a `DetectorAdequacy` certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope. This paper carries no such certificate, and the gap is live rather than theoretical: §16 already books "Parser insufficiency" and "Canonicalizer collapse" as serious attacks. A constant-true relation would be a collapsed detector, and this deposit does not count that witness as a proof. A green C2/C3/C5 therefore certifies nothing until the detector behind it is shown adequate.

1. Claim Discipline

This paper is an authority theory for proposal systems. It is not a theory of consciousness, not a proof of general intelligence, not a refutation of Turing computation, and not a claim that all truth is finite.

Its claims are narrow:

1. A generated trace is a proposal.
2. A proposal does not become authority unless it descends through a declared finite packet.
3. No proposal process may serve as the terminal authority for its own output unless the verifier and terminalizer are separately declared, replayable, and included in the explicit trust root.
4. Scale, prompting, tool use, self-critique, benchmarks, retries, and agent orchestration may improve proposal quality or coverage, but none replaces the terminalizer.
5. Formal computation may halt, but halting is not by itself authority.
6. Public authority claims must disclose the packet: representation, evaluator, verifier, replay, leakage/provenance boundary, residuals, and terminal status.

$$
\boxed{
\begin{gathered}\text{A generated claim is not authority until it survives finite descent}\\
\text{through a declared evaluator.}\end{gathered}
}
$$

### 1.1 Why a Researcher Should Care

Three live engineering failures motivate this paper, and all three are category errors of the same kind. (1) Agent pipelines ship when every local validator is green and fail globally — the local/global gluing defect of §11 — and postmortems blame the model instead of the missing boundary object. (2) Benchmark scores are routinely transported to deployment tasks with no declared transport map, so procurement and safety cases inherit numbers that certify only survival inside the benchmark packet (§9). (3) Generative systems now produce authority-*looking* artifacts — citations, audit logs, JSON certificates — cheaper than institutions can verify them (§14), so any review process that screens on the *signs* of verification is already counterfeit-vulnerable. The paper gives each failure a typed name, a place in one descent discipline, and a concrete gate that would have refused it.

### 1.2 Related Work and Positioning

Nearest neighbors, and how this paper differs:

1. **Proof-carrying code** (Necula, *Proof-Carrying Code*, POPL 1997). The closest engineering ancestor: the artifact ships with a checkable certificate, and trust sits in a small verifier rather than the producer. This paper generalizes the pattern from code+proof to arbitrary proposal traces, and adds the packet fields PCC does not model: replay, leakage/provenance boundary, residual ledger, and typed refusal.
2. **Social-process critique of verification** (DeMillo, Lipton & Perlis, *Social Processes and Proofs of Theorems and Programs*, CACM 22(5), 1979). They argued mechanical proof does not create belief; authority is social. This paper accepts the gap but inverts the response: instead of abandoning mechanical authority, it narrows authority to what a declared finite packet can terminalize, and types everything else as proposal.
3. **LLM-as-judge** (Zheng et al., *Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena*, NeurIPS 2023 Datasets & Benchmarks; arXiv:2306.05685). Empirically useful evaluator surrogates. In this paper's terms an LLM judge is another proposal law: usable inside a packet only if declared as the evaluator, never as a self-terminalizing authority (§15; LLM-as-evaluator circularity is a fatal row of §16).
4. **Limits of self-correction** (Huang et al., *Large Language Models Cannot Self-Correct Reasoning Yet*, ICLR 2024; arXiv:2310.01798). Empirical evidence that intrinsic self-critique fails to improve reasoning reliably — the empirical face of §7's structural claim that self-critique is $P_\theta \circ P_\theta$ and never escapes the proposal type.
5. **Internal:** Layered Authority Framework (`999_Layered Authority Framework/`, controlling); Papers 020/023/025 (EPK composition calculus — §4 and §11 import their objects); Paper 024 (machine-checked Authority Firewall); Paper 026 (downstream residual classification of what survives closure).

2. Proposal Systems

A **proposal system** is any system that emits candidate claims before those claims have been externally terminalized. LLMs are proposal systems. Programs are proposal systems when their outputs require verification. Humans, institutions, laboratories, courts, markets, and proof assistants can also behave as proposal systems when they generate claims that require evaluation.

This is a structural analogy, not an ontological equivalence. Human beings are embodied biological agents. LLMs are parameterized generative models. Turing machines are formal symbol systems. They are not the same kind of thing. But in public authority contexts, all can emit proposals that require a finite packet before they become shared authority.

### 2.1 LLMs as Proposal Laws

Let $M$ be an LLM with parameters $\theta$. Given input $x$, the model defines a proposal law:

$$
P_\theta(\gamma\mid x),
$$

where $\gamma$ is a finite trace: tokens, tool calls, code edits, reasoning steps, or emitted actions. An extracted answer is:

$$
a=\operatorname{extract}(\gamma).
$$

The model can increase the probability of useful traces. It can generate long chains of apparent reasoning. It can call tools. It can critique itself. But the proposal law remains a proposal law.

$$
\boxed{
P_\theta(\gamma\mid x)>0
\not\Rightarrow
\mathsf{Authority}_D(x,a).
}
$$

### 2.2 Formal Programs as Proposal Traces

A formal computation also emits traces. A program may halt and return an output. In the classical Turing model, halting is a syntactic terminal: execution reaches a halt state under the declared transition function. Layered Authority Framework asks a different question:

$$
\boxed{
\begin{gathered}\text{Does the halted output carry terminal evidence under a declared}\\
\text{authority packet?}\end{gathered}
}
$$

If no verifier, evidence object, replay record, and authority-bearing terminalizer are supplied, the output remains a syntactic result, not an authority-bearing computation.

$$
\boxed{
\mathsf{Turing\ Halting}
\not\Rightarrow
\mathsf{Authority}.
}
$$

This is not a rejection of computation theory. It is a boundary on authority promotion.

3. Finite Descent Packets

A proposal becomes eligible for authority only through a finite descent packet:

$$
D=(K,E,V,\tau,\Lambda).
$$

| Packet field | Meaning |
|---|---|
| $K$ | representation regime / finite carrier |
| $E$ | evaluator projection over traces or candidates |
| $V$ | verifier satisfying declared independence, determinism, and replayability |
| $\tau$ | terminalizer mapping verified states into authority/refusal/lift statuses |
| $\Lambda$ | lift / retry / repair discipline with typed residuals |

The packet must also provide replay evidence, obstruction accounting, leakage/provenance boundaries, and typed refusal when any gate fails.

A practical LLM packet usually includes:

1. input schema;
2. parser;
3. canonicalizer;
4. verifier;
5. answer-fiber check;
6. replay record;
7. leakage/provenance audit;
8. residual ledger;
9. terminalizer.

$$
\boxed{
\begin{gathered}\text{A proposal is not an authority. To bridge the gap, one must supply the}\\
\text{packet.}\end{gathered}
}
$$

4. Evaluated Path Kernel

The canonical finite trace representation for LLM authority claims is the **Evaluated Path Kernel**:

$$
\boxed{
Z_\theta^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
e^{-\lambda C[\gamma]-\mu R[\gamma]}.
}
$$

where:

| Symbol | Meaning |
|---|---|
| $\Gamma_{x\to y}$ | finite traces from input $x$ to extracted output $y$ |
| $P_\theta(\gamma\mid x)$ | proposal mass assigned by the model |
| $E(\gamma)$ | evaluator projection, often $0/1$ |
| $C[\gamma]$ | cost of the trace |
| $R[\gamma]$ | residual risk / unresolved obstruction |
| $\lambda,\mu\ge0$ | cost and risk sensitivities |
| $Z_\theta^{\lambda,\mu}$ | accepted proposal mass |

**Exact Rational Pade Surrogate (Implementation Formulation).** In exact rational arithmetic on $\mathbb{Q}$, the exponential discounting kernel is represented by its first-order rational Pade surrogate:
$$
Z_{\theta,\text{rat}}^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
\frac{1}{1 + \lambda C[\gamma] + \mu R[\gamma]}.
$$
Both kernels are monotonically non-increasing in cost $C$ and residual risk $R$, strictly positive for non-negative inputs, and vanish as $C, R \to \infty$. The reference Python module implements both the continuous exponential kernel and the exact rational surrogate.

The EPK is **not** a source of authority. It is a representation of proposal mass after evaluator projection and cost/residual suppression. Authority still descends through Finite Descent Verification-style terminalization.

### 4.1 What the Kernel Is

The kernel is:

1. a finite weighted sum over traces;
2. a way to compare accepted proposal mass under a declared evaluator;
3. a representation of how prompting, scaling, tools, cost, and residuals change proposal geometry;
4. a finite shadow of richer path-like reasoning structures.

### 4.2 What the Kernel Is Not

The kernel is not quantum mechanics, not a Born rule, not a physical path integral, not a proof of consciousness, and not a truth functional. If $E$ is wrong, $Z_\theta$ can be high for wrong answers.

$$
\boxed{
\begin{gathered}\text{High accepted proposal mass under a bad evaluator is still bad}\\
\text{authority.}\end{gathered}
}
$$

### 4.3 Primitive-Difference LGGR Theorem

Let $P$ be a primitive difference object on claims, with zero relation $x\sim_P y$ and residual quotient $Q_P$. Let

$$
L:X\to\mathcal L,\qquad G:X\to\mathcal G
$$

be a local dashboard and a global verdict. If $L$ is invariant on zero-difference classes, but some zero-related pair disagrees globally,

$$
x\sim_P y,\qquad G(x)\ne G(y),
$$

then the local dashboard descends:

$$
\exists \bar L:Q_P\to\mathcal L,\quad
\bar L([z])=L(z),
$$

while the paired local/global dashboard does not:

$$
\neg\exists H:Q_P\to\mathcal L\times\mathcal G,\quad
H([z])=(L(z),G(z)).
$$

This is the precise finite meaning of the slogan:

$$
\boxed{
\text{Local Green } \ne \text{ Global Red}.
}
$$

The finite statement proved in this deposit is `lggr_has_global_split`: if the local color is constant on a declared relation and the joint local/global color is not, then some related pair shares a local color and differs in verdict. `two_point_lggr` is the two-point witness. `three_point_not_lggr` is the three-point carrier on which the local color is not constant, so the obstruction flag is false. The Python checker is `LGGRObstruction.verify_lggr_obstruction`.

The names `local_dashboard_factor_iff`, `joint_dashboard_factor_iff`, `lggr_nonpromotion`, `lggr_witness_and_obstruction`, and `minimal_lggr_witness` are not in this deposit. A witness that sets the relation to the constant true, and is therefore green because it protects no distinction, is not a theorem here.

The quotient-modulo generalization is not a theorem of this deposit. The names `joint_dashboard_mod_requires_global_congruence` and `lggr_mod_nonpromotion` are absent. Local dashboards remain evidence projections in the prose. That sentence is not a Lean theorem here.

### 4.4 Constructive Resolution: Minimal Verdict-Preserving Refinement

While the LGGR obstruction shows that a local quotient dashboard $q: X \twoheadrightarrow Q$ may fail to factor a global verdict $G: X \to Y$, this boundary failure can be resolved constructively by determining the minimal refinement of $Q$ through which $G$ descends.

**Definition (Verdict-Preserving Refinement Relation).** Let $X$ be a declared finite carrier, $q: X \twoheadrightarrow Q$ a quotient map, and $G: X \to Y$ a verdict map. Define the equivalence relation $\sim_*$ on $X$ by:
$$
x \sim_* y \iff q(x) = q(y) \land G(x) = G(y).
$$

**Theorem (Coarsest Refinement).**
1. The quotient $X / {\sim_*}$ preserves the existing quotient ($x \sim_* y \implies q(x) = q(y)$), and $G$ descends to a well-defined map $G_* : X / {\sim_*} \to Y$.
2. $X / {\sim_*}$ is the unique coarsest equivalence relation with these properties: if $\sim'$ refines $q$ and $G$ descends through $X / {\sim'}$, then $\sim' \subseteq \sim_*$.
3. The exact increase in the number of equivalence classes is given by:
$$
|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1).
$$
4. Every required class split admits an explicit witness: a pair $(x, y) \in q^{-1}(u)$ such that $q(x) = q(y)$ while $G(x) \neq G(y)$.

*Proof.*
(1) If $x \sim_* y$, then $q(x) = q(y)$ by definition, so the partition induced by $\sim_*$ refines $Q$. Furthermore, $x \sim_* y \implies G(x) = G(y)$, so the map $G_*([x]_{\sim_*}) := G(x)$ is single-valued and well-defined.
(2) Let $\sim'$ be any equivalence relation on $X$ such that $x \sim' y \implies q(x) = q(y)$ and $x \sim' y \implies G(x) = G(y)$. Then $x \sim' y \implies (q(x) = q(y) \land G(x) = G(y)) \implies x \sim_* y$. Hence $\sim' \subseteq \sim_*$, which establishes that $\sim_*$ is the coarsest such refinement.
(3) For each $u \in Q$, its fiber $q^{-1}(u) \subseteq X$ is partitioned by $\sim_*$ into classes corresponding to the distinct values in $G(q^{-1}(u))$. The number of such sub-classes is precisely $|G(q^{-1}(u))|$. Summing over all $u \in Q$, $|X / {\sim_*}| = \sum_{u \in Q} |G(q^{-1}(u))|$. Subtracting $|Q| = \sum_{u \in Q} 1$ yields $|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1)$.
(4) Whenever $|G(q^{-1}(u))| > 1$, there exist at least two distinct values $v_a \neq v_b \in G(q^{-1}(u))$. Selecting any $x \in q^{-1}(u) \cap G^{-1}(v_a)$ and $y \in q^{-1}(u) \cap G^{-1}(v_b)$ provides the witness: $q(x) = q(y) = u$ but $G(x) = v_a \neq v_b = G(y)$. $\square$

This constructive refinement converts the LGGR negative obstruction into a deterministic recipe for identifying exactly which boundary distinctions must be retained. `increase_formula` verifies the class-increase identity for nonempty verdict fibers. `compute_minimal_verdict_refinement` is the shipped checker, and `test_minimal_verdict_refinement_derivation` calls it. The coarsest refinement sentence above is this prose argument. It is not a theorem of `lean4/FiniteAuthority.lean`.

5. Imported Fifteen-Theorem LLM Spine

The following is an imported theorem map from the archived LLM-spine companion files. This paper uses it as a dependency map, not as a self-contained proof ledger. Republication of theorem-grade claims requires either bundling those files or migrating them into the canonical encyclopedia.

| ID | Result | Role in this paper |
|---|---|---|
| T1 | Proposal Non-Authority | generation does not authorize |
| T2 | Self-Critique Non-Verification | model critique is still proposal |
| T3 | Scaling Non-Transfer | scale moves proposal mass |
| T4 | Benchmark Packet Non-Transfer | scores are packet-local |
| T5 | Prompting as Perturbation | prompts change proposal distribution |
| T6 | Tool Use as Path Extension | tools extend trace space |
| T7 | Agent Boundary Non-Composition | local green does not compose |
| T8 | Boundary Sufficiency | handoffs need evaluator-relevant preservation |
| T9 | Retry Saturation | blind retry has diminishing returns |
| T10 | Answer Fiber Terminalization | unique accepted answer required |
| T11 | Replay Authority | certification requires replay |
| T12 | Leakage-Free Evaluation | visible-input derivation matters |
| T13 | Counterfeit Descent | forged authority signs must be detected |
| T14 | Finite Authority Closure | complete gate stack is required |
| T15 | Finite Terminalization Dominance | terminalized local solvers can dominate under measured conditions |

The dependency shape is:

``​`mermaid
graph TD
    T1["T1 Proposal Non-Authority"]
    T10["T10 Answer Fiber Terminalization"]
    T12["T12 Leakage-Free Evaluation"]

    T2["T2 Self-Critique Non-Verification"]
    T3["T3 Scaling Non-Transfer"]
    T5["T5 Prompting Perturbation"]
    T6["T6 Tool Path Extension"]
    T8["T8 Boundary Sufficiency"]
    T11["T11 Replay Authority"]

    T4["T4 Benchmark Non-Transfer"]
    T7["T7 Agent Boundary Non-Composition"]
    T9["T9 Retry Saturation"]

    T13["T13 Counterfeit Descent"]
    T14["T14 Finite Authority Closure"]
    T15["T15 Finite Terminalization Dominance"]

    T1 --> T2
    T1 --> T3
    T1 --> T5
    T1 --> T6
    T1 --> T8
    T1 --> T13
    T1 --> T14

    T3 --> T4
    T3 --> T9
    T8 --> T7
    T10 --> T11
    T10 --> T14
    T11 --> T13
    T11 --> T14
    T12 --> T13
    T12 --> T14
    T13 --> T14
    T14 --> T15
``​`

6. Finite Authority Closure

For an LLM output $a$ on input $x$, certified authority relative to a declared packet $D$ requires the complete gate stack:

$$
\boxed{
\mathsf{CertifiedAuthority}_D(x,a)
\iff
\bigwedge_{i=1}^{8} C_i.
}
$$

The equivalence is definitional. The stronger minimality claim — that removing each gate admits a concrete counterfeit or failure mode — is open until the per-gate witness catalog PL-027-1 is supplied.

| Gate | Condition | Failure terminal |
|---|---|---|
| C1 | proposal generated | `ProposalFailure` |
| C2 | parseable output | `ExtractionFailure` / `ParserInsufficient` |
| C3 | canonicalization succeeds | `CanonicalizerFailure` / `CanonicalizerAmbiguity` |
| C4 | verifier accepts | `VerifierRejected` / `VerifierFailure` |
| C5 | unique answer fiber | `NoAccepted` / `AmbiguousAnswerFiber` |
| C6 | replay confirms | `ReplayHashMismatch` / `EnvironmentMismatch` |
| C7 | leakage/provenance boundary clean | `LeakageDetected` / `ProvenanceUnknown` |
| C8 | terminal gate accepts | `NonAuthorityTerminal` / `TerminalMismatch` |

Failure of any single gate blocks packet-local certification:

$$
\exists i\in\{1,\dots,8\}:\neg C_i
\Rightarrow
\neg\mathsf{CertifiedAuthority}_D(x,a).
$$

This is the contrapositive of the definition above and carries nothing beyond it. Two further steps are **not** discharged here, and earlier revisions of this section elided both by writing $\mathsf{Authority}_D$ where $\mathsf{CertifiedAuthority}_D$ was meant:

- **Necessity — declared, not proved.** $\mathsf{Authority}_D(x,a)\Rightarrow\bigwedge_{i=1}^{8}C_i$ is a `[POLICY RULE]`: it is what a compliant packet $D$ is *required to enforce*, not a theorem of this paper. Only under that declared rule does a failed gate refuse the §0 authority object rather than solely refusing this paper's certificate.
- **Sufficiency — refused.** $\bigwedge_{i=1}^{8}C_i\Rightarrow\mathsf{Authority}_D(x,a)$ is **not claimed and is refused here.** $\mathsf{Authority}_D$ is the Finite Descent Verification dependent object of §0: it requires a terminal $t$ with $\Pi_D^\sharp(x,a)=\mathsf{inl}(t)$ *and* a proof of $\mathsf{IsAuth}_D(t)$. A conjunction of eight Boolean gates does not construct that dependent pair, and no theorem in this paper or its Lean module constructs it. $\mathsf{CertifiedAuthority}$ is a **packet-local certificate name**; the token "Authority" inside that name carries no authority. Granting to a conjunction of predicates what §2.1, §7, §8 and §13 deny to generation, self-critique, scaling and halting would be the same category error this paper exists to refuse.

> **OBSTRUCTION.** The following cannot be derived from what is available at this degree: a route from the gate conjunction $\bigwedge_i C_i$ to $\mathsf{Authority}_D(x,a)$. What would have to be admitted: a Finite Descent Verification descent packet with a constructed terminal $t$, an $\mathsf{IsAuth}_D(t)$ witness, a `DetectorAdequacy` certificate for each gate's detector, and an `ExhaustionWitness` for C5. What is lost if it is admitted without those: the gate stack becomes a counterfeit-descent surface — eight green Booleans that *look* like a terminal seal and are not one.

The C1–C8 conjunction of this section is not a Lean theorem of this deposit. An external `DescentGateVector` with fields `hasRepresentation`, `hasEvaluator`, `hasVerifier`, `hasReplay`, `hasLeakageBoundary`, `hasResidualLedger`, `hasTerminalizer`, and `terminalAccepts` is a different eight-tuple, and that file is not bundled here. The names `certified_iff_all_gates_true`, `full_descent_gate_vector_certified`, and the `missing_*_refuses_certification` lemmas are absent. PL-027-1, the per-gate removal catalog, stays open.

### 6.1 Worked Example: One Row Through the Gate Stack `[WORKED EXAMPLE]`

Declared packet $D$ for the task $x$ = "compute $17 \times 23$; return the integer only":
$K$ = decimal integer strings; parser = first integer token; canonicalizer = strip whitespace/leading zeros; $V$ = independent recomputation ($17 \times 23 = 391$, evaluated outside the proposal process); answer-fiber check on canonical equality; replay = rerun with pinned environment hash; leakage audit = prompt contains no target; $\tau$ = signed terminal status.

**Run 1.** Model emits "The answer is 391." Parser extracts `391`; canonical form `391`; $V$ accepts; fiber $\mathcal F_x = \{391\}$, $|\mathcal F_x| = 1$; replay reproduces; leakage clean; terminal accepts. Gate vector $(C_1,\dots,C_8) = (1,1,1,1,1,1,1,1)$ → $\mathsf{CertifiedAuthority}_D(x, 391)$.

**Run 2.** Model emits a fluent, self-audited paragraph concluding "…having carefully re-verified each partial product, the answer is certainly 397." Gates: $C_1$–$C_3$ pass; $C_4$ fails ($V$: $17 \times 23 = 391 \neq 397$). Terminal: `VerifierRejected`. Gate vector $(1,1,1,0,-,-,-,-)$. The embedded self-verification prose is a $P_\theta \circ P_\theta$ trace (§7); it never touches the gate outcome.

**Retry saturation (§10.3, concrete).** Assume independent retries under a fixed prompt and fixed evaluator, with per-sample acceptance probability $p = 0.3$. Then the marginal probability that the $(n{+}1)$-th retry is the first accepted sample is $(1-p)^n p$: retry 1 contributes $0.3$, retry 4 contributes $\approx 0.103$, retry 10 contributes $\approx 0.012$. The packet, evaluator, and authority object are unchanged throughout — added retries move only proposal mass, with geometrically decaying returns, which is the §10.3 saturation claim in numbers.

*Import note (probability).* These numbers import probability semantics: a probability measure over samples, plus an independence assumption across retries. Neither is constructed at this paper's declared degree, and **no probability adapter is declared**. Read doctrinally, $p$ is a **declared finite normalized weight** — an exhibited acceptance tally over a declared retry window — and $(1-p)^n p$ is the arithmetic of that weight profile under a declared independence hypothesis. The saturation *conclusion* (retries under a fixed packet move only proposal mass) does not depend on the probabilistic reading; only the decay numbers do. The same import governs §8's $\Pr[\,\cdot\,]\to 1$ and §18's measured error rates $\epsilon_T,\epsilon_G$.

7. Self-Critique Is Not Verification

A model-generated critique is another generated trace:

$$
\gamma_2\sim P_\theta(\cdot\mid x,\gamma_1).
$$

It may be useful. It may improve the next proposal. But it is not a verifier unless routed through an independent, deterministic, replayable verification specification.

$$
\boxed{
\text{Self-critique is }P_\theta\circ P_\theta.\text{ It does not escape the proposal type.}
}
$$

A self-critique may discover errors. It may be statistically correlated with correctness. It may improve pass rates. None of that makes it authority. Authority begins only when the critique is terminalized by a declared evaluator external to the proposal process being judged.

8. Scaling Does Not Transfer Authority

Scaling changes $P_\theta$. It may improve fluency, coverage, candidate quality, benchmark survival, and probability of hitting an accepted answer. It does not define $E$, prove $V$, supply $\tau$, or generate a replay certificate.

$$
\boxed{
\text{Scaling moves proposal mass. It does not create authority.}
}
$$

Even if:

$$
\Pr_{\gamma\sim P_{\theta_n}(\cdot\mid x)}
[V(\operatorname{extract}(\gamma))=\mathsf{Accept}]
\to 1,
$$

the authority still comes from the verifier and terminalizer, not from the scale curve.

The legitimate scaling claim is narrower:

> Larger models may increase the probability of proposing traces that survive a declared finite packet.

That is useful. It is not authority transfer.

9. Benchmarks Are Packet-Local

A benchmark score is a terminal value inside a benchmark packet:

$$
D_B=(X_B,E_B,V_B,\tau_B,\Lambda_B).
$$

It certifies survival under that packet. It does not certify general intelligence, general reasoning authority, or authority on another task packet $D_T$.

A transfer claim requires a declared transport map:

$$
\chi:D_B\to D_T
$$

and a justified bound $\delta(\chi)$. Only then may one assert a relation such as:

$$
s_T(\theta)\ge s_B(\theta)-\delta(\chi).
$$

The existence of $\chi$ alone does not supply $\delta$.

Without $\chi$, benchmark transfer is authority laundering.

$$
\boxed{
\begin{gathered}\text{A benchmark score is packet-local. Transfer without a declared}\\
\text{transport map is counterfeit authority.}\end{gathered}
}
$$

10. Prompting, Tools, and Retry

### 10.1 Prompting

Prompting changes the proposal distribution:

$$
P_\theta(\gamma\mid x)\to P_\theta(\gamma\mid x,p).
$$

It does not change the verifier, terminalizer, replay rule, or authority object. A prompt can help the model find better proposals. It cannot make a failed answer authoritative.

### 10.2 Tool Use

Tools extend the trace space:

$$
\Gamma\to\Gamma_{\mathrm{tool}}.
$$

A calculator, search engine, code interpreter, database, proof assistant, or solver may introduce new candidate traces. If the tool is a verifier, then the packet must declare it as such. Otherwise, tool use remains proposal-path extension.

### 10.3 Retry Saturation

Retry samples additional traces from the same or modified proposal geometry. Blind retry under a fixed prompt and fixed evaluator eventually saturates. Packet-changing retry can be useful when it changes the representation, parser, verifier, search space, or repair path.

$$
\boxed{
\begin{gathered}\text{Retry is justified only when it is information-bearing or}\\
\text{packet-changing.}\end{gathered}
}
$$

11. Boundary Sufficiency and Agentic AI

Agentic workflows often treat local validator success as global task success. The invalid inference is:

$$
E_A(\gamma_A)=1,\quad E_B(\gamma_B)=1
\not\Rightarrow
E_G(\gamma_B\star\gamma_A)=1.
$$

Local acceptance certifies global success only when the boundary object preserves evaluator-relevant information or the global evaluator factorizes across the handoff.

Let:

$$
b=\pi(\gamma_A)
$$

be the boundary object passed from Agent A to Agent B. Boundary sufficiency requires:

1. the downstream trace depends on Agent A only through $b$;
2. $b$ preserves everything needed by the global evaluator;
3. dropped information is recorded as residual/loss;
4. global evaluation is performed on the composed trace or validly factorized.

The evaluator gluing defect is:

$$
\Delta_E(\gamma) = E_G(\gamma_B\star\gamma_A) - E_A(\gamma_A)E_B(\gamma_B).
$$

The safety-critical case is:

$$
E_A=1,\quad E_B=1,\quad E_G=0,
$$

so:

$$
\Delta_E=-1.
$$

This is local green / global red.

$$
\boxed{
\text{Local green is not global authority unless the projections glue.}
}
$$

Section §4.3 gives the quotient theorem behind this engineering rule. Local validation can be a well-defined quotient observation while the global verdict fails to factor through the same quotient. In that case the handoff has not preserved evaluator-relevant information; it has hidden the obstruction.

12. Answer Fibers, Replay, and Leakage

### 12.1 Answer Fibers

Let $A_x$ be the accepted canonical-answer set:

$$
A_x = \{ \operatorname{canon}(\operatorname{extract}(\gamma)) : V(\operatorname{canon}(\operatorname{extract}(\gamma))) = \mathsf{Accept} \}.
$$

Authority requires $|A_x| = 1$.

For the unique accepted answer $a \in A_x$, the fiber $\mathcal F_x(a)$ may contain many traces. Multiple traces supporting the same canonical answer are not ambiguity; multiple distinct accepted canonical answers are ambiguity.

**Exhaustion is required, and this paper does not supply it (`ExhaustionWitness`).** The set-builder above ranges over **all** traces $\gamma$. So $|A_x| = 1$ is a claim about the entire trace space — for a proposal law $P_\theta$, a claim about every generation the model could emit. It cannot be read off a run. Gate C5 is therefore **not finitely checkable as stated**: discharging it requires either an `ExhaustionWitness` over a declared finite enumeration of $\Gamma_x$, or a declared property of $V$ that fixes uniqueness independently of sampling. §6.1's Run 1 recovers $|A_x| = 1$ only because its $V$ is an independent recomputation accepting exactly one value — a property of *that* verifier, never stated as a requirement, and not a property of the gate. Absent one of those two routes, C5 is a sampling claim wearing an unbounded quantifier, and a green C5 is a `DetectorAdequacy` failure in disguise.

### 12.2 Replay

Replay is the independent rerun of the descent path:

$$
x\to\gamma\to a\to V(a)\to\tau(D(x,a)).
$$

A replay certificate records the environment, parser, canonicalizer, verifier, inputs, outputs, hashes, and terminal status. If replay cannot reproduce the terminal, authority fails.

### 12.3 Leakage and Provenance

Leakage-free evaluation requires more than runtime isolation. It also requires provenance discipline: hidden labels, leaderboard tuning, private targets, contaminated examples, and rules learned from the test set must not enter the authority packet.

Runtime leakage is easier to check than provenance leakage. This remains a hard boundary.

13. Non-Terminal Computation

Turing computation is a correct abstraction of formal symbolic procedure. The overclaim begins when syntactic halting is promoted into evidential authority.

A Turing machine may halt with output $o$. That means it reached a halt state under the transition rules. It does not mean $o$ is physically valid, semantically correct, resource-appropriate, externally verified, or authority-bearing.

Layered Authority Framework refines computation into:

$$
\boxed{
\mathsf{Computation}_{Layered Authority Framework}
(\mathsf{Process},\mathsf{Bound},\mathsf{Verifier},\mathsf{Evidence},\mathsf{Terminal}).
}
$$

| Turing model | Layered Authority Framework refinement |
|---|---|
| infinite tape idealization | finite carrier / declared resource envelope |
| transition rules | Kleisli process with typed refusals |
| halting state | terminal evidence object |
| computable function | verified descent relation |
| general machine | representation transport, not autonomous authority |
| divergent execution | refusal / timeout / evidence-ceiling terminal |

The durable claim is:

$$
\boxed{
\mathsf{Formal\ Computability}
\not\Rightarrow
\mathsf{Authority}.
}
$$

`halt_alone_not_authority` states that `evalHalt true none none` is `nonAuthorityHalt`. `gates_without_witness_not_authority` states that gates without a witness are `checklistCertified`. `gates_and_witness_authority` requires both flags. These are equalities of `HaltStatus`. `halted` is a `Bool`, not a halting predicate, and `HaltStatus.authority` is not $\mathsf{Authority}_D$. The Python checker is `evaluate_halted_trace`. This is not a theorem about Turing machines.

This is not a theorem about computability. It is a typing boundary: halting supplies a syntactic terminal, while authority requires an evidence terminal in a declared packet. This does not diminish Turing. It prevents the illegal promotion of symbol motion into evidence terminalization.

14. Counterfeit Descent

The main modern risk is not just that generative systems produce false text. It is that they imitate the signs of authority:

- citations;
- proof style;
- JSON certificates;
- audit logs;
- chain-of-thought rationales;
- institutional prose;
- legal tone;
- peer-review language;
- benchmark tables;
- “verified” badges.

`residual_surface_counterfeit` states that a halted flag, a positive residual flag, and a surface flag yield `counterfeitRefusal`. `zero_residual_no_gates` yields `nonAuthorityHalt`. The Python checker is `detect_counterfeit_descent`. These are equalities of `CounterfeitStatus`, not a theorem that surface signs never imply $\mathsf{Authority}_D$.

A counterfeit descent packet claims terminal authority while carrying missing, malformed, or inconsistent descent evidence.

The basic contradiction is:

$$
\boxed{
\mathsf{ClaimedTerminal}=\mathsf{Exact}
\quad\wedge\quad
\Phi([\delta_C])>0.
}
$$

The packet claims exact authority, but replayed obstruction accounting shows nonzero residual. That is not a style defect. It is a structural contradiction.

**Conditionality hedge (v1.1).** This detection test is conditional on the Layered Authority Framework v1.3 **Known Gate**: the gauge $\Phi$ is *declared*, not proved, positive-definite on nonzero quotient classes. If $\Phi$ vanishes on some nonzero residual class, a counterfeit packet carrying that residual passes the $\Phi$-test undetected. The test is therefore sound for refusal (a positive $\Phi$ reading is a real contradiction) but complete only under the declared separation hypothesis. The hypothesis is tracked at its home (Layered Authority Framework v1.3, Open Check #1), not re-registered here.

### 14.1 Counterfeit Packet Asymmetry

Generative systems lower the cost of producing authority-looking artifacts faster than institutions can scale verification. In the simplest no-prioritization backlog model, if generated authority-looking artifacts arrive at rate $r_G$ and real verification clears them at rate $r_V$, then whenever:

$$
r_G>r_V,
$$

the unresolved authority backlog grows. This is a pressure model, not a full queueing theorem.

This is an institutional verification-pressure problem. It cannot be solved by asking the same proposal systems to certify themselves.

### 14.2 Defense Rule

$$
\boxed{
\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}
}
$$

The defense stack is:

1. external verifier;
2. replay record;
3. signed terminal status;
4. obstruction ledger;
5. leakage/provenance boundary;
6. typed refusal;
7. terminal consistency check.

15. Evaluator Sovereignty

Alignment is not model virtue. It is governed terminal evaluation.

A model may propose. It may be helpful. It may be powerful. It may route work, call tools, and generate candidate certificates. But it may not own the terminal gate for the authority claim being judged.

Evaluator sovereignty means:

$$
\boxed{
\begin{gathered}\text{The evaluator and terminalizer must be declared outside the proposal}\\
\text{authority being evaluated.}\end{gathered}
}
$$

This does not require metaphysical certainty. It is an engineering reduction of trust surface. The claim is not:

> we solved truth absolutely.

The claim is:

> we moved trust from an opaque generative system over arbitrary outputs to a declared, inspectable, replayable finite predicate over a specific packet.

That reduction is valuable even though verifier soundness remains a load-bearing assumption.

The evaluator-sovereignty witness named `self_owned_evaluator_boundary_witness` is not in this deposit. Section 15 does not record that witness as a proved theorem.

16. Red-Team Boundary

This framework is conditional. It fails or loses usefulness under predictable conditions.

**Falsifiability.** This framework fails if a sound counterexample to gate minimality is exhibited — a gate $C_i$ whose removal admits *no* counterfeit or failure mode (§6) — or if a verifier-independent route to transferable authority is demonstrated: a proposal system whose un-terminalized outputs achieve the declared authority predicate on a packet it does not own. Verifier unsoundness does not falsify the framework (it is the declared trust root, §0.1); it bounds it.

| Attack | Severity | Status |
|---|---|---|
| Verifier unsoundness | fatal | known load-bearing assumption |
| Parser insufficiency | serious | coverage must be measured |
| Canonicalizer collapse | serious | false uniqueness / false multiplicity |
| Hidden label leakage | serious | runtime isolation easier than provenance proof |
| Routing error | moderate/serious | first-class error term |
| Non-deterministic replay | moderate | typed failure via environment mismatch |
| Boundary information loss | serious | must be measured or refused |
| Benchmark overfitting | serious | packet-local scores only |
| Evaluator mismatch | moderate | authority is evaluator-relative |
| LLM-as-evaluator circularity | fatal | proposal cannot terminalize itself |
| Verifier regress | philosophical/foundational | trust surface reduction, not absolute truth |
| Practicality cost | serious | certified partition may be small |

The honest formulation is:

$$
\boxed{
\begin{gathered}\text{We do not eliminate the authority problem. We reduce it to visible}\\
\text{finite descent and expose every place where descent can fail.}\end{gathered}
}
$$

17. Engineering Protocol

A compliant runtime must log:

``​`text
task_id
input_packet_hash
model_id / proposal_source
trace_hash
parser_id
canonicalizer_id
verifier_id
evaluator_version
candidate_answer
canonical_answer
fiber_size
replay_environment_hash
replay_trace_hash
leakage_status
provenance_status
residual_vector / obstruction summary
terminal_status
terminal_signature
failure_terminal_if_any
``​`

A minimal runtime flow is:

``​`text
raw input
  -> input packet handler
  -> proposal engine
  -> parser
  -> canonicalizer
  -> verifier
  -> answer fiber checker
  -> replay logger
  -> leakage/provenance audit
  -> residual ledger
  -> terminalizer
  -> signed authority/refusal/lift certificate
``​`

Any skipped stage must either be justified by a declared equivalence certificate or produce a typed refusal. Silent skipping is not allowed.

18. Residual-First Row Terminalization

For finite task distributions such as benchmark rows, the practical pattern is:

``​`text
row
  -> family route
  -> parser
  -> deterministic solver / constrained proposer
  -> verifier
  -> answer fiber
  -> replay
  -> leakage audit
  -> terminal status
``​`

Each row must end in one of three classes:

1. terminalized;
2. residualized / lifted;
3. fallback-handled without authority claim.

Nothing is trusted because it sounds right.

The finite terminalization system dominates an unmanaged global proposal model only under measured conditions:

$$
\epsilon_T<\epsilon_G,
$$

where $\epsilon_T$ and $\epsilon_G$ are measured error rates on the same task distribution, under the same scoring rule and deployment constraints.

A poorly engineered terminalizer can lose to a strong raw model. The dominance theorem is conditional and empirical, not guaranteed by doctrine.

### 18.1 Kaggle/Sweeper Evidence Reading

The Kaggle/Nemotron evidence review gives the paper a concrete LGGR warning. In the current evidence folder, firewall and replay checks can be green for the local artifact spine while global deployability remains yellow or red until the label-free submission, release paths, and policy gates also close.

The relevant evidence files read in this pass are:

- `omega_engine/products/omega_engine_kaggle/evidence/current_kaggle_situation_review.md`
- `omega_engine/products/omega_engine_kaggle/evidence/kaggle_claim_to_test_matrix.md`
- `omega_engine/products/omega_engine_kaggle/evidence/kaggle_mechanization_boundary.md`
- `omega_engine/products/omega_engine_kaggle/evidence/yellow_to_green_lock_gate_report.md`
- `omega_engine/products/omega_engine_kaggle/evidence/evidence_residual_authority_reconciliation.md`

The local facts are valuable: forged certified metadata is rejected, residual and score lanes cannot teach or certify, training export is separated, and replay/audit artifacts are checked. The global inference is narrower: those local gates do not prove private/test-time deployability or full Rust/Lean/ENC authority. This is exactly the §4.3 theorem in operational form. Local green certificates are admissible evidence only for the quotient they actually preserve.

19. Measured Intelligence and Soft Claims

*Note: This paper does not address consciousness, personhood, or private experience. Public claims about such matters require their own finite packets.*

20. Non-Claims

This paper does not claim:

1. all truth is finite;
2. LLMs cannot be useful;
3. LLMs cannot improve;
4. self-critique is useless;
5. benchmarks are meaningless;
6. Turing computation is false;
7. formal computation lacks value;
8. proof-assistant results with declared kernels and replay contracts are solely proposals;
9. authority is absolute semantic truth;
10. verifier soundness is automatic;
11. every domain has a clean verifier;
12. this framework fully solves AI safety.

The claim is narrower and harder to evade:

$$
\boxed{
\begin{gathered}\text{No generated output, formal trace, benchmark score, or halted}\\
\text{computation has authority without declared finite terminal descent.}\end{gathered}
}
$$

21. Conclusion

LLMs propose. Programs compute. Agents route. Tools extend traces. Benchmarks score. Self-critiques generate. Turing machines halt.

None of these facts alone creates authority.

Authority begins only when a claim descends through a declared finite packet and reaches an authority-bearing terminal under an evaluator that is not owned by the proposal process being judged.

$$
\boxed{
\text{A proposal is not authority.}
}
$$

$$
\boxed{
\text{A halt is not authority.}
}
$$

$$
\boxed{
\text{When authority signs can be forged, only replayable descent remains.}
}
$$

22. Finite Obstruction Calculus / Layered Authority Framework Compliance Note

**Role:** Layered Authority Framework companion / application paper. Consolidates four private drafts into one publication-facing treatment of finite authority for LLM proposal systems and formal computation. It applies the authority spine; it does not constitute it.

**Degree:** Packet-relative, finite. This paper operates at two declared layers: (i) the **quotient/factorization layer** — a `PrimitiveDifference` object with a zero-relation $\sim_P$ and residual quotient $Q_P$ (§4.3); and (ii) the **Layered Authority Framework terminal layer** — packets, verifiers, terminalizers, typed refusals. **It does not operate a cochain complex.** No $C^k$, no $d_k$, and no $d_{k+1}\circ d_k=0$ certificate is declared or used anywhere, and none is claimed. The LGGR result is a **factorization/gluing obstruction through a residual quotient**, not a coboundary obstruction; in Finite Obstruction Calculus classification terms it is an `ActiveClosureFailure` shape — local sections exist, the global section does not glue.

**Consumes:** the Finite Descent Verification authority object $\mathsf{Authority}_S$/$\mathsf{Authority}_D$ and the $\mathsf{IsAuth}$ guard (§0); Layered Authority Framework v1.3 terminalization discipline, non-promotion rules, terminal taxonomy, and the $\Phi$ gauge with its declared **Known Gate** (§14); the EPK (Papers 020/023/025); the `PrimitiveDifference` primitives (Lean); the LLM-spine T1–T15 (`PROVED-PROSE`, unmigrated — PL-027-2).

**Produces:** the consolidation and LLM/computation-facing exposition; the packet schema $D=(K,E,V,\tau,\Lambda)$ (definition); the C1–C8 gate stack (definition); the finite LGGR split, halt-status separation, counterfeit-status separation, and class-increase identity in `lean4/FiniteAuthority.lean`; the §17 engineering protocol and Appendix B terminal taxonomy. It does not produce the quotient-modulo generalization.

**Does not produce:** authority of any kind; semantic truth; a limitation theorem about Turing computability; a probability adapter; a benchmark-transfer theorem; gate minimality (PL-027-1); a `DetectorAdequacy` certificate; an `ExhaustionWitness`; a construction of $\mathsf{IsAuth}$; any route from a gate conjunction to $\mathsf{Authority}_D$ (§6, refused).

**Authority status:** **This paper mints no authority.** It is an authority-*theory* paper, not an authority *source* — the distinction §2 draws between proposal and terminal applies to this paper as much as to its objects. Scoped per §0.2: `ContractAuthority` and `VerifierScopedAuthority` are available only relative to a declared packet $D$ and a named verifier $V$, and inherit every unsoundness of $V$. **`SemanticAuthority` is UNAVAILABLE** — no semantic adapter is declared at any degree of this paper. No theorem, gate vector, Lean witness, worked example, or conjunction of predicates in this paper authorizes anything. Any authority-bearing use requires a separate Finite Descent Verification/Layered Authority Framework descent packet, terminalizer, evidence ceiling, replay witness, `DetectorAdequacy` certificate, and `IsAuth` guard (§0.3).

**Declared imports:** probability semantics (§6.1, §8, §18 — no adapter declared; see the import boundary below); independence across retries (§6.1); a rate/backlog pressure reading (§14.1, already hedged as "not a full queueing theorem"); Turing computation as the abstraction of formal symbol motion (§13, used as a boundary, never derived); the $\Phi$ gauge's positive-definiteness (§14, Layered Authority Framework v1.3 Known Gate — *declared, not proved*).

**OracleNeeded / Q-gated items:** none claimed. This paper makes no Hilbert-space, Born, phase, continuum, entanglement, physical-realization, or quantum claim; §4.2 explicitly fences the EPK against exactly those readings ("not quantum mechanics, not a Born rule, not a physical path integral"). The $e^{-\lambda C-\mu R}$ weighting is a **declared scalar suppression**, not a path integral.

**Layered Authority Framework boundary:** Finite Obstruction Calculus diagnoses and routes; it mints nothing. Finite Descent Verification owns the Authority type, `IsAuth`, and descent-packet data. Layered Authority Framework owns the governance capstone, terminalization discipline, and non-promotion rules. **This paper owns none of the three** — it consolidates and applies them (§0, ownership split).

**Mechanization status:** D1, D5, D6, and the class-increase identity D16 are proved in `lean4/FiniteAuthority.lean` and checked by the Python tests that call `code/mod_finite_authority_core.py`. A 2026-07-17 receipt for `lake build PaperAF003` names files that are not in this archive. Those names are not proofs of this package. The coarsest refinement sentence, the quotient-modulo generalization, evaluator sovereignty, and the EPK lift lemmas are not theorems here.

**Remaining open obligations:** **PL-027-1** — per-gate minimality witness catalog (§6, ``OPEN``). **PL-027-2** — verify and migrate the LLM-spine T1–T15 homes from `encyclopedia/archived_research/` into the indexed canonical encyclopedia with statuses (§0, §5). Further gaps opened by this compliance pass, **not yet registered with global ledger IDs**: (a) the necessity direction $\mathsf{Authority}_D\Rightarrow\bigwedge_i C_i$ is a declared `[POLICY RULE]`, not a theorem (§6); (b) no `DetectorAdequacy` certificate for any gate (§0.3); (c) no `ExhaustionWitness` for gate C5 (§12.1); (d) no probability adapter for §6.1/§8/§18; (e) `SpecificationIdentity` unsupplied — §9's transport map $\chi$ remains an obligation, not an object.

**Formalization-status firewall.** Any Lean or Python artifact cited here supports only the exact finite statement it checks. It does not discharge continuum, physical-realization, or Layered Authority Framework authority obligations. `HaltStatus.authority` and `CounterfeitStatus.authority` are enumeration constructors. They are not $\mathsf{Authority}_D$. This Lean file has no `IsAuth` and no descent packet.

**Import / Oracle boundary.** Any use of Hilbert space, Born uniqueness, phase, continuum, probability semantics, dynamics, physical interpretation, tensor composition, or empirical realization is an imported representation structure unless explicitly constructed at this paper's declared degree. Imported structures are not finite cochain operations and do not produce authority. This paper's live imports are **probability semantics and retry independence** (§6.1, §8, §18) and the **$\Phi$ separation hypothesis** (§14). A later probabilistic adapter may read this paper's unit-sum acceptance profiles as probability distributions; **this paper does not supply that adapter**, and none of its structural conclusions depends on one.

References

- Necula, G. C. (1997). Proof-Carrying Code. POPL.
- DeMillo, R. A., Lipton, R. J., & Perlis, A. J. (1979). Social Processes and Proofs of Theorems and Programs. CACM.
- Zheng et al. (2023). Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena. NeurIPS Datasets & Benchmarks.
- Huang et al. (2024). Large Language Models Cannot Self-Correct Reasoning Yet. ICLR.
- Internal: Layered Authority Framework v1.3 preprint, Layered Authority Framework math spine, Papers 020, 023, 024, 025, 026.

Appendix A — Source Consolidation Notes

This paper consolidates four overlapping source drafts:

1. `021_Finite_Authority_Reasoning_Theory.md`
2. `022_A Theory of Finite Authority of Large Language Models.md`
3. `003_Layered Authority Framework_and_the_Authority_Boundary_of_Formal_Computation.md`
4. `005_Finite_Authority_Reasoning_Theory.md`

**Numbering-bridge note (v1.1).** The four source-draft titles above are *pre-renumber* draft names. In the current repository numbering, papers `003`, `005`, `021`, and `022` are unrelated works (see `published/number_crosswalk_20260609.md`); the drafts listed here were absorbed into this paper and do not exist as separate published papers.

The Layered Authority Framework documents are imported as controlling references (paths current as of v1.1; the paper was drafted against Layered Authority Framework v1.2):

1. `999_Layered Authority Framework/v1.3_preprint.md` (controlling preprint; contains the Layered Authority Framework theorem ledger tables — there is no separate `theorem_ledger.md` in `999_Layered Authority Framework/`)
2. `999_Layered Authority Framework/math_spine.md`
3. `omega_engine/research/encyclopedia/archived_research/encyclopedia_anomalon/` files `08`–`37` (LLM-spine T1–T15 companion theorem files; `Status: PROVED-PROSE` at home). **Path corrected this pass:** earlier revisions cited `research/archive/encyclopedia_anomalon/`, which does not exist in the repository. The files do exist, at the path above. Migration into the indexed canonical encyclopedia remains **PL-027-2**.

Material intentionally **not duplicated** here:

- Layered Authority Framework soundness axioms A0–A7 in full;
- Layered Authority Framework role tower proof ledger in full;
- full fifteen-theorem proof files;
- long red-team monograph;
- full engineering protocol;
- detailed Kaggle/Nemotron execution logs;
- full qualia/consciousness packet discussion.

Those belong in companion files or Foundational Research Archive entries.

Appendix B — Minimal Failure Terminals

| Failure terminal | Meaning |
|---|---|
| `NoRepresentation` | input or claim has no declared carrier |
| `ParserInsufficient` | parser cannot extract required structure |
| `CanonicalizerFailure` | canonical form missing or inconsistent |
| `VerifierRejected` | verifier rejects candidate |
| `VerifierFailure` | verifier crashes or cannot decide |
| `AmbiguousAnswerFiber` | more than one accepted canonical answer |
| `ReplayHashMismatch` | replay does not reproduce terminal |
| `EnvironmentMismatch` | replay environment changed |
| `LeakageDetected` | hidden/prohibited information entered |
| `ProvenanceUnknown` | ruleset or example source cannot be trusted |
| `BoundaryInsufficient` | handoff loses evaluator-relevant information |
| `TerminalMismatch` | claimed terminal disagrees with replayed state |
| `CounterfeitPacket` | authority-looking packet lacks valid descent evidence |
| `NonAuthorityTerminal` | packet terminalizes, but not as authority |
| `BudgetUnknown` | finite budget exhausted before authority/refusal |
| `LiftRequired` | current packet cannot decide without declared lift |

Appendix C — Single-Paper Kernel

$$
\boxed{
\begin{aligned}
&\text{Formal systems, LLMs, and agents produce traces.}\\
&\text{Traces are proposals until terminalized.}\\
&\text{Terminalization requires declared finite descent.}\\
&\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}\\
&\text{Authority signs are now forgeable.}\\
&\text{Therefore authority must be replayable, typed, and packet-bound.}
\end{aligned}
}
$$

Appendix D — Claim-Type Ledger

Claim types per `paper_hygiene_standard.md` Part B. This is a consolidation/companion paper: it imports its formal objects and theorems; the standalone companion ledger lives in this paper's directory (`003_finite_authority_claim_ledger.md`).

| # | Claim (location) | Type |
|---|---|---|
| D1 | Authority object, kernel chain, descent packet $D = (K,E,V,\tau,\Lambda)$ (§0, §3) | `[DEFINITION]` — imported. **Finite Descent Verification** owns the Authority type and $\mathsf{IsAuth}$; Layered Authority Framework owns terminalization/non-promotion discipline. This paper owns neither (attribution corrected this pass) |
| D2 | $P_\theta(\gamma \mid x) > 0 \not\Rightarrow \mathsf{Authority}_D(x,a)$ (§2.1) and the claims of §7, §8 | `[NEGATIVE BOUNDARY]` — the cited homes are prose outside this deposit. H1 and H2 are not discharged here |
| D3 | Halt-status separation (§2.2, §13) | `[PROVED]` + `[SCOPE FENCE]` — `halt_alone_not_authority`, `gates_without_witness_not_authority`, `gates_and_witness_authority`. Equalities of `HaltStatus`. Not a theorem about Turing machines, and not $\mathsf{Authority}_D$ |
| D4 | EPK $Z_\theta^{\lambda,\mu}$ (§4) | `[DEFINITION]` — imported (Papers 020/025); explicitly not an authority source (§4.2) |
| D5 | Finite LGGR split (§4.3, §11) | `[PROVED]` — `lggr_has_global_split`, `two_point_lggr`, `three_point_not_lggr`. The quotient-modulo names are not in this deposit |
| D6 | $\mathsf{CertifiedAuthority}_D \iff \bigwedge C_i$ (§6) | `[DEFINITION]` — definitional, as §6 states. The external `certified_iff_all_gates_true` name is not in this deposit. $\mathsf{CertifiedAuthority}_D \Rightarrow \mathsf{Authority}_D$ is **refused** (§6); $\mathsf{Authority}_D \Rightarrow \bigwedge C_i$ is a `[POLICY RULE]`, not a theorem |
| D7 | Gate minimality — removing any $C_i$ admits a known counterfeit/failure mode (§6) | ``OPEN`` — asserted with named failure terminals but no per-gate witness catalog in this paper; obligation **PL-027-1** |
| D8 | Worked example (§6.1) | `[WORKED EXAMPLE]` |
| D9 | Benchmark transfer schema $\chi$, $s_T \ge s_B - \delta(\chi)$ (§9) | `[POLICY RULE]` — states what a transfer claim must supply; not a transfer theorem. The `SpecificationIdentity` this would require is unsupplied (§0.3) |
| D10 | $\Delta_E$ gluing defect; local green / global red (§11) | `[DEFINITION]` + the finite split in D5 + inherited Paper 020/023 cases. Those inherited cases are not re-proved here |
| D11 | Counterfeit-status separation (§14) | `[PROVED]` + `[SCOPE FENCE]` — `residual_surface_counterfeit`, `zero_residual_no_gates`. Equalities of `CounterfeitStatus`, not $\mathsf{Authority}_D$ |
| D12 | Counterfeit contradiction test $\mathsf{ClaimedTerminal} = \mathsf{Exact} \wedge \Phi([\delta_C]) > 0$ (§14) | `[DEFINITION]` (the typed contradiction). Detection-completeness is `[NEGATIVE BOUNDARY]`: the $\Phi$ separation is an open gate, not a check in this deposit |
| D13 | Evaluator sovereignty witness (§15) | `[NEGATIVE BOUNDARY]` — `self_owned_evaluator_boundary_witness` is not in this deposit |
| D14 | $r_G > r_V \Rightarrow$ backlog grows (§14.1) | `[INTERPRETIVE]` — elementary rate argument; no queueing model is claimed |
| D15 | Dominance $\epsilon_T < \epsilon_G$ (§18) | `[NEGATIVE BOUNDARY]` — the cited home is prose outside this deposit. Finite family cover is a modelling assumption, not a theorem here |
| D16 | Kaggle/sweeper evidence reading (§18.1) | `[INTERPRETIVE]` — a reading of evidence files, not a result. Local firewall/replay checks do not imply global deployability |
| D17 | Non-claims (§19, §20) | `[SCOPE FENCE]` |

Appendix E — External Lean4 Design Inventory & Scope Fence

> **SCOPE FENCE — External names are not proofs of this deposit.**
> The table below lists developmental names from `omega_engine/lean4/PaperAF003`. Those files are not in this package. The proved statements of this deposit are in `lean4/FiniteAuthority.lean`, and the Python checks call `code/mod_finite_authority_core.py`.

| Theme | Name cited from outside this deposit | Status |
|---|---|---|
| local dashboard factorization | `local_dashboard_factor_iff` | `[NEGATIVE BOUNDARY]` — file absent |
| paired local/global factorization criterion | `joint_dashboard_factor_iff` | `[NEGATIVE BOUNDARY]` — file absent |
| ordinary LGGR names | `lggr_nonpromotion`, `lggr_witness_and_obstruction` | `[NEGATIVE BOUNDARY]` — file absent. The finite split proved here is `lggr_has_global_split` |
| quotient-modulo LGGR | `joint_dashboard_mod_requires_global_congruence`, `lggr_mod_nonpromotion` | `[NEGATIVE BOUNDARY]` — file absent |
| minimal finite LGGR witness | `minimal_lggr_witness` | `[NEGATIVE BOUNDARY]` — file absent |
| finite gate stack | `certified_iff_all_gates_true`, missing-gate refusal lemmas | `[NEGATIVE BOUNDARY]` — file absent. Not the §6 C1–C8 stack |
| halted-computation name | `halting_does_not_imply_authority` | `[NEGATIVE BOUNDARY]` — file absent. The finite statement proved here is `halt_alone_not_authority` |
| counterfeit-surface name | `surface_signs_do_not_imply_terminalized_authority` | `[NEGATIVE BOUNDARY]` — file absent. The finite statement proved here is `residual_surface_counterfeit` |
| evaluator sovereignty | `self_owned_evaluator_boundary_witness` | `[NEGATIVE BOUNDARY]` — file absent |
| EPK lift-candidate requirements | `licensed_epk_lift_requires_all_fields`, `carrier_change_alone_refuses_epk_lift` | `[NEGATIVE BOUNDARY]` — file absent |

A 2026-07-17 note that `lake build PaperAF003` passed is not re-checked here, because those sources are not in this deposit.

Verification command:

``​`text
py -3.12 verify_deposit.py --test code/tests/test_finite_authority.py --lean
``​`

Revision Notes

Version Note: v1 Pre-Print (June 2026).** Initial public pre-print after consolidation and release-hygiene review. Consolidates earlier private drafts on finite authority, LLM proposal systems, evaluated path kernels, boundary sufficiency, counterfeit descent, and the authority boundary of formal computation. External Lean names from that draft are not files in this deposit. The Lean in this deposit is `lean4/FiniteAuthority.lean`. No generated trace, formal halt, benchmark score, self-critique, tool call, or agent-local validation is claimed to carry authority without declared finite terminal descent.


Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `A1` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `A2` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `A3` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `A4` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `B1` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `B1a` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `B2` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `B3` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `B4` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `C1` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `C1a` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `C2` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `C3` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D1` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D2` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D3` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D3a` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D3b` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D3c` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D4` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D5` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D6` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D7` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D8` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D9` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D10` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D11` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D12` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D13` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D14` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `D15` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `Theme` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |
| `Layered Authority Framework-T15` | sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md` |


```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_monograph.tex`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_monograph.tex`
- sha256: `318269f983e63ba8210b68a6b1dba24caa57b4727c0eba2709fee3898e1ce4ea`
- words: 10823

```tex
% manuscript-sha256: a7af57ec39e56b87c1a9c4a8b4a44d52219931055bb0874c67947e92d6c9bd2b
% spine-sha256: 2e2ddab64ca0b6d487cab39e09658aec7b563c8648ae189ac4c3994c11a84bcd
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
  10pt,
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{color}
\usepackage{fancyvrb}
\newcommand{\VerbBar}{|}
\newcommand{\VERB}{\Verb[commandchars=\\\{\}]}
\DefineVerbatimEnvironment{Highlighting}{Verbatim}{commandchars=\\\{\}}
% Add ',fontsize=\small' for more characters per line
\newenvironment{Shaded}{}{}
\newcommand{\AlertTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\AnnotationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\AttributeTok}[1]{\textcolor[rgb]{0.49,0.56,0.16}{#1}}
\newcommand{\BaseNTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\BuiltInTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{#1}}
\newcommand{\CharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\CommentTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textit{#1}}}
\newcommand{\CommentVarTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\ConstantTok}[1]{\textcolor[rgb]{0.53,0.00,0.00}{#1}}
\newcommand{\ControlFlowTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\DataTypeTok}[1]{\textcolor[rgb]{0.56,0.13,0.00}{#1}}
\newcommand{\DecValTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\DocumentationTok}[1]{\textcolor[rgb]{0.73,0.13,0.13}{\textit{#1}}}
\newcommand{\ErrorTok}[1]{\textcolor[rgb]{1.00,0.00,0.00}{\textbf{#1}}}
\newcommand{\ExtensionTok}[1]{#1}
\newcommand{\FloatTok}[1]{\textcolor[rgb]{0.25,0.63,0.44}{#1}}
\newcommand{\FunctionTok}[1]{\textcolor[rgb]{0.02,0.16,0.49}{#1}}
\newcommand{\ImportTok}[1]{\textcolor[rgb]{0.00,0.50,0.00}{\textbf{#1}}}
\newcommand{\InformationTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\newcommand{\KeywordTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{\textbf{#1}}}
\newcommand{\NormalTok}[1]{#1}
\newcommand{\OperatorTok}[1]{\textcolor[rgb]{0.40,0.40,0.40}{#1}}
\newcommand{\OtherTok}[1]{\textcolor[rgb]{0.00,0.44,0.13}{#1}}
\newcommand{\PreprocessorTok}[1]{\textcolor[rgb]{0.74,0.48,0.00}{#1}}
\newcommand{\RegionMarkerTok}[1]{#1}
\newcommand{\SpecialCharTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\SpecialStringTok}[1]{\textcolor[rgb]{0.73,0.40,0.53}{#1}}
\newcommand{\StringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\VariableTok}[1]{\textcolor[rgb]{0.10,0.09,0.49}{#1}}
\newcommand{\VerbatimStringTok}[1]{\textcolor[rgb]{0.25,0.44,0.63}{#1}}
\newcommand{\WarningTok}[1]{\textcolor[rgb]{0.38,0.63,0.69}{\textbf{\textit{#1}}}}
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% Academic LaTeX preamble for representation abundance is not physical authority.
%
% Typesetting is not evidence for any claim.
% Uses XeLaTeX for comprehensive Unicode and math font support.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Times New Roman}
\setmonofont{Cascadia Mono}[Scale=0.80]
\setmathfont{Latin Modern Math}
\usepackage{newunicodechar}
\newunicodechar{⊕}{\ensuremath{\oplus}}
\newunicodechar{⟨}{\ensuremath{\langle}}
\newunicodechar{⟩}{\ensuremath{\rangle}}
\newunicodechar{∧}{\ensuremath{\wedge}}
\newunicodechar{⊔}{\ensuremath{\sqcup}}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy
\hfuzz=0pt
\vfuzz=0pt
\hbadness=10000
\vbadness=10000

% Preserve Unicode symbols in prose and verbatim code with a local font fallback.
\newfontfamily\paperSymbolFont{Cambria Math}
\newXeTeXintercharclass\paperSymbolClass
\XeTeXcharclass"21CF=\paperSymbolClass
\XeTeXcharclass"2200=\paperSymbolClass
\XeTeXcharclass"2203=\paperSymbolClass
\XeTeXcharclass"2208=\paperSymbolClass
\XeTeXcharclass"2227=\paperSymbolClass
\XeTeXcharclass"2205=\paperSymbolClass
\XeTeXcharclass"2295=\paperSymbolClass
\XeTeXcharclass"2294=\paperSymbolClass
\XeTeXcharclass"27E8=\paperSymbolClass
\XeTeXcharclass"27E9=\paperSymbolClass
\XeTeXcharclass"1D53D=\paperSymbolClass
\XeTeXcharclass"1D54B=\paperSymbolClass
\XeTeXinterchartoks 0 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 0={\endgroup}
\XeTeXinterchartoks 4095 \paperSymbolClass={\begingroup\paperSymbolFont}
\XeTeXinterchartoks \paperSymbolClass 4095={\endgroup}
\XeTeXinterchartokenstate=1

% Long code identifiers in narrow table cells may break without changing tokens.
\DeclareRobustCommand{\texttt}[1]{{\paperSymbolFont\nolinkurl{#1}}}

\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\begin{document}

\begin{center}
{\LARGE\bfseries Finite Authority and Non-Terminal Computation\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.0.3\par
\end{center}

\subsection{Abstract}\label{abstract}

Large Language Models, agentic AI systems, formal programs, and general symbolic machines generate traces. They emit strings, code, plans, proofs, critiques, tool calls, simulations, and candidate answers. None of those traces acquire authority by generation alone. Authority requires finite descent through declared representation, evaluation, verification, replay, obstruction accounting, leakage control, and terminalization.

This paper consolidates four overlapping drafts into one publication-facing companion to the current Layered Authority Framework v1.3 controlling preprint. Earlier drafts were written against Layered Authority Framework v1.2; v1.3 now controls the authority spine and theorem ledger. It does \textbf{not} reproduce the Layered Authority Framework authority spine, proof ledger, or higher-categorical machinery. Those documents control the formal definitions. This paper imports their authority object and compressed kernel, then applies them to LLM reasoning and formal computation.

The central claim is structural. A model output, benchmark score, tool trace, self-critique, program halt, or multi-agent local validation is a proposal unless it descends through a declared finite packet and reaches an authority-bearing terminal. Scaling, prompting, self-critique, benchmarks, tool use, retry, and agent orchestration can improve proposal quality or coverage. None replaces the terminalizer.

The paper develops five consequences: self-critique is not verification; scaling moves proposal mass but does not transfer authority; benchmark scores are packet-local; local agent validation does not compose without boundary sufficiency; and retry saturates unless it changes the evaluated packet. It then connects those results to the older computation boundary: Turing computation supplies the definitive abstraction of formal symbol motion, but halting is a syntactic terminal, not automatically an evidence terminal.

The final sections address the modern security risk: counterfeit descent. Generative systems reduce the cost of imitating authority signs---citations, proof style, JSON certificates, audit logs, institutional language, and review tone---faster than human institutions can scale verification. The defense is not trust in model fluency. The defense is terminalized finite descent: independent verifiers, replayable packets, typed refusals, obstruction signatures, and sovereign terminal gates.

In primitive-difference form, \textbf{Local Green != Global Red} means: a local dashboard may factor through the residual quotient while the paired local/global dashboard does not. This deposit verifies the finite split, the two-point witness, the three-point refusal, the class-increase identity, the halt-status separation, and the counterfeit-status separation in \texttt{lean4/FiniteAuthority.lean}. The quotient-modulo generalization and the evaluator-sovereignty witness are not theorems of this deposit. \texttt{omega\_engine/lean4/PaperAF003} is not bundled here.

\protect\hypertarget{math-E0001-0001}{}{\[
\boxed{
\text{Fluency proposes. Descent authorizes.}
}
\]}

\subsection{Context}\label{context}

\protect\hypertarget{math-E0002-0002}{}{\[
\boxed{
\text{Reasoning authority is not generated. It is terminalized.}
}
\]}

\protect\hypertarget{math-E0003-0003}{}{\[
\boxed{
\text{General symbol manipulation is not autonomous authority.}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{-1}
\tightlist
\item
  Relation to Layered Authority Framework
\end{enumerate}

This paper is a \textbf{companion application}, not a replacement for Layered Authority Framework.

Layered Authority Framework is the controlling authority spine. It defines the Omega Tower, the typed terminal taxonomy, the Kleisli authority normal form, the soundness axioms, the role tower, and the proof ledger. This paper imports those results rather than reprinting them.

\textbf{Ownership split (Finite Descent Verification / Layered Authority Framework / Finite Obstruction Calculus).} Under the tower ownership split, the \textbf{Authority type, the \protect\hypertarget{math-E0004-0004}{}{\(\mathsf{IsAuth}\)} guard, and descent-packet data are owned by Finite Descent Verification}; \textbf{Layered Authority Framework} owns the governance capstone, terminalization discipline, and the authority non-promotion rules; \textbf{Finite Obstruction Calculus} routes and diagnoses obstruction packets and mints no authority. Earlier drafts of this paper attributed the dependent authority object to Layered Authority Framework. That attribution is corrected here: this paper imports the authority object and \protect\hypertarget{math-E0004-0005}{}{\(\mathsf{IsAuth}\)} from \textbf{Finite Descent Verification}, and imports terminalization and non-promotion discipline from \textbf{Layered Authority Framework}. It owns neither, and it mints neither.

\textbf{Reference lineage (v1.1 note).} This paper was drafted against Layered Authority Framework v1.2. The controlling preprint is now \texttt{999\_Layered\ Authority\ Framework/v1.3\_preprint.md} (which contains the Layered Authority Framework theorem ledger tables; \texttt{999\_Layered\ Authority\ Framework/} carries no separate ledger file), together with \texttt{999\_Layered\ Authority\ Framework/math\_spine.md}. The LLM-spine theorem files for T1--T15 (§5) live at \texttt{omega\_engine/research/encyclopedia/archived\_research/encyclopedia\_anomalon/} (files \texttt{08}--\texttt{37}). \textbf{Path correction (this pass).} Earlier revisions cited these files at \texttt{research/archive/encyclopedia\_anomalon/}; that path does not exist in the repository (nor does \texttt{omega\_engine/research/archive/}). The files themselves are present at the corrected path above and were read in this pass. \textbf{Status of those homes (verified, not assumed).} They carry \texttt{Status:\ PROVED-PROSE} --- prose proofs, not mechanized --- and \texttt{archived\_research/} is a harvest folder, not the indexed canonical encyclopedia (\texttt{encyclopedia/indexes/by\_layer.md}, \texttt{indexes/ledgers/}). Verifying and migrating them remains open as \textbf{PL-027-2}. \textbf{Namespace note:} this paper's T1--T15 are the \emph{LLM-spine} theorems; they are distinct from the \texttt{Layered\ Authority\ Framework-T*} identifiers used inside the Layered Authority Framework v1.3 ledger (e.g., Layered Authority Framework-T15 is a different result from this paper's T15). One v1.3 change is load-bearing here: v1.3 declares a \textbf{Known Gate} --- the gauge \protect\hypertarget{math-E0005-0006}{}{\(\Phi\)} is \emph{assumed}, not proved, positive-definite on nonzero quotient classes --- which conditions the counterfeit-detection test of §14 (see the hedge there).

The imported compressed kernel is:

\protect\hypertarget{math-E0006-0007}{}{\[
\boxed{
\text{Difference}\to\text{Repair}\to\text{Quotient}\to\text{Closure}\to\text{Authority}.
}
\]}

\textbf{Root fence.} This arrow chain is a pipeline of declared packet stages. It is \textbf{not} a genesis order and \textbf{not} a derivation of the system from a single primitive. \texttt{Difference} here names the \textbf{non-sameness aspect of an admitted cut}, co-admitted with that cut's exhibited-retention aspect; neither aspect precedes, contains, creates, produces, or explains the other. This paper does not claim that difference alone derives the system, that difference creates structure, or that either requires the other as a prior carrier. The chain is imported; its root pricing is tracked at its home, not re-derived here.

For this paper:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Layered Authority Framework primitive
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
LLM/computation reading
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Difference & parser deltas, verifier failures, local/global mismatch, trace defects \\
Repair & declared transformations preserving the task boundary \\
Quotient & residual distinction modulo admissible repair \\
Closure & failure or success of local residuals to glue globally \\
Authority & finite terminalization under a declared verifier and terminalizer \\
\end{longtable}

The controlling authority object --- \textbf{Finite Descent Verification-owned, imported here, defined by neither this paper nor Layered Authority Framework} --- is:

\protect\hypertarget{math-E0007-0008}{}{\[
\boxed{
\mathsf{Authority}_S(x)
:=
\Sigma(t:\mathbb T_S)
\bigl(
\Pi_S^\sharp(x)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_S(t)
\bigr).
}
\]}

This paper uses the same object in the LLM-specific form:

\protect\hypertarget{math-E0008-0009}{}{\[
\mathsf{Authority}_D(x,a)
:=
\Sigma(t:\mathbb T_D)
\bigl(
\Pi_D^\sharp(x,a)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_D(t)
\bigr).
\]}

Here \protect\hypertarget{math-E0009-0010}{}{\(D\)} is the declared descent packet for a task, model output, program trace, or benchmark claim.

\textbf{Non-duplication rule.} This paper does not restate the full Layered Authority Framework theorem ledger. It summarizes only the LLM/computation consequences needed for a reader to apply the finite-authority discipline.

This paper owns the consolidation, terminology, and LLM/computation-facing exposition. It does not own the Finite Descent Verification authority object, the Layered Authority Framework terminalization discipline, the EPK theorem, or the T1--T15 theorem proofs.

\textbf{Scope of Mechanization \& Verification Grounding.} \texttt{lean4/FiniteAuthority.lean} mechanizes the finite statements named in the claim ledger (D1, D5, D6, D16). \texttt{code/tests/test\_finite\_authority.py} calls the shipped checkers in \texttt{code/mod\_finite\_authority\_core.py} on those same finite cases. \texttt{PaperAF003} is not in this deposit. The halt and counterfeit theorems are equalities of finite enumerations. They are not \protect\hypertarget{math-E0010-0011}{}{\(\mathsf{Authority}_D\)}, they do not use the §6 C1--C8 stack as a Lean structure, and they discharge no Finite Descent Verification obligation.

0.1 Verifier Soundness Is the Trust Root

All authority in this paper is verifier-relative. Layered Authority Framework does not declare V sound by fiat. It exposes V as the trust root and prevents proposal systems from silently replacing it.

0.2 Authority Scope Typing

``Verifier-relative'' is a scope, and this paper now names it. Every occurrence of \protect\hypertarget{math-E0010-0012}{}{\(\mathsf{Authority}_D\)}, \protect\hypertarget{math-E0011-0013}{}{\(\mathsf{CertifiedAuthority}_D\)}, ``certified'', and ``terminalized'' in this paper is to be read at exactly one of these scopes:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Scope
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Available here?
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Meaning
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{ContractAuthority} & \textbf{yes, where a packet \protect\hypertarget{math-E0009-0014}{}{\(D\)} is declared} & the claim satisfies a declared, replayable contract --- the packet fields of §3, discharged and logged per §17 \\
\texttt{VerifierScopedAuthority} & \textbf{yes, relative to a declared \protect\hypertarget{math-E0012-0015}{}{\(V\)}} & the claim survives descent under a \emph{named} verifier \protect\hypertarget{math-E0012-0016}{}{\(V\)}, and inherits every unsoundness of \protect\hypertarget{math-E0012-0017}{}{\(V\)} (§0.1, §16 fatal row) \\
\texttt{SemanticAuthority} & \textbf{NO --- UNAVAILABLE} & that the claim is \emph{true}. This paper declares \textbf{no semantic adapter}, so this scope is not available at any degree of this paper and is not claimed anywhere in it \\
\end{longtable}

\protect\hypertarget{math-E0010-0018}{}{\(\mathsf{Authority}_D\)} is therefore always \texttt{ContractAuthority} ∧ \texttt{VerifierScopedAuthority}, never \texttt{SemanticAuthority}. §20's closing claim, §6's gate stack, and §21's conclusion are all to be read at that scope. The paper's own §15 already says this in prose --- ``we moved trust from an opaque generative system \ldots{} to a declared, inspectable, replayable finite predicate over a specific packet'' --- and §16's ``Verifier regress'' row prices the residue. \textbf{An exact repair, a green gate vector, or a signed terminal does not imply semantic truth.}

0.3 What Authority-Bearing Use Requires

This paper is an authority paper, so it must state its own price. Nothing in this paper mints authority. Any \emph{authority-bearing} use of its results --- anything that would let a terminal act on a claim --- requires all of the following, and this paper supplies only the ones marked:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Requirement
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Supplied here?
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{SpecificationIdentity} --- which spec is being certified, fixed and named & \textbf{no.} §9's transport map \protect\hypertarget{math-E0013-0019}{}{\(\chi\)} is the same concern, left as a declared obligation, not a typed object \\
\texttt{DetectorAdequacy} --- the detectors protect the distinctions the claim needs & \textbf{no.} See the warning below; this is the sharpest gap in the paper \\
\texttt{ExhaustionWitness} --- the accepted set was actually exhausted, not sampled & \textbf{no.} Required by gate C5 / §12.1; see the note there \\
\texttt{EvidenceCeiling} --- the declared bound past which evidence stops & \textbf{partial.} Named as a terminal (§13) and as \texttt{BudgetUnknown} (Appendix B); not required as a packet field \\
\texttt{ReplayWitness} --- the descent path reruns and reproduces the terminal & \textbf{yes.} §12.2, gate C6, §17 log fields \\
\texttt{Terminalizer} --- a declared \protect\hypertarget{math-E0014-0020}{}{\(\tau\)} mapping verified states to typed status & \textbf{yes.} §3, gate C8, §17 \\
\texttt{IsAuth} --- the Finite Descent Verification guard on the terminal & \textbf{no.} Imported and displayed in §0; never constructed in this paper, and absent from its Lean module (see the formalization firewall) \\
\end{longtable}

\textbf{Detector adequacy warning.} A replayable detector/profile is not automatically adequate for a claim. \textbf{A collapsing detector can make every profile exact.} Any authority-bearing Layered Authority Framework use requires a \texttt{DetectorAdequacy} certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope. This paper carries no such certificate, and the gap is live rather than theoretical: §16 already books ``Parser insufficiency'' and ``Canonicalizer collapse'' as serious attacks. A constant-true relation would be a collapsed detector, and this deposit does not count that witness as a proof. A green C2/C3/C5 therefore certifies nothing until the detector behind it is shown adequate.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Claim Discipline
\end{enumerate}

This paper is an authority theory for proposal systems. It is not a theory of consciousness, not a proof of general intelligence, not a refutation of Turing computation, and not a claim that all truth is finite.

Its claims are narrow:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  A generated trace is a proposal.
\item
  A proposal does not become authority unless it descends through a declared finite packet.
\item
  No proposal process may serve as the terminal authority for its own output unless the verifier and terminalizer are separately declared, replayable, and included in the explicit trust root.
\item
  Scale, prompting, tool use, self-critique, benchmarks, retries, and agent orchestration may improve proposal quality or coverage, but none replaces the terminalizer.
\item
  Formal computation may halt, but halting is not by itself authority.
\item
  Public authority claims must disclose the packet: representation, evaluator, verifier, replay, leakage/provenance boundary, residuals, and terminal status.
\end{enumerate}

\protect\hypertarget{math-E0015-0021}{}{\[
\boxed{
\begin{gathered}\text{A generated claim is not authority until it survives finite descent}\\
\text{through a declared evaluator.}\end{gathered}
}
\]}

\subsubsection{1.1 Why a Researcher Should Care}\label{why-a-researcher-should-care}

Three live engineering failures motivate this paper, and all three are category errors of the same kind. (1) Agent pipelines ship when every local validator is green and fail globally --- the local/global gluing defect of §11 --- and postmortems blame the model instead of the missing boundary object. (2) Benchmark scores are routinely transported to deployment tasks with no declared transport map, so procurement and safety cases inherit numbers that certify only survival inside the benchmark packet (§9). (3) Generative systems now produce authority-\emph{looking} artifacts --- citations, audit logs, JSON certificates --- cheaper than institutions can verify them (§14), so any review process that screens on the \emph{signs} of verification is already counterfeit-vulnerable. The paper gives each failure a typed name, a place in one descent discipline, and a concrete gate that would have refused it.

\subsubsection{1.2 Related Work and Positioning}\label{related-work-and-positioning}

Nearest neighbors, and how this paper differs:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\item
  \textbf{Proof-carrying code} (Necula, \emph{Proof-Carrying Code}, POPL 1997). The closest engineering ancestor: the artifact ships with a checkable certificate, and trust sits in a small verifier rather than the producer. This paper generalizes the pattern from code+proof to arbitrary proposal traces, and adds the packet fields PCC does not model: replay, leakage/provenance boundary, residual ledger, and typed refusal.
\item
  \textbf{Social-process critique of verification} (DeMillo, Lipton \& Perlis, \emph{Social Processes and Proofs of Theorems and Programs}, CACM 22(5), 1979). They argued mechanical proof does not create belief; authority is social. This paper accepts the gap but inverts the response: instead of abandoning mechanical authority, it narrows authority to what a declared finite packet can terminalize, and types everything else as proposal.
\item
  \textbf{LLM-as-judge} (Zheng et al., \emph{Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena}, NeurIPS 2023 Datasets \& Benchmarks; arXiv:2306.05685). Empirically useful evaluator surrogates. In this paper's terms an LLM judge is another proposal law: usable inside a packet only if declared as the evaluator, never as a self-terminalizing authority (§15; LLM-as-evaluator circularity is a fatal row of §16).
\item
  \textbf{Limits of self-correction} (Huang et al., \emph{Large Language Models Cannot Self-Correct Reasoning Yet}, ICLR 2024; arXiv:2310.01798). Empirical evidence that intrinsic self-critique fails to improve reasoning reliably --- the empirical face of §7's structural claim that self-critique is \protect\hypertarget{math-E0016-0022}{}{\(P_\theta \circ P_\theta\)} and never escapes the proposal type.
\item
  \textbf{Internal:} Layered Authority Framework (\texttt{999\_Layered\ Authority\ Framework/}, controlling); Papers 020/023/025 (EPK composition calculus --- §4 and §11 import their objects); Paper 024 (machine-checked Authority Firewall); Paper 026 (downstream residual classification of what survives closure).
\item
  Proposal Systems
\end{enumerate}

A \textbf{proposal system} is any system that emits candidate claims before those claims have been externally terminalized. LLMs are proposal systems. Programs are proposal systems when their outputs require verification. Humans, institutions, laboratories, courts, markets, and proof assistants can also behave as proposal systems when they generate claims that require evaluation.

This is a structural analogy, not an ontological equivalence. Human beings are embodied biological agents. LLMs are parameterized generative models. Turing machines are formal symbol systems. They are not the same kind of thing. But in public authority contexts, all can emit proposals that require a finite packet before they become shared authority.

\subsubsection{2.1 LLMs as Proposal Laws}\label{llms-as-proposal-laws}

Let \protect\hypertarget{math-E0017-0023}{}{\(M\)} be an LLM with parameters \protect\hypertarget{math-E0018-0024}{}{\(\theta\)}. Given input \protect\hypertarget{math-E0019-0025}{}{\(x\)}, the model defines a proposal law:

\protect\hypertarget{math-E0020-0026}{}{\[
P_\theta(\gamma\mid x),
\]}

where \protect\hypertarget{math-E0021-0027}{}{\(\gamma\)} is a finite trace: tokens, tool calls, code edits, reasoning steps, or emitted actions. An extracted answer is:

\protect\hypertarget{math-E0022-0028}{}{\[
a=\operatorname{extract}(\gamma).
\]}

The model can increase the probability of useful traces. It can generate long chains of apparent reasoning. It can call tools. It can critique itself. But the proposal law remains a proposal law.

\protect\hypertarget{math-E0023-0029}{}{\[
\boxed{
P_\theta(\gamma\mid x)>0
\not\Rightarrow
\mathsf{Authority}_D(x,a).
}
\]}

\subsubsection{2.2 Formal Programs as Proposal Traces}\label{formal-programs-as-proposal-traces}

A formal computation also emits traces. A program may halt and return an output. In the classical Turing model, halting is a syntactic terminal: execution reaches a halt state under the declared transition function. Layered Authority Framework asks a different question:

\protect\hypertarget{math-E0024-0030}{}{\[
\boxed{
\begin{gathered}\text{Does the halted output carry terminal evidence under a declared}\\
\text{authority packet?}\end{gathered}
}
\]}

If no verifier, evidence object, replay record, and authority-bearing terminalizer are supplied, the output remains a syntactic result, not an authority-bearing computation.

\protect\hypertarget{math-E0025-0031}{}{\[
\boxed{
\mathsf{Turing\ Halting}
\not\Rightarrow
\mathsf{Authority}.
}
\]}

This is not a rejection of computation theory. It is a boundary on authority promotion.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{2}
\tightlist
\item
  Finite Descent Packets
\end{enumerate}

A proposal becomes eligible for authority only through a finite descent packet:

\protect\hypertarget{math-E0026-0032}{}{\[
D=(K,E,V,\tau,\Lambda).
\]}

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Packet field
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Meaning
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\protect\hypertarget{math-E0027-0033}{}{\(K\)} & representation regime / finite carrier \\
\protect\hypertarget{math-E0028-0034}{}{\(E\)} & evaluator projection over traces or candidates \\
\protect\hypertarget{math-E0012-0035}{}{\(V\)} & verifier satisfying declared independence, determinism, and replayability \\
\protect\hypertarget{math-E0014-0036}{}{\(\tau\)} & terminalizer mapping verified states into authority/refusal/lift statuses \\
\protect\hypertarget{math-E0029-0037}{}{\(\Lambda\)} & lift / retry / repair discipline with typed residuals \\
\end{longtable}

The packet must also provide replay evidence, obstruction accounting, leakage/provenance boundaries, and typed refusal when any gate fails.

A practical LLM packet usually includes:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  input schema;
\item
  parser;
\item
  canonicalizer;
\item
  verifier;
\item
  answer-fiber check;
\item
  replay record;
\item
  leakage/provenance audit;
\item
  residual ledger;
\item
  terminalizer.
\end{enumerate}

\protect\hypertarget{math-E0030-0038}{}{\[
\boxed{
\begin{gathered}\text{A proposal is not an authority. To bridge the gap, one must supply the}\\
\text{packet.}\end{gathered}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{3}
\tightlist
\item
  Evaluated Path Kernel
\end{enumerate}

The canonical finite trace representation for LLM authority claims is the \textbf{Evaluated Path Kernel}:

\protect\hypertarget{math-E0031-0039}{}{\[
\boxed{
Z_\theta^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
e^{-\lambda C[\gamma]-\mu R[\gamma]}.
}
\]}

where:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Symbol
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Meaning
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\protect\hypertarget{math-E0032-0040}{}{\(\Gamma_{x\to y}\)} & finite traces from input \protect\hypertarget{math-E0019-0041}{}{\(x\)} to extracted output \protect\hypertarget{math-E0033-0042}{}{\(y\)} \\
\protect\hypertarget{math-E0034-0043}{}{\(P_\theta(\gamma\mid x)\)} & proposal mass assigned by the model \\
\protect\hypertarget{math-E0035-0044}{}{\(E(\gamma)\)} & evaluator projection, often \protect\hypertarget{math-E0036-0045}{}{\(0/1\)} \\
\protect\hypertarget{math-E0037-0046}{}{\(C[\gamma]\)} & cost of the trace \\
\protect\hypertarget{math-E0038-0047}{}{\(R[\gamma]\)} & residual risk / unresolved obstruction \\
\protect\hypertarget{math-E0039-0048}{}{\(\lambda,\mu\ge0\)} & cost and risk sensitivities \\
\protect\hypertarget{math-E0040-0049}{}{\(Z_\theta^{\lambda,\mu}\)} & accepted proposal mass \\
\end{longtable}

\textbf{Exact Rational Pade Surrogate (Implementation Formulation).} In exact rational arithmetic on \protect\hypertarget{math-E0041-0050}{}{\(\mathbb{Q}\)}, the exponential discounting kernel is represented by its first-order rational Pade surrogate: \protect\hypertarget{math-E0042-0051}{}{\[
Z_{\theta,\text{rat}}^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
\frac{1}{1 + \lambda C[\gamma] + \mu R[\gamma]}.
\]} Both kernels are monotonically non-increasing in cost \protect\hypertarget{math-E0043-0052}{}{\(C\)} and residual risk \protect\hypertarget{math-E0044-0053}{}{\(R\)}, strictly positive for non-negative inputs, and vanish as \protect\hypertarget{math-E0045-0054}{}{\(C, R \to \infty\)}. The reference Python module implements both the continuous exponential kernel and the exact rational surrogate.

The EPK is \textbf{not} a source of authority. It is a representation of proposal mass after evaluator projection and cost/residual suppression. Authority still descends through Finite Descent Verification-style terminalization.

\subsubsection{4.1 What the Kernel Is}\label{what-the-kernel-is}

The kernel is:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  a finite weighted sum over traces;
\item
  a way to compare accepted proposal mass under a declared evaluator;
\item
  a representation of how prompting, scaling, tools, cost, and residuals change proposal geometry;
\item
  a finite shadow of richer path-like reasoning structures.
\end{enumerate}

\subsubsection{4.2 What the Kernel Is Not}\label{what-the-kernel-is-not}

The kernel is not quantum mechanics, not a Born rule, not a physical path integral, not a proof of consciousness, and not a truth functional. If \protect\hypertarget{math-E0028-0055}{}{\(E\)} is wrong, \protect\hypertarget{math-E0046-0056}{}{\(Z_\theta\)} can be high for wrong answers.

\protect\hypertarget{math-E0047-0057}{}{\[
\boxed{
\begin{gathered}\text{High accepted proposal mass under a bad evaluator is still bad}\\
\text{authority.}\end{gathered}
}
\]}

\subsubsection{4.3 Primitive-Difference LGGR Theorem}\label{primitive-difference-lggr-theorem}

Let \protect\hypertarget{math-E0048-0058}{}{\(P\)} be a primitive difference object on claims, with zero relation \protect\hypertarget{math-E0049-0059}{}{\(x\sim_P y\)} and residual quotient \protect\hypertarget{math-E0050-0060}{}{\(Q_P\)}. Let

\protect\hypertarget{math-E0051-0061}{}{\[
L:X\to\mathcal L,\qquad G:X\to\mathcal G
\]}

be a local dashboard and a global verdict. If \protect\hypertarget{math-E0052-0062}{}{\(L\)} is invariant on zero-difference classes, but some zero-related pair disagrees globally,

\protect\hypertarget{math-E0053-0063}{}{\[
x\sim_P y,\qquad G(x)\ne G(y),
\]}

then the local dashboard descends:

\protect\hypertarget{math-E0054-0064}{}{\[
\exists \bar L:Q_P\to\mathcal L,\quad
\bar L([z])=L(z),
\]}

while the paired local/global dashboard does not:

\protect\hypertarget{math-E0055-0065}{}{\[
\neg\exists H:Q_P\to\mathcal L\times\mathcal G,\quad
H([z])=(L(z),G(z)).
\]}

This is the precise finite meaning of the slogan:

\protect\hypertarget{math-E0056-0066}{}{\[
\boxed{
\text{Local Green } \ne \text{ Global Red}.
}
\]}

The finite statement proved in this deposit is \texttt{lggr\_has\_global\_split}: if the local color is constant on a declared relation and the joint local/global color is not, then some related pair shares a local color and differs in verdict. \texttt{two\_point\_lggr} is the two-point witness. \texttt{three\_point\_not\_lggr} is the three-point carrier on which the local color is not constant, so the obstruction flag is false. The Python checker is \texttt{LGGRObstruction.verify\_lggr\_obstruction}.

The names \texttt{local\_dashboard\_factor\_iff}, \texttt{joint\_dashboard\_factor\_iff}, \texttt{lggr\_nonpromotion}, \texttt{lggr\_witness\_and\_obstruction}, and \texttt{minimal\_lggr\_witness} are not in this deposit. A witness that sets the relation to the constant true, and is therefore green because it protects no distinction, is not a theorem here.

The quotient-modulo generalization is not a theorem of this deposit. The names \texttt{joint\_dashboard\_mod\_requires\_global\_congruence} and \texttt{lggr\_mod\_nonpromotion} are absent. Local dashboards remain evidence projections in the prose. That sentence is not a Lean theorem here.

\subsubsection{4.4 Constructive Resolution: Minimal Verdict-Preserving Refinement}\label{constructive-resolution-minimal-verdict-preserving-refinement}

While the LGGR obstruction shows that a local quotient dashboard \protect\hypertarget{math-E0057-0067}{}{\(q: X \twoheadrightarrow Q\)} may fail to factor a global verdict \protect\hypertarget{math-E0058-0068}{}{\(G: X \to Y\)}, this boundary failure can be resolved constructively by determining the minimal refinement of \protect\hypertarget{math-E0059-0069}{}{\(Q\)} through which \protect\hypertarget{math-E0060-0070}{}{\(G\)} descends.

\textbf{Definition (Verdict-Preserving Refinement Relation).} Let \protect\hypertarget{math-E0061-0071}{}{\(X\)} be a declared finite carrier, \protect\hypertarget{math-E0057-0072}{}{\(q: X \twoheadrightarrow Q\)} a quotient map, and \protect\hypertarget{math-E0058-0073}{}{\(G: X \to Y\)} a verdict map. Define the equivalence relation \protect\hypertarget{math-E0062-0074}{}{\(\sim_*\)} on \protect\hypertarget{math-E0061-0075}{}{\(X\)} by: \protect\hypertarget{math-E0063-0076}{}{\[
x \sim_* y \iff q(x) = q(y) \land G(x) = G(y).
\]}

\textbf{Theorem (Coarsest Refinement).} 1. The quotient \protect\hypertarget{math-E0064-0077}{}{\(X / {\sim_*}\)} preserves the existing quotient (\protect\hypertarget{math-E0065-0078}{}{\(x \sim_* y \implies q(x) = q(y)\)}), and \protect\hypertarget{math-E0060-0079}{}{\(G\)} descends to a well-defined map \protect\hypertarget{math-E0066-0080}{}{\(G_* : X / {\sim_*} \to Y\)}. 2. \protect\hypertarget{math-E0064-0081}{}{\(X / {\sim_*}\)} is the unique coarsest equivalence relation with these properties: if \protect\hypertarget{math-E0067-0082}{}{\(\sim'\)} refines \protect\hypertarget{math-E0068-0083}{}{\(q\)} and \protect\hypertarget{math-E0060-0084}{}{\(G\)} descends through \protect\hypertarget{math-E0069-0085}{}{\(X / {\sim'}\)}, then \protect\hypertarget{math-E0070-0086}{}{\(\sim' \subseteq \sim_*\)}. 3. The exact increase in the number of equivalence classes is given by: \protect\hypertarget{math-E0071-0087}{}{\[
|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1).
\]} 4. Every required class split admits an explicit witness: a pair \protect\hypertarget{math-E0072-0088}{}{\((x, y) \in q^{-1}(u)\)} such that \protect\hypertarget{math-E0073-0089}{}{\(q(x) = q(y)\)} while \protect\hypertarget{math-E0074-0090}{}{\(G(x) \neq G(y)\)}.

\emph{Proof.} (1) If \protect\hypertarget{math-E0075-0091}{}{\(x \sim_* y\)}, then \protect\hypertarget{math-E0073-0092}{}{\(q(x) = q(y)\)} by definition, so the partition induced by \protect\hypertarget{math-E0062-0093}{}{\(\sim_*\)} refines \protect\hypertarget{math-E0059-0094}{}{\(Q\)}. Furthermore, \protect\hypertarget{math-E0076-0095}{}{\(x \sim_* y \implies G(x) = G(y)\)}, so the map \protect\hypertarget{math-E0077-0096}{}{\(G_*([x]_{\sim_*}) := G(x)\)} is single-valued and well-defined. (2) Let \protect\hypertarget{math-E0067-0097}{}{\(\sim'\)} be any equivalence relation on \protect\hypertarget{math-E0061-0098}{}{\(X\)} such that \protect\hypertarget{math-E0078-0099}{}{\(x \sim' y \implies q(x) = q(y)\)} and \protect\hypertarget{math-E0079-0100}{}{\(x \sim' y \implies G(x) = G(y)\)}. Then \protect\hypertarget{math-E0080-0101}{}{\(x \sim' y \implies (q(x) = q(y) \land G(x) = G(y)) \implies x \sim_* y\)}. Hence \protect\hypertarget{math-E0070-0102}{}{\(\sim' \subseteq \sim_*\)}, which establishes that \protect\hypertarget{math-E0062-0103}{}{\(\sim_*\)} is the coarsest such refinement. (3) For each \protect\hypertarget{math-E0081-0104}{}{\(u \in Q\)}, its fiber \protect\hypertarget{math-E0082-0105}{}{\(q^{-1}(u) \subseteq X\)} is partitioned by \protect\hypertarget{math-E0062-0106}{}{\(\sim_*\)} into classes corresponding to the distinct values in \protect\hypertarget{math-E0083-0107}{}{\(G(q^{-1}(u))\)}. The number of such sub-classes is precisely \protect\hypertarget{math-E0084-0108}{}{\(|G(q^{-1}(u))|\)}. Summing over all \protect\hypertarget{math-E0081-0109}{}{\(u \in Q\)}, \protect\hypertarget{math-E0085-0110}{}{\(|X / {\sim_*}| = \sum_{u \in Q} |G(q^{-1}(u))|\)}. Subtracting \protect\hypertarget{math-E0086-0111}{}{\(|Q| = \sum_{u \in Q} 1\)} yields \protect\hypertarget{math-E0087-0112}{}{\(|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1)\)}. (4) Whenever \protect\hypertarget{math-E0088-0113}{}{\(|G(q^{-1}(u))| > 1\)}, there exist at least two distinct values \protect\hypertarget{math-E0089-0114}{}{\(v_a \neq v_b \in G(q^{-1}(u))\)}. Selecting any \protect\hypertarget{math-E0090-0115}{}{\(x \in q^{-1}(u) \cap G^{-1}(v_a)\)} and \protect\hypertarget{math-E0091-0116}{}{\(y \in q^{-1}(u) \cap G^{-1}(v_b)\)} provides the witness: \protect\hypertarget{math-E0092-0117}{}{\(q(x) = q(y) = u\)} but \protect\hypertarget{math-E0093-0118}{}{\(G(x) = v_a \neq v_b = G(y)\)}. \protect\hypertarget{math-E0094-0119}{}{\(\square\)}

This constructive refinement converts the LGGR negative obstruction into a deterministic recipe for identifying exactly which boundary distinctions must be retained. \texttt{increase\_formula} verifies the class-increase identity for nonempty verdict fibers. \texttt{compute\_minimal\_verdict\_refinement} is the shipped checker, and \texttt{test\_minimal\_verdict\_refinement\_derivation} calls it. The coarsest refinement sentence above is this prose argument. It is not a theorem of \texttt{lean4/FiniteAuthority.lean}.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{4}
\tightlist
\item
  Imported Fifteen-Theorem LLM Spine
\end{enumerate}

The following is an imported theorem map from the archived LLM-spine companion files. This paper uses it as a dependency map, not as a self-contained proof ledger. Republication of theorem-grade claims requires either bundling those files or migrating them into the canonical encyclopedia.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
ID
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Result
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Role in this paper
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
T1 & Proposal Non-Authority & generation does not authorize \\
T2 & Self-Critique Non-Verification & model critique is still proposal \\
T3 & Scaling Non-Transfer & scale moves proposal mass \\
T4 & Benchmark Packet Non-Transfer & scores are packet-local \\
T5 & Prompting as Perturbation & prompts change proposal distribution \\
T6 & Tool Use as Path Extension & tools extend trace space \\
T7 & Agent Boundary Non-Composition & local green does not compose \\
T8 & Boundary Sufficiency & handoffs need evaluator-relevant preservation \\
T9 & Retry Saturation & blind retry has diminishing returns \\
T10 & Answer Fiber Terminalization & unique accepted answer required \\
T11 & Replay Authority & certification requires replay \\
T12 & Leakage-Free Evaluation & visible-input derivation matters \\
T13 & Counterfeit Descent & forged authority signs must be detected \\
T14 & Finite Authority Closure & complete gate stack is required \\
T15 & Finite Terminalization Dominance & terminalized local solvers can dominate under measured conditions \\
\end{longtable}

The dependency shape is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{graph TD}
\NormalTok{    T1["T1 Proposal Non{-}Authority"]}
\NormalTok{    T10["T10 Answer Fiber Terminalization"]}
\NormalTok{    T12["T12 Leakage{-}Free Evaluation"]}

\NormalTok{    T2["T2 Self{-}Critique Non{-}Verification"]}
\NormalTok{    T3["T3 Scaling Non{-}Transfer"]}
\NormalTok{    T5["T5 Prompting Perturbation"]}
\NormalTok{    T6["T6 Tool Path Extension"]}
\NormalTok{    T8["T8 Boundary Sufficiency"]}
\NormalTok{    T11["T11 Replay Authority"]}

\NormalTok{    T4["T4 Benchmark Non{-}Transfer"]}
\NormalTok{    T7["T7 Agent Boundary Non{-}Composition"]}
\NormalTok{    T9["T9 Retry Saturation"]}

\NormalTok{    T13["T13 Counterfeit Descent"]}
\NormalTok{    T14["T14 Finite Authority Closure"]}
\NormalTok{    T15["T15 Finite Terminalization Dominance"]}

\NormalTok{    T1 {-}{-}\textgreater{} T2}
\NormalTok{    T1 {-}{-}\textgreater{} T3}
\NormalTok{    T1 {-}{-}\textgreater{} T5}
\NormalTok{    T1 {-}{-}\textgreater{} T6}
\NormalTok{    T1 {-}{-}\textgreater{} T8}
\NormalTok{    T1 {-}{-}\textgreater{} T13}
\NormalTok{    T1 {-}{-}\textgreater{} T14}

\NormalTok{    T3 {-}{-}\textgreater{} T4}
\NormalTok{    T3 {-}{-}\textgreater{} T9}
\NormalTok{    T8 {-}{-}\textgreater{} T7}
\NormalTok{    T10 {-}{-}\textgreater{} T11}
\NormalTok{    T10 {-}{-}\textgreater{} T14}
\NormalTok{    T11 {-}{-}\textgreater{} T13}
\NormalTok{    T11 {-}{-}\textgreater{} T14}
\NormalTok{    T12 {-}{-}\textgreater{} T13}
\NormalTok{    T12 {-}{-}\textgreater{} T14}
\NormalTok{    T13 {-}{-}\textgreater{} T14}
\NormalTok{    T14 {-}{-}\textgreater{} T15}
\end{Highlighting}
\end{Shaded}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{5}
\tightlist
\item
  Finite Authority Closure
\end{enumerate}

For an LLM output \protect\hypertarget{math-E0095-0120}{}{\(a\)} on input \protect\hypertarget{math-E0019-0121}{}{\(x\)}, certified authority relative to a declared packet \protect\hypertarget{math-E0009-0122}{}{\(D\)} requires the complete gate stack:

\protect\hypertarget{math-E0096-0123}{}{\[
\boxed{
\mathsf{CertifiedAuthority}_D(x,a)
\iff
\bigwedge_{i=1}^{8} C_i.
}
\]}

The equivalence is definitional. The stronger minimality claim --- that removing each gate admits a concrete counterfeit or failure mode --- is open until the per-gate witness catalog PL-027-1 is supplied.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Gate
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Condition
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Failure terminal
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
C1 & proposal generated & \texttt{ProposalFailure} \\
C2 & parseable output & \texttt{ExtractionFailure} / \texttt{ParserInsufficient} \\
C3 & canonicalization succeeds & \texttt{CanonicalizerFailure} / \texttt{CanonicalizerAmbiguity} \\
C4 & verifier accepts & \texttt{VerifierRejected} / \texttt{VerifierFailure} \\
C5 & unique answer fiber & \texttt{NoAccepted} / \texttt{AmbiguousAnswerFiber} \\
C6 & replay confirms & \texttt{ReplayHashMismatch} / \texttt{EnvironmentMismatch} \\
C7 & leakage/provenance boundary clean & \texttt{LeakageDetected} / \texttt{ProvenanceUnknown} \\
C8 & terminal gate accepts & \texttt{NonAuthorityTerminal} / \texttt{TerminalMismatch} \\
\end{longtable}

Failure of any single gate blocks packet-local certification:

\protect\hypertarget{math-E0097-0124}{}{\[
\exists i\in\{1,\dots,8\}:\neg C_i
\Rightarrow
\neg\mathsf{CertifiedAuthority}_D(x,a).
\]}

This is the contrapositive of the definition above and carries nothing beyond it. Two further steps are \textbf{not} discharged here, and earlier revisions of this section elided both by writing \protect\hypertarget{math-E0010-0125}{}{\(\mathsf{Authority}_D\)} where \protect\hypertarget{math-E0011-0126}{}{\(\mathsf{CertifiedAuthority}_D\)} was meant:

\begin{itemize}
\tightlist
\item
  \textbf{Necessity --- declared, not proved.} \protect\hypertarget{math-E0098-0127}{}{\(\mathsf{Authority}_D(x,a)\Rightarrow\bigwedge_{i=1}^{8}C_i\)} is a \texttt{{[}POLICY\ RULE{]}}: it is what a compliant packet \protect\hypertarget{math-E0009-0128}{}{\(D\)} is \emph{required to enforce}, not a theorem of this paper. Only under that declared rule does a failed gate refuse the §0 authority object rather than solely refusing this paper's certificate.
\item
  \textbf{Sufficiency --- refused.} \protect\hypertarget{math-E0099-0129}{}{\(\bigwedge_{i=1}^{8}C_i\Rightarrow\mathsf{Authority}_D(x,a)\)} is \textbf{not claimed and is refused here.} \protect\hypertarget{math-E0010-0130}{}{\(\mathsf{Authority}_D\)} is the Finite Descent Verification dependent object of §0: it requires a terminal \protect\hypertarget{math-E0100-0131}{}{\(t\)} with \protect\hypertarget{math-E0101-0132}{}{\(\Pi_D^\sharp(x,a)=\mathsf{inl}(t)\)} \emph{and} a proof of \protect\hypertarget{math-E0102-0133}{}{\(\mathsf{IsAuth}_D(t)\)}. A conjunction of eight Boolean gates does not construct that dependent pair, and no theorem in this paper or its Lean module constructs it. \protect\hypertarget{math-E0103-0134}{}{\(\mathsf{CertifiedAuthority}\)} is a \textbf{packet-local certificate name}; the token ``Authority'' inside that name carries no authority. Granting to a conjunction of predicates what §2.1, §7, §8 and §13 deny to generation, self-critique, scaling and halting would be the same category error this paper exists to refuse.
\end{itemize}

\begin{quote}
\textbf{OBSTRUCTION.} The following cannot be derived from what is available at this degree: a route from the gate conjunction \protect\hypertarget{math-E0104-0135}{}{\(\bigwedge_i C_i\)} to \protect\hypertarget{math-E0105-0136}{}{\(\mathsf{Authority}_D(x,a)\)}. What would have to be admitted: a Finite Descent Verification descent packet with a constructed terminal \protect\hypertarget{math-E0100-0137}{}{\(t\)}, an \protect\hypertarget{math-E0102-0138}{}{\(\mathsf{IsAuth}_D(t)\)} witness, a \texttt{DetectorAdequacy} certificate for each gate's detector, and an \texttt{ExhaustionWitness} for C5. What is lost if it is admitted without those: the gate stack becomes a counterfeit-descent surface --- eight green Booleans that \emph{look} like a terminal seal and are not one.
\end{quote}

The C1--C8 conjunction of this section is not a Lean theorem of this deposit. An external \texttt{DescentGateVector} with fields \texttt{hasRepresentation}, \texttt{hasEvaluator}, \texttt{hasVerifier}, \texttt{hasReplay}, \texttt{hasLeakageBoundary}, \texttt{hasResidualLedger}, \texttt{hasTerminalizer}, and \texttt{terminalAccepts} is a different eight-tuple, and that file is not bundled here. The names \texttt{certified\_iff\_all\_gates\_true}, \texttt{full\_descent\_gate\_vector\_certified}, and the \texttt{missing\_*\_refuses\_certification} lemmas are absent. PL-027-1, the per-gate removal catalog, stays open.

\subsubsection{\texorpdfstring{6.1 Worked Example: One Row Through the Gate Stack \texttt{{[}WORKED\ EXAMPLE{]}}}{6.1 Worked Example: One Row Through the Gate Stack {[}WORKED EXAMPLE{]}}}\label{worked-example-one-row-through-the-gate-stack-worked-example}

Declared packet \protect\hypertarget{math-E0009-0139}{}{\(D\)} for the task \protect\hypertarget{math-E0019-0140}{}{\(x\)} = ``compute \protect\hypertarget{math-E0106-0141}{}{\(17 \times 23\)}; return the integer only'': \protect\hypertarget{math-E0027-0142}{}{\(K\)} = decimal integer strings; parser = first integer token; canonicalizer = strip whitespace/leading zeros; \protect\hypertarget{math-E0012-0143}{}{\(V\)} = independent recomputation (\protect\hypertarget{math-E0107-0144}{}{\(17 \times 23 = 391\)}, evaluated outside the proposal process); answer-fiber check on canonical equality; replay = rerun with pinned environment hash; leakage audit = prompt contains no target; \protect\hypertarget{math-E0014-0145}{}{\(\tau\)} = signed terminal status.

\textbf{Run 1.} Model emits ``The answer is 391.'' Parser extracts \texttt{391}; canonical form \texttt{391}; \protect\hypertarget{math-E0012-0146}{}{\(V\)} accepts; fiber \protect\hypertarget{math-E0108-0147}{}{\(\mathcal F_x = \{391\}\)}, \protect\hypertarget{math-E0109-0148}{}{\(|\mathcal F_x| = 1\)}; replay reproduces; leakage clean; terminal accepts. Gate vector \protect\hypertarget{math-E0110-0149}{}{\((C_1,\dots,C_8) = (1,1,1,1,1,1,1,1)\)} → \protect\hypertarget{math-E0111-0150}{}{\(\mathsf{CertifiedAuthority}_D(x, 391)\)}.

\textbf{Run 2.} Model emits a fluent, self-audited paragraph concluding ``\ldots having carefully re-verified each partial product, the answer is certainly 397.'' Gates: \protect\hypertarget{math-E0112-0151}{}{\(C_1\)}--\protect\hypertarget{math-E0113-0152}{}{\(C_3\)} pass; \protect\hypertarget{math-E0114-0153}{}{\(C_4\)} fails (\protect\hypertarget{math-E0012-0154}{}{\(V\)}: \protect\hypertarget{math-E0115-0155}{}{\(17 \times 23 = 391 \neq 397\)}). Terminal: \texttt{VerifierRejected}. Gate vector \protect\hypertarget{math-E0116-0156}{}{\((1,1,1,0,-,-,-,-)\)}. The embedded self-verification prose is a \protect\hypertarget{math-E0016-0157}{}{\(P_\theta \circ P_\theta\)} trace (§7); it never touches the gate outcome.

\textbf{Retry saturation (§10.3, concrete).} Assume independent retries under a fixed prompt and fixed evaluator, with per-sample acceptance probability \protect\hypertarget{math-E0117-0158}{}{\(p = 0.3\)}. Then the marginal probability that the \protect\hypertarget{math-E0118-0159}{}{\((n{+}1)\)}-th retry is the first accepted sample is \protect\hypertarget{math-E0119-0160}{}{\((1-p)^n p\)}: retry 1 contributes \protect\hypertarget{math-E0120-0161}{}{\(0.3\)}, retry 4 contributes \protect\hypertarget{math-E0121-0162}{}{\(\approx 0.103\)}, retry 10 contributes \protect\hypertarget{math-E0122-0163}{}{\(\approx 0.012\)}. The packet, evaluator, and authority object are unchanged throughout --- added retries move only proposal mass, with geometrically decaying returns, which is the §10.3 saturation claim in numbers.

\emph{Import note (probability).} These numbers import probability semantics: a probability measure over samples, plus an independence assumption across retries. Neither is constructed at this paper's declared degree, and \textbf{no probability adapter is declared}. Read doctrinally, \protect\hypertarget{math-E0123-0164}{}{\(p\)} is a \textbf{declared finite normalized weight} --- an exhibited acceptance tally over a declared retry window --- and \protect\hypertarget{math-E0119-0165}{}{\((1-p)^n p\)} is the arithmetic of that weight profile under a declared independence hypothesis. The saturation \emph{conclusion} (retries under a fixed packet move only proposal mass) does not depend on the probabilistic reading; only the decay numbers do. The same import governs §8's \protect\hypertarget{math-E0124-0166}{}{\(\Pr[\,\cdot\,]\to 1\)} and §18's measured error rates \protect\hypertarget{math-E0125-0167}{}{\(\epsilon_T,\epsilon_G\)}.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{6}
\tightlist
\item
  Self-Critique Is Not Verification
\end{enumerate}

A model-generated critique is another generated trace:

\protect\hypertarget{math-E0126-0168}{}{\[
\gamma_2\sim P_\theta(\cdot\mid x,\gamma_1).
\]}

It may be useful. It may improve the next proposal. But it is not a verifier unless routed through an independent, deterministic, replayable verification specification.

\protect\hypertarget{math-E0127-0169}{}{\[
\boxed{
\text{Self-critique is }P_\theta\circ P_\theta.\text{ It does not escape the proposal type.}
}
\]}

A self-critique may discover errors. It may be statistically correlated with correctness. It may improve pass rates. None of that makes it authority. Authority begins only when the critique is terminalized by a declared evaluator external to the proposal process being judged.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{7}
\tightlist
\item
  Scaling Does Not Transfer Authority
\end{enumerate}

Scaling changes \protect\hypertarget{math-E0128-0170}{}{\(P_\theta\)}. It may improve fluency, coverage, candidate quality, benchmark survival, and probability of hitting an accepted answer. It does not define \protect\hypertarget{math-E0028-0171}{}{\(E\)}, prove \protect\hypertarget{math-E0012-0172}{}{\(V\)}, supply \protect\hypertarget{math-E0014-0173}{}{\(\tau\)}, or generate a replay certificate.

\protect\hypertarget{math-E0129-0174}{}{\[
\boxed{
\text{Scaling moves proposal mass. It does not create authority.}
}
\]}

Even if:

\protect\hypertarget{math-E0130-0175}{}{\[
\Pr_{\gamma\sim P_{\theta_n}(\cdot\mid x)}
[V(\operatorname{extract}(\gamma))=\mathsf{Accept}]
\to 1,
\]}

the authority still comes from the verifier and terminalizer, not from the scale curve.

The legitimate scaling claim is narrower:

\begin{quote}
Larger models may increase the probability of proposing traces that survive a declared finite packet.
\end{quote}

That is useful. It is not authority transfer.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{8}
\tightlist
\item
  Benchmarks Are Packet-Local
\end{enumerate}

A benchmark score is a terminal value inside a benchmark packet:

\protect\hypertarget{math-E0131-0176}{}{\[
D_B=(X_B,E_B,V_B,\tau_B,\Lambda_B).
\]}

It certifies survival under that packet. It does not certify general intelligence, general reasoning authority, or authority on another task packet \protect\hypertarget{math-E0132-0177}{}{\(D_T\)}.

A transfer claim requires a declared transport map:

\protect\hypertarget{math-E0133-0178}{}{\[
\chi:D_B\to D_T
\]}

and a justified bound \protect\hypertarget{math-E0134-0179}{}{\(\delta(\chi)\)}. Only then may one assert a relation such as:

\protect\hypertarget{math-E0135-0180}{}{\[
s_T(\theta)\ge s_B(\theta)-\delta(\chi).
\]}

The existence of \protect\hypertarget{math-E0013-0181}{}{\(\chi\)} alone does not supply \protect\hypertarget{math-E0136-0182}{}{\(\delta\)}.

Without \protect\hypertarget{math-E0013-0183}{}{\(\chi\)}, benchmark transfer is authority laundering.

\protect\hypertarget{math-E0137-0184}{}{\[
\boxed{
\begin{gathered}\text{A benchmark score is packet-local. Transfer without a declared}\\
\text{transport map is counterfeit authority.}\end{gathered}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{9}
\tightlist
\item
  Prompting, Tools, and Retry
\end{enumerate}

\subsubsection{10.1 Prompting}\label{prompting}

Prompting changes the proposal distribution:

\protect\hypertarget{math-E0138-0185}{}{\[
P_\theta(\gamma\mid x)\to P_\theta(\gamma\mid x,p).
\]}

It does not change the verifier, terminalizer, replay rule, or authority object. A prompt can help the model find better proposals. It cannot make a failed answer authoritative.

\subsubsection{10.2 Tool Use}\label{tool-use}

Tools extend the trace space:

\protect\hypertarget{math-E0139-0186}{}{\[
\Gamma\to\Gamma_{\mathrm{tool}}.
\]}

A calculator, search engine, code interpreter, database, proof assistant, or solver may introduce new candidate traces. If the tool is a verifier, then the packet must declare it as such. Otherwise, tool use remains proposal-path extension.

\subsubsection{10.3 Retry Saturation}\label{retry-saturation}

Retry samples additional traces from the same or modified proposal geometry. Blind retry under a fixed prompt and fixed evaluator eventually saturates. Packet-changing retry can be useful when it changes the representation, parser, verifier, search space, or repair path.

\protect\hypertarget{math-E0140-0187}{}{\[
\boxed{
\begin{gathered}\text{Retry is justified only when it is information-bearing or}\\
\text{packet-changing.}\end{gathered}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{10}
\tightlist
\item
  Boundary Sufficiency and Agentic AI
\end{enumerate}

Agentic workflows often treat local validator success as global task success. The invalid inference is:

\protect\hypertarget{math-E0141-0188}{}{\[
E_A(\gamma_A)=1,\quad E_B(\gamma_B)=1
\not\Rightarrow
E_G(\gamma_B\star\gamma_A)=1.
\]}

Local acceptance certifies global success only when the boundary object preserves evaluator-relevant information or the global evaluator factorizes across the handoff.

Let:

\protect\hypertarget{math-E0142-0189}{}{\[
b=\pi(\gamma_A)
\]}

be the boundary object passed from Agent A to Agent B. Boundary sufficiency requires:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  the downstream trace depends on Agent A only through \protect\hypertarget{math-E0143-0190}{}{\(b\)};
\item
  \protect\hypertarget{math-E0143-0191}{}{\(b\)} preserves everything needed by the global evaluator;
\item
  dropped information is recorded as residual/loss;
\item
  global evaluation is performed on the composed trace or validly factorized.
\end{enumerate}

The evaluator gluing defect is:

\protect\hypertarget{math-E0144-0192}{}{\[
\Delta_E(\gamma) = E_G(\gamma_B\star\gamma_A) - E_A(\gamma_A)E_B(\gamma_B).
\]}

The safety-critical case is:

\protect\hypertarget{math-E0145-0193}{}{\[
E_A=1,\quad E_B=1,\quad E_G=0,
\]}

so:

\protect\hypertarget{math-E0146-0194}{}{\[
\Delta_E=-1.
\]}

This is local green / global red.

\protect\hypertarget{math-E0147-0195}{}{\[
\boxed{
\text{Local green is not global authority unless the projections glue.}
}
\]}

Section §4.3 gives the quotient theorem behind this engineering rule. Local validation can be a well-defined quotient observation while the global verdict fails to factor through the same quotient. In that case the handoff has not preserved evaluator-relevant information; it has hidden the obstruction.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{11}
\tightlist
\item
  Answer Fibers, Replay, and Leakage
\end{enumerate}

\subsubsection{12.1 Answer Fibers}\label{answer-fibers}

Let \protect\hypertarget{math-E0148-0196}{}{\(A_x\)} be the accepted canonical-answer set:

\protect\hypertarget{math-E0149-0197}{}{\[
A_x = \{ \operatorname{canon}(\operatorname{extract}(\gamma)) : V(\operatorname{canon}(\operatorname{extract}(\gamma))) = \mathsf{Accept} \}.
\]}

Authority requires \protect\hypertarget{math-E0150-0198}{}{\(|A_x| = 1\)}.

For the unique accepted answer \protect\hypertarget{math-E0151-0199}{}{\(a \in A_x\)}, the fiber \protect\hypertarget{math-E0152-0200}{}{\(\mathcal F_x(a)\)} may contain many traces. Multiple traces supporting the same canonical answer are not ambiguity; multiple distinct accepted canonical answers are ambiguity.

\textbf{Exhaustion is required, and this paper does not supply it (\texttt{ExhaustionWitness}).} The set-builder above ranges over \textbf{all} traces \protect\hypertarget{math-E0021-0201}{}{\(\gamma\)}. So \protect\hypertarget{math-E0150-0202}{}{\(|A_x| = 1\)} is a claim about the entire trace space --- for a proposal law \protect\hypertarget{math-E0128-0203}{}{\(P_\theta\)}, a claim about every generation the model could emit. It cannot be read off a run. Gate C5 is therefore \textbf{not finitely checkable as stated}: discharging it requires either an \texttt{ExhaustionWitness} over a declared finite enumeration of \protect\hypertarget{math-E0153-0204}{}{\(\Gamma_x\)}, or a declared property of \protect\hypertarget{math-E0012-0205}{}{\(V\)} that fixes uniqueness independently of sampling. §6.1's Run 1 recovers \protect\hypertarget{math-E0150-0206}{}{\(|A_x| = 1\)} only because its \protect\hypertarget{math-E0012-0207}{}{\(V\)} is an independent recomputation accepting exactly one value --- a property of \emph{that} verifier, never stated as a requirement, and not a property of the gate. Absent one of those two routes, C5 is a sampling claim wearing an unbounded quantifier, and a green C5 is a \texttt{DetectorAdequacy} failure in disguise.

\subsubsection{12.2 Replay}\label{replay}

Replay is the independent rerun of the descent path:

\protect\hypertarget{math-E0154-0208}{}{\[
x\to\gamma\to a\to V(a)\to\tau(D(x,a)).
\]}

A replay certificate records the environment, parser, canonicalizer, verifier, inputs, outputs, hashes, and terminal status. If replay cannot reproduce the terminal, authority fails.

\subsubsection{12.3 Leakage and Provenance}\label{leakage-and-provenance}

Leakage-free evaluation requires more than runtime isolation. It also requires provenance discipline: hidden labels, leaderboard tuning, private targets, contaminated examples, and rules learned from the test set must not enter the authority packet.

Runtime leakage is easier to check than provenance leakage. This remains a hard boundary.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{12}
\tightlist
\item
  Non-Terminal Computation
\end{enumerate}

Turing computation is a correct abstraction of formal symbolic procedure. The overclaim begins when syntactic halting is promoted into evidential authority.

A Turing machine may halt with output \protect\hypertarget{math-E0155-0209}{}{\(o\)}. That means it reached a halt state under the transition rules. It does not mean \protect\hypertarget{math-E0155-0210}{}{\(o\)} is physically valid, semantically correct, resource-appropriate, externally verified, or authority-bearing.

Layered Authority Framework refines computation into:

\protect\hypertarget{math-E0156-0211}{}{\[
\boxed{
\mathsf{Computation}_{Layered Authority Framework}
(\mathsf{Process},\mathsf{Bound},\mathsf{Verifier},\mathsf{Evidence},\mathsf{Terminal}).
}
\]}

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Turing model
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Layered Authority Framework refinement
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
infinite tape idealization & finite carrier / declared resource envelope \\
transition rules & Kleisli process with typed refusals \\
halting state & terminal evidence object \\
computable function & verified descent relation \\
general machine & representation transport, not autonomous authority \\
divergent execution & refusal / timeout / evidence-ceiling terminal \\
\end{longtable}

The durable claim is:

\protect\hypertarget{math-E0157-0212}{}{\[
\boxed{
\mathsf{Formal\ Computability}
\not\Rightarrow
\mathsf{Authority}.
}
\]}

\texttt{halt\_alone\_not\_authority} states that \texttt{evalHalt\ true\ none\ none} is \texttt{nonAuthorityHalt}. \texttt{gates\_without\_witness\_not\_authority} states that gates without a witness are \texttt{checklistCertified}. \texttt{gates\_and\_witness\_authority} requires both flags. These are equalities of \texttt{HaltStatus}. \texttt{halted} is a \texttt{Bool}, not a halting predicate, and \texttt{HaltStatus.authority} is not \protect\hypertarget{math-E0010-0213}{}{\(\mathsf{Authority}_D\)}. The Python checker is \texttt{evaluate\_halted\_trace}. This is not a theorem about Turing machines.

This is not a theorem about computability. It is a typing boundary: halting supplies a syntactic terminal, while authority requires an evidence terminal in a declared packet. This does not diminish Turing. It prevents the illegal promotion of symbol motion into evidence terminalization.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{13}
\tightlist
\item
  Counterfeit Descent
\end{enumerate}

The main modern risk is not just that generative systems produce false text. It is that they imitate the signs of authority:

\begin{itemize}
\tightlist
\item
  citations;
\item
  proof style;
\item
  JSON certificates;
\item
  audit logs;
\item
  chain-of-thought rationales;
\item
  institutional prose;
\item
  legal tone;
\item
  peer-review language;
\item
  benchmark tables;
\item
  ``verified'' badges.
\end{itemize}

\texttt{residual\_surface\_counterfeit} states that a halted flag, a positive residual flag, and a surface flag yield \texttt{counterfeitRefusal}. \texttt{zero\_residual\_no\_gates} yields \texttt{nonAuthorityHalt}. The Python checker is \texttt{detect\_counterfeit\_descent}. These are equalities of \texttt{CounterfeitStatus}, not a theorem that surface signs never imply \protect\hypertarget{math-E0010-0214}{}{\(\mathsf{Authority}_D\)}.

A counterfeit descent packet claims terminal authority while carrying missing, malformed, or inconsistent descent evidence.

The basic contradiction is:

\protect\hypertarget{math-E0158-0215}{}{\[
\boxed{
\mathsf{ClaimedTerminal}=\mathsf{Exact}
\quad\wedge\quad
\Phi([\delta_C])>0.
}
\]}

The packet claims exact authority, but replayed obstruction accounting shows nonzero residual. That is not a style defect. It is a structural contradiction.

\textbf{Conditionality hedge (v1.1).} This detection test is conditional on the Layered Authority Framework v1.3 \textbf{Known Gate}: the gauge \protect\hypertarget{math-E0005-0216}{}{\(\Phi\)} is \emph{declared}, not proved, positive-definite on nonzero quotient classes. If \protect\hypertarget{math-E0005-0217}{}{\(\Phi\)} vanishes on some nonzero residual class, a counterfeit packet carrying that residual passes the \protect\hypertarget{math-E0005-0218}{}{\(\Phi\)}-test undetected. The test is therefore sound for refusal (a positive \protect\hypertarget{math-E0005-0219}{}{\(\Phi\)} reading is a real contradiction) but complete only under the declared separation hypothesis. The hypothesis is tracked at its home (Layered Authority Framework v1.3, Open Check \#1), not re-registered here.

\subsubsection{14.1 Counterfeit Packet Asymmetry}\label{counterfeit-packet-asymmetry}

Generative systems lower the cost of producing authority-looking artifacts faster than institutions can scale verification. In the simplest no-prioritization backlog model, if generated authority-looking artifacts arrive at rate \protect\hypertarget{math-E0159-0220}{}{\(r_G\)} and real verification clears them at rate \protect\hypertarget{math-E0160-0221}{}{\(r_V\)}, then whenever:

\protect\hypertarget{math-E0161-0222}{}{\[
r_G>r_V,
\]}

the unresolved authority backlog grows. This is a pressure model, not a full queueing theorem.

This is an institutional verification-pressure problem. It cannot be solved by asking the same proposal systems to certify themselves.

\subsubsection{14.2 Defense Rule}\label{defense-rule}

\protect\hypertarget{math-E0162-0223}{}{\[
\boxed{
\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}
}
\]}

The defense stack is:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\item
  external verifier;
\item
  replay record;
\item
  signed terminal status;
\item
  obstruction ledger;
\item
  leakage/provenance boundary;
\item
  typed refusal;
\item
  terminal consistency check.
\item
  Evaluator Sovereignty
\end{enumerate}

Alignment is not model virtue. It is governed terminal evaluation.

A model may propose. It may be helpful. It may be powerful. It may route work, call tools, and generate candidate certificates. But it may not own the terminal gate for the authority claim being judged.

Evaluator sovereignty means:

\protect\hypertarget{math-E0163-0224}{}{\[
\boxed{
\begin{gathered}\text{The evaluator and terminalizer must be declared outside the proposal}\\
\text{authority being evaluated.}\end{gathered}
}
\]}

This does not require metaphysical certainty. It is an engineering reduction of trust surface. The claim is not:

\begin{quote}
we solved truth absolutely.
\end{quote}

The claim is:

\begin{quote}
we moved trust from an opaque generative system over arbitrary outputs to a declared, inspectable, replayable finite predicate over a specific packet.
\end{quote}

That reduction is valuable even though verifier soundness remains a load-bearing assumption.

The evaluator-sovereignty witness named \texttt{self\_owned\_evaluator\_boundary\_witness} is not in this deposit. Section 15 does not record that witness as a proved theorem.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{15}
\tightlist
\item
  Red-Team Boundary
\end{enumerate}

This framework is conditional. It fails or loses usefulness under predictable conditions.

\textbf{Falsifiability.} This framework fails if a sound counterexample to gate minimality is exhibited --- a gate \protect\hypertarget{math-E0164-0225}{}{\(C_i\)} whose removal admits \emph{no} counterfeit or failure mode (§6) --- or if a verifier-independent route to transferable authority is demonstrated: a proposal system whose un-terminalized outputs achieve the declared authority predicate on a packet it does not own. Verifier unsoundness does not falsify the framework (it is the declared trust root, §0.1); it bounds it.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Attack
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Severity
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Status
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Verifier unsoundness & fatal & known load-bearing assumption \\
Parser insufficiency & serious & coverage must be measured \\
Canonicalizer collapse & serious & false uniqueness / false multiplicity \\
Hidden label leakage & serious & runtime isolation easier than provenance proof \\
Routing error & moderate/serious & first-class error term \\
Non-deterministic replay & moderate & typed failure via environment mismatch \\
Boundary information loss & serious & must be measured or refused \\
Benchmark overfitting & serious & packet-local scores only \\
Evaluator mismatch & moderate & authority is evaluator-relative \\
LLM-as-evaluator circularity & fatal & proposal cannot terminalize itself \\
Verifier regress & philosophical/foundational & trust surface reduction, not absolute truth \\
Practicality cost & serious & certified partition may be small \\
\end{longtable}

The honest formulation is:

\protect\hypertarget{math-E0165-0226}{}{\[
\boxed{
\begin{gathered}\text{We do not eliminate the authority problem. We reduce it to visible}\\
\text{finite descent and expose every place where descent can fail.}\end{gathered}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{16}
\tightlist
\item
  Engineering Protocol
\end{enumerate}

A compliant runtime must log:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{task\_id}
\NormalTok{input\_packet\_hash}
\NormalTok{model\_id / proposal\_source}
\NormalTok{trace\_hash}
\NormalTok{parser\_id}
\NormalTok{canonicalizer\_id}
\NormalTok{verifier\_id}
\NormalTok{evaluator\_version}
\NormalTok{candidate\_answer}
\NormalTok{canonical\_answer}
\NormalTok{fiber\_size}
\NormalTok{replay\_environment\_hash}
\NormalTok{replay\_trace\_hash}
\NormalTok{leakage\_status}
\NormalTok{provenance\_status}
\NormalTok{residual\_vector / obstruction summary}
\NormalTok{terminal\_status}
\NormalTok{terminal\_signature}
\NormalTok{failure\_terminal\_if\_any}
\end{Highlighting}
\end{Shaded}

A minimal runtime flow is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{raw input}
\NormalTok{  {-}\textgreater{} input packet handler}
\NormalTok{  {-}\textgreater{} proposal engine}
\NormalTok{  {-}\textgreater{} parser}
\NormalTok{  {-}\textgreater{} canonicalizer}
\NormalTok{  {-}\textgreater{} verifier}
\NormalTok{  {-}\textgreater{} answer fiber checker}
\NormalTok{  {-}\textgreater{} replay logger}
\NormalTok{  {-}\textgreater{} leakage/provenance audit}
\NormalTok{  {-}\textgreater{} residual ledger}
\NormalTok{  {-}\textgreater{} terminalizer}
\NormalTok{  {-}\textgreater{} signed authority/refusal/lift certificate}
\end{Highlighting}
\end{Shaded}

Any skipped stage must either be justified by a declared equivalence certificate or produce a typed refusal. Silent skipping is not allowed.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{17}
\tightlist
\item
  Residual-First Row Terminalization
\end{enumerate}

For finite task distributions such as benchmark rows, the practical pattern is:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{row}
\NormalTok{  {-}\textgreater{} family route}
\NormalTok{  {-}\textgreater{} parser}
\NormalTok{  {-}\textgreater{} deterministic solver / constrained proposer}
\NormalTok{  {-}\textgreater{} verifier}
\NormalTok{  {-}\textgreater{} answer fiber}
\NormalTok{  {-}\textgreater{} replay}
\NormalTok{  {-}\textgreater{} leakage audit}
\NormalTok{  {-}\textgreater{} terminal status}
\end{Highlighting}
\end{Shaded}

Each row must end in one of three classes:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  terminalized;
\item
  residualized / lifted;
\item
  fallback-handled without authority claim.
\end{enumerate}

Nothing is trusted because it sounds right.

The finite terminalization system dominates an unmanaged global proposal model only under measured conditions:

\protect\hypertarget{math-E0166-0227}{}{\[
\epsilon_T<\epsilon_G,
\]}

where \protect\hypertarget{math-E0167-0228}{}{\(\epsilon_T\)} and \protect\hypertarget{math-E0168-0229}{}{\(\epsilon_G\)} are measured error rates on the same task distribution, under the same scoring rule and deployment constraints.

A poorly engineered terminalizer can lose to a strong raw model. The dominance theorem is conditional and empirical, not guaranteed by doctrine.

\subsubsection{18.1 Kaggle/Sweeper Evidence Reading}\label{kagglesweeper-evidence-reading}

The Kaggle/Nemotron evidence review gives the paper a concrete LGGR warning. In the current evidence folder, firewall and replay checks can be green for the local artifact spine while global deployability remains yellow or red until the label-free submission, release paths, and policy gates also close.

The relevant evidence files read in this pass are:

\begin{itemize}
\tightlist
\item
  \texttt{omega\_engine/products/omega\_engine\_kaggle/evidence/current\_kaggle\_situation\_review.md}
\item
  \texttt{omega\_engine/products/omega\_engine\_kaggle/evidence/kaggle\_claim\_to\_test\_matrix.md}
\item
  \texttt{omega\_engine/products/omega\_engine\_kaggle/evidence/kaggle\_mechanization\_boundary.md}
\item
  \texttt{omega\_engine/products/omega\_engine\_kaggle/evidence/yellow\_to\_green\_lock\_gate\_report.md}
\item
  \texttt{omega\_engine/products/omega\_engine\_kaggle/evidence/evidence\_residual\_authority\_reconciliation.md}
\end{itemize}

The local facts are valuable: forged certified metadata is rejected, residual and score lanes cannot teach or certify, training export is separated, and replay/audit artifacts are checked. The global inference is narrower: those local gates do not prove private/test-time deployability or full Rust/Lean/ENC authority. This is exactly the §4.3 theorem in operational form. Local green certificates are admissible evidence only for the quotient they actually preserve.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{18}
\tightlist
\item
  Measured Intelligence and Soft Claims
\end{enumerate}

\emph{Note: This paper does not address consciousness, personhood, or private experience. Public claims about such matters require their own finite packets.}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{19}
\tightlist
\item
  Non-Claims
\end{enumerate}

This paper does not claim:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  all truth is finite;
\item
  LLMs cannot be useful;
\item
  LLMs cannot improve;
\item
  self-critique is useless;
\item
  benchmarks are meaningless;
\item
  Turing computation is false;
\item
  formal computation lacks value;
\item
  proof-assistant results with declared kernels and replay contracts are solely proposals;
\item
  authority is absolute semantic truth;
\item
  verifier soundness is automatic;
\item
  every domain has a clean verifier;
\item
  this framework fully solves AI safety.
\end{enumerate}

The claim is narrower and harder to evade:

\protect\hypertarget{math-E0169-0230}{}{\[
\boxed{
\begin{gathered}\text{No generated output, formal trace, benchmark score, or halted}\\
\text{computation has authority without declared finite terminal descent.}\end{gathered}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{20}
\tightlist
\item
  Conclusion
\end{enumerate}

LLMs propose. Programs compute. Agents route. Tools extend traces. Benchmarks score. Self-critiques generate. Turing machines halt.

None of these facts alone creates authority.

Authority begins only when a claim descends through a declared finite packet and reaches an authority-bearing terminal under an evaluator that is not owned by the proposal process being judged.

\protect\hypertarget{math-E0170-0231}{}{\[
\boxed{
\text{A proposal is not authority.}
}
\]}

\protect\hypertarget{math-E0171-0232}{}{\[
\boxed{
\text{A halt is not authority.}
}
\]}

\protect\hypertarget{math-E0172-0233}{}{\[
\boxed{
\text{When authority signs can be forged, only replayable descent remains.}
}
\]}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\setcounter{enumi}{21}
\tightlist
\item
  Finite Obstruction Calculus / Layered Authority Framework Compliance Note
\end{enumerate}

\textbf{Role:} Layered Authority Framework companion / application paper. Consolidates four private drafts into one publication-facing treatment of finite authority for LLM proposal systems and formal computation. It applies the authority spine; it does not constitute it.

\textbf{Degree:} Packet-relative, finite. This paper operates at two declared layers: (i) the \textbf{quotient/factorization layer} --- a \texttt{PrimitiveDifference} object with a zero-relation \protect\hypertarget{math-E0173-0234}{}{\(\sim_P\)} and residual quotient \protect\hypertarget{math-E0050-0235}{}{\(Q_P\)} (§4.3); and (ii) the \textbf{Layered Authority Framework terminal layer} --- packets, verifiers, terminalizers, typed refusals. \textbf{It does not operate a cochain complex.} No \protect\hypertarget{math-E0174-0236}{}{\(C^k\)}, no \protect\hypertarget{math-E0175-0237}{}{\(d_k\)}, and no \protect\hypertarget{math-E0176-0238}{}{\(d_{k+1}\circ d_k=0\)} certificate is declared or used anywhere, and none is claimed. The LGGR result is a \textbf{factorization/gluing obstruction through a residual quotient}, not a coboundary obstruction; in Finite Obstruction Calculus classification terms it is an \texttt{ActiveClosureFailure} shape --- local sections exist, the global section does not glue.

\textbf{Consumes:} the Finite Descent Verification authority object \protect\hypertarget{math-E0177-0239}{}{\(\mathsf{Authority}_S\)}/\protect\hypertarget{math-E0010-0240}{}{\(\mathsf{Authority}_D\)} and the \protect\hypertarget{math-E0004-0241}{}{\(\mathsf{IsAuth}\)} guard (§0); Layered Authority Framework v1.3 terminalization discipline, non-promotion rules, terminal taxonomy, and the \protect\hypertarget{math-E0005-0242}{}{\(\Phi\)} gauge with its declared \textbf{Known Gate} (§14); the EPK (Papers 020/023/025); the \texttt{PrimitiveDifference} primitives (Lean); the LLM-spine T1--T15 (\texttt{PROVED-PROSE}, unmigrated --- PL-027-2).

\textbf{Produces:} the consolidation and LLM/computation-facing exposition; the packet schema \protect\hypertarget{math-E0178-0243}{}{\(D=(K,E,V,\tau,\Lambda)\)} (definition); the C1--C8 gate stack (definition); the finite LGGR split, halt-status separation, counterfeit-status separation, and class-increase identity in \texttt{lean4/FiniteAuthority.lean}; the §17 engineering protocol and Appendix B terminal taxonomy. It does not produce the quotient-modulo generalization.

\textbf{Does not produce:} authority of any kind; semantic truth; a limitation theorem about Turing computability; a probability adapter; a benchmark-transfer theorem; gate minimality (PL-027-1); a \texttt{DetectorAdequacy} certificate; an \texttt{ExhaustionWitness}; a construction of \protect\hypertarget{math-E0004-0244}{}{\(\mathsf{IsAuth}\)}; any route from a gate conjunction to \protect\hypertarget{math-E0010-0245}{}{\(\mathsf{Authority}_D\)} (§6, refused).

\textbf{Authority status:} \textbf{This paper mints no authority.} It is an authority-\emph{theory} paper, not an authority \emph{source} --- the distinction §2 draws between proposal and terminal applies to this paper as much as to its objects. Scoped per §0.2: \texttt{ContractAuthority} and \texttt{VerifierScopedAuthority} are available only relative to a declared packet \protect\hypertarget{math-E0009-0246}{}{\(D\)} and a named verifier \protect\hypertarget{math-E0012-0247}{}{\(V\)}, and inherit every unsoundness of \protect\hypertarget{math-E0012-0248}{}{\(V\)}. \textbf{\texttt{SemanticAuthority} is UNAVAILABLE} --- no semantic adapter is declared at any degree of this paper. No theorem, gate vector, Lean witness, worked example, or conjunction of predicates in this paper authorizes anything. Any authority-bearing use requires a separate Finite Descent Verification/Layered Authority Framework descent packet, terminalizer, evidence ceiling, replay witness, \texttt{DetectorAdequacy} certificate, and \texttt{IsAuth} guard (§0.3).

\textbf{Declared imports:} probability semantics (§6.1, §8, §18 --- no adapter declared; see the import boundary below); independence across retries (§6.1); a rate/backlog pressure reading (§14.1, already hedged as ``not a full queueing theorem''); Turing computation as the abstraction of formal symbol motion (§13, used as a boundary, never derived); the \protect\hypertarget{math-E0005-0249}{}{\(\Phi\)} gauge's positive-definiteness (§14, Layered Authority Framework v1.3 Known Gate --- \emph{declared, not proved}).

\textbf{OracleNeeded / Q-gated items:} none claimed. This paper makes no Hilbert-space, Born, phase, continuum, entanglement, physical-realization, or quantum claim; §4.2 explicitly fences the EPK against exactly those readings (``not quantum mechanics, not a Born rule, not a physical path integral''). The \protect\hypertarget{math-E0179-0250}{}{\(e^{-\lambda C-\mu R}\)} weighting is a \textbf{declared scalar suppression}, not a path integral.

\textbf{Layered Authority Framework boundary:} Finite Obstruction Calculus diagnoses and routes; it mints nothing. Finite Descent Verification owns the Authority type, \texttt{IsAuth}, and descent-packet data. Layered Authority Framework owns the governance capstone, terminalization discipline, and non-promotion rules. \textbf{This paper owns none of the three} --- it consolidates and applies them (§0, ownership split).

\textbf{Mechanization status:} D1, D5, D6, and the class-increase identity D16 are proved in \texttt{lean4/FiniteAuthority.lean} and checked by the Python tests that call \texttt{code/mod\_finite\_authority\_core.py}. A 2026-07-17 receipt for \texttt{lake\ build\ PaperAF003} names files that are not in this archive. Those names are not proofs of this package. The coarsest refinement sentence, the quotient-modulo generalization, evaluator sovereignty, and the EPK lift lemmas are not theorems here.

\textbf{Remaining open obligations:} \textbf{PL-027-1} --- per-gate minimality witness catalog (§6, \texttt{OPEN}). \textbf{PL-027-2} --- verify and migrate the LLM-spine T1--T15 homes from \texttt{encyclopedia/archived\_research/} into the indexed canonical encyclopedia with statuses (§0, §5). Further gaps opened by this compliance pass, \textbf{not yet registered with global ledger IDs}: (a) the necessity direction \protect\hypertarget{math-E0180-0251}{}{\(\mathsf{Authority}_D\Rightarrow\bigwedge_i C_i\)} is a declared \texttt{{[}POLICY\ RULE{]}}, not a theorem (§6); (b) no \texttt{DetectorAdequacy} certificate for any gate (§0.3); (c) no \texttt{ExhaustionWitness} for gate C5 (§12.1); (d) no probability adapter for §6.1/§8/§18; (e) \texttt{SpecificationIdentity} unsupplied --- §9's transport map \protect\hypertarget{math-E0013-0252}{}{\(\chi\)} remains an obligation, not an object.

\textbf{Formalization-status firewall.} Any Lean or Python artifact cited here supports only the exact finite statement it checks. It does not discharge continuum, physical-realization, or Layered Authority Framework authority obligations. \texttt{HaltStatus.authority} and \texttt{CounterfeitStatus.authority} are enumeration constructors. They are not \protect\hypertarget{math-E0010-0253}{}{\(\mathsf{Authority}_D\)}. This Lean file has no \texttt{IsAuth} and no descent packet.

\textbf{Import / Oracle boundary.} Any use of Hilbert space, Born uniqueness, phase, continuum, probability semantics, dynamics, physical interpretation, tensor composition, or empirical realization is an imported representation structure unless explicitly constructed at this paper's declared degree. Imported structures are not finite cochain operations and do not produce authority. This paper's live imports are \textbf{probability semantics and retry independence} (§6.1, §8, §18) and the \textbf{\protect\hypertarget{math-E0005-0254}{}{\(\Phi\)} separation hypothesis} (§14). A later probabilistic adapter may read this paper's unit-sum acceptance profiles as probability distributions; \textbf{this paper does not supply that adapter}, and none of its structural conclusions depends on one.

References

\begin{itemize}
\tightlist
\item
  Necula, G. C. (1997). Proof-Carrying Code. POPL.
\item
  DeMillo, R. A., Lipton, R. J., \& Perlis, A. J. (1979). Social Processes and Proofs of Theorems and Programs. CACM.
\item
  Zheng et al.~(2023). Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena. NeurIPS Datasets \& Benchmarks.
\item
  Huang et al.~(2024). Large Language Models Cannot Self-Correct Reasoning Yet. ICLR.
\item
  Internal: Layered Authority Framework v1.3 preprint, Layered Authority Framework math spine, Papers 020, 023, 024, 025, 026.
\end{itemize}

Appendix A --- Source Consolidation Notes

This paper consolidates four overlapping source drafts:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \texttt{021\_Finite\_Authority\_Reasoning\_Theory.md}
\item
  \texttt{022\_A\ Theory\ of\ Finite\ Authority\ of\ Large\ Language\ Models.md}
\item
  \texttt{003\_Layered\ Authority\ Framework\_and\_the\_Authority\_Boundary\_of\_Formal\_Computation.md}
\item
  \texttt{005\_Finite\_Authority\_Reasoning\_Theory.md}
\end{enumerate}

\textbf{Numbering-bridge note (v1.1).} The four source-draft titles above are \emph{pre-renumber} draft names. In the current repository numbering, papers \texttt{003}, \texttt{005}, \texttt{021}, and \texttt{022} are unrelated works (see \texttt{published/number\_crosswalk\_20260609.md}); the drafts listed here were absorbed into this paper and do not exist as separate published papers.

The Layered Authority Framework documents are imported as controlling references (paths current as of v1.1; the paper was drafted against Layered Authority Framework v1.2):

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \texttt{999\_Layered\ Authority\ Framework/v1.3\_preprint.md} (controlling preprint; contains the Layered Authority Framework theorem ledger tables --- there is no separate \texttt{theorem\_ledger.md} in \texttt{999\_Layered\ Authority\ Framework/})
\item
  \texttt{999\_Layered\ Authority\ Framework/math\_spine.md}
\item
  \texttt{omega\_engine/research/encyclopedia/archived\_research/encyclopedia\_anomalon/} files \texttt{08}--\texttt{37} (LLM-spine T1--T15 companion theorem files; \texttt{Status:\ PROVED-PROSE} at home). \textbf{Path corrected this pass:} earlier revisions cited \texttt{research/archive/encyclopedia\_anomalon/}, which does not exist in the repository. The files do exist, at the path above. Migration into the indexed canonical encyclopedia remains \textbf{PL-027-2}.
\end{enumerate}

Material intentionally \textbf{not duplicated} here:

\begin{itemize}
\tightlist
\item
  Layered Authority Framework soundness axioms A0--A7 in full;
\item
  Layered Authority Framework role tower proof ledger in full;
\item
  full fifteen-theorem proof files;
\item
  long red-team monograph;
\item
  full engineering protocol;
\item
  detailed Kaggle/Nemotron execution logs;
\item
  full qualia/consciousness packet discussion.
\end{itemize}

Those belong in companion files or Foundational Research Archive entries.

Appendix B --- Minimal Failure Terminals

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Failure terminal
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Meaning
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{NoRepresentation} & input or claim has no declared carrier \\
\texttt{ParserInsufficient} & parser cannot extract required structure \\
\texttt{CanonicalizerFailure} & canonical form missing or inconsistent \\
\texttt{VerifierRejected} & verifier rejects candidate \\
\texttt{VerifierFailure} & verifier crashes or cannot decide \\
\texttt{AmbiguousAnswerFiber} & more than one accepted canonical answer \\
\texttt{ReplayHashMismatch} & replay does not reproduce terminal \\
\texttt{EnvironmentMismatch} & replay environment changed \\
\texttt{LeakageDetected} & hidden/prohibited information entered \\
\texttt{ProvenanceUnknown} & ruleset or example source cannot be trusted \\
\texttt{BoundaryInsufficient} & handoff loses evaluator-relevant information \\
\texttt{TerminalMismatch} & claimed terminal disagrees with replayed state \\
\texttt{CounterfeitPacket} & authority-looking packet lacks valid descent evidence \\
\texttt{NonAuthorityTerminal} & packet terminalizes, but not as authority \\
\texttt{BudgetUnknown} & finite budget exhausted before authority/refusal \\
\texttt{LiftRequired} & current packet cannot decide without declared lift \\
\end{longtable}

Appendix C --- Single-Paper Kernel

\protect\hypertarget{math-E0181-0255}{}{\[
\boxed{
\begin{aligned}
&\text{Formal systems, LLMs, and agents produce traces.}\\
&\text{Traces are proposals until terminalized.}\\
&\text{Terminalization requires declared finite descent.}\\
&\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}\\
&\text{Authority signs are now forgeable.}\\
&\text{Therefore authority must be replayable, typed, and packet-bound.}
\end{aligned}
}
\]}

Appendix D --- Claim-Type Ledger

Claim types per \texttt{paper\_hygiene\_standard.md} Part B. This is a consolidation/companion paper: it imports its formal objects and theorems; the standalone companion ledger lives in this paper's directory (\texttt{003\_finite\_authority\_claim\_ledger.md}).

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
\#
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Claim (location)
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Type
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
D1 & Authority object, kernel chain, descent packet \protect\hypertarget{math-E0182-0256}{}{\(D = (K,E,V,\tau,\Lambda)\)} (§0, §3) & \texttt{{[}DEFINITION{]}} --- imported. \textbf{Finite Descent Verification} owns the Authority type and \protect\hypertarget{math-E0004-0257}{}{\(\mathsf{IsAuth}\)}; Layered Authority Framework owns terminalization/non-promotion discipline. This paper owns neither (attribution corrected this pass) \\
D2 & \protect\hypertarget{math-E0183-0258}{}{\(P_\theta(\gamma \mid x) > 0 \not\Rightarrow \mathsf{Authority}_D(x,a)\)} (§2.1) and the claims of §7, §8 & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- the cited homes are prose outside this deposit. H1 and H2 are not discharged here \\
D3 & Halt-status separation (§2.2, §13) & \texttt{{[}PROVED{]}} + \texttt{{[}SCOPE\ FENCE{]}} --- \texttt{halt\_alone\_not\_authority}, \texttt{gates\_without\_witness\_not\_authority}, \texttt{gates\_and\_witness\_authority}. Equalities of \texttt{HaltStatus}. Not a theorem about Turing machines, and not \protect\hypertarget{math-E0010-0259}{}{\(\mathsf{Authority}_D\)} \\
D4 & EPK \protect\hypertarget{math-E0040-0260}{}{\(Z_\theta^{\lambda,\mu}\)} (§4) & \texttt{{[}DEFINITION{]}} --- imported (Papers 020/025); explicitly not an authority source (§4.2) \\
D5 & Finite LGGR split (§4.3, §11) & \texttt{{[}PROVED{]}} --- \texttt{lggr\_has\_global\_split}, \texttt{two\_point\_lggr}, \texttt{three\_point\_not\_lggr}. The quotient-modulo names are not in this deposit \\
D6 & \protect\hypertarget{math-E0184-0261}{}{\(\mathsf{CertifiedAuthority}_D \iff \bigwedge C_i\)} (§6) & \texttt{{[}DEFINITION{]}} --- definitional, as §6 states. The external \texttt{certified\_iff\_all\_gates\_true} name is not in this deposit. \protect\hypertarget{math-E0185-0262}{}{\(\mathsf{CertifiedAuthority}_D \Rightarrow \mathsf{Authority}_D\)} is \textbf{refused} (§6); \protect\hypertarget{math-E0186-0263}{}{\(\mathsf{Authority}_D \Rightarrow \bigwedge C_i\)} is a \texttt{{[}POLICY\ RULE{]}}, not a theorem \\
D7 & Gate minimality --- removing any \protect\hypertarget{math-E0164-0264}{}{\(C_i\)} admits a known counterfeit/failure mode (§6) & \texttt{OPEN} --- asserted with named failure terminals but no per-gate witness catalog in this paper; obligation \textbf{PL-027-1} \\
D8 & Worked example (§6.1) & \texttt{{[}WORKED\ EXAMPLE{]}} \\
D9 & Benchmark transfer schema \protect\hypertarget{math-E0013-0265}{}{\(\chi\)}, \protect\hypertarget{math-E0187-0266}{}{\(s_T \ge s_B - \delta(\chi)\)} (§9) & \texttt{{[}POLICY\ RULE{]}} --- states what a transfer claim must supply; not a transfer theorem. The \texttt{SpecificationIdentity} this would require is unsupplied (§0.3) \\
D10 & \protect\hypertarget{math-E0188-0267}{}{\(\Delta_E\)} gluing defect; local green / global red (§11) & \texttt{{[}DEFINITION{]}} + the finite split in D5 + inherited Paper 020/023 cases. Those inherited cases are not re-proved here \\
D11 & Counterfeit-status separation (§14) & \texttt{{[}PROVED{]}} + \texttt{{[}SCOPE\ FENCE{]}} --- \texttt{residual\_surface\_counterfeit}, \texttt{zero\_residual\_no\_gates}. Equalities of \texttt{CounterfeitStatus}, not \protect\hypertarget{math-E0010-0268}{}{\(\mathsf{Authority}_D\)} \\
D12 & Counterfeit contradiction test \protect\hypertarget{math-E0189-0269}{}{\(\mathsf{ClaimedTerminal} = \mathsf{Exact} \wedge \Phi([\delta_C]) > 0\)} (§14) & \texttt{{[}DEFINITION{]}} (the typed contradiction). Detection-completeness is \texttt{{[}NEGATIVE\ BOUNDARY{]}}: the \protect\hypertarget{math-E0005-0270}{}{\(\Phi\)} separation is an open gate, not a check in this deposit \\
D13 & Evaluator sovereignty witness (§15) & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- \texttt{self\_owned\_evaluator\_boundary\_witness} is not in this deposit \\
D14 & \protect\hypertarget{math-E0190-0271}{}{\(r_G > r_V \Rightarrow\)} backlog grows (§14.1) & \texttt{{[}INTERPRETIVE{]}} --- elementary rate argument; no queueing model is claimed \\
D15 & Dominance \protect\hypertarget{math-E0191-0272}{}{\(\epsilon_T < \epsilon_G\)} (§18) & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- the cited home is prose outside this deposit. Finite family cover is a modelling assumption, not a theorem here \\
D16 & Kaggle/sweeper evidence reading (§18.1) & \texttt{{[}INTERPRETIVE{]}} --- a reading of evidence files, not a result. Local firewall/replay checks do not imply global deployability \\
D17 & Non-claims (§19, §20) & \texttt{{[}SCOPE\ FENCE{]}} \\
\end{longtable}

Appendix E --- External Lean4 Design Inventory \& Scope Fence

\begin{quote}
\textbf{SCOPE FENCE --- External names are not proofs of this deposit.} The table below lists developmental names from \texttt{omega\_engine/lean4/PaperAF003}. Those files are not in this package. The proved statements of this deposit are in \texttt{lean4/FiniteAuthority.lean}, and the Python checks call \texttt{code/mod\_finite\_authority\_core.py}.
\end{quote}

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Theme
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Name cited from outside this deposit
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Status
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
local dashboard factorization & \texttt{local\_dashboard\_factor\_iff} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent \\
paired local/global factorization criterion & \texttt{joint\_dashboard\_factor\_iff} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent \\
ordinary LGGR names & \texttt{lggr\_nonpromotion}, \texttt{lggr\_witness\_and\_obstruction} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent. The finite split proved here is \texttt{lggr\_has\_global\_split} \\
quotient-modulo LGGR & \texttt{joint\_dashboard\_mod\_requires\_global\_congruence}, \texttt{lggr\_mod\_nonpromotion} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent \\
minimal finite LGGR witness & \texttt{minimal\_lggr\_witness} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent \\
finite gate stack & \texttt{certified\_iff\_all\_gates\_true}, missing-gate refusal lemmas & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent. Not the §6 C1--C8 stack \\
halted-computation name & \texttt{halting\_does\_not\_imply\_authority} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent. The finite statement proved here is \texttt{halt\_alone\_not\_authority} \\
counterfeit-surface name & \texttt{surface\_signs\_do\_not\_imply\_terminalized\_authority} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent. The finite statement proved here is \texttt{residual\_surface\_counterfeit} \\
evaluator sovereignty & \texttt{self\_owned\_evaluator\_boundary\_witness} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent \\
EPK lift-candidate requirements & \texttt{licensed\_epk\_lift\_requires\_all\_fields}, \texttt{carrier\_change\_alone\_refuses\_epk\_lift} & \texttt{{[}NEGATIVE\ BOUNDARY{]}} --- file absent \\
\end{longtable}

A 2026-07-17 note that \texttt{lake\ build\ PaperAF003} passed is not re-checked here, because those sources are not in this deposit.

Verification command:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{py {-}3.12 verify\_deposit.py {-}{-}test code/tests/test\_finite\_authority.py {-}{-}lean}
\end{Highlighting}
\end{Shaded}

Revision Notes

Version Note: v1 Pre-Print (June 2026).** Initial public pre-print after consolidation and release-hygiene review. Consolidates earlier private drafts on finite authority, LLM proposal systems, evaluated path kernels, boundary sufficiency, counterfeit descent, and the authority boundary of formal computation. External Lean names from that draft are not files in this deposit. The Lean in this deposit is \texttt{lean4/FiniteAuthority.lean}. No generated trace, formal halt, benchmark score, self-critique, tool call, or agent-local validation is claimed to carry authority without declared finite terminal descent.

Claim-ID body index (packaging)

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
ID
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Home
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{A1} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{A2} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{A3} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{A4} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{B1} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{B1a} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{B2} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{B3} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{B4} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{C1} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{C1a} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{C2} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{C3} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D1} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D2} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D3} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D3a} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D3b} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D3c} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D4} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D5} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D6} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D7} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D8} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D9} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D10} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D11} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D12} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D13} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D14} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{D15} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{Theme} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\texttt{Layered\ Authority\ Framework-T15} & sibling \texttt{003\_finite\_authority\_and\_non\_terminal\_computation\_claim\_ledger.md} \\
\end{longtable}

\end{document}

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_monograph.txt`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_monograph.txt`
- sha256: `2906a93718c22c20858a3ce8216bae0888810ee890ba845c4942bef31bf5c153`
- words: 9516

```text
Finite Authority and Non-Terminal Computation
Jeremy H. Carroll
2026-10-23
Version 2.0.3

## Abstract

Large Language Models, agentic AI systems, formal programs, and general symbolic machines generate traces. They emit strings, code, plans, proofs, critiques, tool calls, simulations, and candidate answers. None of those traces acquire authority by generation alone. Authority requires finite descent through declared representation, evaluation, verification, replay, obstruction accounting, leakage control, and terminalization.

This paper consolidates four overlapping drafts into one publication-facing companion to the current Layered Authority Framework v1.3 controlling preprint. Earlier drafts were written against Layered Authority Framework v1.2; v1.3 now controls the authority spine and theorem ledger. It does **not** reproduce the Layered Authority Framework authority spine, proof ledger, or higher-categorical machinery. Those documents control the formal definitions. This paper imports their authority object and compressed kernel, then applies them to LLM reasoning and formal computation.

The central claim is structural. A model output, benchmark score, tool trace, self-critique, program halt, or multi-agent local validation is a proposal unless it descends through a declared finite packet and reaches an authority-bearing terminal. Scaling, prompting, self-critique, benchmarks, tool use, retry, and agent orchestration can improve proposal quality or coverage. None replaces the terminalizer.

The paper develops five consequences: self-critique is not verification; scaling moves proposal mass but does not transfer authority; benchmark scores are packet-local; local agent validation does not compose without boundary sufficiency; and retry saturates unless it changes the evaluated packet. It then connects those results to the older computation boundary: Turing computation supplies the definitive abstraction of formal symbol motion, but halting is a syntactic terminal, not automatically an evidence terminal.

The final sections address the modern security risk: counterfeit descent. Generative systems reduce the cost of imitating authority signs---citations, proof style, JSON certificates, audit logs, institutional language, and review tone---faster than human institutions can scale verification. The defense is not trust in model fluency. The defense is terminalized finite descent: independent verifiers, replayable packets, typed refusals, obstruction signatures, and sovereign terminal gates.

In primitive-difference form, **Local Green != Global Red** means: a local dashboard may factor through the residual quotient while the paired local/global dashboard does not. This deposit verifies the finite split, the two-point witness, the three-point refusal, the class-increase identity, the halt-status separation, and the counterfeit-status separation in `lean4/FiniteAuthority.lean`. The quotient-modulo generalization and the evaluator-sovereignty witness are not theorems of this deposit. `omega_engine/lean4/PaperAF003` is not bundled here.

$$\boxed{
\text{Fluency proposes. Descent authorizes.}
}$$

## Context

$$\boxed{
\text{Reasoning authority is not generated. It is terminalized.}
}$$

$$\boxed{
\text{General symbol manipulation is not autonomous authority.}
}$$

0.  Relation to Layered Authority Framework

This paper is a **companion application**, not a replacement for Layered Authority Framework.

Layered Authority Framework is the controlling authority spine. It defines the Omega Tower, the typed terminal taxonomy, the Kleisli authority normal form, the soundness axioms, the role tower, and the proof ledger. This paper imports those results rather than reprinting them.

**Ownership split (Finite Descent Verification / Layered Authority Framework / Finite Obstruction Calculus).** Under the tower ownership split, the **Authority type, the $\mathsf{IsAuth}$ guard, and descent-packet data are owned by Finite Descent Verification**; **Layered Authority Framework** owns the governance capstone, terminalization discipline, and the authority non-promotion rules; **Finite Obstruction Calculus** routes and diagnoses obstruction packets and mints no authority. Earlier drafts of this paper attributed the dependent authority object to Layered Authority Framework. That attribution is corrected here: this paper imports the authority object and $\mathsf{IsAuth}$ from **Finite Descent Verification**, and imports terminalization and non-promotion discipline from **Layered Authority Framework**. It owns neither, and it mints neither.

**Reference lineage (v1.1 note).** This paper was drafted against Layered Authority Framework v1.2. The controlling preprint is now `999_Layered Authority Framework/v1.3_preprint.md` (which contains the Layered Authority Framework theorem ledger tables; `999_Layered Authority Framework/` carries no separate ledger file), together with `999_Layered Authority Framework/math_spine.md`. The LLM-spine theorem files for T1--T15 (§5) live at `omega_engine/research/encyclopedia/archived_research/encyclopedia_anomalon/` (files `08`--`37`). **Path correction (this pass).** Earlier revisions cited these files at `research/archive/encyclopedia_anomalon/`; that path does not exist in the repository (nor does `omega_engine/research/archive/`). The files themselves are present at the corrected path above and were read in this pass. **Status of those homes (verified, not assumed).** They carry `Status: PROVED-PROSE` --- prose proofs, not mechanized --- and `archived_research/` is a harvest folder, not the indexed canonical encyclopedia (`encyclopedia/indexes/by_layer.md`, `indexes/ledgers/`). Verifying and migrating them remains open as **PL-027-2**. **Namespace note:** this paper's T1--T15 are the *LLM-spine* theorems; they are distinct from the `Layered Authority Framework-T*` identifiers used inside the Layered Authority Framework v1.3 ledger (e.g., Layered Authority Framework-T15 is a different result from this paper's T15). One v1.3 change is load-bearing here: v1.3 declares a **Known Gate** --- the gauge $\Phi$ is *assumed*, not proved, positive-definite on nonzero quotient classes --- which conditions the counterfeit-detection test of §14 (see the hedge there).

The imported compressed kernel is:

$$\boxed{
\text{Difference}\to\text{Repair}\to\text{Quotient}\to\text{Closure}\to\text{Authority}.
}$$

**Root fence.** This arrow chain is a pipeline of declared packet stages. It is **not** a genesis order and **not** a derivation of the system from a single primitive. `Difference` here names the **non-sameness aspect of an admitted cut**, co-admitted with that cut's exhibited-retention aspect; neither aspect precedes, contains, creates, produces, or explains the other. This paper does not claim that difference alone derives the system, that difference creates structure, or that either requires the other as a prior carrier. The chain is imported; its root pricing is tracked at its home, not re-derived here.

For this paper:

  ----------------------------------------------------------------------------------------------------------------
  Layered Authority Framework primitive   LLM/computation reading
  --------------------------------------- ------------------------------------------------------------------------
  Difference                              parser deltas, verifier failures, local/global mismatch, trace defects

  Repair                                  declared transformations preserving the task boundary

  Quotient                                residual distinction modulo admissible repair

  Closure                                 failure or success of local residuals to glue globally

  Authority                               finite terminalization under a declared verifier and terminalizer
  ----------------------------------------------------------------------------------------------------------------

The controlling authority object --- **Finite Descent Verification-owned, imported here, defined by neither this paper nor Layered Authority Framework** --- is:

$$\boxed{
\mathsf{Authority}_S(x)
:=
\Sigma(t:\mathbb T_S)
\bigl(
\Pi_S^\sharp(x)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_S(t)
\bigr).
}$$

This paper uses the same object in the LLM-specific form:

$$\mathsf{Authority}_D(x,a)
:=
\Sigma(t:\mathbb T_D)
\bigl(
\Pi_D^\sharp(x,a)=\mathsf{inl}(t)
\wedge
\mathsf{IsAuth}_D(t)
\bigr).$$

Here $D$ is the declared descent packet for a task, model output, program trace, or benchmark claim.

**Non-duplication rule.** This paper does not restate the full Layered Authority Framework theorem ledger. It summarizes only the LLM/computation consequences needed for a reader to apply the finite-authority discipline.

This paper owns the consolidation, terminology, and LLM/computation-facing exposition. It does not own the Finite Descent Verification authority object, the Layered Authority Framework terminalization discipline, the EPK theorem, or the T1--T15 theorem proofs.

**Scope of Mechanization & Verification Grounding.** `lean4/FiniteAuthority.lean` mechanizes the finite statements named in the claim ledger (D1, D5, D6, D16). `code/tests/test_finite_authority.py` calls the shipped checkers in `code/mod_finite_authority_core.py` on those same finite cases. `PaperAF003` is not in this deposit. The halt and counterfeit theorems are equalities of finite enumerations. They are not $\mathsf{Authority}_D$, they do not use the §6 C1--C8 stack as a Lean structure, and they discharge no Finite Descent Verification obligation.

0.1 Verifier Soundness Is the Trust Root

All authority in this paper is verifier-relative. Layered Authority Framework does not declare V sound by fiat. It exposes V as the trust root and prevents proposal systems from silently replacing it.

0.2 Authority Scope Typing

"Verifier-relative" is a scope, and this paper now names it. Every occurrence of $\mathsf{Authority}_D$, $\mathsf{CertifiedAuthority}_D$, "certified", and "terminalized" in this paper is to be read at exactly one of these scopes:

  -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Scope                       Available here?                           Meaning
  --------------------------- ----------------------------------------- ---------------------------------------------------------------------------------------------------------------------------------------------------------------------
  `ContractAuthority`         **yes, where a packet $D$ is declared**   the claim satisfies a declared, replayable contract --- the packet fields of §3, discharged and logged per §17

  `VerifierScopedAuthority`   **yes, relative to a declared $V$**       the claim survives descent under a *named* verifier $V$, and inherits every unsoundness of $V$ (§0.1, §16 fatal row)

  `SemanticAuthority`         **NO --- UNAVAILABLE**                    that the claim is *true*. This paper declares **no semantic adapter**, so this scope is not available at any degree of this paper and is not claimed anywhere in it
  -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

$\mathsf{Authority}_D$ is therefore always `ContractAuthority` ∧ `VerifierScopedAuthority`, never `SemanticAuthority`. §20's closing claim, §6's gate stack, and §21's conclusion are all to be read at that scope. The paper's own §15 already says this in prose --- "we moved trust from an opaque generative system ... to a declared, inspectable, replayable finite predicate over a specific packet" --- and §16's "Verifier regress" row prices the residue. **An exact repair, a green gate vector, or a signed terminal does not imply semantic truth.**

0.3 What Authority-Bearing Use Requires

This paper is an authority paper, so it must state its own price. Nothing in this paper mints authority. Any *authority-bearing* use of its results --- anything that would let a terminal act on a claim --- requires all of the following, and this paper supplies only the ones marked:

  -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Requirement                                                                     Supplied here?
  ------------------------------------------------------------------------------- -----------------------------------------------------------------------------------------------------------------------------------------
  `SpecificationIdentity` --- which spec is being certified, fixed and named      **no.** §9's transport map $\chi$ is the same concern, left as a declared obligation, not a typed object

  `DetectorAdequacy` --- the detectors protect the distinctions the claim needs   **no.** See the warning below; this is the sharpest gap in the paper

  `ExhaustionWitness` --- the accepted set was actually exhausted, not sampled    **no.** Required by gate C5 / §12.1; see the note there

  `EvidenceCeiling` --- the declared bound past which evidence stops              **partial.** Named as a terminal (§13) and as `BudgetUnknown` (Appendix B); not required as a packet field

  `ReplayWitness` --- the descent path reruns and reproduces the terminal         **yes.** §12.2, gate C6, §17 log fields

  `Terminalizer` --- a declared $\tau$ mapping verified states to typed status    **yes.** §3, gate C8, §17

  `IsAuth` --- the Finite Descent Verification guard on the terminal              **no.** Imported and displayed in §0; never constructed in this paper, and absent from its Lean module (see the formalization firewall)
  -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

**Detector adequacy warning.** A replayable detector/profile is not automatically adequate for a claim. **A collapsing detector can make every profile exact.** Any authority-bearing Layered Authority Framework use requires a `DetectorAdequacy` certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope. This paper carries no such certificate, and the gap is live rather than theoretical: §16 already books "Parser insufficiency" and "Canonicalizer collapse" as serious attacks. A constant-true relation would be a collapsed detector, and this deposit does not count that witness as a proof. A green C2/C3/C5 therefore certifies nothing until the detector behind it is shown adequate.

1.  Claim Discipline

This paper is an authority theory for proposal systems. It is not a theory of consciousness, not a proof of general intelligence, not a refutation of Turing computation, and not a claim that all truth is finite.

Its claims are narrow:

1.  A generated trace is a proposal.
2.  A proposal does not become authority unless it descends through a declared finite packet.
3.  No proposal process may serve as the terminal authority for its own output unless the verifier and terminalizer are separately declared, replayable, and included in the explicit trust root.
4.  Scale, prompting, tool use, self-critique, benchmarks, retries, and agent orchestration may improve proposal quality or coverage, but none replaces the terminalizer.
5.  Formal computation may halt, but halting is not by itself authority.
6.  Public authority claims must disclose the packet: representation, evaluator, verifier, replay, leakage/provenance boundary, residuals, and terminal status.

$$\boxed{
\begin{gathered}\text{A generated claim is not authority until it survives finite descent}\\
\text{through a declared evaluator.}\end{gathered}
}$$

### 1.1 Why a Researcher Should Care

Three live engineering failures motivate this paper, and all three are category errors of the same kind. (1) Agent pipelines ship when every local validator is green and fail globally --- the local/global gluing defect of §11 --- and postmortems blame the model instead of the missing boundary object. (2) Benchmark scores are routinely transported to deployment tasks with no declared transport map, so procurement and safety cases inherit numbers that certify only survival inside the benchmark packet (§9). (3) Generative systems now produce authority-*looking* artifacts --- citations, audit logs, JSON certificates --- cheaper than institutions can verify them (§14), so any review process that screens on the *signs* of verification is already counterfeit-vulnerable. The paper gives each failure a typed name, a place in one descent discipline, and a concrete gate that would have refused it.

### 1.2 Related Work and Positioning

Nearest neighbors, and how this paper differs:

1.  **Proof-carrying code** (Necula, *Proof-Carrying Code*, POPL 1997). The closest engineering ancestor: the artifact ships with a checkable certificate, and trust sits in a small verifier rather than the producer. This paper generalizes the pattern from code+proof to arbitrary proposal traces, and adds the packet fields PCC does not model: replay, leakage/provenance boundary, residual ledger, and typed refusal.

2.  **Social-process critique of verification** (DeMillo, Lipton & Perlis, *Social Processes and Proofs of Theorems and Programs*, CACM 22(5), 1979). They argued mechanical proof does not create belief; authority is social. This paper accepts the gap but inverts the response: instead of abandoning mechanical authority, it narrows authority to what a declared finite packet can terminalize, and types everything else as proposal.

3.  **LLM-as-judge** (Zheng et al., *Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena*, NeurIPS 2023 Datasets & Benchmarks; arXiv:2306.05685). Empirically useful evaluator surrogates. In this paper's terms an LLM judge is another proposal law: usable inside a packet only if declared as the evaluator, never as a self-terminalizing authority (§15; LLM-as-evaluator circularity is a fatal row of §16).

4.  **Limits of self-correction** (Huang et al., *Large Language Models Cannot Self-Correct Reasoning Yet*, ICLR 2024; arXiv:2310.01798). Empirical evidence that intrinsic self-critique fails to improve reasoning reliably --- the empirical face of §7's structural claim that self-critique is $P_\theta \circ P_\theta$ and never escapes the proposal type.

5.  **Internal:** Layered Authority Framework (`999_Layered Authority Framework/`, controlling); Papers 020/023/025 (EPK composition calculus --- §4 and §11 import their objects); Paper 024 (machine-checked Authority Firewall); Paper 026 (downstream residual classification of what survives closure).

6.  Proposal Systems

A **proposal system** is any system that emits candidate claims before those claims have been externally terminalized. LLMs are proposal systems. Programs are proposal systems when their outputs require verification. Humans, institutions, laboratories, courts, markets, and proof assistants can also behave as proposal systems when they generate claims that require evaluation.

This is a structural analogy, not an ontological equivalence. Human beings are embodied biological agents. LLMs are parameterized generative models. Turing machines are formal symbol systems. They are not the same kind of thing. But in public authority contexts, all can emit proposals that require a finite packet before they become shared authority.

### 2.1 LLMs as Proposal Laws

Let $M$ be an LLM with parameters $\theta$. Given input $x$, the model defines a proposal law:

$$P_\theta(\gamma\mid x),$$

where $\gamma$ is a finite trace: tokens, tool calls, code edits, reasoning steps, or emitted actions. An extracted answer is:

$$a=\operatorname{extract}(\gamma).$$

The model can increase the probability of useful traces. It can generate long chains of apparent reasoning. It can call tools. It can critique itself. But the proposal law remains a proposal law.

$$\boxed{
P_\theta(\gamma\mid x)>0
\not\Rightarrow
\mathsf{Authority}_D(x,a).
}$$

### 2.2 Formal Programs as Proposal Traces

A formal computation also emits traces. A program may halt and return an output. In the classical Turing model, halting is a syntactic terminal: execution reaches a halt state under the declared transition function. Layered Authority Framework asks a different question:

$$\boxed{
\begin{gathered}\text{Does the halted output carry terminal evidence under a declared}\\
\text{authority packet?}\end{gathered}
}$$

If no verifier, evidence object, replay record, and authority-bearing terminalizer are supplied, the output remains a syntactic result, not an authority-bearing computation.

$$\boxed{
\mathsf{Turing\ Halting}
\not\Rightarrow
\mathsf{Authority}.
}$$

This is not a rejection of computation theory. It is a boundary on authority promotion.

3.  Finite Descent Packets

A proposal becomes eligible for authority only through a finite descent packet:

$$D=(K,E,V,\tau,\Lambda).$$

  ---------------------------------------------------------------------------------------------------------------
  Packet field                        Meaning
  ----------------------------------- ---------------------------------------------------------------------------
  $K$                                 representation regime / finite carrier

  $E$                                 evaluator projection over traces or candidates

  $V$                                 verifier satisfying declared independence, determinism, and replayability

  $\tau$                              terminalizer mapping verified states into authority/refusal/lift statuses

  $\Lambda$                           lift / retry / repair discipline with typed residuals
  ---------------------------------------------------------------------------------------------------------------

The packet must also provide replay evidence, obstruction accounting, leakage/provenance boundaries, and typed refusal when any gate fails.

A practical LLM packet usually includes:

1.  input schema;
2.  parser;
3.  canonicalizer;
4.  verifier;
5.  answer-fiber check;
6.  replay record;
7.  leakage/provenance audit;
8.  residual ledger;
9.  terminalizer.

$$\boxed{
\begin{gathered}\text{A proposal is not an authority. To bridge the gap, one must supply the}\\
\text{packet.}\end{gathered}
}$$

4.  Evaluated Path Kernel

The canonical finite trace representation for LLM authority claims is the **Evaluated Path Kernel**:

$$\boxed{
Z_\theta^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
e^{-\lambda C[\gamma]-\mu R[\gamma]}.
}$$

where:

  ------------------------------------------------------------------------------------------
  Symbol                              Meaning
  ----------------------------------- ------------------------------------------------------
  $\Gamma_{x\to y}$                   finite traces from input $x$ to extracted output $y$

  $P_\theta(\gamma\mid x)$            proposal mass assigned by the model

  $E(\gamma)$                         evaluator projection, often $0/1$

  $C[\gamma]$                         cost of the trace

  $R[\gamma]$                         residual risk / unresolved obstruction

  $\lambda,\mu\ge0$                   cost and risk sensitivities

  $Z_\theta^{\lambda,\mu}$            accepted proposal mass
  ------------------------------------------------------------------------------------------

**Exact Rational Pade Surrogate (Implementation Formulation).** In exact rational arithmetic on $\mathbb{Q}$, the exponential discounting kernel is represented by its first-order rational Pade surrogate:
$$Z_{\theta,\text{rat}}^{\lambda,\mu}(y\mid x) =
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,
P_\theta(\gamma\mid x)\,
\frac{1}{1 + \lambda C[\gamma] + \mu R[\gamma]}.$$
Both kernels are monotonically non-increasing in cost $C$ and residual risk $R$, strictly positive for non-negative inputs, and vanish as $C, R \to \infty$. The reference Python module implements both the continuous exponential kernel and the exact rational surrogate.

The EPK is **not** a source of authority. It is a representation of proposal mass after evaluator projection and cost/residual suppression. Authority still descends through Finite Descent Verification-style terminalization.

### 4.1 What the Kernel Is

The kernel is:

1.  a finite weighted sum over traces;
2.  a way to compare accepted proposal mass under a declared evaluator;
3.  a representation of how prompting, scaling, tools, cost, and residuals change proposal geometry;
4.  a finite shadow of richer path-like reasoning structures.

### 4.2 What the Kernel Is Not

The kernel is not quantum mechanics, not a Born rule, not a physical path integral, not a proof of consciousness, and not a truth functional. If $E$ is wrong, $Z_\theta$ can be high for wrong answers.

$$\boxed{
\begin{gathered}\text{High accepted proposal mass under a bad evaluator is still bad}\\
\text{authority.}\end{gathered}
}$$

### 4.3 Primitive-Difference LGGR Theorem

Let $P$ be a primitive difference object on claims, with zero relation $x\sim_P y$ and residual quotient $Q_P$. Let

$$L:X\to\mathcal L,\qquad G:X\to\mathcal G$$

be a local dashboard and a global verdict. If $L$ is invariant on zero-difference classes, but some zero-related pair disagrees globally,

$$x\sim_P y,\qquad G(x)\ne G(y),$$

then the local dashboard descends:

$$\exists \bar L:Q_P\to\mathcal L,\quad
\bar L([z])=L(z),$$

while the paired local/global dashboard does not:

$$\neg\exists H:Q_P\to\mathcal L\times\mathcal G,\quad
H([z])=(L(z),G(z)).$$

This is the precise finite meaning of the slogan:

$$\boxed{
\text{Local Green } \ne \text{ Global Red}.
}$$

The finite statement proved in this deposit is `lggr_has_global_split`: if the local color is constant on a declared relation and the joint local/global color is not, then some related pair shares a local color and differs in verdict. `two_point_lggr` is the two-point witness. `three_point_not_lggr` is the three-point carrier on which the local color is not constant, so the obstruction flag is false. The Python checker is `LGGRObstruction.verify_lggr_obstruction`.

The names `local_dashboard_factor_iff`, `joint_dashboard_factor_iff`, `lggr_nonpromotion`, `lggr_witness_and_obstruction`, and `minimal_lggr_witness` are not in this deposit. A witness that sets the relation to the constant true, and is therefore green because it protects no distinction, is not a theorem here.

The quotient-modulo generalization is not a theorem of this deposit. The names `joint_dashboard_mod_requires_global_congruence` and `lggr_mod_nonpromotion` are absent. Local dashboards remain evidence projections in the prose. That sentence is not a Lean theorem here.

### 4.4 Constructive Resolution: Minimal Verdict-Preserving Refinement

While the LGGR obstruction shows that a local quotient dashboard $q: X \twoheadrightarrow Q$ may fail to factor a global verdict $G: X \to Y$, this boundary failure can be resolved constructively by determining the minimal refinement of $Q$ through which $G$ descends.

**Definition (Verdict-Preserving Refinement Relation).** Let $X$ be a declared finite carrier, $q: X \twoheadrightarrow Q$ a quotient map, and $G: X \to Y$ a verdict map. Define the equivalence relation $\sim_*$ on $X$ by:
$$x \sim_* y \iff q(x) = q(y) \land G(x) = G(y).$$

**Theorem (Coarsest Refinement).** 1. The quotient $X / {\sim_*}$ preserves the existing quotient ($x \sim_* y \implies q(x) = q(y)$), and $G$ descends to a well-defined map $G_* : X / {\sim_*} \to Y$. 2. $X / {\sim_*}$ is the unique coarsest equivalence relation with these properties: if $\sim'$ refines $q$ and $G$ descends through $X / {\sim'}$, then $\sim' \subseteq \sim_*$. 3. The exact increase in the number of equivalence classes is given by:
$$|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1).$$
4. Every required class split admits an explicit witness: a pair $(x, y) \in q^{-1}(u)$ such that $q(x) = q(y)$ while $G(x) \neq G(y)$.

*Proof.* (1) If $x \sim_* y$, then $q(x) = q(y)$ by definition, so the partition induced by $\sim_*$ refines $Q$. Furthermore, $x \sim_* y \implies G(x) = G(y)$, so the map $G_*([x]_{\sim_*}) := G(x)$ is single-valued and well-defined. (2) Let $\sim'$ be any equivalence relation on $X$ such that $x \sim' y \implies q(x) = q(y)$ and $x \sim' y \implies G(x) = G(y)$. Then $x \sim' y \implies (q(x) = q(y) \land G(x) = G(y)) \implies x \sim_* y$. Hence $\sim' \subseteq \sim_*$, which establishes that $\sim_*$ is the coarsest such refinement. (3) For each $u \in Q$, its fiber $q^{-1}(u) \subseteq X$ is partitioned by $\sim_*$ into classes corresponding to the distinct values in $G(q^{-1}(u))$. The number of such sub-classes is precisely $|G(q^{-1}(u))|$. Summing over all $u \in Q$, $|X / {\sim_*}| = \sum_{u \in Q} |G(q^{-1}(u))|$. Subtracting $|Q| = \sum_{u \in Q} 1$ yields $|X / {\sim_*}| - |Q| = \sum_{u \in Q} (|G(q^{-1}(u))| - 1)$. (4) Whenever $|G(q^{-1}(u))| > 1$, there exist at least two distinct values $v_a \neq v_b \in G(q^{-1}(u))$. Selecting any $x \in q^{-1}(u) \cap G^{-1}(v_a)$ and $y \in q^{-1}(u) \cap G^{-1}(v_b)$ provides the witness: $q(x) = q(y) = u$ but $G(x) = v_a \neq v_b = G(y)$. $\square$

This constructive refinement converts the LGGR negative obstruction into a deterministic recipe for identifying exactly which boundary distinctions must be retained. `increase_formula` verifies the class-increase identity for nonempty verdict fibers. `compute_minimal_verdict_refinement` is the shipped checker, and `test_minimal_verdict_refinement_derivation` calls it. The coarsest refinement sentence above is this prose argument. It is not a theorem of `lean4/FiniteAuthority.lean`.

5.  Imported Fifteen-Theorem LLM Spine

The following is an imported theorem map from the archived LLM-spine companion files. This paper uses it as a dependency map, not as a self-contained proof ledger. Republication of theorem-grade claims requires either bundling those files or migrating them into the canonical encyclopedia.

  ------------------------------------------------------------------------------------------------------------------------------
  ID                      Result                             Role in this paper
  ----------------------- ---------------------------------- -------------------------------------------------------------------
  T1                      Proposal Non-Authority             generation does not authorize

  T2                      Self-Critique Non-Verification     model critique is still proposal

  T3                      Scaling Non-Transfer               scale moves proposal mass

  T4                      Benchmark Packet Non-Transfer      scores are packet-local

  T5                      Prompting as Perturbation          prompts change proposal distribution

  T6                      Tool Use as Path Extension         tools extend trace space

  T7                      Agent Boundary Non-Composition     local green does not compose

  T8                      Boundary Sufficiency               handoffs need evaluator-relevant preservation

  T9                      Retry Saturation                   blind retry has diminishing returns

  T10                     Answer Fiber Terminalization       unique accepted answer required

  T11                     Replay Authority                   certification requires replay

  T12                     Leakage-Free Evaluation            visible-input derivation matters

  T13                     Counterfeit Descent                forged authority signs must be detected

  T14                     Finite Authority Closure           complete gate stack is required

  T15                     Finite Terminalization Dominance   terminalized local solvers can dominate under measured conditions
  ------------------------------------------------------------------------------------------------------------------------------

The dependency shape is:

``​` mermaid
graph TD
    T1["T1 Proposal Non-Authority"]
    T10["T10 Answer Fiber Terminalization"]
    T12["T12 Leakage-Free Evaluation"]

    T2["T2 Self-Critique Non-Verification"]
    T3["T3 Scaling Non-Transfer"]
    T5["T5 Prompting Perturbation"]
    T6["T6 Tool Path Extension"]
    T8["T8 Boundary Sufficiency"]
    T11["T11 Replay Authority"]

    T4["T4 Benchmark Non-Transfer"]
    T7["T7 Agent Boundary Non-Composition"]
    T9["T9 Retry Saturation"]

    T13["T13 Counterfeit Descent"]
    T14["T14 Finite Authority Closure"]
    T15["T15 Finite Terminalization Dominance"]

    T1 --> T2
    T1 --> T3
    T1 --> T5
    T1 --> T6
    T1 --> T8
    T1 --> T13
    T1 --> T14

    T3 --> T4
    T3 --> T9
    T8 --> T7
    T10 --> T11
    T10 --> T14
    T11 --> T13
    T11 --> T14
    T12 --> T13
    T12 --> T14
    T13 --> T14
    T14 --> T15
``​`

6.  Finite Authority Closure

For an LLM output $a$ on input $x$, certified authority relative to a declared packet $D$ requires the complete gate stack:

$$\boxed{
\mathsf{CertifiedAuthority}_D(x,a)
\iff
\bigwedge_{i=1}^{8} C_i.
}$$

The equivalence is definitional. The stronger minimality claim --- that removing each gate admits a concrete counterfeit or failure mode --- is open until the per-gate witness catalog PL-027-1 is supplied.

  ---------------------------------------------------------------------------------------------------------------
  Gate                    Condition                           Failure terminal
  ----------------------- ----------------------------------- ---------------------------------------------------
  C1                      proposal generated                  `ProposalFailure`

  C2                      parseable output                    `ExtractionFailure` / `ParserInsufficient`

  C3                      canonicalization succeeds           `CanonicalizerFailure` / `CanonicalizerAmbiguity`

  C4                      verifier accepts                    `VerifierRejected` / `VerifierFailure`

  C5                      unique answer fiber                 `NoAccepted` / `AmbiguousAnswerFiber`

  C6                      replay confirms                     `ReplayHashMismatch` / `EnvironmentMismatch`

  C7                      leakage/provenance boundary clean   `LeakageDetected` / `ProvenanceUnknown`

  C8                      terminal gate accepts               `NonAuthorityTerminal` / `TerminalMismatch`
  ---------------------------------------------------------------------------------------------------------------

Failure of any single gate blocks packet-local certification:

$$\exists i\in\{1,\dots,8\}:\neg C_i
\Rightarrow
\neg\mathsf{CertifiedAuthority}_D(x,a).$$

This is the contrapositive of the definition above and carries nothing beyond it. Two further steps are **not** discharged here, and earlier revisions of this section elided both by writing $\mathsf{Authority}_D$ where $\mathsf{CertifiedAuthority}_D$ was meant:

- **Necessity --- declared, not proved.** $\mathsf{Authority}_D(x,a)\Rightarrow\bigwedge_{i=1}^{8}C_i$ is a `[POLICY RULE]`: it is what a compliant packet $D$ is *required to enforce*, not a theorem of this paper. Only under that declared rule does a failed gate refuse the §0 authority object rather than solely refusing this paper's certificate.
- **Sufficiency --- refused.** $\bigwedge_{i=1}^{8}C_i\Rightarrow\mathsf{Authority}_D(x,a)$ is **not claimed and is refused here.** $\mathsf{Authority}_D$ is the Finite Descent Verification dependent object of §0: it requires a terminal $t$ with $\Pi_D^\sharp(x,a)=\mathsf{inl}(t)$ *and* a proof of $\mathsf{IsAuth}_D(t)$. A conjunction of eight Boolean gates does not construct that dependent pair, and no theorem in this paper or its Lean module constructs it. $\mathsf{CertifiedAuthority}$ is a **packet-local certificate name**; the token "Authority" inside that name carries no authority. Granting to a conjunction of predicates what §2.1, §7, §8 and §13 deny to generation, self-critique, scaling and halting would be the same category error this paper exists to refuse.

> **OBSTRUCTION.** The following cannot be derived from what is available at this degree: a route from the gate conjunction $\bigwedge_i C_i$ to $\mathsf{Authority}_D(x,a)$. What would have to be admitted: a Finite Descent Verification descent packet with a constructed terminal $t$, an $\mathsf{IsAuth}_D(t)$ witness, a `DetectorAdequacy` certificate for each gate's detector, and an `ExhaustionWitness` for C5. What is lost if it is admitted without those: the gate stack becomes a counterfeit-descent surface --- eight green Booleans that *look* like a terminal seal and are not one.

The C1--C8 conjunction of this section is not a Lean theorem of this deposit. An external `DescentGateVector` with fields `hasRepresentation`, `hasEvaluator`, `hasVerifier`, `hasReplay`, `hasLeakageBoundary`, `hasResidualLedger`, `hasTerminalizer`, and `terminalAccepts` is a different eight-tuple, and that file is not bundled here. The names `certified_iff_all_gates_true`, `full_descent_gate_vector_certified`, and the `missing_*_refuses_certification` lemmas are absent. PL-027-1, the per-gate removal catalog, stays open.

### 6.1 Worked Example: One Row Through the Gate Stack `[WORKED EXAMPLE]`

Declared packet $D$ for the task $x$ = "compute $17 \times 23$; return the integer only": $K$ = decimal integer strings; parser = first integer token; canonicalizer = strip whitespace/leading zeros; $V$ = independent recomputation ($17 \times 23 = 391$, evaluated outside the proposal process); answer-fiber check on canonical equality; replay = rerun with pinned environment hash; leakage audit = prompt contains no target; $\tau$ = signed terminal status.

**Run 1.** Model emits "The answer is 391." Parser extracts `391`; canonical form `391`; $V$ accepts; fiber $\mathcal F_x = \{391\}$, $|\mathcal F_x| = 1$; replay reproduces; leakage clean; terminal accepts. Gate vector $(C_1,\dots,C_8) = (1,1,1,1,1,1,1,1)$ → $\mathsf{CertifiedAuthority}_D(x, 391)$.

**Run 2.** Model emits a fluent, self-audited paragraph concluding "...having carefully re-verified each partial product, the answer is certainly 397." Gates: $C_1$--$C_3$ pass; $C_4$ fails ($V$: $17 \times 23 = 391 \neq 397$). Terminal: `VerifierRejected`. Gate vector $(1,1,1,0,-,-,-,-)$. The embedded self-verification prose is a $P_\theta \circ P_\theta$ trace (§7); it never touches the gate outcome.

**Retry saturation (§10.3, concrete).** Assume independent retries under a fixed prompt and fixed evaluator, with per-sample acceptance probability $p = 0.3$. Then the marginal probability that the $(n{+}1)$-th retry is the first accepted sample is $(1-p)^n p$: retry 1 contributes $0.3$, retry 4 contributes $\approx 0.103$, retry 10 contributes $\approx 0.012$. The packet, evaluator, and authority object are unchanged throughout --- added retries move only proposal mass, with geometrically decaying returns, which is the §10.3 saturation claim in numbers.

*Import note (probability).* These numbers import probability semantics: a probability measure over samples, plus an independence assumption across retries. Neither is constructed at this paper's declared degree, and **no probability adapter is declared**. Read doctrinally, $p$ is a **declared finite normalized weight** --- an exhibited acceptance tally over a declared retry window --- and $(1-p)^n p$ is the arithmetic of that weight profile under a declared independence hypothesis. The saturation *conclusion* (retries under a fixed packet move only proposal mass) does not depend on the probabilistic reading; only the decay numbers do. The same import governs §8's $\Pr[\,\cdot\,]\to 1$ and §18's measured error rates $\epsilon_T,\epsilon_G$.

7.  Self-Critique Is Not Verification

A model-generated critique is another generated trace:

$$\gamma_2\sim P_\theta(\cdot\mid x,\gamma_1).$$

It may be useful. It may improve the next proposal. But it is not a verifier unless routed through an independent, deterministic, replayable verification specification.

$$\boxed{
\text{Self-critique is }P_\theta\circ P_\theta.\text{ It does not escape the proposal type.}
}$$

A self-critique may discover errors. It may be statistically correlated with correctness. It may improve pass rates. None of that makes it authority. Authority begins only when the critique is terminalized by a declared evaluator external to the proposal process being judged.

8.  Scaling Does Not Transfer Authority

Scaling changes $P_\theta$. It may improve fluency, coverage, candidate quality, benchmark survival, and probability of hitting an accepted answer. It does not define $E$, prove $V$, supply $\tau$, or generate a replay certificate.

$$\boxed{
\text{Scaling moves proposal mass. It does not create authority.}
}$$

Even if:

$$\Pr_{\gamma\sim P_{\theta_n}(\cdot\mid x)}
[V(\operatorname{extract}(\gamma))=\mathsf{Accept}]
\to 1,$$

the authority still comes from the verifier and terminalizer, not from the scale curve.

The legitimate scaling claim is narrower:

> Larger models may increase the probability of proposing traces that survive a declared finite packet.

That is useful. It is not authority transfer.

9.  Benchmarks Are Packet-Local

A benchmark score is a terminal value inside a benchmark packet:

$$D_B=(X_B,E_B,V_B,\tau_B,\Lambda_B).$$

It certifies survival under that packet. It does not certify general intelligence, general reasoning authority, or authority on another task packet $D_T$.

A transfer claim requires a declared transport map:

$$\chi:D_B\to D_T$$

and a justified bound $\delta(\chi)$. Only then may one assert a relation such as:

$$s_T(\theta)\ge s_B(\theta)-\delta(\chi).$$

The existence of $\chi$ alone does not supply $\delta$.

Without $\chi$, benchmark transfer is authority laundering.

$$\boxed{
\begin{gathered}\text{A benchmark score is packet-local. Transfer without a declared}\\
\text{transport map is counterfeit authority.}\end{gathered}
}$$

10. Prompting, Tools, and Retry

### 10.1 Prompting

Prompting changes the proposal distribution:

$$P_\theta(\gamma\mid x)\to P_\theta(\gamma\mid x,p).$$

It does not change the verifier, terminalizer, replay rule, or authority object. A prompt can help the model find better proposals. It cannot make a failed answer authoritative.

### 10.2 Tool Use

Tools extend the trace space:

$$\Gamma\to\Gamma_{\mathrm{tool}}.$$

A calculator, search engine, code interpreter, database, proof assistant, or solver may introduce new candidate traces. If the tool is a verifier, then the packet must declare it as such. Otherwise, tool use remains proposal-path extension.

### 10.3 Retry Saturation

Retry samples additional traces from the same or modified proposal geometry. Blind retry under a fixed prompt and fixed evaluator eventually saturates. Packet-changing retry can be useful when it changes the representation, parser, verifier, search space, or repair path.

$$\boxed{
\begin{gathered}\text{Retry is justified only when it is information-bearing or}\\
\text{packet-changing.}\end{gathered}
}$$

11. Boundary Sufficiency and Agentic AI

Agentic workflows often treat local validator success as global task success. The invalid inference is:

$$E_A(\gamma_A)=1,\quad E_B(\gamma_B)=1
\not\Rightarrow
E_G(\gamma_B\star\gamma_A)=1.$$

Local acceptance certifies global success only when the boundary object preserves evaluator-relevant information or the global evaluator factorizes across the handoff.

Let:

$$b=\pi(\gamma_A)$$

be the boundary object passed from Agent A to Agent B. Boundary sufficiency requires:

1.  the downstream trace depends on Agent A only through $b$;
2.  $b$ preserves everything needed by the global evaluator;
3.  dropped information is recorded as residual/loss;
4.  global evaluation is performed on the composed trace or validly factorized.

The evaluator gluing defect is:

$$\Delta_E(\gamma) = E_G(\gamma_B\star\gamma_A) - E_A(\gamma_A)E_B(\gamma_B).$$

The safety-critical case is:

$$E_A=1,\quad E_B=1,\quad E_G=0,$$

so:

$$\Delta_E=-1.$$

This is local green / global red.

$$\boxed{
\text{Local green is not global authority unless the projections glue.}
}$$

Section §4.3 gives the quotient theorem behind this engineering rule. Local validation can be a well-defined quotient observation while the global verdict fails to factor through the same quotient. In that case the handoff has not preserved evaluator-relevant information; it has hidden the obstruction.

12. Answer Fibers, Replay, and Leakage

### 12.1 Answer Fibers

Let $A_x$ be the accepted canonical-answer set:

$$A_x = \{ \operatorname{canon}(\operatorname{extract}(\gamma)) : V(\operatorname{canon}(\operatorname{extract}(\gamma))) = \mathsf{Accept} \}.$$

Authority requires $|A_x| = 1$.

For the unique accepted answer $a \in A_x$, the fiber $\mathcal F_x(a)$ may contain many traces. Multiple traces supporting the same canonical answer are not ambiguity; multiple distinct accepted canonical answers are ambiguity.

**Exhaustion is required, and this paper does not supply it (`ExhaustionWitness`).** The set-builder above ranges over **all** traces $\gamma$. So $|A_x| = 1$ is a claim about the entire trace space --- for a proposal law $P_\theta$, a claim about every generation the model could emit. It cannot be read off a run. Gate C5 is therefore **not finitely checkable as stated**: discharging it requires either an `ExhaustionWitness` over a declared finite enumeration of $\Gamma_x$, or a declared property of $V$ that fixes uniqueness independently of sampling. §6.1's Run 1 recovers $|A_x| = 1$ only because its $V$ is an independent recomputation accepting exactly one value --- a property of *that* verifier, never stated as a requirement, and not a property of the gate. Absent one of those two routes, C5 is a sampling claim wearing an unbounded quantifier, and a green C5 is a `DetectorAdequacy` failure in disguise.

### 12.2 Replay

Replay is the independent rerun of the descent path:

$$x\to\gamma\to a\to V(a)\to\tau(D(x,a)).$$

A replay certificate records the environment, parser, canonicalizer, verifier, inputs, outputs, hashes, and terminal status. If replay cannot reproduce the terminal, authority fails.

### 12.3 Leakage and Provenance

Leakage-free evaluation requires more than runtime isolation. It also requires provenance discipline: hidden labels, leaderboard tuning, private targets, contaminated examples, and rules learned from the test set must not enter the authority packet.

Runtime leakage is easier to check than provenance leakage. This remains a hard boundary.

13. Non-Terminal Computation

Turing computation is a correct abstraction of formal symbolic procedure. The overclaim begins when syntactic halting is promoted into evidential authority.

A Turing machine may halt with output $o$. That means it reached a halt state under the transition rules. It does not mean $o$ is physically valid, semantically correct, resource-appropriate, externally verified, or authority-bearing.

Layered Authority Framework refines computation into:

$$\boxed{
\mathsf{Computation}_{Layered Authority Framework}
(\mathsf{Process},\mathsf{Bound},\mathsf{Verifier},\mathsf{Evidence},\mathsf{Terminal}).
}$$

  ----------------------------------------------------------------------------------------
  Turing model                        Layered Authority Framework refinement
  ----------------------------------- ----------------------------------------------------
  infinite tape idealization          finite carrier / declared resource envelope

  transition rules                    Kleisli process with typed refusals

  halting state                       terminal evidence object

  computable function                 verified descent relation

  general machine                     representation transport, not autonomous authority

  divergent execution                 refusal / timeout / evidence-ceiling terminal
  ----------------------------------------------------------------------------------------

The durable claim is:

$$\boxed{
\mathsf{Formal\ Computability}
\not\Rightarrow
\mathsf{Authority}.
}$$

`halt_alone_not_authority` states that `evalHalt true none none` is `nonAuthorityHalt`. `gates_without_witness_not_authority` states that gates without a witness are `checklistCertified`. `gates_and_witness_authority` requires both flags. These are equalities of `HaltStatus`. `halted` is a `Bool`, not a halting predicate, and `HaltStatus.authority` is not $\mathsf{Authority}_D$. The Python checker is `evaluate_halted_trace`. This is not a theorem about Turing machines.

This is not a theorem about computability. It is a typing boundary: halting supplies a syntactic terminal, while authority requires an evidence terminal in a declared packet. This does not diminish Turing. It prevents the illegal promotion of symbol motion into evidence terminalization.

14. Counterfeit Descent

The main modern risk is not just that generative systems produce false text. It is that they imitate the signs of authority:

- citations;
- proof style;
- JSON certificates;
- audit logs;
- chain-of-thought rationales;
- institutional prose;
- legal tone;
- peer-review language;
- benchmark tables;
- "verified" badges.

`residual_surface_counterfeit` states that a halted flag, a positive residual flag, and a surface flag yield `counterfeitRefusal`. `zero_residual_no_gates` yields `nonAuthorityHalt`. The Python checker is `detect_counterfeit_descent`. These are equalities of `CounterfeitStatus`, not a theorem that surface signs never imply $\mathsf{Authority}_D$.

A counterfeit descent packet claims terminal authority while carrying missing, malformed, or inconsistent descent evidence.

The basic contradiction is:

$$\boxed{
\mathsf{ClaimedTerminal}=\mathsf{Exact}
\quad\wedge\quad
\Phi([\delta_C])>0.
}$$

The packet claims exact authority, but replayed obstruction accounting shows nonzero residual. That is not a style defect. It is a structural contradiction.

**Conditionality hedge (v1.1).** This detection test is conditional on the Layered Authority Framework v1.3 **Known Gate**: the gauge $\Phi$ is *declared*, not proved, positive-definite on nonzero quotient classes. If $\Phi$ vanishes on some nonzero residual class, a counterfeit packet carrying that residual passes the $\Phi$-test undetected. The test is therefore sound for refusal (a positive $\Phi$ reading is a real contradiction) but complete only under the declared separation hypothesis. The hypothesis is tracked at its home (Layered Authority Framework v1.3, Open Check #1), not re-registered here.

### 14.1 Counterfeit Packet Asymmetry

Generative systems lower the cost of producing authority-looking artifacts faster than institutions can scale verification. In the simplest no-prioritization backlog model, if generated authority-looking artifacts arrive at rate $r_G$ and real verification clears them at rate $r_V$, then whenever:

$$r_G>r_V,$$

the unresolved authority backlog grows. This is a pressure model, not a full queueing theorem.

This is an institutional verification-pressure problem. It cannot be solved by asking the same proposal systems to certify themselves.

### 14.2 Defense Rule

$$\boxed{
\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}
}$$

The defense stack is:

1.  external verifier;

2.  replay record;

3.  signed terminal status;

4.  obstruction ledger;

5.  leakage/provenance boundary;

6.  typed refusal;

7.  terminal consistency check.

8.  Evaluator Sovereignty

Alignment is not model virtue. It is governed terminal evaluation.

A model may propose. It may be helpful. It may be powerful. It may route work, call tools, and generate candidate certificates. But it may not own the terminal gate for the authority claim being judged.

Evaluator sovereignty means:

$$\boxed{
\begin{gathered}\text{The evaluator and terminalizer must be declared outside the proposal}\\
\text{authority being evaluated.}\end{gathered}
}$$

This does not require metaphysical certainty. It is an engineering reduction of trust surface. The claim is not:

> we solved truth absolutely.

The claim is:

> we moved trust from an opaque generative system over arbitrary outputs to a declared, inspectable, replayable finite predicate over a specific packet.

That reduction is valuable even though verifier soundness remains a load-bearing assumption.

The evaluator-sovereignty witness named `self_owned_evaluator_boundary_witness` is not in this deposit. Section 15 does not record that witness as a proved theorem.

16. Red-Team Boundary

This framework is conditional. It fails or loses usefulness under predictable conditions.

**Falsifiability.** This framework fails if a sound counterexample to gate minimality is exhibited --- a gate $C_i$ whose removal admits *no* counterfeit or failure mode (§6) --- or if a verifier-independent route to transferable authority is demonstrated: a proposal system whose un-terminalized outputs achieve the declared authority predicate on a packet it does not own. Verifier unsoundness does not falsify the framework (it is the declared trust root, §0.1); it bounds it.

  ------------------------------------------------------------------------------------------------------------
  Attack                         Severity                     Status
  ------------------------------ ---------------------------- ------------------------------------------------
  Verifier unsoundness           fatal                        known load-bearing assumption

  Parser insufficiency           serious                      coverage must be measured

  Canonicalizer collapse         serious                      false uniqueness / false multiplicity

  Hidden label leakage           serious                      runtime isolation easier than provenance proof

  Routing error                  moderate/serious             first-class error term

  Non-deterministic replay       moderate                     typed failure via environment mismatch

  Boundary information loss      serious                      must be measured or refused

  Benchmark overfitting          serious                      packet-local scores only

  Evaluator mismatch             moderate                     authority is evaluator-relative

  LLM-as-evaluator circularity   fatal                        proposal cannot terminalize itself

  Verifier regress               philosophical/foundational   trust surface reduction, not absolute truth

  Practicality cost              serious                      certified partition may be small
  ------------------------------------------------------------------------------------------------------------

The honest formulation is:

$$\boxed{
\begin{gathered}\text{We do not eliminate the authority problem. We reduce it to visible}\\
\text{finite descent and expose every place where descent can fail.}\end{gathered}
}$$

17. Engineering Protocol

A compliant runtime must log:

``​` text
task_id
input_packet_hash
model_id / proposal_source
trace_hash
parser_id
canonicalizer_id
verifier_id
evaluator_version
candidate_answer
canonical_answer
fiber_size
replay_environment_hash
replay_trace_hash
leakage_status
provenance_status
residual_vector / obstruction summary
terminal_status
terminal_signature
failure_terminal_if_any
``​`

A minimal runtime flow is:

``​` text
raw input
  -> input packet handler
  -> proposal engine
  -> parser
  -> canonicalizer
  -> verifier
  -> answer fiber checker
  -> replay logger
  -> leakage/provenance audit
  -> residual ledger
  -> terminalizer
  -> signed authority/refusal/lift certificate
``​`

Any skipped stage must either be justified by a declared equivalence certificate or produce a typed refusal. Silent skipping is not allowed.

18. Residual-First Row Terminalization

For finite task distributions such as benchmark rows, the practical pattern is:

``​` text
row
  -> family route
  -> parser
  -> deterministic solver / constrained proposer
  -> verifier
  -> answer fiber
  -> replay
  -> leakage audit
  -> terminal status
``​`

Each row must end in one of three classes:

1.  terminalized;
2.  residualized / lifted;
3.  fallback-handled without authority claim.

Nothing is trusted because it sounds right.

The finite terminalization system dominates an unmanaged global proposal model only under measured conditions:

$$\epsilon_T<\epsilon_G,$$

where $\epsilon_T$ and $\epsilon_G$ are measured error rates on the same task distribution, under the same scoring rule and deployment constraints.

A poorly engineered terminalizer can lose to a strong raw model. The dominance theorem is conditional and empirical, not guaranteed by doctrine.

### 18.1 Kaggle/Sweeper Evidence Reading

The Kaggle/Nemotron evidence review gives the paper a concrete LGGR warning. In the current evidence folder, firewall and replay checks can be green for the local artifact spine while global deployability remains yellow or red until the label-free submission, release paths, and policy gates also close.

The relevant evidence files read in this pass are:

- `omega_engine/products/omega_engine_kaggle/evidence/current_kaggle_situation_review.md`
- `omega_engine/products/omega_engine_kaggle/evidence/kaggle_claim_to_test_matrix.md`
- `omega_engine/products/omega_engine_kaggle/evidence/kaggle_mechanization_boundary.md`
- `omega_engine/products/omega_engine_kaggle/evidence/yellow_to_green_lock_gate_report.md`
- `omega_engine/products/omega_engine_kaggle/evidence/evidence_residual_authority_reconciliation.md`

The local facts are valuable: forged certified metadata is rejected, residual and score lanes cannot teach or certify, training export is separated, and replay/audit artifacts are checked. The global inference is narrower: those local gates do not prove private/test-time deployability or full Rust/Lean/ENC authority. This is exactly the §4.3 theorem in operational form. Local green certificates are admissible evidence only for the quotient they actually preserve.

19. Measured Intelligence and Soft Claims

*Note: This paper does not address consciousness, personhood, or private experience. Public claims about such matters require their own finite packets.*

20. Non-Claims

This paper does not claim:

1.  all truth is finite;
2.  LLMs cannot be useful;
3.  LLMs cannot improve;
4.  self-critique is useless;
5.  benchmarks are meaningless;
6.  Turing computation is false;
7.  formal computation lacks value;
8.  proof-assistant results with declared kernels and replay contracts are solely proposals;
9.  authority is absolute semantic truth;
10. verifier soundness is automatic;
11. every domain has a clean verifier;
12. this framework fully solves AI safety.

The claim is narrower and harder to evade:

$$\boxed{
\begin{gathered}\text{No generated output, formal trace, benchmark score, or halted}\\
\text{computation has authority without declared finite terminal descent.}\end{gathered}
}$$

21. Conclusion

LLMs propose. Programs compute. Agents route. Tools extend traces. Benchmarks score. Self-critiques generate. Turing machines halt.

None of these facts alone creates authority.

Authority begins only when a claim descends through a declared finite packet and reaches an authority-bearing terminal under an evaluator that is not owned by the proposal process being judged.

$$\boxed{
\text{A proposal is not authority.}
}$$

$$\boxed{
\text{A halt is not authority.}
}$$

$$\boxed{
\text{When authority signs can be forged, only replayable descent remains.}
}$$

22. Finite Obstruction Calculus / Layered Authority Framework Compliance Note

**Role:** Layered Authority Framework companion / application paper. Consolidates four private drafts into one publication-facing treatment of finite authority for LLM proposal systems and formal computation. It applies the authority spine; it does not constitute it.

**Degree:** Packet-relative, finite. This paper operates at two declared layers: (i) the **quotient/factorization layer** --- a `PrimitiveDifference` object with a zero-relation $\sim_P$ and residual quotient $Q_P$ (§4.3); and (ii) the **Layered Authority Framework terminal layer** --- packets, verifiers, terminalizers, typed refusals. **It does not operate a cochain complex.** No $C^k$, no $d_k$, and no $d_{k+1}\circ d_k=0$ certificate is declared or used anywhere, and none is claimed. The LGGR result is a **factorization/gluing obstruction through a residual quotient**, not a coboundary obstruction; in Finite Obstruction Calculus classification terms it is an `ActiveClosureFailure` shape --- local sections exist, the global section does not glue.

**Consumes:** the Finite Descent Verification authority object $\mathsf{Authority}_S$/$\mathsf{Authority}_D$ and the $\mathsf{IsAuth}$ guard (§0); Layered Authority Framework v1.3 terminalization discipline, non-promotion rules, terminal taxonomy, and the $\Phi$ gauge with its declared **Known Gate** (§14); the EPK (Papers 020/023/025); the `PrimitiveDifference` primitives (Lean); the LLM-spine T1--T15 (`PROVED-PROSE`, unmigrated --- PL-027-2).

**Produces:** the consolidation and LLM/computation-facing exposition; the packet schema $D=(K,E,V,\tau,\Lambda)$ (definition); the C1--C8 gate stack (definition); the finite LGGR split, halt-status separation, counterfeit-status separation, and class-increase identity in `lean4/FiniteAuthority.lean`; the §17 engineering protocol and Appendix B terminal taxonomy. It does not produce the quotient-modulo generalization.

**Does not produce:** authority of any kind; semantic truth; a limitation theorem about Turing computability; a probability adapter; a benchmark-transfer theorem; gate minimality (PL-027-1); a `DetectorAdequacy` certificate; an `ExhaustionWitness`; a construction of $\mathsf{IsAuth}$; any route from a gate conjunction to $\mathsf{Authority}_D$ (§6, refused).

**Authority status:** **This paper mints no authority.** It is an authority-*theory* paper, not an authority *source* --- the distinction §2 draws between proposal and terminal applies to this paper as much as to its objects. Scoped per §0.2: `ContractAuthority` and `VerifierScopedAuthority` are available only relative to a declared packet $D$ and a named verifier $V$, and inherit every unsoundness of $V$. **`SemanticAuthority` is UNAVAILABLE** --- no semantic adapter is declared at any degree of this paper. No theorem, gate vector, Lean witness, worked example, or conjunction of predicates in this paper authorizes anything. Any authority-bearing use requires a separate Finite Descent Verification/Layered Authority Framework descent packet, terminalizer, evidence ceiling, replay witness, `DetectorAdequacy` certificate, and `IsAuth` guard (§0.3).

**Declared imports:** probability semantics (§6.1, §8, §18 --- no adapter declared; see the import boundary below); independence across retries (§6.1); a rate/backlog pressure reading (§14.1, already hedged as "not a full queueing theorem"); Turing computation as the abstraction of formal symbol motion (§13, used as a boundary, never derived); the $\Phi$ gauge's positive-definiteness (§14, Layered Authority Framework v1.3 Known Gate --- *declared, not proved*).

**OracleNeeded / Q-gated items:** none claimed. This paper makes no Hilbert-space, Born, phase, continuum, entanglement, physical-realization, or quantum claim; §4.2 explicitly fences the EPK against exactly those readings ("not quantum mechanics, not a Born rule, not a physical path integral"). The $e^{-\lambda C-\mu R}$ weighting is a **declared scalar suppression**, not a path integral.

**Layered Authority Framework boundary:** Finite Obstruction Calculus diagnoses and routes; it mints nothing. Finite Descent Verification owns the Authority type, `IsAuth`, and descent-packet data. Layered Authority Framework owns the governance capstone, terminalization discipline, and non-promotion rules. **This paper owns none of the three** --- it consolidates and applies them (§0, ownership split).

**Mechanization status:** D1, D5, D6, and the class-increase identity D16 are proved in `lean4/FiniteAuthority.lean` and checked by the Python tests that call `code/mod_finite_authority_core.py`. A 2026-07-17 receipt for `lake build PaperAF003` names files that are not in this archive. Those names are not proofs of this package. The coarsest refinement sentence, the quotient-modulo generalization, evaluator sovereignty, and the EPK lift lemmas are not theorems here.

**Remaining open obligations:** **PL-027-1** --- per-gate minimality witness catalog (§6, `OPEN`). **PL-027-2** --- verify and migrate the LLM-spine T1--T15 homes from `encyclopedia/archived_research/` into the indexed canonical encyclopedia with statuses (§0, §5). Further gaps opened by this compliance pass, **not yet registered with global ledger IDs**: (a) the necessity direction $\mathsf{Authority}_D\Rightarrow\bigwedge_i C_i$ is a declared `[POLICY RULE]`, not a theorem (§6); (b) no `DetectorAdequacy` certificate for any gate (§0.3); (c) no `ExhaustionWitness` for gate C5 (§12.1); (d) no probability adapter for §6.1/§8/§18; (e) `SpecificationIdentity` unsupplied --- §9's transport map $\chi$ remains an obligation, not an object.

**Formalization-status firewall.** Any Lean or Python artifact cited here supports only the exact finite statement it checks. It does not discharge continuum, physical-realization, or Layered Authority Framework authority obligations. `HaltStatus.authority` and `CounterfeitStatus.authority` are enumeration constructors. They are not $\mathsf{Authority}_D$. This Lean file has no `IsAuth` and no descent packet.

**Import / Oracle boundary.** Any use of Hilbert space, Born uniqueness, phase, continuum, probability semantics, dynamics, physical interpretation, tensor composition, or empirical realization is an imported representation structure unless explicitly constructed at this paper's declared degree. Imported structures are not finite cochain operations and do not produce authority. This paper's live imports are **probability semantics and retry independence** (§6.1, §8, §18) and the **$\Phi$ separation hypothesis** (§14). A later probabilistic adapter may read this paper's unit-sum acceptance profiles as probability distributions; **this paper does not supply that adapter**, and none of its structural conclusions depends on one.

References

- Necula, G. C. (1997). Proof-Carrying Code. POPL.
- DeMillo, R. A., Lipton, R. J., & Perlis, A. J. (1979). Social Processes and Proofs of Theorems and Programs. CACM.
- Zheng et al. (2023). Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena. NeurIPS Datasets & Benchmarks.
- Huang et al. (2024). Large Language Models Cannot Self-Correct Reasoning Yet. ICLR.
- Internal: Layered Authority Framework v1.3 preprint, Layered Authority Framework math spine, Papers 020, 023, 024, 025, 026.

Appendix A --- Source Consolidation Notes

This paper consolidates four overlapping source drafts:

1.  `021_Finite_Authority_Reasoning_Theory.md`
2.  `022_A Theory of Finite Authority of Large Language Models.md`
3.  `003_Layered Authority Framework_and_the_Authority_Boundary_of_Formal_Computation.md`
4.  `005_Finite_Authority_Reasoning_Theory.md`

**Numbering-bridge note (v1.1).** The four source-draft titles above are *pre-renumber* draft names. In the current repository numbering, papers `003`, `005`, `021`, and `022` are unrelated works (see `published/number_crosswalk_20260609.md`); the drafts listed here were absorbed into this paper and do not exist as separate published papers.

The Layered Authority Framework documents are imported as controlling references (paths current as of v1.1; the paper was drafted against Layered Authority Framework v1.2):

1.  `999_Layered Authority Framework/v1.3_preprint.md` (controlling preprint; contains the Layered Authority Framework theorem ledger tables --- there is no separate `theorem_ledger.md` in `999_Layered Authority Framework/`)
2.  `999_Layered Authority Framework/math_spine.md`
3.  `omega_engine/research/encyclopedia/archived_research/encyclopedia_anomalon/` files `08`--`37` (LLM-spine T1--T15 companion theorem files; `Status: PROVED-PROSE` at home). **Path corrected this pass:** earlier revisions cited `research/archive/encyclopedia_anomalon/`, which does not exist in the repository. The files do exist, at the path above. Migration into the indexed canonical encyclopedia remains **PL-027-2**.

Material intentionally **not duplicated** here:

- Layered Authority Framework soundness axioms A0--A7 in full;
- Layered Authority Framework role tower proof ledger in full;
- full fifteen-theorem proof files;
- long red-team monograph;
- full engineering protocol;
- detailed Kaggle/Nemotron execution logs;
- full qualia/consciousness packet discussion.

Those belong in companion files or Foundational Research Archive entries.

Appendix B --- Minimal Failure Terminals

  -------------------------------------------------------------------------------------------
  Failure terminal                    Meaning
  ----------------------------------- -------------------------------------------------------
  `NoRepresentation`                  input or claim has no declared carrier

  `ParserInsufficient`                parser cannot extract required structure

  `CanonicalizerFailure`              canonical form missing or inconsistent

  `VerifierRejected`                  verifier rejects candidate

  `VerifierFailure`                   verifier crashes or cannot decide

  `AmbiguousAnswerFiber`              more than one accepted canonical answer

  `ReplayHashMismatch`                replay does not reproduce terminal

  `EnvironmentMismatch`               replay environment changed

  `LeakageDetected`                   hidden/prohibited information entered

  `ProvenanceUnknown`                 ruleset or example source cannot be trusted

  `BoundaryInsufficient`              handoff loses evaluator-relevant information

  `TerminalMismatch`                  claimed terminal disagrees with replayed state

  `CounterfeitPacket`                 authority-looking packet lacks valid descent evidence

  `NonAuthorityTerminal`              packet terminalizes, but not as authority

  `BudgetUnknown`                     finite budget exhausted before authority/refusal

  `LiftRequired`                      current packet cannot decide without declared lift
  -------------------------------------------------------------------------------------------

Appendix C --- Single-Paper Kernel

$$\boxed{
\begin{aligned}
&\text{Formal systems, LLMs, and agents produce traces.}\\
&\text{Traces are proposals until terminalized.}\\
&\text{Terminalization requires declared finite descent.}\\
&\begin{gathered}\text{No proposal process may serve as the terminal authority for its own}\\
\text{output unless the verifier and terminalizer are separately declared,}\\
\text{replayable, and included in the explicit trust root.}\end{gathered}\\
&\text{Authority signs are now forgeable.}\\
&\text{Therefore authority must be replayable, typed, and packet-bound.}
\end{aligned}
}$$

Appendix D --- Claim-Type Ledger

Claim types per `paper_hygiene_standard.md` Part B. This is a consolidation/companion paper: it imports its formal objects and theorems; the standalone companion ledger lives in this paper's directory (`003_finite_authority_claim_ledger.md`).

  -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  \#                      Claim (location)                                                                                               Type
  ----------------------- -------------------------------------------------------------------------------------------------------------- ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  D1                      Authority object, kernel chain, descent packet $D = (K,E,V,\tau,\Lambda)$ (§0, §3)                             `[DEFINITION]` --- imported. **Finite Descent Verification** owns the Authority type and $\mathsf{IsAuth}$; Layered Authority Framework owns terminalization/non-promotion discipline. This paper owns neither (attribution corrected this pass)

  D2                      $P_\theta(\gamma \mid x) > 0 \not\Rightarrow \mathsf{Authority}_D(x,a)$ (§2.1) and the claims of §7, §8        `[NEGATIVE BOUNDARY]` --- the cited homes are prose outside this deposit. H1 and H2 are not discharged here

  D3                      Halt-status separation (§2.2, §13)                                                                             `[PROVED]` + `[SCOPE FENCE]` --- `halt_alone_not_authority`, `gates_without_witness_not_authority`, `gates_and_witness_authority`. Equalities of `HaltStatus`. Not a theorem about Turing machines, and not $\mathsf{Authority}_D$

  D4                      EPK $Z_\theta^{\lambda,\mu}$ (§4)                                                                              `[DEFINITION]` --- imported (Papers 020/025); explicitly not an authority source (§4.2)

  D5                      Finite LGGR split (§4.3, §11)                                                                                  `[PROVED]` --- `lggr_has_global_split`, `two_point_lggr`, `three_point_not_lggr`. The quotient-modulo names are not in this deposit

  D6                      $\mathsf{CertifiedAuthority}_D \iff \bigwedge C_i$ (§6)                                                        `[DEFINITION]` --- definitional, as §6 states. The external `certified_iff_all_gates_true` name is not in this deposit. $\mathsf{CertifiedAuthority}_D \Rightarrow \mathsf{Authority}_D$ is **refused** (§6); $\mathsf{Authority}_D \Rightarrow \bigwedge C_i$ is a `[POLICY RULE]`, not a theorem

  D7                      Gate minimality --- removing any $C_i$ admits a known counterfeit/failure mode (§6)                            `OPEN` --- asserted with named failure terminals but no per-gate witness catalog in this paper; obligation **PL-027-1**

  D8                      Worked example (§6.1)                                                                                          `[WORKED EXAMPLE]`

  D9                      Benchmark transfer schema $\chi$, $s_T \ge s_B - \delta(\chi)$ (§9)                                            `[POLICY RULE]` --- states what a transfer claim must supply; not a transfer theorem. The `SpecificationIdentity` this would require is unsupplied (§0.3)

  D10                     $\Delta_E$ gluing defect; local green / global red (§11)                                                       `[DEFINITION]` + the finite split in D5 + inherited Paper 020/023 cases. Those inherited cases are not re-proved here

  D11                     Counterfeit-status separation (§14)                                                                            `[PROVED]` + `[SCOPE FENCE]` --- `residual_surface_counterfeit`, `zero_residual_no_gates`. Equalities of `CounterfeitStatus`, not $\mathsf{Authority}_D$

  D12                     Counterfeit contradiction test $\mathsf{ClaimedTerminal} = \mathsf{Exact} \wedge \Phi([\delta_C]) > 0$ (§14)   `[DEFINITION]` (the typed contradiction). Detection-completeness is `[NEGATIVE BOUNDARY]`: the $\Phi$ separation is an open gate, not a check in this deposit

  D13                     Evaluator sovereignty witness (§15)                                                                            `[NEGATIVE BOUNDARY]` --- `self_owned_evaluator_boundary_witness` is not in this deposit

  D14                     $r_G > r_V \Rightarrow$ backlog grows (§14.1)                                                                  `[INTERPRETIVE]` --- elementary rate argument; no queueing model is claimed

  D15                     Dominance $\epsilon_T < \epsilon_G$ (§18)                                                                      `[NEGATIVE BOUNDARY]` --- the cited home is prose outside this deposit. Finite family cover is a modelling assumption, not a theorem here

  D16                     Kaggle/sweeper evidence reading (§18.1)                                                                        `[INTERPRETIVE]` --- a reading of evidence files, not a result. Local firewall/replay checks do not imply global deployability

  D17                     Non-claims (§19, §20)                                                                                          `[SCOPE FENCE]`
  -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

Appendix E --- External Lean4 Design Inventory & Scope Fence

> **SCOPE FENCE --- External names are not proofs of this deposit.** The table below lists developmental names from `omega_engine/lean4/PaperAF003`. Those files are not in this package. The proved statements of this deposit are in `lean4/FiniteAuthority.lean`, and the Python checks call `code/mod_finite_authority_core.py`.

  --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  Theme                                         Name cited from outside this deposit                                               Status
  --------------------------------------------- ---------------------------------------------------------------------------------- -----------------------------------------------------------------------------------------------------------
  local dashboard factorization                 `local_dashboard_factor_iff`                                                       `[NEGATIVE BOUNDARY]` --- file absent

  paired local/global factorization criterion   `joint_dashboard_factor_iff`                                                       `[NEGATIVE BOUNDARY]` --- file absent

  ordinary LGGR names                           `lggr_nonpromotion`, `lggr_witness_and_obstruction`                                `[NEGATIVE BOUNDARY]` --- file absent. The finite split proved here is `lggr_has_global_split`

  quotient-modulo LGGR                          `joint_dashboard_mod_requires_global_congruence`, `lggr_mod_nonpromotion`          `[NEGATIVE BOUNDARY]` --- file absent

  minimal finite LGGR witness                   `minimal_lggr_witness`                                                             `[NEGATIVE BOUNDARY]` --- file absent

  finite gate stack                             `certified_iff_all_gates_true`, missing-gate refusal lemmas                        `[NEGATIVE BOUNDARY]` --- file absent. Not the §6 C1--C8 stack

  halted-computation name                       `halting_does_not_imply_authority`                                                 `[NEGATIVE BOUNDARY]` --- file absent. The finite statement proved here is `halt_alone_not_authority`

  counterfeit-surface name                      `surface_signs_do_not_imply_terminalized_authority`                                `[NEGATIVE BOUNDARY]` --- file absent. The finite statement proved here is `residual_surface_counterfeit`

  evaluator sovereignty                         `self_owned_evaluator_boundary_witness`                                            `[NEGATIVE BOUNDARY]` --- file absent

  EPK lift-candidate requirements               `licensed_epk_lift_requires_all_fields`, `carrier_change_alone_refuses_epk_lift`   `[NEGATIVE BOUNDARY]` --- file absent
  --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

A 2026-07-17 note that `lake build PaperAF003` passed is not re-checked here, because those sources are not in this deposit.

Verification command:

``​` text
py -3.12 verify_deposit.py --test code/tests/test_finite_authority.py --lean
``​`

Revision Notes

Version Note: v1 Pre-Print (June 2026).\*\* Initial public pre-print after consolidation and release-hygiene review. Consolidates earlier private drafts on finite authority, LLM proposal systems, evaluated path kernels, boundary sufficiency, counterfeit descent, and the authority boundary of formal computation. External Lean names from that draft are not files in this deposit. The Lean in this deposit is `lean4/FiniteAuthority.lean`. No generated trace, formal halt, benchmark score, self-critique, tool call, or agent-local validation is claimed to carry authority without declared finite terminal descent.

Claim-ID body index (packaging)

  -----------------------------------------------------------------------------------------------------------------
  ID                                  Home
  ----------------------------------- -----------------------------------------------------------------------------
  `A1`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `A2`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `A3`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `A4`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `B1`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `B1a`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `B2`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `B3`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `B4`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `C1`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `C1a`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `C2`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `C3`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D1`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D2`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D3`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D3a`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D3b`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D3c`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D4`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D5`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D6`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D7`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D8`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D9`                                sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D10`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D11`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D12`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D13`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D14`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `D15`                               sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `Theme`                             sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`

  `Layered Authority Framework-T15`   sibling `003_finite_authority_and_non_terminal_computation_claim_ledger.md`
  -----------------------------------------------------------------------------------------------------------------

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/MANIFEST.sha256`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/MANIFEST.sha256`
- sha256: `869895c81eb6e491e8762dcb9765c1678ecdb7a129bdf0f7107faba2b075bc0e`
- words: 66

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
2a40d56a51acdade927e0fa45bfa348c7f37144601d00d0619ae121bd14b68e3  README.md
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
a13b6eef22510d221691944b9b90cf56e2a098ba9eb781944a548a5fa4a051ce  code/mod_finite_authority_core.py
ffed33c0f5c9a5be72cbc7d84a6529f63a7f07390c9804ddcdb05eb561923b0e  code/tests/test_finite_authority.py
41545934138f92b8548fe034d0a6bfb621ca46d486442cf69e9332af06943d86  docs/descriptions.md
cd4416c0a6254d6cc670c548dd311491c33d6d7af99aad1471584fb807899986  docs/equation_locations.json
d44d686c21569f4ff84dba8150885b0be85b2544e4d8fec3278207c2e381b7d1  docs/references.md
04b58559168fb7b8107f8d6a226466cb8fce5615956afd0192de29513492a323  docs/render_receipt.json
8c45278080a33479ee194f913a7622a1e37f1ad1a6c87ad6b3569d93eabf7e6e  docs/rendered_text.txt
ca9ac2fbccce9b35aa920ff30fa528ba38a4f4e90f4ee05aac443486b7d8effc  finite_authority_and_non_terminal_computation_change_log.md
cdc594fae120fa6de6d6cd5ee60b106391851814203931947f657ed9c52de9d8  finite_authority_and_non_terminal_computation_claim_ledger.md
44d211c9f260f754422ce474dc182a675a88ba3d1feb2a8c3e115e1bca244482  finite_authority_and_non_terminal_computation_math_spine.json
2e2ddab64ca0b6d487cab39e09658aec7b563c8648ae189ac4c3994c11a84bcd  finite_authority_and_non_terminal_computation_math_spine.md
a7af57ec39e56b87c1a9c4a8b4a44d52219931055bb0874c67947e92d6c9bd2b  finite_authority_and_non_terminal_computation_monograph.md
1f63680c506d36c982c25cd5b291ff39044f15aee6ed3601058f5356d6f1480c  finite_authority_and_non_terminal_computation_monograph.pdf
318269f983e63ba8210b68a6b1dba24caa57b4727c0eba2709fee3898e1ce4ea  finite_authority_and_non_terminal_computation_monograph.tex
2906a93718c22c20858a3ce8216bae0888810ee890ba845c4942bef31bf5c153  finite_authority_and_non_terminal_computation_monograph.txt
99220749ea671875e9832af562a39413c5ddeec9a97b427297fc5afead089c69  lean4/Census.lean
9dcc2a4e73620c8946b309e3a862f33f13a7f1f32c640afe0fa7bca19db4cc93  lean4/FiniteAuthority.lean
18a5afc49d18d5a6466c299c74b9efd5e1c21e9b621d9d976919b064c75f8445  lean4/axiom_report.txt
ecd70424df3fc80468a9e8af89333402b19274cc395b2f47e55296e81314e2f7  lean4/lake-manifest.json
5ac8aa50614c454c4ac9a453a0cd0645dc94e9ca4c48245396601b9a6184259c  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
fcca7bdc47d77a3444560d104a4b2b1fd576885a430c472e467a27a9a6b8b114  pyproject.toml
91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27  scripts/build_pdf.py
6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d  scripts/obstruction-preamble.tex
d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f  scripts/paper_spine.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
2b5b9e38535e212a72c70998df22c95c83c31ff6b48b62e169279c42f0f6c522  verify_deposit.py
ce9bdaa07ade0d70a0b2eabb564a0b63f0c34aa866958a52805ed9a7731bc060  zenodo_metadata.json

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/pyproject.toml`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/pyproject.toml`
- sha256: `fcca7bdc47d77a3444560d104a4b2b1fd576885a430c472e467a27a9a6b8b114`
- words: 83

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "finite-authority-and-non-terminal-computation"
version = "2.0.3"
description = "Finite Authority and Non-Terminal Computation: Proposal Systems, Evaluated Path Kernels, and Structural Firewalls"
readme = "finite_authority_and_non_terminal_computation_monograph.md"
requires-python = ">=3.10"
dependencies = []

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
]

[tool.setuptools]
package-dir = {"" = "code"}

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code", "."]
addopts = "-p no:debugging"

[tool.ruff]
line-length = 100
target-version = "py312"

[tool.mypy]
mypy_path = ["code"]
warn_unused_configs = true
warn_redundant_casts = true
warn_unused_ignores = true

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/README.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/README.md`
- sha256: `2a40d56a51acdade927e0fa45bfa348c7f37144601d00d0619ae121bd14b68e3`
- words: 529

```markdown
# Finite Authority and Non-Terminal Computation

Prepared republication edition 2.0.3 · 2026-10-23. No new public deposit or DOI is asserted.

PDF regeneration: `py -3.12 scripts/build_pdf.py`. This uses the canonical math-spine renderer and requires Pandoc, XeLaTeX, PyMuPDF, and the Times New Roman, Cascadia Mono, Cambria Math and Latin Modern Math fonts. The shipped PDF is already rendered. The standalone proofs remain pinned to Lean 4.35.0.

**Proposal Systems, Evaluated Path Kernels, Local Green != Global Red Obstructions, and Structural Firewalls**

Author: Jeremy H. Carroll  
Series: `001_finite_obstruction_calculus`  
Paper Key: `001_finite_obstruction_calculus/028_finite_authority_and_non_terminal_computation`  
Version: 2.0.3 (2026-10-23)  
License: Creative Commons Attribution 4.0 International (CC-BY-4.0) / Apache-2.0 (Code)  
DOI: not assigned for this prepared edition.

---

## Nonclaims and Scope

This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing. All computational claims are demonstrated over finite discrete complexes with exact rational arithmetic. No claim of continuum dynamics or empirical realism is asserted.

---

## Overview

This research package formalizes the boundary between non-terminal computation (traces, proposals, token sequences, and halting states) and terminalized operational authority:
1. **Proposal Systems vs Authority**: Generative models, search engines, and Turing machines generate traces with probability $P_\theta(\gamma \mid x) > 0$. High proposal mass is not authority.
2. **Evaluated Path Kernel (EPK)**: Traces are integrated into an accepted mass $Z_\theta^{\lambda, \mu}(y \mid x)$ under declared evaluators, with exact rational costs and residual penalties.
3. **C1–C8 Gate Stack**: Operational authority requires the conjunction of eight gates (schema validity, evaluator projection, verifier sovereignty, trust root audit, exhaustive bounds, replay determinism, boundary sufficiency, and terminalization). Any failure yields a typed refusal.
4. **Halting is not Authority**: Formal program termination represents syntactic halting; operational authority requires an independent, replayable evidence terminal.
5. **Local Green != Global Red (LGGR)**: A local dashboard can factor through zero-difference equivalence classes while the joint local/global dashboard provably fails to factor due to global cycle obstructions.
6. **Counterfeit Descent Detection**: Structural defenses against systems that imitate authority surface signs (citations, JSON tags, confidence markers) without valid descent witnesses.

---

## Directory Structure

``​`text
.
├── README.md                                          # Package overview
├── LICENSE                                            # Creative Commons Attribution 4.0
├── LICENSE-CODE                                       # Apache 2.0 / MIT
├── MANIFEST.sha256                                    # Release checksum manifest
├── SHA256SUMS                                         # Full tree cryptographic checksums
├── pyproject.toml                                     # Python configuration
├── zenodo_metadata.json                               # Zenodo deposit metadata
├── verify_deposit.py                                  # Deterministic verification runner
├── finite_authority_and_non_terminal_computation_monograph.md # Canonical monograph
├── finite_authority_and_non_terminal_computation_change_log.md # Revision history
├── finite_authority_and_non_terminal_computation_claim_ledger.md # Claim registry
├── code/
│   ├── deposit_paths.py                               # Safe path traversal
│   ├── mod_finite_authority_core.py                   # Core exact rational model and evaluator
│   └── tests/
│       └── test_finite_authority.py                   # Pytest suite
├── lean4/
│   ├── FiniteAuthority.lean                           # Finite LGGR, halt, counterfeit, and class-increase proofs
│   ├── Census.lean                                    # Axiom census
│   ├── lakefile.lean
│   ├── lake-manifest.json
│   └── lean-toolchain                                 # leanprover/lean4:v4.33.1
├── docs/
│   ├── descriptions.md                                # Single-Version Unicode Word documentation
│   └── references.md                                  # Bibliography & citation register
├── scripts/
│   └── regen_sha256sums.py                            # Checksum generator
└── tools/
    └── rebuild_release.py                             # Deterministic zip builder
``​`

---

## Verification

To verify this package locally:

``​`bash
# 1. Run unit test suite
py -3.12 -m pytest code/tests/test_finite_authority.py

# 2. Run deposit verifier
py -3.12 verify_deposit.py --test code/tests/test_finite_authority.py --lean
``​`

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/SHA256SUMS`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/SHA256SUMS`
- sha256: `a153ca691b60a831f2923237535de5173a3fe74ddd71419e260747de74e7d4b2`
- words: 68

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
869895c81eb6e491e8762dcb9765c1678ecdb7a129bdf0f7107faba2b075bc0e  MANIFEST.sha256
2a40d56a51acdade927e0fa45bfa348c7f37144601d00d0619ae121bd14b68e3  README.md
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
a13b6eef22510d221691944b9b90cf56e2a098ba9eb781944a548a5fa4a051ce  code/mod_finite_authority_core.py
ffed33c0f5c9a5be72cbc7d84a6529f63a7f07390c9804ddcdb05eb561923b0e  code/tests/test_finite_authority.py
41545934138f92b8548fe034d0a6bfb621ca46d486442cf69e9332af06943d86  docs/descriptions.md
cd4416c0a6254d6cc670c548dd311491c33d6d7af99aad1471584fb807899986  docs/equation_locations.json
d44d686c21569f4ff84dba8150885b0be85b2544e4d8fec3278207c2e381b7d1  docs/references.md
04b58559168fb7b8107f8d6a226466cb8fce5615956afd0192de29513492a323  docs/render_receipt.json
8c45278080a33479ee194f913a7622a1e37f1ad1a6c87ad6b3569d93eabf7e6e  docs/rendered_text.txt
ca9ac2fbccce9b35aa920ff30fa528ba38a4f4e90f4ee05aac443486b7d8effc  finite_authority_and_non_terminal_computation_change_log.md
cdc594fae120fa6de6d6cd5ee60b106391851814203931947f657ed9c52de9d8  finite_authority_and_non_terminal_computation_claim_ledger.md
44d211c9f260f754422ce474dc182a675a88ba3d1feb2a8c3e115e1bca244482  finite_authority_and_non_terminal_computation_math_spine.json
2e2ddab64ca0b6d487cab39e09658aec7b563c8648ae189ac4c3994c11a84bcd  finite_authority_and_non_terminal_computation_math_spine.md
a7af57ec39e56b87c1a9c4a8b4a44d52219931055bb0874c67947e92d6c9bd2b  finite_authority_and_non_terminal_computation_monograph.md
1f63680c506d36c982c25cd5b291ff39044f15aee6ed3601058f5356d6f1480c  finite_authority_and_non_terminal_computation_monograph.pdf
318269f983e63ba8210b68a6b1dba24caa57b4727c0eba2709fee3898e1ce4ea  finite_authority_and_non_terminal_computation_monograph.tex
2906a93718c22c20858a3ce8216bae0888810ee890ba845c4942bef31bf5c153  finite_authority_and_non_terminal_computation_monograph.txt
99220749ea671875e9832af562a39413c5ddeec9a97b427297fc5afead089c69  lean4/Census.lean
9dcc2a4e73620c8946b309e3a862f33f13a7f1f32c640afe0fa7bca19db4cc93  lean4/FiniteAuthority.lean
18a5afc49d18d5a6466c299c74b9efd5e1c21e9b621d9d976919b064c75f8445  lean4/axiom_report.txt
ecd70424df3fc80468a9e8af89333402b19274cc395b2f47e55296e81314e2f7  lean4/lake-manifest.json
5ac8aa50614c454c4ac9a453a0cd0645dc94e9ca4c48245396601b9a6184259c  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
fcca7bdc47d77a3444560d104a4b2b1fd576885a430c472e467a27a9a6b8b114  pyproject.toml
91e390fcd15c1617e7940c744ed37e10b817a243a25daf75ab86e208c2e49c27  scripts/build_pdf.py
6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d  scripts/obstruction-preamble.tex
d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f  scripts/paper_spine.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
2b5b9e38535e212a72c70998df22c95c83c31ff6b48b62e169279c42f0f6c522  verify_deposit.py
ce9bdaa07ade0d70a0b2eabb564a0b63f0c34aa866958a52805ed9a7731bc060  zenodo_metadata.json

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/zenodo_metadata.json`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/zenodo_metadata.json`
- sha256: `ce9bdaa07ade0d70a0b2eabb564a0b63f0c34aa866958a52805ed9a7731bc060`
- words: 286

```json
{
  "title": "Finite Authority and Non-Terminal Computation",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-23",
  "version": "2.0.3",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "description": "Large Language Models, agentic AI systems, formal programs, and general symbolic machines generate traces: strings, code, plans, proofs, critiques, tool calls, simulations, and candidate answers. None of those traces acquire authority by generation alone. Authority requires finite descent through declared representation, evaluation, verification, replay, obstruction accounting, leakage control, and terminalization. A model output, benchmark score, tool trace, self-critique, program halt, or multi-agent local validation is a proposal unless it descends through a declared finite packet and reaches an authority-bearing terminal. Scaling, prompting, self-critique, benchmarks, tool use, retry, and agent orchestration can improve proposal quality or coverage; none replaces the terminalizer. We establish five structural consequences: self-critique is not verification; scaling moves proposal mass but does not transfer authority; benchmark scores are packet-local; local agent validation does not compose without boundary sufficiency (Local Green != Global Red); and retry saturates unless it changes the evaluated packet. Halting of a Turing computation supplies a syntactic terminal, not automatically an evidence terminal. We further formalize counterfeit descent detection and evaluator sovereignty. This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.",
  "keywords": [
    "finite authority",
    "non-terminal computation",
    "proposal systems",
    "evaluated path kernel",
    "verifier sovereignty",
    "boundary sufficiency",
    "counterfeit descent",
    "local green global red",
    "exact rational arithmetic"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Python reference implementation and tests: Apache-2.0 / MIT. To verify the deposit locally, run 'py -3.12 -m pytest code/tests/test_finite_authority.py' followed by 'py -3.12 verify_deposit.py --test code/tests/test_finite_authority.py --lean'. Prepared republication edition dated 2026-10-23; not a new public deposit or DOI."
}

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/descriptions.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/descriptions.md`
- sha256: `41545934138f92b8548fe034d0a6bfb621ca46d486442cf69e9332af06943d86`
- words: 664

```markdown
# Scientific Description: Finite Authority and Non-Terminal Computation

This deposit contains the complete research package for Finite Authority and Non-Terminal Computation, authored by Jeremy H. Carroll.

Series: 001_finite_obstruction_calculus  
Paper ID: 001_finite_obstruction_calculus/028_finite_authority_and_non_terminal_computation  
Version: 2.0.3 (2026-10-23)  
DOI: not assigned for this prepared edition.  

---

## 1. Context and Problem Statement

Automated reasoning systems, generative language models, and formal program executions generate symbolic traces (proof sketches, token sequences, code edits, simulation results). A widespread category error conflates trace generation or syntactic program halting with normative epistemic or operational authority. Fluency or execution survival is treated as proof of correctness. This monograph formalizes the boundary between non-terminal computation (proposals) and terminalized operational authority, establishing the necessary finite descent machinery required for verifiable certification.

---

## 2. Core Mathematical Contributions

1. Proposal Law Formulation: Precise characterization of model emissions as proposal laws P_theta(gamma | x) that do not imply operational authority without finite descent.
2. Evaluated Path Kernel (EPK): Formalization of accepted proposal mass Z_theta(y | x) across traces under a declared evaluator with exact rational cost and residual suppression.
3. Primitive-Difference LGGR Theorem: Proof that local dashboards can factor through zero-difference quotient spaces while the paired local/global dashboard provably fails to factor due to global cycle obstructions (Local Green != Global Red).
4. C1–C8 Conjunctive Gate Stack: Complete specification of eight operational gates (schema validity, evaluator projection, verifier sovereignty, trust root audit, exhaustive bounds, replay determinism, boundary sufficiency, and terminalization) whose conjunction is required for authority certification.
5. Halting-Authority Non-Implication: Formal demonstration that Turing halting provides a syntactic terminal but does not by itself constitute an evidence terminal.
6. Counterfeit Descent Refusal: Structural criteria for detecting and rejecting counterfeit descent packets where surface signs imitate authority despite non-zero residual obstruction.

---

## 3. Mathematical Framework

- Finite Descent Packets: Formal tuple D = (K, E, V, tau, Lambda) encompassing representation carrier, evaluator, verifier, terminalizer, and lift/repair discipline.
- Scoped Authority Taxonomy: Demarcation of ContractAuthority (schema fulfillment), VerifierScopedAuthority (verifier-relative descent), and the unavailability of SemanticAuthority without a declared semantic adapter.
- Typed Refusal Terminals: Complete catalog of typed failure terminals (NoRepresentation, VerifierRejected, ReplayHashMismatch, BoundaryInsufficient, CounterfeitPacket, etc.) ensuring fail-closed operation.

---

## 4. Computational Implementation and Conformance

The package includes an audited Python reference implementation under `code/mod_finite_authority_core.py` and a unit test suite under `code/tests/`:
- Exact Rational Arithmetic: Evaluated Path Kernel mass and defect fractions computed using fractions.Fraction.
- Gate Stack Validator: Evaluates conjunction across all eight gates and returns typed refusal reasons upon defect detection.
- Halting Non-Implication Tester: Demonstrates that halted execution without verifier gates yields NonAuthorityTerminal.
- Counterfeit Detector: Identifies surface signs (citations, JSON tags, confidence markers) paired with non-zero residual defects.
- LGGR Quotient Obstruction: Validates factorization of local dashboard alongside failure of joint local/global dashboard.

---

## 5. Evaluator Soundness and Non-Claims

This monograph assigns no authorization, changes no jurisdiction, and confers no institutional standing. It does not establish semantic truth or empirical realism. Verifier satisfaction reflects compliance with declared finite checks, not universal truth. The external verifier remains the irreducible trust root.

---

## 6. Scope Boundaries and Falsifiability

- Bounded Discrete Complexes: Formal models apply to finite state systems and discrete computational traces.
- Model Passivity: Evaluator decisions remain independent of generative model parameters or internal chain-of-thought structures.
- Falsifiability: The framework is falsified if any proposal generation process can be shown to establish operational authority without independent verifier descent, or if a local dashboard factorization ensures global section existence across non-trivial cycles.

---

## 7. Deposit Contents

- `finite_authority_and_non_terminal_computation_monograph.md`: Canonical monograph manuscript.
- `finite_authority_and_non_terminal_computation_claim_ledger.md`: Claim status register.
- `finite_authority_and_non_terminal_computation_change_log.md`: Package version log.
- `code/mod_finite_authority_core.py`: Python reference implementation.
- `code/tests/test_finite_authority.py`: Unit test suite.
- `lean4/FiniteAuthority.lean`: Finite proofs checked by `verify_deposit.py --lean`.
- `docs/descriptions.md`: Scientific description register.
- `docs/references.md`: Bibliography and citation register.
- `pyproject.toml`, `zenodo_metadata.json`, `LICENSE`, `LICENSE-CODE`: Metadata and packaging.
- `verify_deposit.py`, `scripts/regen_sha256sums.py`, `tools/rebuild_release.py`: Deterministic verification and release tooling.

---

## 8. Citation and Verification Notice

To verify the deposit:
``​`bash
py -3.12 -m pytest code/tests/test_finite_authority.py
py -3.12 verify_deposit.py --test code/tests/test_finite_authority.py --lean
``​`

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/equation_locations.json`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/equation_locations.json`
- sha256: `cd4416c0a6254d6cc670c548dd311491c33d6d7af99aad1471584fb807899986`
- words: 9

```json
{"locations":[{"destination":{"page":0,"to":[72.0,252.66],"zoom":0.0},"equation_id":"f19e767f-217f-585c-944e-b947bccc7ecd","equation_key":"E0001","expression_sha256":"52e281b0eac9898d1c9e8c20962d4a871b6d99554c4d390c2670bc41447b39e0","marker":"math-E0001-0001","occurrence":1},{"destination":{"page":0,"to":[72.0,195.58],"zoom":0.0},"equation_id":"e7a10f3d-1011-5011-b792-321c4f1a08c5","equation_key":"E0002","expression_sha256":"17473ef01fcd89dfb24b3adf084abc3f4c813911a41f157dfa4a4fd3c253d069","marker":"math-E0002-0002","occurrence":2},{"destination":{"page":0,"to":[72.0,166.32],"zoom":0.0},"equation_id":"a87a5c13-1ce6-5c57-822b-312e2a046188","equation_key":"E0003","expression_sha256":"35488983dbd697720b223cc6be8cc84a379c75b5989b9282d7aef90d2b669c9d","marker":"math-E0003-0003","occurrence":3},{"destination":{"page":1,"to":[296.61,656.24],"zoom":0.0},"equation_id":"a87e4e64-24c7-5083-ae5d-e33a7f2a71ab","equation_key":"E0004","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0004-0004","occurrence":4},{"destination":{"page":1,"to":[375.6,608.42],"zoom":0.0},"equation_id":"a87e4e64-24c7-5083-ae5d-e33a7f2a71ab","equation_key":"E0004","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0004-0005","occurrence":5},{"destination":{"page":1,"to":[261.62,411.16],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0006","occurrence":6},{"destination":{"page":1,"to":[72.0,379.14],"zoom":0.0},"equation_id":"b27552ec-e28b-5a45-9e5b-b7b884b4be79","equation_key":"E0006","expression_sha256":"b8b2a5d62a4abb201efc821c98ca5e2fb97782d40c706d0773f896387afeda52","marker":"math-E0006-0007","occurrence":7},{"destination":{"page":1,"to":[72.0,104.51],"zoom":0.0},"equation_id":"5925ed3e-12e3-5ddd-a711-997c1e64b14c","equation_key":"E0007","expression_sha256":"0e50125eec48a64031aed25f9a6833265f3a33d73e75e2e12e71f6d95a6c4724","marker":"math-E0007-0008","occurrence":8},{"destination":{"page":2,"to":[72.0,707.89],"zoom":0.0},"equation_id":"19a7b060-6791-5806-a956-6bf6ee841a6b","equation_key":"E0008","expression_sha256":"9d57b1ecafbcab1c90c3746b200a4e1811463367406bbe2ee76e711c58ac0f2c","marker":"math-E0008-0009","occurrence":9},{"destination":{"page":2,"to":[93.85,656.24],"zoom":0.0},"equation_id":"206e3276-2a2b-5d9c-8aee-3c6c5696925e","equation_key":"E0009","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0009-0010","occurrence":10},{"destination":{"page":2,"to":[365.59,530.71],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0011","occurrence":11},{"destination":{"page":2,"to":[403.91,435.07],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0012","occurrence":12},{"destination":{"page":2,"to":[456.82,435.07],"zoom":0.0},"equation_id":"06acead5-f6d2-519e-9069-6aa6e74e76e3","equation_key":"E0011","expression_sha256":"3073f8b8c991ddfdfc0f806b69987fe70b65f612c2591db1ec92ec46cb5301cf","marker":"math-E0011-0013","occurrence":13},{"destination":{"page":2,"to":[306.95,378.99],"zoom":0.0},"equation_id":"206e3276-2a2b-5d9c-8aee-3c6c5696925e","equation_key":"E0009","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0009-0014","occurrence":14},{"destination":{"page":2,"to":[329.44,344.47],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0015","occurrence":15},{"destination":{"page":2,"to":[417.71,333.51],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0016","occurrence":16},{"destination":{"page":2,"to":[447.09,322.55],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0017","occurrence":17},{"destination":{"page":2,"to":[72.0,258.82],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0018","occurrence":18},{"destination":{"page":2,"to":[393.67,89.17],"zoom":0.0},"equation_id":"e72407fe-cda0-56f8-8c24-f4ea77c29d07","equation_key":"E0013","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0013-0019","occurrence":19},{"destination":{"page":3,"to":[172.0,595.73],"zoom":0.0},"equation_id":"08f09a86-855b-5b5b-aaee-7f18de889515","equation_key":"E0014","expression_sha256":"55d1823545b5b4c3cbc42b784c5e84605ffbe8e59d1dee9782cd87741eef9dc3","marker":"math-E0014-0020","occurrence":20},{"destination":{"page":3,"to":[72.0,260.86],"zoom":0.0},"equation_id":"967cfc95-7e2d-53cb-a91e-d784f30f0931","equation_key":"E0015","expression_sha256":"09aecb10b6a15ad817faac1948b0505a3c3e9e317b8f013d8e4a01e4c6dc90a2","marker":"math-E0015-0021","occurrence":21},{"destination":{"page":4,"to":[293.7,506.09],"zoom":0.0},"equation_id":"ae124f67-43a1-523e-925b-f060ba2acf36","equation_key":"E0016","expression_sha256":"7768b2ace70354969b4c3516dc6d5bc58a146823f0c0ee743ae94adc992dddf3","marker":"math-E0016-0022","occurrence":22},{"destination":{"page":4,"to":[87.77,317.56],"zoom":0.0},"equation_id":"d9dcb158-7223-5a62-9c26-378aae82368d","equation_key":"E0017","expression_sha256":"08f271887ce94707da822d5263bae19d5519cb3614e0daedc4c7ce5dab7473f1","marker":"math-E0017-0023","occurrence":23},{"destination":{"page":4,"to":[215.04,317.56],"zoom":0.0},"equation_id":"2d2c5be3-255a-5252-a736-c438d8fd34f1","equation_key":"E0018","expression_sha256":"2b4af44cb17349bb9452292a447fe70d48c9ce08e68dd2f74e9628cf8ac625b8","marker":"math-E0018-0024","occurrence":24},{"destination":{"page":4,"to":[275.65,317.56],"zoom":0.0},"equation_id":"dbbcc4c3-e691-5229-99eb-13c121f3a0ee","equation_key":"E0019","expression_sha256":"2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881","marker":"math-E0019-0025","occurrence":25},{"destination":{"page":4,"to":[72.0,315.42],"zoom":0.0},"equation_id":"d9e816c9-6127-5835-8d37-b92433323a1a","equation_key":"E0020","expression_sha256":"2f5e26f2f6c417345e5b0ced2f37cb3d2f4a69d63fc2effa87acbe11725e51d9","marker":"math-E0020-0026","occurrence":26},{"destination":{"page":4,"to":[98.47,263.76],"zoom":0.0},"equation_id":"c5f2f2c0-40a0-5902-a7ec-716c0401c241","equation_key":"E0021","expression_sha256":"67610b0632683369b69db194167ac4c38ed7c7cfab252970ced9e152b9b45554","marker":"math-E0021-0027","occurrence":27},{"destination":{"page":4,"to":[72.0,261.53],"zoom":0.0},"equation_id":"e5e1aaff-b156-5e59-b738-cb0a4a666e53","equation_key":"E0022","expression_sha256":"8115a31ea6409f371e8c0ff8662d8db42c8ba2bc064cbfaaff856a0df5f0a72d","marker":"math-E0022-0028","occurrence":28},{"destination":{"page":4,"to":[72.0,195.87],"zoom":0.0},"equation_id":"9428fed3-d78c-5f01-bdca-f15e128365b4","equation_key":"E0023","expression_sha256":"2e78828676daf88795fbfd616d11d0e0ec9e20896da08d696bcb5a43ccc2afa3","marker":"math-E0023-0029","occurrence":29},{"destination":{"page":4,"to":[72.0,94.35],"zoom":0.0},"equation_id":"13548804-392c-5b69-84fb-2e82ffa5decc","equation_key":"E0024","expression_sha256":"a73b7f6c3e764778bf47f32a3f285728e3914bef005edb9e335a091943686a9d","marker":"math-E0024-0030","occurrence":30},{"destination":{"page":5,"to":[72.0,642.74],"zoom":0.0},"equation_id":"b1fb6408-72d5-5b37-bec2-5efcf28960ec","equation_key":"E0025","expression_sha256":"1ea7c9f4b88494aeb5bb921e4ba9ba2918b0b348936a02c4822e0a7aceef05c8","marker":"math-E0025-0031","occurrence":31},{"destination":{"page":5,"to":[72.0,553.03],"zoom":0.0},"equation_id":"ae160f71-5e96-561c-90da-a59a7a9cc678","equation_key":"E0026","expression_sha256":"a01fdf5a36647db1d3d4ddf088845b9fd6e796d1e0f8c0e4586763d1d6d78eb5","marker":"math-E0026-0032","occurrence":32},{"destination":{"page":5,"to":[72.0,477.94],"zoom":0.0},"equation_id":"c978a4a7-5e4b-5fec-b818-f135306dc964","equation_key":"E0027","expression_sha256":"86be9a55762d316a3026c2836d044f5fc76e34da10e1b45feee5f18be7edb177","marker":"math-E0027-0033","occurrence":33},{"destination":{"page":5,"to":[72.0,456.51],"zoom":0.0},"equation_id":"5770bc08-7f00-57d5-8f78-4e893a75ee39","equation_key":"E0028","expression_sha256":"a9f51566bd6705f7ea6ad54bb9deb449f795582d6529a0e22207b8981233ec58","marker":"math-E0028-0034","occurrence":34},{"destination":{"page":5,"to":[72.0,435.09],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0035","occurrence":35},{"destination":{"page":5,"to":[72.0,411.53],"zoom":0.0},"equation_id":"08f09a86-855b-5b5b-aaee-7f18de889515","equation_key":"E0014","expression_sha256":"55d1823545b5b4c3cbc42b784c5e84605ffbe8e59d1dee9782cd87741eef9dc3","marker":"math-E0014-0036","occurrence":36},{"destination":{"page":5,"to":[72.0,387.96],"zoom":0.0},"equation_id":"59e9f671-6d5c-596a-b214-c77fe6615a5b","equation_key":"E0029","expression_sha256":"4e73a24d6dbb26ffc7286927b7452dfaae09dbed05a0d0c38adab081c78d96fe","marker":"math-E0029-0037","occurrence":37},{"destination":{"page":5,"to":[72.0,201.17],"zoom":0.0},"equation_id":"ce54da12-8968-530e-8bea-0b7890412905","equation_key":"E0030","expression_sha256":"b2ce8dc0c3a3f8c724ea230d15b63d36e2d7208ad29484f2f2502ce06998cb16","marker":"math-E0030-0038","occurrence":38},{"destination":{"page":5,"to":[72.0,116.08],"zoom":0.0},"equation_id":"2d0117a5-751a-5693-bc66-9736001deda1","equation_key":"E0031","expression_sha256":"efee5f5dbf0e6b8acc5584c1714bcd896e11a79d68602efd2365f4f5253faec9","marker":"math-E0031-0039","occurrence":39},{"destination":{"page":6,"to":[72.0,667.93],"zoom":0.0},"equation_id":"06d94013-b40f-5296-9968-5b97b9c55774","equation_key":"E0032","expression_sha256":"d1daadd313ef8d84c6fc1789a27131f670a80c175ac54e5d0880a6f644af18e3","marker":"math-E0032-0040","occurrence":40},{"destination":{"page":6,"to":[394.64,667.93],"zoom":0.0},"equation_id":"dbbcc4c3-e691-5229-99eb-13c121f3a0ee","equation_key":"E0019","expression_sha256":"2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881","marker":"math-E0019-0041","occurrence":41},{"destination":{"page":6,"to":[471.67,667.93],"zoom":0.0},"equation_id":"68bfb4a1-5d98-5f2f-9214-cea350abfd51","equation_key":"E0033","expression_sha256":"a1fce4363854ff888cff4b8e7875d600c2682390412a8cf79b37d0b11148b0fa","marker":"math-E0033-0042","occurrence":42},{"destination":{"page":6,"to":[72.0,646.5],"zoom":0.0},"equation_id":"2b534540-3729-5d0e-a5ea-045571602623","equation_key":"E0034","expression_sha256":"dbbfddcc5e99461cecce8259edbd160e161fd05d0ce8e441305b113bd48dbabc","marker":"math-E0034-0043","occurrence":43},{"destination":{"page":6,"to":[72.0,625.08],"zoom":0.0},"equation_id":"381f2266-e081-57fd-9215-941f67ef16f6","equation_key":"E0035","expression_sha256":"3e76a2f915a13151a088e1b62cc6d13badba15222e2b6690c3f7ee1ccfe93cae","marker":"math-E0035-0044","occurrence":44},{"destination":{"page":6,"to":[407.08,625.08],"zoom":0.0},"equation_id":"78d6871c-8cf1-5345-8f28-43b407bf2d9b","equation_key":"E0036","expression_sha256":"a93875fe509ac2fae0e0939d3ec71c4d978244c7398dd7185ca68c393426a5a6","marker":"math-E0036-0045","occurrence":45},{"destination":{"page":6,"to":[72.0,603.65],"zoom":0.0},"equation_id":"3b23abee-89a0-5605-88c4-fb95f41f9905","equation_key":"E0037","expression_sha256":"0b48edf18f7147254059dd09610a34422ddeb83a84cf880984f090dfa116faab","marker":"math-E0037-0046","occurrence":46},{"destination":{"page":6,"to":[72.0,582.23],"zoom":0.0},"equation_id":"4ff858ac-8f43-54c6-88f7-f8b944f55a1b","equation_key":"E0038","expression_sha256":"f118871b9616a47f0eb332e2fc0ae4532f64f6c22603a71580d00e2c915bc48c","marker":"math-E0038-0047","occurrence":47},{"destination":{"page":6,"to":[72.0,560.8],"zoom":0.0},"equation_id":"c46ff6d8-56e4-5167-8cbe-36ca44333cf7","equation_key":"E0039","expression_sha256":"a7e63584e0f2e11708ee994ab96d9833d3196fef39be33c5044fd5cc6a37e0ac","marker":"math-E0039-0048","occurrence":48},{"destination":{"page":6,"to":[72.0,539.38],"zoom":0.0},"equation_id":"b79283c0-699e-5c26-a369-625d8f5ff75b","equation_key":"E0040","expression_sha256":"296fd778fc6960fd6c76054f489816ae77264f66fbbef492190f15e84301369b","marker":"math-E0040-0049","occurrence":49},{"destination":{"page":6,"to":[466.77,494.36],"zoom":0.0},"equation_id":"91c18e31-83a4-541d-83b7-18d019eb9ec6","equation_key":"E0041","expression_sha256":"e8f19fc28423d827ada9ca8879d296789c93c677139b2eba4f2ddb9ec9edfe46","marker":"math-E0041-0050","occurrence":50},{"destination":{"page":6,"to":[371.07,482.41],"zoom":0.0},"equation_id":"9ee76a9f-497a-5792-bc13-118d3c4fc735","equation_key":"E0042","expression_sha256":"27a7ebc58afd6329b453dcc565c625b4b9ce84b1e3691d757b8a83908c9ba031","marker":"math-E0042-0051","occurrence":51},{"destination":{"page":6,"to":[291.24,421.79],"zoom":0.0},"equation_id":"681018c9-3a9f-501a-9b1e-740383c6547f","equation_key":"E0043","expression_sha256":"6b23c0d5f35d1b11f9b683f0b0a617355deb11277d91ae091d399c655b87940d","marker":"math-E0043-0052","occurrence":52},{"destination":{"page":6,"to":[369.44,421.79],"zoom":0.0},"equation_id":"3c9b5b11-1272-5d09-9d28-92146091bf80","equation_key":"E0044","expression_sha256":"8c2574892063f995fdf756bce07f46c1a5193e54cd52837ed91e32008ccf41ac","marker":"math-E0044-0053","occurrence":53},{"destination":{"page":6,"to":[128.54,409.83],"zoom":0.0},"equation_id":"0f2aa8f4-f4ce-5fa9-ab9b-259d619dc5f4","equation_key":"E0045","expression_sha256":"3b9ded77f432c135f1b5c383cdf0b6d81d918b9c30dd3de5b963444ff6da8cf3","marker":"math-E0045-0054","occurrence":54},{"destination":{"page":6,"to":[170.77,212.08],"zoom":0.0},"equation_id":"5770bc08-7f00-57d5-8f78-4e893a75ee39","equation_key":"E0028","expression_sha256":"a9f51566bd6705f7ea6ad54bb9deb449f795582d6529a0e22207b8981233ec58","marker":"math-E0028-0055","occurrence":55},{"destination":{"page":6,"to":[221.02,212.08],"zoom":0.0},"equation_id":"3022c307-20c3-50c3-b3b9-ca358c4d62f1","equation_key":"E0046","expression_sha256":"10fe1936c50972770c568b962aa0de55ed721d15c6d494d87eac1c2672ebb3e6","marker":"math-E0046-0056","occurrence":56},{"destination":{"page":6,"to":[72.0,209.46],"zoom":0.0},"equation_id":"de4de00f-88d3-5d20-9317-d24331517d34","equation_key":"E0047","expression_sha256":"8ea985fc0058b3af929ba5456067faf193af38451ba9cb7cc9246bfb4a034da5","marker":"math-E0047-0057","occurrence":57},{"destination":{"page":6,"to":[87.77,118.61],"zoom":0.0},"equation_id":"3bcc8012-f576-593f-8875-9ea3e2e6624b","equation_key":"E0048","expression_sha256":"5c62e091b8c0565f1bafad0dad5934276143ae2ccef7a5381e8ada5b1a8d26d2","marker":"math-E0048-0058","occurrence":58},{"destination":{"page":6,"to":[341.87,118.61],"zoom":0.0},"equation_id":"2bdbd508-f228-5c66-ace4-b6df9ed0a891","equation_key":"E0049","expression_sha256":"ea3aa3904f8d31059116aba7c92da3ec03acfc1dbbed74b9c5c6a1b0beaff39d","marker":"math-E0049-0059","occurrence":59},{"destination":{"page":6,"to":[462.15,118.61],"zoom":0.0},"equation_id":"32bb1506-703b-5aa0-b5c9-a7c5946af834","equation_key":"E0050","expression_sha256":"b73ca142130b43fe3e5d00b40760d106187fab5bf9d32c4adffdd16ecc4874c1","marker":"math-E0050-0060","occurrence":60},{"destination":{"page":6,"to":[72.0,116.06],"zoom":0.0},"equation_id":"36483d00-0cb3-5ea5-ab04-f07bfb657f07","equation_key":"E0051","expression_sha256":"ed9fe23704685f0a689fa33620ced30663e18f464e89e1575171105c732e2a57","marker":"math-E0051-0061","occurrence":61},{"destination":{"page":7,"to":[261.39,710.04],"zoom":0.0},"equation_id":"2292129d-c119-5a1e-be4d-d9bed58df224","equation_key":"E0052","expression_sha256":"72dfcfb0c470ac255cde83fb8fe38de8a128188e03ea5ba5b2a93adbea1062fa","marker":"math-E0052-0062","occurrence":62},{"destination":{"page":7,"to":[72.0,695.93],"zoom":0.0},"equation_id":"da0bf14a-3ad8-54b0-9201-4ac327baab4b","equation_key":"E0053","expression_sha256":"0791ba2bbae4226b7b2a8997c86b5b23e4e384ebea6c68e781fcbd0acaeb6922","marker":"math-E0053-0063","occurrence":63},{"destination":{"page":7,"to":[72.0,644.66],"zoom":0.0},"equation_id":"45b39694-e044-5a66-9a9b-0961df0f8f3a","equation_key":"E0054","expression_sha256":"929ce11288cc2e0f4a1b279153780a0fa08c7c48c1a05773d956a047580f343a","marker":"math-E0054-0064","occurrence":64},{"destination":{"page":7,"to":[72.0,589.36],"zoom":0.0},"equation_id":"f3a329de-45c8-5f67-b4c0-e8198f352b72","equation_key":"E0055","expression_sha256":"f4aa1a3ca35f78c27be17c652aefccab8b2334313300da2ddd12acf48ad00bd1","marker":"math-E0055-0065","occurrence":65},{"destination":{"page":7,"to":[72.0,536.07],"zoom":0.0},"equation_id":"36b6d09d-81cf-52da-b8fa-cf510f1440e9","equation_key":"E0056","expression_sha256":"800114a24ad2dbfad565079c7d02e7ab6e53cc58216844cdf3162503da47fc23","marker":"math-E0056-0066","occurrence":66},{"destination":{"page":7,"to":[347.83,318.74],"zoom":0.0},"equation_id":"e97e1694-c9ab-5fa8-82c5-176e05f5175c","equation_key":"E0057","expression_sha256":"d23a5082ee49b09f73a1964d067edad04a8809fb40931c4e28cfd9c8de5b5265","marker":"math-E0057-0067","occurrence":67},{"destination":{"page":7,"to":[72.0,306.78],"zoom":0.0},"equation_id":"fc4f4660-89fd-55e1-b2c5-69c5c3342f80","equation_key":"E0058","expression_sha256":"a6a4b563f1c58a2f640b421e197408d8af4236b6e62a5a14a682b63541647f79","marker":"math-E0058-0068","occurrence":68},{"destination":{"page":7,"to":[498.84,306.78],"zoom":0.0},"equation_id":"392f0a56-0d8b-5d1c-9723-d014c11d6e9b","equation_key":"E0059","expression_sha256":"4ae81572f06e1b88fd5ced7a1a000945432e83e1551e6f721ee9c00b8cc33260","marker":"math-E0059-0069","occurrence":69},{"destination":{"page":7,"to":[98.48,294.83],"zoom":0.0},"equation_id":"8017655a-eb6b-5559-9d06-c44771369ac9","equation_key":"E0060","expression_sha256":"333e0a1e27815d0ceee55c473fe3dc93d56c63e3bee2b3b4aee8eed6d70191a3","marker":"math-E0060-0070","occurrence":70},{"destination":{"page":7,"to":[319.87,276.9],"zoom":0.0},"equation_id":"0845a56f-2c18-5d2e-ad81-278dc5b0ca8a","equation_key":"E0061","expression_sha256":"4b68ab3847feda7d6c62c1fbcbeebfa35eab7351ed5e78f4ddadea5df64b8015","marker":"math-E0061-0071","occurrence":71},{"destination":{"page":7,"to":[444.24,276.9],"zoom":0.0},"equation_id":"e97e1694-c9ab-5fa8-82c5-176e05f5175c","equation_key":"E0057","expression_sha256":"d23a5082ee49b09f73a1964d067edad04a8809fb40931c4e28cfd9c8de5b5265","marker":"math-E0057-0072","occurrence":72},{"destination":{"page":7,"to":[111.01,264.94],"zoom":0.0},"equation_id":"fc4f4660-89fd-55e1-b2c5-69c5c3342f80","equation_key":"E0058","expression_sha256":"a6a4b563f1c58a2f640b421e197408d8af4236b6e62a5a14a682b63541647f79","marker":"math-E0058-0073","occurrence":73},{"destination":{"page":7,"to":[350.85,264.94],"zoom":0.0},"equation_id":"a82788bd-dc00-5a66-8b80-1aa8a0a9e77f","equation_key":"E0062","expression_sha256":"e8575b6603c7da2ebabbccb00f427c277653e3f4b609d57654a914c5f5523801","marker":"math-E0062-0074","occurrence":74},{"destination":{"page":7,"to":[377.9,264.94],"zoom":0.0},"equation_id":"0845a56f-2c18-5d2e-ad81-278dc5b0ca8a","equation_key":"E0061","expression_sha256":"4b68ab3847feda7d6c62c1fbcbeebfa35eab7351ed5e78f4ddadea5df64b8015","marker":"math-E0061-0075","occurrence":75},{"destination":{"page":7,"to":[405.53,264.94],"zoom":0.0},"equation_id":"0534ed4e-06bc-5f9d-90c4-7fc35f5637c4","equation_key":"E0063","expression_sha256":"faa7729b75a586f7f461150fc3770105f36d7ff81190abe3ab16858242538572","marker":"math-E0063-0076","occurrence":76},{"destination":{"page":7,"to":[275.49,216.83],"zoom":0.0},"equation_id":"fb01eab9-14b7-5de1-97ab-58f87a0360b0","equation_key":"E0064","expression_sha256":"17dc460cdea9155f7b66871c751a596a1c8c9aa6a7346099ad2ad175721b36eb","marker":"math-E0064-0077","occurrence":77},{"destination":{"page":7,"to":[428.7,216.83],"zoom":0.0},"equation_id":"945e6f02-5666-5ee1-b633-f2a3747e1ff5","equation_key":"E0065","expression_sha256":"4eb6eb9b4650ffa320133e0c83a9537a0c0a769391611c640445bf315c3ac050","marker":"math-E0065-0078","occurrence":78},{"destination":{"page":7,"to":[89.11,204.88],"zoom":0.0},"equation_id":"8017655a-eb6b-5559-9d06-c44771369ac9","equation_key":"E0060","expression_sha256":"333e0a1e27815d0ceee55c473fe3dc93d56c63e3bee2b3b4aee8eed6d70191a3","marker":"math-E0060-0079","occurrence":79},{"destination":{"page":7,"to":[229.21,204.88],"zoom":0.0},"equation_id":"9f1e0bf8-a13c-51e5-a8a3-ba22c226898c","equation_key":"E0066","expression_sha256":"b781d06651c95668855fca53ed4fd264663c61c15d6864d8a958e89e6d7237b9","marker":"math-E0066-0080","occurrence":80},{"destination":{"page":7,"to":[320.84,204.88],"zoom":0.0},"equation_id":"fb01eab9-14b7-5de1-97ab-58f87a0360b0","equation_key":"E0064","expression_sha256":"17dc460cdea9155f7b66871c751a596a1c8c9aa6a7346099ad2ad175721b36eb","marker":"math-E0064-0081","occurrence":81},{"destination":{"page":7,"to":[149.31,192.92],"zoom":0.0},"equation_id":"3266fb22-ce77-5e6d-bfdd-f14579adab78","equation_key":"E0067","expression_sha256":"012fce9e8ddce20a3a8652461b3f1937cbc17aeb33aa5ac4b4f6e8f9a92a92c5","marker":"math-E0067-0082","occurrence":82},{"destination":{"page":7,"to":[192.71,192.92],"zoom":0.0},"equation_id":"72e74572-3c95-546f-9a5b-66a57f3fcf6a","equation_key":"E0068","expression_sha256":"8e35c2cd3bf6641bdb0e2050b76932cbb2e6034a0ddacc1d9bea82a6ba57f7cf","marker":"math-E0068-0083","occurrence":83},{"destination":{"page":7,"to":[216.91,192.92],"zoom":0.0},"equation_id":"8017655a-eb6b-5559-9d06-c44771369ac9","equation_key":"E0060","expression_sha256":"333e0a1e27815d0ceee55c473fe3dc93d56c63e3bee2b3b4aee8eed6d70191a3","marker":"math-E0060-0084","occurrence":84},{"destination":{"page":7,"to":[299.28,192.92],"zoom":0.0},"equation_id":"3f591431-7e5b-52d7-b3a5-6d893b22f4a8","equation_key":"E0069","expression_sha256":"1391facb5e46cfa671cb98fb833c5b62a04d6a6f62a42a5df9d3593f003c4369","marker":"math-E0069-0085","occurrence":85},{"destination":{"page":7,"to":[349.49,192.92],"zoom":0.0},"equation_id":"72ad3899-0287-547a-99f1-e8c91766a0b6","equation_key":"E0070","expression_sha256":"c83507cf16bb78a5b7b8305c7169816efba96f8529b0b402bb025c0622113ee2","marker":"math-E0070-0086","occurrence":86},{"destination":{"page":7,"to":[202.03,180.97],"zoom":0.0},"equation_id":"fd2f3cee-6ef6-5428-ab2c-f5c98d607322","equation_key":"E0071","expression_sha256":"6ad8674c1221d4a31b66d4bded357da1a49a74a64afbae84170f3c21e4c12fcf","marker":"math-E0071-0087","occurrence":87},{"destination":{"page":7,"to":[341.53,138.87],"zoom":0.0},"equation_id":"eb8b4890-5d55-572c-b2b3-9d6b0afe5ece","equation_key":"E0072","expression_sha256":"3a60730e369fe213e6cdaebbf4f9343ad9188c188a9c5ecccc948b7108b13d5d","marker":"math-E0072-0088","occurrence":88},{"destination":{"page":7,"to":[457.35,138.87],"zoom":0.0},"equation_id":"34ee42d9-4296-55e9-969f-37a8c49ff548","equation_key":"E0073","expression_sha256":"52d6266cc1287ea24b44283e05e25462c7d42aa337fcdbd6f06e489b04f310e8","marker":"math-E0073-0089","occurrence":89},{"destination":{"page":7,"to":[72.0,126.91],"zoom":0.0},"equation_id":"8233037d-fd10-5937-8763-a2cc9002d71a","equation_key":"E0074","expression_sha256":"0daba5d1473ac4da1d9f7b48c8f634abe329e6e055e953648adf77aa05b01724","marker":"math-E0074-0090","occurrence":90},{"destination":{"page":7,"to":[129.29,108.98],"zoom":0.0},"equation_id":"a65ef76b-d1fa-5d17-9c2d-7d14e459fab6","equation_key":"E0075","expression_sha256":"924d707befee5948c0b64515c99707669f83834b5d25691e981c15ad3ae68597","marker":"math-E0075-0091","occurrence":91},{"destination":{"page":7,"to":[191.16,108.98],"zoom":0.0},"equation_id":"34ee42d9-4296-55e9-969f-37a8c49ff548","equation_key":"E0073","expression_sha256":"52d6266cc1287ea24b44283e05e25462c7d42aa337fcdbd6f06e489b04f310e8","marker":"math-E0073-0092","occurrence":92},{"destination":{"page":7,"to":[424.85,108.98],"zoom":0.0},"equation_id":"a82788bd-dc00-5a66-8b80-1aa8a0a9e77f","equation_key":"E0062","expression_sha256":"e8575b6603c7da2ebabbccb00f427c277653e3f4b609d57654a914c5f5523801","marker":"math-E0062-0093","occurrence":93},{"destination":{"page":7,"to":[471.42,108.98],"zoom":0.0},"equation_id":"392f0a56-0d8b-5d1c-9723-d014c11d6e9b","equation_key":"E0059","expression_sha256":"4ae81572f06e1b88fd5ced7a1a000945432e83e1551e6f721ee9c00b8cc33260","marker":"math-E0059-0094","occurrence":94},{"destination":{"page":7,"to":[72.0,97.03],"zoom":0.0},"equation_id":"b7920fd9-507f-57ed-9691-40389443d4fe","equation_key":"E0076","expression_sha256":"60990e3e1e004c5baba3fe71be32971265981ac9f640c27aa6c0b60f0d487a3e","marker":"math-E0076-0095","occurrence":95},{"destination":{"page":7,"to":[254.17,97.03],"zoom":0.0},"equation_id":"6f9641f6-b1fc-5f8e-aefd-6f94372a7270","equation_key":"E0077","expression_sha256":"514d1eda25291ef3f2f138d1201e87227ea1d13acb2b5dec12aab4d35d6067ec","marker":"math-E0077-0096","occurrence":96},{"destination":{"page":7,"to":[515.86,97.03],"zoom":0.0},"equation_id":"3266fb22-ce77-5e6d-bfdd-f14579adab78","equation_key":"E0067","expression_sha256":"012fce9e8ddce20a3a8652461b3f1937cbc17aeb33aa5ac4b4f6e8f9a92a92c5","marker":"math-E0067-0097","occurrence":97},{"destination":{"page":7,"to":[187.73,83.96],"zoom":0.0},"equation_id":"0845a56f-2c18-5d2e-ad81-278dc5b0ca8a","equation_key":"E0061","expression_sha256":"4b68ab3847feda7d6c62c1fbcbeebfa35eab7351ed5e78f4ddadea5df64b8015","marker":"math-E0061-0098","occurrence":98},{"destination":{"page":7,"to":[240.06,83.96],"zoom":0.0},"equation_id":"7dfe192b-c3b8-58df-9b7b-6dc9657787d1","equation_key":"E0078","expression_sha256":"eb23269c29b07eab2853f1c490750c9da2197618d6570add6fb3b55ae807922f","marker":"math-E0078-0099","occurrence":99},{"destination":{"page":7,"to":[382.98,83.96],"zoom":0.0},"equation_id":"4e1fd76b-3cbf-5937-8bd3-1e10edb8da85","equation_key":"E0079","expression_sha256":"854051ea96be9f7c33bbf2ae70a8c50468325944e4a185f53c169e2383170276","marker":"math-E0079-0100","occurrence":100},{"destination":{"page":7,"to":[72.0,72.0],"zoom":0.0},"equation_id":"011912ff-bf5a-5a2d-a0be-0f531bd778e2","equation_key":"E0080","expression_sha256":"928547ba2f928915f3747a7bc43d9e9d80d9c4683721ea90e8eea077a456cef0","marker":"math-E0080-0101","occurrence":101},{"destination":{"page":7,"to":[343.72,72.0],"zoom":0.0},"equation_id":"72ad3899-0287-547a-99f1-e8c91766a0b6","equation_key":"E0070","expression_sha256":"c83507cf16bb78a5b7b8305c7169816efba96f8529b0b402bb025c0622113ee2","marker":"math-E0070-0102","occurrence":102},{"destination":{"page":7,"to":[469.82,72.0],"zoom":0.0},"equation_id":"a82788bd-dc00-5a66-8b80-1aa8a0a9e77f","equation_key":"E0062","expression_sha256":"e8575b6603c7da2ebabbccb00f427c277653e3f4b609d57654a914c5f5523801","marker":"math-E0062-0103","occurrence":103},{"destination":{"page":8,"to":[196.77,710.04],"zoom":0.0},"equation_id":"f1305c6d-3f29-5e38-8857-d3abda85bef6","equation_key":"E0081","expression_sha256":"994c16f52c7d966b76bc27a05849bf390469e209bb01cbd6f9c57911fa70aed7","marker":"math-E0081-0104","occurrence":104},{"destination":{"page":8,"to":[266.04,710.04],"zoom":0.0},"equation_id":"44438027-0001-55f7-9529-de20a7636f53","equation_key":"E0082","expression_sha256":"6bed80b94ff0fa8aeb1949570630e456707efe70c697447c26b668a69f19e9ff","marker":"math-E0082-0105","occurrence":105},{"destination":{"page":8,"to":[392.59,710.04],"zoom":0.0},"equation_id":"a82788bd-dc00-5a66-8b80-1aa8a0a9e77f","equation_key":"E0062","expression_sha256":"e8575b6603c7da2ebabbccb00f427c277653e3f4b609d57654a914c5f5523801","marker":"math-E0062-0106","occurrence":106},{"destination":{"page":8,"to":[143.37,698.08],"zoom":0.0},"equation_id":"f82b3184-ef60-5c60-ab96-b6b7b4b6b5dc","equation_key":"E0083","expression_sha256":"61367ffffde97376155df4bd739b3fc6195b5ca06384d2b902a5bbd07beac12f","marker":"math-E0083-0107","occurrence":107},{"destination":{"page":8,"to":[376.41,698.08],"zoom":0.0},"equation_id":"b0f93d3f-cebd-58e7-9da0-eb5a8c67e76b","equation_key":"E0084","expression_sha256":"712f6e4629a11af8df431a2aaf50be572e0e59ff914aa12cc6645d1ba58a61cf","marker":"math-E0084-0108","occurrence":108},{"destination":{"page":8,"to":[509.92,698.08],"zoom":0.0},"equation_id":"f1305c6d-3f29-5e38-8857-d3abda85bef6","equation_key":"E0081","expression_sha256":"994c16f52c7d966b76bc27a05849bf390469e209bb01cbd6f9c57911fa70aed7","marker":"math-E0081-0109","occurrence":109},{"destination":{"page":8,"to":[72.0,686.13],"zoom":0.0},"equation_id":"c4ccdccf-0caa-56bf-b65f-d853f307cf24","equation_key":"E0085","expression_sha256":"43433b1319bc8a503b583aeeca0e29525f0ffe09e46d75a0b0409f762c98c53b","marker":"math-E0085-0110","occurrence":110},{"destination":{"page":8,"to":[259.39,686.13],"zoom":0.0},"equation_id":"2ab127c1-12a2-5d61-9fa0-1bc18ec51afe","equation_key":"E0086","expression_sha256":"4bbc4eccf756518d6e9e4eb213a21e583d8152e9a944d4e55a4182cb27731b4f","marker":"math-E0086-0111","occurrence":111},{"destination":{"page":8,"to":[355.65,686.13],"zoom":0.0},"equation_id":"5e1544f7-3a26-5157-b709-f894785d5286","equation_key":"E0087","expression_sha256":"a26087414390d33ad451f7b4438e9ec8366ff8636507af8db8d6bf3f8765d50f","marker":"math-E0087-0112","occurrence":112},{"destination":{"page":8,"to":[130.19,671.14],"zoom":0.0},"equation_id":"eb9b2793-5cd9-5843-8d01-326337126571","equation_key":"E0088","expression_sha256":"ab0f913e7a53c45a1083c19a8d126a5470268e63683b785532c38f176de6c158","marker":"math-E0088-0113","occurrence":113},{"destination":{"page":8,"to":[362.94,671.14],"zoom":0.0},"equation_id":"c0f9d9bd-ebae-5fae-9335-47facd2b9145","equation_key":"E0089","expression_sha256":"6d4cec67c16f14482eb933fb4028ec670681a1f8bb6cfcddd4990fc5638393ba","marker":"math-E0089-0114","occurrence":114},{"destination":{"page":8,"to":[523.17,671.14],"zoom":0.0},"equation_id":"6bd061bf-28ff-5db6-b00a-59f0b93b8eae","equation_key":"E0090","expression_sha256":"66cfb88894fc0c2795086268ff9c18e3ebcbb2a27315f18de355c064a490c71c","marker":"math-E0090-0115","occurrence":115},{"destination":{"page":8,"to":[166.03,659.18],"zoom":0.0},"equation_id":"59574953-73d2-54c8-8507-9a061a999e14","equation_key":"E0091","expression_sha256":"a141e7316ee47e7fe315d88a6e35dc0023eeb3f879fdec35ebdc14cd17e88d38","marker":"math-E0091-0116","occurrence":116},{"destination":{"page":8,"to":[347.29,659.18],"zoom":0.0},"equation_id":"827c8af3-9780-54cc-a89a-0b3b22622a57","equation_key":"E0092","expression_sha256":"36bf48534d31eea3a49e7bfa4cb29a6267d79e61a68d1cff98b90a0698d572b7","marker":"math-E0092-0117","occurrence":117},{"destination":{"page":8,"to":[435.14,659.18],"zoom":0.0},"equation_id":"744b267d-3b4e-515d-b6f1-72eeb2e0aa9c","equation_key":"E0093","expression_sha256":"035c54254cae0b0fc8225656f39ed4814902f6680763c07a472361af406d59d8","marker":"math-E0093-0118","occurrence":118},{"destination":{"page":8,"to":[72.0,647.23],"zoom":0.0},"equation_id":"3f21054d-c9c2-5afa-bc59-5c442edee5b8","equation_key":"E0094","expression_sha256":"d51be8ddc0d648b9f9e1ab2ddc6a9b5921bdcffc5ff78712f128304a4fd56a5e","marker":"math-E0094-0119","occurrence":119},{"destination":{"page":9,"to":[151.7,427.85],"zoom":0.0},"equation_id":"db29657b-76ed-5b32-95f8-bde3f40f3755","equation_key":"E0095","expression_sha256":"ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb","marker":"math-E0095-0120","occurrence":120},{"destination":{"page":9,"to":[195.08,427.85],"zoom":0.0},"equation_id":"dbbcc4c3-e691-5229-99eb-13c121f3a0ee","equation_key":"E0019","expression_sha256":"2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881","marker":"math-E0019-0121","occurrence":121},{"destination":{"page":9,"to":[394.34,427.85],"zoom":0.0},"equation_id":"206e3276-2a2b-5d9c-8aee-3c6c5696925e","equation_key":"E0009","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0009-0122","occurrence":122},{"destination":{"page":9,"to":[72.0,425.7],"zoom":0.0},"equation_id":"d1101e1d-844b-5ba3-a871-574d395d797e","equation_key":"E0096","expression_sha256":"cc416d73c041be572518f39e2ac4b4448dc8992d16826f342be437774e74068e","marker":"math-E0096-0123","occurrence":123},{"destination":{"page":9,"to":[72.0,136.01],"zoom":0.0},"equation_id":"a4b8c477-b484-57a5-a11e-5d482a4d863f","equation_key":"E0097","expression_sha256":"e3caf2ba5509a8570bd1ecdcd2909871a03f86dedd26be22a4a11e162011994d","marker":"math-E0097-0124","occurrence":124},{"destination":{"page":9,"to":[326.53,72.41],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0125","occurrence":125},{"destination":{"page":9,"to":[402.61,72.41],"zoom":0.0},"equation_id":"06acead5-f6d2-519e-9069-6aa6e74e76e3","equation_key":"E0011","expression_sha256":"3073f8b8c991ddfdfc0f806b69987fe70b65f612c2591db1ec92ec46cb5301cf","marker":"math-E0011-0126","occurrence":126},{"destination":{"page":10,"to":[231.75,708.91],"zoom":0.0},"equation_id":"5526141f-e1d1-58fa-a219-d8e0d24f0fa9","equation_key":"E0098","expression_sha256":"1a8ca61d6078b52a6d8a4ed020260e13a93e55323ef74310721b853326a32380","marker":"math-E0098-0127","occurrence":127},{"destination":{"page":10,"to":[114.27,696.95],"zoom":0.0},"equation_id":"206e3276-2a2b-5d9c-8aee-3c6c5696925e","equation_key":"E0009","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0009-0128","occurrence":128},{"destination":{"page":10,"to":[188.23,670.76],"zoom":0.0},"equation_id":"782ffbd2-eb11-587b-a940-59df7f54a223","equation_key":"E0099","expression_sha256":"e3520d1ce47ef7aef5cc3d6e073c2f6e0ff20bc751a93dc5a47350efa0512e5c","marker":"math-E0099-0129","occurrence":129},{"destination":{"page":10,"to":[468.19,670.76],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0130","occurrence":130},{"destination":{"page":10,"to":[378.81,655.02],"zoom":0.0},"equation_id":"89a842ad-4860-54ca-b96b-8d981db10333","equation_key":"E0100","expression_sha256":"e3b98a4da31a127d4bde6e43033f66ba274cab0eb7eb1c70ec41402bf6273dd8","marker":"math-E0100-0131","occurrence":131},{"destination":{"page":10,"to":[405.36,655.02],"zoom":0.0},"equation_id":"940fb5d6-10c5-5608-89d8-3fa84d4ba6fa","equation_key":"E0101","expression_sha256":"9fab28737e4606e311cf0f5d373af0b8230713a217ea02f9fb856cbcf7bbaece","marker":"math-E0101-0132","occurrence":132},{"destination":{"page":10,"to":[85.95,643.06],"zoom":0.0},"equation_id":"c123dd77-ef68-5c39-b177-9bf526f3558a","equation_key":"E0102","expression_sha256":"64b55375641f0ab30cced2ac632edee58ca420ffe6cc471499b4e7ac4ddb056b","marker":"math-E0102-0133","occurrence":133},{"destination":{"page":10,"to":[238.39,631.11],"zoom":0.0},"equation_id":"4dff1ec9-39f9-53b5-8db1-c7b4bf5ffdea","equation_key":"E0103","expression_sha256":"451fded72b057359ad3c1858269e2ef3f31095bcb3e392c7777200ca0ee73c06","marker":"math-E0103-0134","occurrence":134},{"destination":{"page":10,"to":[84.95,584.03],"zoom":0.0},"equation_id":"8a76a56e-5a0f-5cf4-a9dc-4313d6163f46","equation_key":"E0104","expression_sha256":"bc374f45c32c6d0fc5cd679992f4d6b639fa3f64180d301dd2b01d5a261e9c7c","marker":"math-E0104-0135","occurrence":135},{"destination":{"page":10,"to":[118.78,584.03],"zoom":0.0},"equation_id":"3613b1bd-eb2d-54aa-a584-31138e413446","equation_key":"E0105","expression_sha256":"d36f2172e9f84ef336bd35cdbf75c6f443ff026b7414523bda7a71912d33fb25","marker":"math-E0105-0136","occurrence":136},{"destination":{"page":10,"to":[117.21,573.07],"zoom":0.0},"equation_id":"89a842ad-4860-54ca-b96b-8d981db10333","equation_key":"E0100","expression_sha256":"e3b98a4da31a127d4bde6e43033f66ba274cab0eb7eb1c70ec41402bf6273dd8","marker":"math-E0100-0137","occurrence":137},{"destination":{"page":10,"to":[136.06,573.07],"zoom":0.0},"equation_id":"c123dd77-ef68-5c39-b177-9bf526f3558a","equation_key":"E0102","expression_sha256":"64b55375641f0ab30cced2ac632edee58ca420ffe6cc471499b4e7ac4ddb056b","marker":"math-E0102-0138","occurrence":138},{"destination":{"page":10,"to":[139.51,440.2],"zoom":0.0},"equation_id":"206e3276-2a2b-5d9c-8aee-3c6c5696925e","equation_key":"E0009","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0009-0139","occurrence":139},{"destination":{"page":10,"to":[199.08,440.2],"zoom":0.0},"equation_id":"dbbcc4c3-e691-5229-99eb-13c121f3a0ee","equation_key":"E0019","expression_sha256":"2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881","marker":"math-E0019-0140","occurrence":140},{"destination":{"page":10,"to":[257.69,440.2],"zoom":0.0},"equation_id":"e8b50a65-e3b5-51f2-9634-37965e06acc6","equation_key":"E0106","expression_sha256":"b2be1fbcbce217192e71d86d137cfb3f9f7f7d2e69b2bdc3f2601180e4768b61","marker":"math-E0106-0141","occurrence":141},{"destination":{"page":10,"to":[398.14,440.2],"zoom":0.0},"equation_id":"c978a4a7-5e4b-5fec-b818-f135306dc964","equation_key":"E0027","expression_sha256":"86be9a55762d316a3026c2836d044f5fc76e34da10e1b45feee5f18be7edb177","marker":"math-E0027-0142","occurrence":142},{"destination":{"page":10,"to":[354.6,428.25],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0143","occurrence":143},{"destination":{"page":10,"to":[491.73,428.25],"zoom":0.0},"equation_id":"a7b74468-f4bc-5213-ba8a-09d1566f4673","equation_key":"E0107","expression_sha256":"f8dc9fb0a8b3c50e7e238cec5f71772a6125b5bf99d4f747e461f12db7a84153","marker":"math-E0107-0144","occurrence":144},{"destination":{"page":10,"to":[318.96,404.34],"zoom":0.0},"equation_id":"08f09a86-855b-5b5b-aaee-7f18de889515","equation_key":"E0014","expression_sha256":"55d1823545b5b4c3cbc42b784c5e84605ffbe8e59d1dee9782cd87741eef9dc3","marker":"math-E0014-0145","occurrence":145},{"destination":{"page":10,"to":[415.51,386.4],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0146","occurrence":146},{"destination":{"page":10,"to":[483.18,386.4],"zoom":0.0},"equation_id":"e9759b02-c286-5eff-8cf9-b07bdb46e883","equation_key":"E0108","expression_sha256":"aec69fef5b6909bcb9cd9dc305126e48c67bdc5b3a4879fca0d04aea7d7b9205","marker":"math-E0108-0147","occurrence":147},{"destination":{"page":10,"to":[72.0,374.45],"zoom":0.0},"equation_id":"bd554520-68bd-520b-9840-7f61cf99e7ee","equation_key":"E0109","expression_sha256":"e519b1c6600826893600026c97ed7dc42ee77dc7bce9924bb2a5d3a87bfb8101","marker":"math-E0109-0148","occurrence":148},{"destination":{"page":10,"to":[378.32,374.45],"zoom":0.0},"equation_id":"912f8ff5-d957-5d0c-acaa-944b87f0902b","equation_key":"E0110","expression_sha256":"8a6f5e77d211e814cc17778cc22d87f5f4b7fff57336537947d0ea36ec2aee63","marker":"math-E0110-0149","occurrence":149},{"destination":{"page":10,"to":[72.0,362.49],"zoom":0.0},"equation_id":"087ed138-be70-59c0-a0a6-4284785975ce","equation_key":"E0111","expression_sha256":"ea687322970bfa802ad94951afc8b19df9aed2831cb02a50106f719d23ea66d8","marker":"math-E0111-0150","occurrence":150},{"destination":{"page":10,"to":[219.26,332.61],"zoom":0.0},"equation_id":"362166ab-7374-50d2-b59b-f48c8ce5bd10","equation_key":"E0112","expression_sha256":"c205c00dfeb99d0b579f04044f2f0d3ffb2eaedbf6b48ae0a3a3c9697ce69996","marker":"math-E0112-0151","occurrence":151},{"destination":{"page":10,"to":[236.25,332.61],"zoom":0.0},"equation_id":"dc5282ec-f36b-5d6b-8c72-d0feb0751a36","equation_key":"E0113","expression_sha256":"aa663e271377445dff58aff38e430135489e71cfcb674e437bd605706a8e8221","marker":"math-E0113-0152","occurrence":152},{"destination":{"page":10,"to":[273.58,332.61],"zoom":0.0},"equation_id":"26b3a596-9f95-5dd2-8898-97ab0e940e5c","equation_key":"E0114","expression_sha256":"d4e58ada952ec6abcb4b1ae03aab99e5dc1fdde059300321bfc96031a40deca9","marker":"math-E0114-0153","occurrence":153},{"destination":{"page":10,"to":[311.36,332.61],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0154","occurrence":154},{"destination":{"page":10,"to":[326.02,332.61],"zoom":0.0},"equation_id":"2efab072-e4d5-50d2-96da-6129fba404c9","equation_key":"E0115","expression_sha256":"47429eb757daf7d4020e6716ae7c230bd235addb804f3465db58ef1d36eaa9fd","marker":"math-E0115-0155","occurrence":155},{"destination":{"page":10,"to":[120.46,320.65],"zoom":0.0},"equation_id":"2e9f1ab3-215f-5eaf-8b97-d916e4191eca","equation_key":"E0116","expression_sha256":"7b627ed7b420d8a89f53b6007b538524e614df86c07367c0e234b6a81c598368","marker":"math-E0116-0156","occurrence":156},{"destination":{"page":10,"to":[386.3,320.65],"zoom":0.0},"equation_id":"ae124f67-43a1-523e-925b-f060ba2acf36","equation_key":"E0016","expression_sha256":"7768b2ace70354969b4c3516dc6d5bc58a146823f0c0ee743ae94adc992dddf3","marker":"math-E0016-0157","occurrence":157},{"destination":{"page":10,"to":[196.98,278.81],"zoom":0.0},"equation_id":"66a414e3-c6cf-50b7-b8d5-a3376f31d13e","equation_key":"E0117","expression_sha256":"9795bc82b53f488a53e622462163c1b98afefcffbde49a35f72936b5bcc36223","marker":"math-E0117-0158","occurrence":158},{"destination":{"page":10,"to":[397.36,278.81],"zoom":0.0},"equation_id":"c7a2c9dd-bbdd-5412-8ad6-51531eed0e61","equation_key":"E0118","expression_sha256":"ccf985f41bb088d7831ecf857eddfd3a2d1ce2c5b4df4109e27ffd7080836ca9","marker":"math-E0118-0159","occurrence":159},{"destination":{"page":10,"to":[112.25,266.85],"zoom":0.0},"equation_id":"fea04741-0fb2-57ce-ad47-7f3c3952defe","equation_key":"E0119","expression_sha256":"474363b42bf4fc24d30d91dd7ae1c5ab149fa26ed6473fab96522e03036e36b3","marker":"math-E0119-0160","occurrence":160},{"destination":{"page":10,"to":[237.44,266.85],"zoom":0.0},"equation_id":"a296e83c-cd03-519c-a528-c7b47a79c2cc","equation_key":"E0120","expression_sha256":"221764976efe04132774d96b0253cc31434c5261737469324f222621baf34b20","marker":"math-E0120-0161","occurrence":161},{"destination":{"page":10,"to":[332.02,266.85],"zoom":0.0},"equation_id":"ebaeb1cd-d8d3-5811-994e-eea2dea99f77","equation_key":"E0121","expression_sha256":"66619389ed0dbdfa81080eea789932ed1e746cd9ede475c236833dd097fe40be","marker":"math-E0121-0162","occurrence":162},{"destination":{"page":10,"to":[453.27,266.85],"zoom":0.0},"equation_id":"a5135f16-07b0-5742-846d-55678befb241","equation_key":"E0122","expression_sha256":"3e604880039ffcf0e9482b4de02f86d5428b83ccb6704637eec77495094aa11b","marker":"math-E0122-0163","occurrence":163},{"destination":{"page":10,"to":[235.13,201.1],"zoom":0.0},"equation_id":"f750fc7a-9339-51f6-a05f-b2a414411e1e","equation_key":"E0123","expression_sha256":"148de9c5a7a44d19e56cd9ae1a554bf67847afb0c58f6e12fa29ac7ddfca9940","marker":"math-E0123-0164","occurrence":164},{"destination":{"page":10,"to":[220.0,189.14],"zoom":0.0},"equation_id":"fea04741-0fb2-57ce-ad47-7f3c3952defe","equation_key":"E0119","expression_sha256":"474363b42bf4fc24d30d91dd7ae1c5ab149fa26ed6473fab96522e03036e36b3","marker":"math-E0119-0165","occurrence":165},{"destination":{"page":10,"to":[394.8,165.23],"zoom":0.0},"equation_id":"ef9ca171-854f-5f9d-a773-c28c4069f1bd","equation_key":"E0124","expression_sha256":"942b3ca3c90fb833d7c4d3a4a79ca2f161e36cdf942a7181621d6d1f72c0ea4c","marker":"math-E0124-0166","occurrence":166},{"destination":{"page":10,"to":[93.3,153.28],"zoom":0.0},"equation_id":"42f4dac3-0d05-5686-8153-a8720c816a9b","equation_key":"E0125","expression_sha256":"2c7735e2af000e92ecf790179e5eb4907b38ee6184418d90f9b206626d88325e","marker":"math-E0125-0167","occurrence":167},{"destination":{"page":10,"to":[72.0,115.26],"zoom":0.0},"equation_id":"dca3e2c4-1352-5170-9c01-f469e039ab99","equation_key":"E0126","expression_sha256":"f310aecd09d56b1575f4528ebd92cecc4a8019f5b041365b2891a9461cd222a4","marker":"math-E0126-0168","occurrence":168},{"destination":{"page":11,"to":[72.0,695.93],"zoom":0.0},"equation_id":"46acf89e-4454-5620-a08b-8b9923561252","equation_key":"E0127","expression_sha256":"3cf800303539a4796518927b9539acc0cdacf7f06998c5fec8ee630f0f535b0e","marker":"math-E0127-0169","occurrence":169},{"destination":{"page":11,"to":[140.98,582.54],"zoom":0.0},"equation_id":"5c015b76-58b9-5251-9948-ff0951acff4a","equation_key":"E0128","expression_sha256":"58fb42807c0a2ca7573db5e7660d6037614d9e86e0e31396f670c2a295d0bb9b","marker":"math-E0128-0170","occurrence":170},{"destination":{"page":11,"to":[255.14,570.58],"zoom":0.0},"equation_id":"5770bc08-7f00-57d5-8f78-4e893a75ee39","equation_key":"E0028","expression_sha256":"a9f51566bd6705f7ea6ad54bb9deb449f795582d6529a0e22207b8981233ec58","marker":"math-E0028-0171","occurrence":171},{"destination":{"page":11,"to":[293.48,570.58],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0172","occurrence":172},{"destination":{"page":11,"to":[335.77,570.58],"zoom":0.0},"equation_id":"08f09a86-855b-5b5b-aaee-7f18de889515","equation_key":"E0014","expression_sha256":"55d1823545b5b4c3cbc42b784c5e84605ffbe8e59d1dee9782cd87741eef9dc3","marker":"math-E0014-0173","occurrence":173},{"destination":{"page":11,"to":[72.0,568.43],"zoom":0.0},"equation_id":"69f24afe-ceb5-582d-9dd9-dc6e98d65c98","equation_key":"E0129","expression_sha256":"832135258fb4fec20d067f65f19d0d208bec915e35a4539ab76b0b4f66b47c45","marker":"math-E0129-0174","occurrence":174},{"destination":{"page":11,"to":[72.0,515.15],"zoom":0.0},"equation_id":"0ed3d1ed-502e-5305-abf7-ad1554ca4125","equation_key":"E0130","expression_sha256":"69672ef4f21c8a59ff41e472f2d3fd3758ce403c6941b8953efc8f10cfc95339","marker":"math-E0130-0175","occurrence":175},{"destination":{"page":11,"to":[72.0,366.01],"zoom":0.0},"equation_id":"97bb8c40-d48f-5e17-8062-b9c5088fe708","equation_key":"E0131","expression_sha256":"2da2aa6e83ba1415f7d898028f7230f430da0a3c5adfb802113f8ed1aceb56c9","marker":"math-E0131-0176","occurrence":176},{"destination":{"page":11,"to":[163.84,302.39],"zoom":0.0},"equation_id":"1c705d32-f675-5111-a706-51f4ffcb33be","equation_key":"E0132","expression_sha256":"acc501056e7d81d5fe67c92a3bd13353ed58ff06ec3ff05b5b0062f48a4e7d7a","marker":"math-E0132-0177","occurrence":177},{"destination":{"page":11,"to":[72.0,282.33],"zoom":0.0},"equation_id":"72aaaa26-ee38-5079-a4e7-75c6226a21dc","equation_key":"E0133","expression_sha256":"271745e4ca92b1048f3b27f12122748791d808f94b5dcdd4313d9ec233d51575","marker":"math-E0133-0178","occurrence":178},{"destination":{"page":11,"to":[158.33,230.66],"zoom":0.0},"equation_id":"1e9199ef-0809-5bfb-8ffd-fa58390ca24d","equation_key":"E0134","expression_sha256":"dc473ce8587b4abc18ea278abe95682d0e42f8b263cf8f9979b0d50484965078","marker":"math-E0134-0179","occurrence":179},{"destination":{"page":11,"to":[72.0,228.1],"zoom":0.0},"equation_id":"25545c9c-f93b-5981-8046-db49b71e710e","equation_key":"E0135","expression_sha256":"56875dca567ec26b5ee60013fe5e42514e343ff17b97cb0ef1972ab446be3565","marker":"math-E0135-0180","occurrence":180},{"destination":{"page":11,"to":[140.01,176.86],"zoom":0.0},"equation_id":"e72407fe-cda0-56f8-8c24-f4ea77c29d07","equation_key":"E0013","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0013-0181","occurrence":181},{"destination":{"page":11,"to":[238.08,176.86],"zoom":0.0},"equation_id":"e6671260-b897-57de-bedd-1712b79357c1","equation_key":"E0136","expression_sha256":"d203ba01eef4198ca268a62391076e5080e260b3fcb9b05b334d66206a893936","marker":"math-E0136-0182","occurrence":182},{"destination":{"page":11,"to":[106.27,158.93],"zoom":0.0},"equation_id":"e72407fe-cda0-56f8-8c24-f4ea77c29d07","equation_key":"E0013","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0013-0183","occurrence":183},{"destination":{"page":11,"to":[72.0,156.78],"zoom":0.0},"equation_id":"da07845b-9962-55e9-b27e-dafc1e880198","equation_key":"E0137","expression_sha256":"faad677bfcc0137b93939bf3fcb22b77e9e340c1d8b16892ae05f20e25f1af12","marker":"math-E0137-0184","occurrence":184},{"destination":{"page":12,"to":[72.0,689.25],"zoom":0.0},"equation_id":"0cfdc5b3-2f7a-5ba1-aea5-216c8a2ce705","equation_key":"E0138","expression_sha256":"f720c9e71d775cb2a1b6a8449e19a6f3057c7a4111ea32e58f0924d31b1ad8d0","marker":"math-E0138-0185","occurrence":185},{"destination":{"page":12,"to":[72.0,579.13],"zoom":0.0},"equation_id":"90313e25-ae40-5a84-a1af-9f9a4e7ecfd2","equation_key":"E0139","expression_sha256":"a1eb04186c0a31460317dc229c2b924341c61a022b467dcb18b8ed2f32ab4d1a","marker":"math-E0139-0186","occurrence":186},{"destination":{"page":12,"to":[72.0,445.08],"zoom":0.0},"equation_id":"ee083b75-5b12-5d53-ab6f-560accfb5872","equation_key":"E0140","expression_sha256":"eed21e50f8c451fb27e0b4546c5edf8d1a61ca496b0fa9ebdf5cc895f834c6fa","marker":"math-E0140-0187","occurrence":187},{"destination":{"page":12,"to":[72.0,361.16],"zoom":0.0},"equation_id":"2023b725-fd0f-5b7a-bc93-3937343c40d9","equation_key":"E0141","expression_sha256":"11083c9a9967794ee0577d36027e2c469baf2cb555fb69bd2b2e80afdafe2be1","marker":"math-E0141-0188","occurrence":188},{"destination":{"page":12,"to":[72.0,280.02],"zoom":0.0},"equation_id":"03526742-455b-5282-a369-0bdcda35f9a9","equation_key":"E0142","expression_sha256":"01080d444745c10e49e7a1bb931b6f1bb587e4a9ef795e01427e4cd6d78e2ff1","marker":"math-E0142-0189","occurrence":189},{"destination":{"page":12,"to":[311.44,208.95],"zoom":0.0},"equation_id":"12d70f13-8553-503c-80f6-32ffeecabdcb","equation_key":"E0143","expression_sha256":"3e23e8160039594a33894f6564e1b1348bbd7a0088d42c4acb73eeaed59c009d","marker":"math-E0143-0190","occurrence":190},{"destination":{"page":12,"to":[72.0,206.8],"zoom":0.0},"equation_id":"12d70f13-8553-503c-80f6-32ffeecabdcb","equation_key":"E0143","expression_sha256":"3e23e8160039594a33894f6564e1b1348bbd7a0088d42c4acb73eeaed59c009d","marker":"math-E0143-0191","occurrence":191},{"destination":{"page":12,"to":[72.0,153.01],"zoom":0.0},"equation_id":"c3d77635-9c1d-5392-9806-107a8ff7c93d","equation_key":"E0144","expression_sha256":"443eb4068ea214fd03301abca3cf598bb8b5023136c14ea30989eb4d11bf4c7b","marker":"math-E0144-0192","occurrence":192},{"destination":{"page":12,"to":[72.0,99.74],"zoom":0.0},"equation_id":"7fb3846d-8cf7-55e3-956d-b47dcbb6b0ce","equation_key":"E0145","expression_sha256":"6f471c03cf02f88878e0af23d890948b153ad9cbd55c9d7a0caeaa45d4a68a61","marker":"math-E0145-0193","occurrence":193},{"destination":{"page":13,"to":[72.0,709.9],"zoom":0.0},"equation_id":"37e7ea6e-0efc-5cd5-bc5b-962db8728097","equation_key":"E0146","expression_sha256":"b85ddb5e003ea7f9ef6cfa6d7d862eb9262e24677bdce21d51ba795d0ef8735b","marker":"math-E0146-0194","occurrence":194},{"destination":{"page":13,"to":[72.0,654.09],"zoom":0.0},"equation_id":"07fd68e9-f2df-57bb-95d9-da9316e819f3","equation_key":"E0147","expression_sha256":"4a3969fa10a01c16f9c59a9dd3797d0d4c222b2d97b547c742071b731487e6b0","marker":"math-E0147-0195","occurrence":195},{"destination":{"page":13,"to":[87.77,514.03],"zoom":0.0},"equation_id":"1fe96692-de7b-557b-988e-b4f28dd20347","equation_key":"E0148","expression_sha256":"895b4c69e53e4df65a4eb8df0f6310504928491e8d0a9cbc55ac603a978f6e66","marker":"math-E0148-0196","occurrence":196},{"destination":{"page":13,"to":[72.0,511.4],"zoom":0.0},"equation_id":"908abc61-8098-5d66-8f2b-bff7a85a50f8","equation_key":"E0149","expression_sha256":"0d664fd33e66041e27fc0afc6c117f01cd45e555d22af81abb4768c7045fd80f","marker":"math-E0149-0197","occurrence":197},{"destination":{"page":13,"to":[147.45,460.23],"zoom":0.0},"equation_id":"5fd54d26-9c3e-5603-bd89-938edb365e6b","equation_key":"E0150","expression_sha256":"392a25ec0e7a0765c00615ec79df39d3a8da958a87e1458f813b4d87588f7af9","marker":"math-E0150-0198","occurrence":198},{"destination":{"page":13,"to":[203.24,442.29],"zoom":0.0},"equation_id":"182caf63-fb1f-50ff-bd41-b35aae1a3b58","equation_key":"E0151","expression_sha256":"64d3058f2d17e7d6bdf3a68d5af340a9062a605a4dfd8e15b6646e25f63c52d1","marker":"math-E0151-0199","occurrence":199},{"destination":{"page":13,"to":[279.33,442.29],"zoom":0.0},"equation_id":"0fed906e-1a80-5e47-9c09-30ad4467216d","equation_key":"E0152","expression_sha256":"c9ad26014dbe9d6a94ae63b39a9e1d955f7646482f771847ccd0ca49ae2fe89e","marker":"math-E0152-0200","occurrence":200},{"destination":{"page":13,"to":[132.12,400.45],"zoom":0.0},"equation_id":"c5f2f2c0-40a0-5902-a7ec-716c0401c241","equation_key":"E0021","expression_sha256":"67610b0632683369b69db194167ac4c38ed7c7cfab252970ced9e152b9b45554","marker":"math-E0021-0201","occurrence":201},{"destination":{"page":13,"to":[158.37,400.45],"zoom":0.0},"equation_id":"5fd54d26-9c3e-5603-bd89-938edb365e6b","equation_key":"E0150","expression_sha256":"392a25ec0e7a0765c00615ec79df39d3a8da958a87e1458f813b4d87588f7af9","marker":"math-E0150-0202","occurrence":202},{"destination":{"page":13,"to":[444.3,400.45],"zoom":0.0},"equation_id":"5c015b76-58b9-5251-9948-ff0951acff4a","equation_key":"E0128","expression_sha256":"58fb42807c0a2ca7573db5e7660d6037614d9e86e0e31396f670c2a295d0bb9b","marker":"math-E0128-0203","occurrence":203},{"destination":{"page":13,"to":[435.13,376.54],"zoom":0.0},"equation_id":"de907158-c610-5b79-9664-969f9b267010","equation_key":"E0153","expression_sha256":"dd7302ce3d24fdcaa42812b45d00327eca6c921d5f8ab492480426f66ae7424c","marker":"math-E0153-0204","occurrence":204},{"destination":{"page":13,"to":[83.74,364.59],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0205","occurrence":205},{"destination":{"page":13,"to":[394.35,364.59],"zoom":0.0},"equation_id":"5fd54d26-9c3e-5603-bd89-938edb365e6b","equation_key":"E0150","expression_sha256":"392a25ec0e7a0765c00615ec79df39d3a8da958a87e1458f813b4d87588f7af9","marker":"math-E0150-0206","occurrence":206},{"destination":{"page":13,"to":[508.82,364.59],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0207","occurrence":207},{"destination":{"page":13,"to":[72.0,281.49],"zoom":0.0},"equation_id":"66b46514-097f-5e11-8506-473665dfd733","equation_key":"E0154","expression_sha256":"27c226a7777585ae27032f011ff623a632996674bb4467d76921288b6ad470d0","marker":"math-E0154-0208","occurrence":208},{"destination":{"page":14,"to":[236.12,680.15],"zoom":0.0},"equation_id":"2693b069-f41e-5191-ad5a-7722619a9f66","equation_key":"E0155","expression_sha256":"65c74c15a686187bb6bbf9958f494fc6b80068034a659a9ad44991b08c58f2d2","marker":"math-E0155-0209","occurrence":209},{"destination":{"page":14,"to":[96.07,668.19],"zoom":0.0},"equation_id":"2693b069-f41e-5191-ad5a-7722619a9f66","equation_key":"E0155","expression_sha256":"65c74c15a686187bb6bbf9958f494fc6b80068034a659a9ad44991b08c58f2d2","marker":"math-E0155-0210","occurrence":210},{"destination":{"page":14,"to":[72.0,648.11],"zoom":0.0},"equation_id":"6d691fb2-b0cf-504b-8bee-defd368b0c59","equation_key":"E0156","expression_sha256":"ce22e0df920d40833c7f1da3d94263212e40b96b425d03c41564fde90a6686d6","marker":"math-E0156-0211","occurrence":211},{"destination":{"page":14,"to":[72.0,464.84],"zoom":0.0},"equation_id":"cec6f108-1ceb-5363-b4cf-1175d0d912b0","equation_key":"E0157","expression_sha256":"ccf7560a9b7ee383f88aad20d747201792c0ca5de6e90b29992fc280bb289aa3","marker":"math-E0157-0212","occurrence":212},{"destination":{"page":14,"to":[72.0,373.93],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0213","occurrence":213},{"destination":{"page":14,"to":[379.24,128.85],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0214","occurrence":214},{"destination":{"page":14,"to":[72.0,80.89],"zoom":0.0},"equation_id":"726093fa-3ed5-512d-8e75-7e8fbb9ce0f4","equation_key":"E0158","expression_sha256":"db2ffc9007501321e89728a0b5c8109794aeaf588ca68ae846bbc584a1835624","marker":"math-E0158-0215","occurrence":215},{"destination":{"page":15,"to":[137.48,630.28],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0216","occurrence":216},{"destination":{"page":15,"to":[428.42,630.28],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0217","occurrence":217},{"destination":{"page":15,"to":[342.84,618.33],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0218","occurrence":218},{"destination":{"page":15,"to":[146.2,606.37],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0219","occurrence":219},{"destination":{"page":15,"to":[494.3,537.39],"zoom":0.0},"equation_id":"6611facf-070a-59b9-9966-82738d296948","equation_key":"E0159","expression_sha256":"c9feb8a3c20d29c9421df713c4f71d058b49704ab37bb9bfcef4da55cb87b874","marker":"math-E0159-0220","occurrence":220},{"destination":{"page":15,"to":[195.39,525.43],"zoom":0.0},"equation_id":"ddbaaae4-46a8-574f-9b9c-36369b8f9e2e","equation_key":"E0160","expression_sha256":"e7ee6176229b1fbc05c4a7788d1b50d32d01b3f918510cc11e6709620091c7d1","marker":"math-E0160-0221","occurrence":221},{"destination":{"page":15,"to":[72.0,522.73],"zoom":0.0},"equation_id":"9ec330f1-cd34-514e-b354-6e840262381a","equation_key":"E0161","expression_sha256":"0334449adeabb5c200e081c35357e451e00d8a616027e42d41f4ed196d268224","marker":"math-E0161-0222","occurrence":222},{"destination":{"page":15,"to":[72.0,414.47],"zoom":0.0},"equation_id":"b4d0c694-51d1-5d04-b703-00c2622b5137","equation_key":"E0162","expression_sha256":"5541b3da0afa172a655b010e5906c93b333ea7243e075df864d29956bba728f9","marker":"math-E0162-0223","occurrence":223},{"destination":{"page":15,"to":[72.0,169.48],"zoom":0.0},"equation_id":"968327e2-cf46-5371-8e18-e8592ab2ec72","equation_key":"E0163","expression_sha256":"6aaec64b844d822d2c25758eb6a577546b6c417dd27eb76a6deb9a94c787ba00","marker":"math-E0163-0224","occurrence":224},{"destination":{"page":16,"to":[500.52,563.22],"zoom":0.0},"equation_id":"f81e46e7-a100-5c1e-8b4b-e50d8bf30986","equation_key":"E0164","expression_sha256":"4222b21eadd5f7b9f99b295a4c24162adc81fcda88e4b1a40b76692ebf507e49","marker":"math-E0164-0225","occurrence":225},{"destination":{"page":16,"to":[72.0,297.33],"zoom":0.0},"equation_id":"3aa9b749-030a-594c-ba54-0dcc760c55a1","equation_key":"E0165","expression_sha256":"4c131129711c54147501ed5364856fa6dc746c9ee130c48fced588370d6302af","marker":"math-E0165-0226","occurrence":226},{"destination":{"page":17,"to":[72.0,227.44],"zoom":0.0},"equation_id":"51a058da-e228-5c32-9c36-4853a50a48b6","equation_key":"E0166","expression_sha256":"b02520ec5343a9838942690a3e2affdcce5802b75689a7ba3fdd1aeef80e56b9","marker":"math-E0166-0227","occurrence":227},{"destination":{"page":17,"to":[98.65,175.79],"zoom":0.0},"equation_id":"8a9ff1f4-2d8b-5263-95be-5080d1ffe2cd","equation_key":"E0167","expression_sha256":"c57ff3e48aac389c3bbf369d3ce21c51d2cfed57c43f87ac8a459d1732d01507","marker":"math-E0167-0228","occurrence":228},{"destination":{"page":17,"to":[128.98,175.79],"zoom":0.0},"equation_id":"683d8520-7602-5885-a007-5199e898593e","equation_key":"E0168","expression_sha256":"2ee8c4ddc29ecc45afc5af19242faf96c8691735a2619f40c1e46c1675599c4d","marker":"math-E0168-0229","occurrence":229},{"destination":{"page":18,"to":[72.0,321.36],"zoom":0.0},"equation_id":"f035d56f-3d58-5cde-8c15-bd4ef59d43ff","equation_key":"E0169","expression_sha256":"6c5e7f32e7621aa82a388ec90380446a2d0ba264fcb96cb0114da04f49f069d8","marker":"math-E0169-0230","occurrence":230},{"destination":{"page":18,"to":[72.0,175.14],"zoom":0.0},"equation_id":"70e5c3ca-3f68-594c-aa78-117904cfaee7","equation_key":"E0170","expression_sha256":"80e5b263948c519e9605788da90a25606aa9dd0f52486457a1891e20b7dcd73a","marker":"math-E0170-0231","occurrence":231},{"destination":{"page":18,"to":[72.0,135.89],"zoom":0.0},"equation_id":"10d3571c-ec19-564c-b5de-d19d34d10b1e","equation_key":"E0171","expression_sha256":"ef0c725fd9bce21ae7bf1ff2265e718552b2ff33e9559c4f09272972091997d9","marker":"math-E0171-0232","occurrence":232},{"destination":{"page":18,"to":[72.0,100.02],"zoom":0.0},"equation_id":"2b55a01a-d643-5f68-bb6e-260851d3e0a9","equation_key":"E0172","expression_sha256":"bc912ac8bdff147796458ffc42f8309a9d8a3c410332652a7237707ae4184792","marker":"math-E0172-0233","occurrence":233},{"destination":{"page":19,"to":[267.66,638.31],"zoom":0.0},"equation_id":"3c87e800-83fb-5783-aefb-79437d2d18a2","equation_key":"E0173","expression_sha256":"e5061fecf202e59ad48bd09c663b52b06743c71fc09100be8629108dbd2b7126","marker":"math-E0173-0234","occurrence":234},{"destination":{"page":19,"to":[372.63,638.31],"zoom":0.0},"equation_id":"32bb1506-703b-5aa0-b5c9-a7c5946af834","equation_key":"E0050","expression_sha256":"b73ca142130b43fe3e5d00b40760d106187fab5bf9d32c4adffdd16ecc4874c1","marker":"math-E0050-0235","occurrence":235},{"destination":{"page":19,"to":[129.65,614.4],"zoom":0.0},"equation_id":"7ee27be4-a0dc-525a-bf5f-23022536fd0a","equation_key":"E0174","expression_sha256":"5cee0473087cadf57cfb079a448691e0a08a50754f07fb6d56ac3d54e52dce0e","marker":"math-E0174-0236","occurrence":236},{"destination":{"page":19,"to":[161.12,614.4],"zoom":0.0},"equation_id":"b1f92cc6-d0eb-516d-bf5a-642b76009bab","equation_key":"E0175","expression_sha256":"61f0cb69c9e8e1d33e548d24aa64c2421ff0749f97d2140db83993c74aa6971c","marker":"math-E0175-0237","occurrence":237},{"destination":{"page":19,"to":[207.12,614.4],"zoom":0.0},"equation_id":"4c8f1e85-6ec6-5353-b261-87a069dfb85e","equation_key":"E0176","expression_sha256":"e51fe89ab318471790213996b5ee4fbfa18448b34857ca1428ce9c27916656e0","marker":"math-E0176-0238","occurrence":238},{"destination":{"page":19,"to":[315.0,560.6],"zoom":0.0},"equation_id":"9b949700-0431-53d5-9f3d-1b7f51327490","equation_key":"E0177","expression_sha256":"e658d57762d2145ab3f81955cf282256343f29c26ef776749c6d152bb75b0ec6","marker":"math-E0177-0239","occurrence":239},{"destination":{"page":19,"to":[363.11,560.6],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0240","occurrence":240},{"destination":{"page":19,"to":[444.96,560.6],"zoom":0.0},"equation_id":"a87e4e64-24c7-5083-ae5d-e33a7f2a71ab","equation_key":"E0004","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0004-0241","occurrence":241},{"destination":{"page":19,"to":[506.22,548.64],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0242","occurrence":242},{"destination":{"page":19,"to":[432.23,506.8],"zoom":0.0},"equation_id":"0729066b-9700-5f1f-a270-5f65a9a031fb","equation_key":"E0178","expression_sha256":"cd7e885b80c15778337df20e7dda07ef6033365218bc6ed4fb2fd3077ed4d065","marker":"math-E0178-0243","occurrence":243},{"destination":{"page":19,"to":[179.57,429.09],"zoom":0.0},"equation_id":"a87e4e64-24c7-5083-ae5d-e33a7f2a71ab","equation_key":"E0004","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0004-0244","occurrence":244},{"destination":{"page":19,"to":[359.41,429.09],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0245","occurrence":245},{"destination":{"page":19,"to":[449.27,387.25],"zoom":0.0},"equation_id":"206e3276-2a2b-5d9c-8aee-3c6c5696925e","equation_key":"E0009","expression_sha256":"3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43","marker":"math-E0009-0246","occurrence":246},{"destination":{"page":19,"to":[72.0,375.29],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0247","occurrence":247},{"destination":{"page":19,"to":[221.2,375.29],"zoom":0.0},"equation_id":"dadb7e82-1662-5983-8ad9-2850bbd964c7","equation_key":"E0012","expression_sha256":"de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc","marker":"math-E0012-0248","occurrence":248},{"destination":{"page":19,"to":[86.66,273.67],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0249","occurrence":249},{"destination":{"page":19,"to":[371.87,231.83],"zoom":0.0},"equation_id":"ca3fd426-0ec8-5c78-80ae-a323b739af11","equation_key":"E0179","expression_sha256":"c1c48d8d502179863dae2d3893ff803893bef922b5e9b2bee70dcb93f8c2011a","marker":"math-E0179-0250","occurrence":250},{"destination":{"page":20,"to":[225.63,698.08],"zoom":0.0},"equation_id":"319686e9-607f-5099-8aaa-ddda82ed4490","equation_key":"E0180","expression_sha256":"4fc35a2399209525de1b9c49b120155422f4053d5afce7b4b091e1f66da4b57c","marker":"math-E0180-0251","occurrence":251},{"destination":{"page":20,"to":[413.39,674.17],"zoom":0.0},"equation_id":"e72407fe-cda0-56f8-8c24-f4ea77c29d07","equation_key":"E0013","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0013-0252","occurrence":252},{"destination":{"page":20,"to":[469.05,620.37],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0253","occurrence":253},{"destination":{"page":20,"to":[124.35,542.66],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0254","occurrence":254},{"destination":{"page":21,"to":[72.0,366.83],"zoom":0.0},"equation_id":"a7f64639-219e-534c-b105-6c68e258f8ac","equation_key":"E0181","expression_sha256":"0d0a830b57556b035de872c69564e0ad3290598befa2f17045b5462f2a4b5093","marker":"math-E0181-0255","occurrence":255},{"destination":{"page":22,"to":[256.3,679.02],"zoom":0.0},"equation_id":"e1e0cbea-5140-5194-8014-26e34adc7aa3","equation_key":"E0182","expression_sha256":"0df194f7beab3c7c3b820987bc7205a8ffe303b4090b5aec7a1c7d84569326ae","marker":"math-E0182-0256","occurrence":256},{"destination":{"page":22,"to":[422.17,668.06],"zoom":0.0},"equation_id":"a87e4e64-24c7-5083-ae5d-e33a7f2a71ab","equation_key":"E0004","expression_sha256":"944b443fe07ae44be48989b1fc1860af5dea093214b041cade83d38408633ee5","marker":"math-E0004-0257","occurrence":257},{"destination":{"page":22,"to":[230.66,611.62],"zoom":0.0},"equation_id":"642ff786-3005-59b4-b139-4f624d3ac5dd","equation_key":"E0183","expression_sha256":"db7960a7b28ec82b404db781be646e4f7114a307bb2a716cfa9039c592b68787","marker":"math-E0183-0258","occurrence":258},{"destination":{"page":22,"to":[482.59,522.31],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0259","occurrence":259},{"destination":{"page":22,"to":[249.85,509.7],"zoom":0.0},"equation_id":"b79283c0-699e-5c26-a369-625d8f5ff75b","equation_key":"E0040","expression_sha256":"296fd778fc6960fd6c76054f489816ae77264f66fbbef492190f15e84301369b","marker":"math-E0040-0260","occurrence":260},{"destination":{"page":22,"to":[230.66,429.7],"zoom":0.0},"equation_id":"4bc3f10a-8a36-51ac-ab70-be7cc2d8f82a","equation_key":"E0184","expression_sha256":"c6e3b93bb9d2b4f532ed0a60e3621b562851eb2a92c6e0b1dca912cd37d4b490","marker":"math-E0184-0261","occurrence":261},{"destination":{"page":22,"to":[389.31,385.86],"zoom":0.0},"equation_id":"373732c6-287d-59e3-8c79-87c85aff401f","equation_key":"E0185","expression_sha256":"dfb86a65e05f3e14dee169877f2cfaf4686e5107621f4372ae51c3ec447ec0ad","marker":"math-E0185-0262","occurrence":262},{"destination":{"page":22,"to":[439.44,374.9],"zoom":0.0},"equation_id":"69755cba-4194-58df-9859-4f0e3cf8091e","equation_key":"E0186","expression_sha256":"dcb6def894d66cb1381c2d2378162fed1c79c7f97c64c51e1363e86febf45bc5","marker":"math-E0186-0263","occurrence":263},{"destination":{"page":22,"to":[354.43,351.34],"zoom":0.0},"equation_id":"f81e46e7-a100-5c1e-8b4b-e50d8bf30986","equation_key":"E0164","expression_sha256":"4222b21eadd5f7b9f99b295a4c24162adc81fcda88e4b1a40b76692ebf507e49","marker":"math-E0164-0264","occurrence":264},{"destination":{"page":22,"to":[332.99,304.22],"zoom":0.0},"equation_id":"e72407fe-cda0-56f8-8c24-f4ea77c29d07","equation_key":"E0013","expression_sha256":"8d50b5beb7fe1e79d493a28bd7b5833f3403ebe867c4ac17d3967b67cfa06141","marker":"math-E0013-0265","occurrence":265},{"destination":{"page":22,"to":[230.66,293.26],"zoom":0.0},"equation_id":"d2e000cf-a3bc-54b6-9dc6-1429972cecd1","equation_key":"E0187","expression_sha256":"d9674549f0ee03f05b412de1921e4a102626e2a6e0b642c2de54f230c14f4931","marker":"math-E0187-0266","occurrence":266},{"destination":{"page":22,"to":[230.66,258.74],"zoom":0.0},"equation_id":"59ace3a1-8858-5925-a73d-63f8e062aaee","equation_key":"E0188","expression_sha256":"0ba612a4176bddf5f76961436bc4cfa8aea2ce8da3d94634fe70b5432c1489ee","marker":"math-E0188-0267","occurrence":267},{"destination":{"page":22,"to":[471.86,191.34],"zoom":0.0},"equation_id":"d21e8caf-bd1b-5508-9753-6ebedf690f86","equation_key":"E0010","expression_sha256":"4f41dfa26f11c3e36db9413e6a01c3963887bc5848b9ddf3fc9e657c1d287d20","marker":"math-E0010-0268","occurrence":268},{"destination":{"page":22,"to":[230.66,167.78],"zoom":0.0},"equation_id":"9dc2ca52-5426-5027-81b2-0b709cee5520","equation_key":"E0189","expression_sha256":"fe70a4dc1c8d73dd69f29c2780cc41db421f392c52c373a7ae2499721f80999e","marker":"math-E0189-0269","occurrence":269},{"destination":{"page":22,"to":[514.46,156.82],"zoom":0.0},"equation_id":"90006f9a-037d-5eba-b645-75255d6fe87c","equation_key":"E0005","expression_sha256":"9a2ae80e5efa1bd70e667dcfdc783a2dff45edef3b6d6bd9d23b93b2a07a810f","marker":"math-E0005-0270","occurrence":270},{"destination":{"page":22,"to":[230.66,87.78],"zoom":0.0},"equation_id":"6f18a215-09ce-527d-9b91-13edb025ae40","equation_key":"E0190","expression_sha256":"be77519a4ca14485a707f1dba2ae9cd236a148547765f2032f6a7914b9c9b4b3","marker":"math-E0190-0271","occurrence":271},{"destination":{"page":23,"to":[274.24,689.98],"zoom":0.0},"equation_id":"bc511276-e292-528d-bd9a-4f38944b28e9","equation_key":"E0191","expression_sha256":"feb58ac7b98789930a493bf273ae994d16dbfebe90d0909f56209f00563819a7","marker":"math-E0191-0272","occurrence":272}],"pdf_sha256":"1f63680c506d36c982c25cd5b291ff39044f15aee6ed3601058f5356d6f1480c","scope":"Destination points only; not glyph recognition or truth verification.","status":"all_occurrences_located"}

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/references.md`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/references.md`
- sha256: `d44d686c21569f4ff84dba8150885b0be85b2544e4d8fec3278207c2e381b7d1`
- words: 178

```markdown
# Bibliography & Reference Register: Finite Authority and Non-Terminal Computation

1. Necula, G. C. (1997). *Proof-Carrying Code*. In Proceedings of the 24th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '97), pages 106–119.
2. DeMillo, R. A., Lipton, R. J., and Perlis, A. J. (1979). *Social Processes and Proofs of Theorems and Programs*. Communications of the ACM, 22(5):271–280.
3. Zheng, L., Chiang, W. L., Sheng, Y., Zhuang, S., Wu, Z., Zhuang, Y., Lin, Z., Li, Z., Xing, E. P., Zhang, H., Gonzalez, J. E., and Stoica, I. (2023). *Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena*. In Advances in Neural Information Processing Systems (NeurIPS 2023 Datasets and Benchmarks Track).
4. Huang, J., Chen, X., Mishra, S., Zheng, H. S., Yu, A. W., Song, X., and Zhou, D. (2024). *Large Language Models Cannot Self-Correct Reasoning Yet*. In International Conference on Learning Representations (ICLR 2024).
5. Turing, A. M. (1936). *On Computable Numbers, with an Application to the Entscheidungsproblem*. Proceedings of the London Mathematical Society, 2(42):230–265.
6. Carroll, J. H. (2026). *Primitive Axiomatics of Finite Obstruction Calculus*. Concept DOI: 10.5281/zenodo.20651224.

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/rendered_text.txt`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/rendered_text.txt`
- sha256: `8c45278080a33479ee194f913a7622a1e37f1ad1a6c87ad6b3569d93eabf7e6e`
- words: 9721

```text
             Finite Authority and Non-Terminal Computation
                                                   Jeremy H. Carroll
                                                       2026-10-23
                                                      Version 2.0.3

Abstract
Large Language Models, agentic AI systems, formal programs, and general symbolic machines generate traces. They
emit strings, code, plans, proofs, critiques, tool calls, simulations, and candidate answers. None of those traces acquire
authority by generation alone. Authority requires finite descent through declared representation, evaluation, verifica-
tion, replay, obstruction accounting, leakage control, and terminalization.
This paper consolidates four overlapping drafts into one publication-facing companion to the current Layered Authority
Framework v1.3 controlling preprint. Earlier drafts were written against Layered Authority Framework v1.2; v1.3 now
controls the authority spine and theorem ledger. It does not reproduce the Layered Authority Framework authority
spine, proof ledger, or higher-categorical machinery. Those documents control the formal definitions. This paper
imports their authority object and compressed kernel, then applies them to LLM reasoning and formal computation.
The central claim is structural. A model output, benchmark score, tool trace, self-critique, program halt, or multi-
agent local validation is a proposal unless it descends through a declared finite packet and reaches an authority-bearing
terminal. Scaling, prompting, self-critique, benchmarks, tool use, retry, and agent orchestration can improve proposal
quality or coverage. None replaces the terminalizer.
The paper develops five consequences: self-critique is not verification; scaling moves proposal mass but does not
transfer authority; benchmark scores are packet-local; local agent validation does not compose without boundary suffi-
ciency; and retry saturates unless it changes the evaluated packet. It then connects those results to the older computation
boundary: Turing computation supplies the definitive abstraction of formal symbol motion, but halting is a syntactic
terminal, not automatically an evidence terminal.
The final sections address the modern security risk: counterfeit descent. Generative systems reduce the cost of imitating
authority signs—citations, proof style, JSON certificates, audit logs, institutional language, and review tone—faster
than human institutions can scale verification. The defense is not trust in model fluency. The defense is terminalized
finite descent: independent verifiers, replayable packets, typed refusals, obstruction signatures, and sovereign terminal
gates.
In primitive-difference form, Local Green != Global Red means: a local dashboard may factor through the residual
quotient while the paired local/global dashboard does not. This deposit verifies the finite split, the two-point witness,
the three-point refusal, the class-increase identity, the halt-status separation, and the counterfeit-status separation in
lean4/FiniteAuthority.lean. The quotient-modulo generalization and the evaluator-sovereignty witness are not
theorems of this deposit. omega_engine/lean4/PaperAF003 is not bundled here.


                                         Fluency proposes. Descent authorizes.

Context
                                Reasoning authority is not generated. It is terminalized.


                              General symbol manipulation is not autonomous authority.
0. Relation to Layered Authority Framework
This paper is a companion application, not a replacement for Layered Authority Framework.




                                                            1
Layered Authority Framework is the controlling authority spine. It defines the Omega Tower, the typed terminal
taxonomy, the Kleisli authority normal form, the soundness axioms, the role tower, and the proof ledger. This paper
imports those results rather than reprinting them.
Ownership split (Finite Descent Verification / Layered Authority Framework / Finite Obstruction Calculus).
Under the tower ownership split, the Authority type, the IsAuth guard, and descent-packet data are owned by Finite
Descent Verification; Layered Authority Framework owns the governance capstone, terminalization discipline, and
the authority non-promotion rules; Finite Obstruction Calculus routes and diagnoses obstruction packets and mints
no authority. Earlier drafts of this paper attributed the dependent authority object to Layered Authority Framework.
That attribution is corrected here: this paper imports the authority object and IsAuth from Finite Descent Verification,
and imports terminalization and non-promotion discipline from Layered Authority Framework. It owns neither, and
it mints neither.
Reference lineage (v1.1 note). This paper was drafted against Layered Authority Framework v1.2. The controlling
preprint is now 999_Layered\Authority\Framework/v1.3_preprint.md (which contains the Layered Authority
Framework theorem ledger tables; 999_Layered\Authority\Framework/ carries no separate ledger file), together
with 999_Layered\Authority\Framework/math_spine.md. The LLM-spine theorem files for T1–T15 (§5) live
at omega_engine/research/encyclopedia/archived_research/encyclopedia_anomalon/ (files 08–37). Path
correction (this pass). Earlier revisions cited these files at research/archive/encyclopedia_anomalon/; that path
does not exist in the repository (nor does omega_engine/research/archive/). The files themselves are present at
the corrected path above and were read in this pass. Status of those homes (verified, not assumed). They carry
Status:\PROVED‑PROSE — prose proofs, not mechanized — and archived_research/ is a harvest folder, not the
indexed canonical encyclopedia (encyclopedia/indexes/by_layer.md, indexes/ledgers/). Verifying and migrating
them remains open as PL-027-2. Namespace note: this paper’s T1–T15 are the LLM-spine theorems; they are distinct
from the Layered\Authority\Framework‑T* identifiers used inside the Layered Authority Framework v1.3 ledger
(e.g., Layered Authority Framework-T15 is a different result from this paper’s T15). One v1.3 change is load-bearing
here: v1.3 declares a Known Gate — the gauge Φ is assumed, not proved, positive-definite on nonzero quotient classes
— which conditions the counterfeit-detection test of §14 (see the hedge there).
The imported compressed kernel is:


                             Difference → Repair → Quotient → Closure → Authority.

Root fence. This arrow chain is a pipeline of declared packet stages. It is not a genesis order and not a derivation of the
system from a single primitive. Difference here names the non-sameness aspect of an admitted cut, co-admitted with
that cut’s exhibited-retention aspect; neither aspect precedes, contains, creates, produces, or explains the other. This
paper does not claim that difference alone derives the system, that difference creates structure, or that either requires
the other as a prior carrier. The chain is imported; its root pricing is tracked at its home, not re-derived here.
For this paper:

Layered Authority Framework primitive                           LLM/computation reading
Difference                                                      parser deltas, verifier failures, local/global mismatch, trace
                                                                defects
Repair                                                          declared transformations preserving the task boundary
Quotient                                                        residual distinction modulo admissible repair
Closure                                                         failure or success of local residuals to glue globally
Authority                                                       finite terminalization under a declared verifier and terminalizer



The controlling authority object — Finite Descent Verification-owned, imported here, defined by neither this paper
nor Layered Authority Framework — is:

                                                                ♯
                             Authority𝑆 (𝑥) ∶= Σ(𝑡 ∶ 𝕋𝑆 )(Π𝑆 (𝑥) = inl(𝑡) ∧ IsAuth𝑆 (𝑡)).


                                                            2
This paper uses the same object in the LLM-specific form:

                                                                    ♯
                           Authority𝐷 (𝑥, 𝑎) ∶= Σ(𝑡 ∶ 𝕋𝐷 )(Π𝐷 (𝑥, 𝑎) = inl(𝑡) ∧ IsAuth𝐷 (𝑡)).

Here 𝐷 is the declared descent packet for a task, model output, program trace, or benchmark claim.
Non-duplication rule. This paper does not restate the full Layered Authority Framework theorem ledger. It summa-
rizes only the LLM/computation consequences needed for a reader to apply the finite-authority discipline.
This paper owns the consolidation, terminology, and LLM/computation-facing exposition. It does not own the Finite
Descent Verification authority object, the Layered Authority Framework terminalization discipline, the EPK theorem,
or the T1–T15 theorem proofs.
Scope of Mechanization & Verification Grounding. lean4/FiniteAuthority.lean mechanizes the finite statements
named in the claim ledger (D1, D5, D6, D16). code/tests/test_finite_authority.py calls the shipped checkers in
code/mod_finite_authority_core.py on those same finite cases. PaperAF003 is not in this deposit. The halt and
counterfeit theorems are equalities of finite enumerations. They are not Authority𝐷 , they do not use the §6 C1–C8
stack as a Lean structure, and they discharge no Finite Descent Verification obligation.
0.1 Verifier Soundness Is the Trust Root
All authority in this paper is verifier-relative. Layered Authority Framework does not declare V sound by fiat. It
exposes V as the trust root and prevents proposal systems from silently replacing it.
0.2 Authority Scope Typing
“Verifier-relative” is a scope, and this paper now names it. Every occurrence of Authority𝐷 , CertifiedAuthority𝐷 ,
“certified”, and “terminalized” in this paper is to be read at exactly one of these scopes:

Scope                                      Available here?                             Meaning
ContractAuthority                          yes, where a packet 𝐷 is declared           the claim satisfies a declared, replayable
                                                                                       contract — the packet fields of §3,
                                                                                       discharged and logged per §17
VerifierScopedAuthority                    yes, relative to a declared 𝑉               the claim survives descent under a named
                                                                                       verifier 𝑉 , and inherits every
                                                                                       unsoundness of 𝑉 (§0.1, §16 fatal row)
SemanticAuthority                          NO — UNAVAILABLE                            that the claim is true. This paper declares
                                                                                       no semantic adapter, so this scope is not
                                                                                       available at any degree of this paper and
                                                                                       is not claimed anywhere in it



Authority𝐷 is therefore always ContractAuthority ∧ VerifierScopedAuthority, never SemanticAuthority. §20’s
closing claim, §6’s gate stack, and §21’s conclusion are all to be read at that scope. The paper’s own §15 already says
this in prose — “we moved trust from an opaque generative system … to a declared, inspectable, replayable finite
predicate over a specific packet” — and §16’s “Verifier regress” row prices the residue. An exact repair, a green gate
vector, or a signed terminal does not imply semantic truth.
0.3 What Authority-Bearing Use Requires
This paper is an authority paper, so it must state its own price. Nothing in this paper mints authority. Any authority-
bearing use of its results — anything that would let a terminal act on a claim — requires all of the following, and this
paper supplies only the ones marked:

Requirement                                                         Supplied here?
SpecificationIdentity — which spec is being certified, fixed and no. §9’s transport map 𝜒 is the same concern, left as a declared
named                                                            obligation, not a typed object



                                                                3
Requirement                                                          Supplied here?
DetectorAdequacy — the detectors protect the distinctions the        no. See the warning below; this is the sharpest gap in the paper
claim needs
ExhaustionWitness — the accepted set was actually exhausted,         no. Required by gate C5 / §12.1; see the note there
not sampled
EvidenceCeiling — the declared bound past which evidence             partial. Named as a terminal (§13) and as BudgetUnknown
stops                                                                (Appendix B); not required as a packet field
ReplayWitness — the descent path reruns and reproduces the           yes. §12.2, gate C6, §17 log fields
terminal
Terminalizer — a declared 𝜏 mapping verified states to typed         yes. §3, gate C8, §17
status
IsAuth — the Finite Descent Verification guard on the terminal       no. Imported and displayed in §0; never constructed in this
                                                                     paper, and absent from its Lean module (see the formalization
                                                                     firewall)



Detector adequacy warning. A replayable detector/profile is not automatically adequate for a claim. A collapsing
detector can make every profile exact. Any authority-bearing Layered Authority Framework use requires a Detect
orAdequacy certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared
claim scope. This paper carries no such certificate, and the gap is live rather than theoretical: §16 already books “Parser
insufficiency” and “Canonicalizer collapse” as serious attacks. A constant-true relation would be a collapsed detector,
and this deposit does not count that witness as a proof. A green C2/C3/C5 therefore certifies nothing until the detector
behind it is shown adequate.
1. Claim Discipline
This paper is an authority theory for proposal systems. It is not a theory of consciousness, not a proof of general
intelligence, not a refutation of Turing computation, and not a claim that all truth is finite.
Its claims are narrow:
1. A generated trace is a proposal.
2. A proposal does not become authority unless it descends through a declared finite packet.
3. No proposal process may serve as the terminal authority for its own output unless the verifier and terminalizer are
   separately declared, replayable, and included in the explicit trust root.
4. Scale, prompting, tool use, self-critique, benchmarks, retries, and agent orchestration may improve proposal quality
   or coverage, but none replaces the terminalizer.
5. Formal computation may halt, but halting is not by itself authority.
6. Public authority claims must disclose the packet: representation, evaluator, verifier, replay, leakage/provenance
   boundary, residuals, and terminal status.


                            A generated claim is not authority until it survives finite descent
                                               through a declared evaluator.

1.1 Why a Researcher Should Care
Three live engineering failures motivate this paper, and all three are category errors of the same kind. (1) Agent
pipelines ship when every local validator is green and fail globally — the local/global gluing defect of §11 — and
postmortems blame the model instead of the missing boundary object. (2) Benchmark scores are routinely transported
to deployment tasks with no declared transport map, so procurement and safety cases inherit numbers that certify only
survival inside the benchmark packet (§9). (3) Generative systems now produce authority-looking artifacts — citations,
audit logs, JSON certificates — cheaper than institutions can verify them (§14), so any review process that screens on
the signs of verification is already counterfeit-vulnerable. The paper gives each failure a typed name, a place in one
descent discipline, and a concrete gate that would have refused it.



                                                                 4
1.2 Related Work and Positioning
Nearest neighbors, and how this paper differs:
1. Proof-carrying code (Necula, Proof-Carrying Code, POPL 1997). The closest engineering ancestor: the artifact
   ships with a checkable certificate, and trust sits in a small verifier rather than the producer. This paper generalizes
   the pattern from code+proof to arbitrary proposal traces, and adds the packet fields PCC does not model: replay,
   leakage/provenance boundary, residual ledger, and typed refusal.
2. Social-process critique of verification (DeMillo, Lipton & Perlis, Social Processes and Proofs of Theorems and
   Programs, CACM 22(5), 1979). They argued mechanical proof does not create belief; authority is social. This
   paper accepts the gap but inverts the response: instead of abandoning mechanical authority, it narrows authority to
   what a declared finite packet can terminalize, and types everything else as proposal.
3. LLM-as-judge (Zheng et al., Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena, NeurIPS 2023 Datasets
   & Benchmarks; arXiv:2306.05685). Empirically useful evaluator surrogates. In this paper’s terms an LLM judge is
   another proposal law: usable inside a packet only if declared as the evaluator, never as a self-terminalizing authority
   (§15; LLM-as-evaluator circularity is a fatal row of §16).
4. Limits of self-correction (Huang et al., Large Language Models Cannot Self-Correct Reasoning Yet, ICLR 2024;
   arXiv:2310.01798). Empirical evidence that intrinsic self-critique fails to improve reasoning reliably — the empir-
   ical face of §7’s structural claim that self-critique is 𝑃𝜃 ∘ 𝑃𝜃 and never escapes the proposal type.
5. Internal: Layered Authority Framework (9 9 9 _ L a y e r e d \ A u t h o r i t y \ F r a m e w o r k/, controlling); Papers
   020/023/025 (EPK composition calculus — §4 and §11 import their objects); Paper 024 (machine-checked Au-
   thority Firewall); Paper 026 (downstream residual classification of what survives closure).
6. Proposal Systems
A proposal system is any system that emits candidate claims before those claims have been externally terminalized.
LLMs are proposal systems. Programs are proposal systems when their outputs require verification. Humans, insti-
tutions, laboratories, courts, markets, and proof assistants can also behave as proposal systems when they generate
claims that require evaluation.
This is a structural analogy, not an ontological equivalence. Human beings are embodied biological agents. LLMs are
parameterized generative models. Turing machines are formal symbol systems. They are not the same kind of thing.
But in public authority contexts, all can emit proposals that require a finite packet before they become shared authority.

2.1 LLMs as Proposal Laws
Let 𝑀 be an LLM with parameters 𝜃. Given input 𝑥, the model defines a proposal law:


                                                        𝑃𝜃 (𝛾 ∣ 𝑥),

where 𝛾 is a finite trace: tokens, tool calls, code edits, reasoning steps, or emitted actions. An extracted answer is:


                                                      𝑎 = extract(𝛾).

The model can increase the probability of useful traces. It can generate long chains of apparent reasoning. It can call
tools. It can critique itself. But the proposal law remains a proposal law.


                                          𝑃𝜃 (𝛾 ∣ 𝑥) > 0 ⇏ Authority𝐷 (𝑥, 𝑎).

2.2 Formal Programs as Proposal Traces
A formal computation also emits traces. A program may halt and return an output. In the classical Turing model,
halting is a syntactic terminal: execution reaches a halt state under the declared transition function. Layered Authority
Framework asks a different question:




                                                             5
                            Does the halted output carry terminal evidence under a declared
                                                  authority packet?

If no verifier, evidence object, replay record, and authority-bearing terminalizer are supplied, the output remains a
syntactic result, not an authority-bearing computation.


                                            Turing Halting ⇏ Authority.

This is not a rejection of computation theory. It is a boundary on authority promotion.
3. Finite Descent Packets
A proposal becomes eligible for authority only through a finite descent packet:


                                                𝐷 = (𝐾, 𝐸, 𝑉 , 𝜏 , Λ).

Packet field                                                   Meaning
                                                               representation regime / finite carrier
𝐾
                                                               evaluator projection over traces or candidates
𝐸
                                                               verifier satisfying declared independence, determinism, and
𝑉                                                              replayability
                                                               terminalizer mapping verified states into authority/refusal/lift
𝜏                                                              statuses
                                                               lift / retry / repair discipline with typed residuals
Λ


The packet must also provide replay evidence, obstruction accounting, leakage/provenance boundaries, and typed
refusal when any gate fails.
A practical LLM packet usually includes:
1. input schema;
2. parser;
3. canonicalizer;
4. verifier;
5. answer-fiber check;
6. replay record;
7. leakage/provenance audit;
8. residual ledger;
9. terminalizer.


                        A proposal is not an authority. To bridge the gap, one must supply the
                                                         packet.
4. Evaluated Path Kernel
The canonical finite trace representation for LLM authority claims is the Evaluated Path Kernel:


                                𝑍𝜃𝜆,𝜇 (𝑦 ∣ 𝑥) = ∑ 𝐸(𝛾) 𝑃𝜃 (𝛾 ∣ 𝑥) 𝑒−𝜆𝐶[𝛾]−𝜇𝑅[𝛾] .
                                                𝛾∈Γ𝑥→𝑦



                                                           6
where:

Symbol                                                          Meaning
                                                                finite traces from input 𝑥 to extracted output 𝑦
Γ𝑥→𝑦
                                                                proposal mass assigned by the model
𝑃𝜃 (𝛾 ∣ 𝑥)
                                                                evaluator projection, often 0/1
𝐸(𝛾)
                                                                cost of the trace
𝐶[𝛾]
                                                                residual risk / unresolved obstruction
𝑅[𝛾]
                                                                cost and risk sensitivities
𝜆, 𝜇 ≥ 0
                                                                accepted proposal mass
𝑍𝜃𝜆,𝜇


Exact Rational Pade Surrogate (Implementation Formulation). In exact rational arithmetic on ℚ, the exponential
discounting kernel is represented by its first-order rational Pade surrogate:

                              𝜆,𝜇                                                 1
                             𝑍𝜃,rat (𝑦 ∣ 𝑥) = ∑ 𝐸(𝛾) 𝑃𝜃 (𝛾 ∣ 𝑥)                             .
                                             𝛾∈Γ𝑥→𝑦
                                                                          1 + 𝜆𝐶[𝛾] + 𝜇𝑅[𝛾]

 Both kernels are monotonically non-increasing in cost 𝐶 and residual risk 𝑅, strictly positive for non-negative inputs,
and vanish as 𝐶, 𝑅 → ∞. The reference Python module implements both the continuous exponential kernel and the
exact rational surrogate.
The EPK is not a source of authority. It is a representation of proposal mass after evaluator projection and cost/residual
suppression. Authority still descends through Finite Descent Verification-style terminalization.

4.1 What the Kernel Is
The kernel is:
1. a finite weighted sum over traces;
2. a way to compare accepted proposal mass under a declared evaluator;
3. a representation of how prompting, scaling, tools, cost, and residuals change proposal geometry;
4. a finite shadow of richer path-like reasoning structures.

4.2 What the Kernel Is Not
The kernel is not quantum mechanics, not a Born rule, not a physical path integral, not a proof of consciousness, and
not a truth functional. If 𝐸 is wrong, 𝑍𝜃 can be high for wrong answers.


                            High accepted proposal mass under a bad evaluator is still bad
                                                        authority.

4.3 Primitive-Difference LGGR Theorem
Let 𝑃 be a primitive difference object on claims, with zero relation 𝑥 ∼𝑃 𝑦 and residual quotient 𝑄𝑃 . Let


                                             𝐿 ∶ 𝑋 → ℒ,           𝐺∶𝑋→𝒢



                                                            7
be a local dashboard and a global verdict. If 𝐿 is invariant on zero-difference classes, but some zero-related pair
disagrees globally,


                                              𝑥 ∼𝑃 𝑦,        𝐺(𝑥) ≠ 𝐺(𝑦),

then the local dashboard descends:


                                           ∃𝐿̄ ∶ 𝑄𝑃 → ℒ,         ̄
                                                                𝐿([𝑧]) = 𝐿(𝑧),

while the paired local/global dashboard does not:


                                  ¬∃𝐻 ∶ 𝑄𝑃 → ℒ × 𝒢,           𝐻([𝑧]) = (𝐿(𝑧), 𝐺(𝑧)).

This is the precise finite meaning of the slogan:


                                              Local Green ≠ Global Red.

The finite statement proved in this deposit is lggr_has_global_split: if the local color is constant on a declared relation
and the joint local/global color is not, then some related pair shares a local color and differs in verdict. two_point_lggr
is the two-point witness. three_point_not_lggr is the three-point carrier on which the local color is not constant, so the
obstruction flag is false. The Python checker is LGGRObstruction.verify_lggr_obstruction.
The names local_dashboard_factor_iff, joint_dashboard_factor_iff, lggr_nonpromotion, lggr_witness_and_obstr
uction, and minimal_lggr_witness are not in this deposit. A witness that sets the relation to the constant true, and is
therefore green because it protects no distinction, is not a theorem here.
The quotient-modulo generalization is not a theorem of this deposit. The names joint_dashboard_mod_requires_glo
bal_congruence and lggr_mod_nonpromotion are absent. Local dashboards remain evidence projections in the prose.
That sentence is not a Lean theorem here.

4.4 Constructive Resolution: Minimal Verdict-Preserving Refinement
While the LGGR obstruction shows that a local quotient dashboard 𝑞 ∶ 𝑋 ↠ 𝑄 may fail to factor a global verdict
𝐺 ∶ 𝑋 → 𝑌 , this boundary failure can be resolved constructively by determining the minimal refinement of 𝑄 through
which 𝐺 descends.
Definition (Verdict-Preserving Refinement Relation). Let 𝑋 be a declared finite carrier, 𝑞 ∶ 𝑋 ↠ 𝑄 a quotient
map, and 𝐺 ∶ 𝑋 → 𝑌 a verdict map. Define the equivalence relation ∼∗ on 𝑋 by:

                                     𝑥 ∼∗ 𝑦 ⟺ 𝑞(𝑥) = 𝑞(𝑦) ∧ 𝐺(𝑥) = 𝐺(𝑦).

Theorem (Coarsest Refinement). 1. The quotient 𝑋/∼∗ preserves the existing quotient (𝑥 ∼∗ 𝑦 ⟹ 𝑞(𝑥) = 𝑞(𝑦)),
and 𝐺 descends to a well-defined map 𝐺∗ ∶ 𝑋/∼∗ → 𝑌 . 2. 𝑋/∼∗ is the unique coarsest equivalence relation with
these properties: if ∼′ refines 𝑞 and 𝐺 descends through 𝑋/∼′ , then ∼′ ⊆∼∗ . 3. The exact increase in the number of
equivalence classes is given by:
                                       |𝑋/∼∗ | − |𝑄| = ∑ (|𝐺(𝑞 −1 (𝑢))| − 1).
                                                          𝑢∈𝑄

4. Every required class split admits an explicit witness: a pair (𝑥, 𝑦) ∈ 𝑞 −1 (𝑢) such that 𝑞(𝑥) = 𝑞(𝑦) while
𝐺(𝑥) ≠ 𝐺(𝑦).
Proof. (1) If 𝑥 ∼∗ 𝑦, then 𝑞(𝑥) = 𝑞(𝑦) by definition, so the partition induced by ∼∗ refines 𝑄. Furthermore,
𝑥 ∼∗ 𝑦 ⟹ 𝐺(𝑥) = 𝐺(𝑦), so the map 𝐺∗ ([𝑥]∼∗ ) ∶= 𝐺(𝑥) is single-valued and well-defined. (2) Let ∼′ be
any equivalence relation on 𝑋 such that 𝑥 ∼′ 𝑦 ⟹ 𝑞(𝑥) = 𝑞(𝑦) and 𝑥 ∼′ 𝑦 ⟹ 𝐺(𝑥) = 𝐺(𝑦). Then
𝑥 ∼′ 𝑦 ⟹ (𝑞(𝑥) = 𝑞(𝑦) ∧ 𝐺(𝑥) = 𝐺(𝑦)) ⟹ 𝑥 ∼∗ 𝑦. Hence ∼′ ⊆∼∗ , which establishes that ∼∗ is the coarsest

                                                            8
such refinement. (3) For each 𝑢 ∈ 𝑄, its fiber 𝑞 −1 (𝑢) ⊆ 𝑋 is partitioned by ∼∗ into classes corresponding to the
distinct values in 𝐺(𝑞 −1 (𝑢)). The number of such sub-classes is precisely |𝐺(𝑞 −1 (𝑢))|. Summing over all 𝑢 ∈ 𝑄,
|𝑋/∼∗ | = ∑𝑢∈𝑄 |𝐺(𝑞 −1 (𝑢))|. Subtracting |𝑄| = ∑𝑢∈𝑄 1 yields |𝑋/∼∗ | − |𝑄| = ∑𝑢∈𝑄 (|𝐺(𝑞 −1 (𝑢))| − 1).
(4) Whenever |𝐺(𝑞 −1 (𝑢))| > 1, there exist at least two distinct values 𝑣𝑎 ≠ 𝑣𝑏 ∈ 𝐺(𝑞 −1 (𝑢)). Selecting any 𝑥 ∈
𝑞 −1 (𝑢) ∩ 𝐺−1 (𝑣𝑎 ) and 𝑦 ∈ 𝑞 −1 (𝑢) ∩ 𝐺−1 (𝑣𝑏 ) provides the witness: 𝑞(𝑥) = 𝑞(𝑦) = 𝑢 but 𝐺(𝑥) = 𝑣𝑎 ≠ 𝑣𝑏 = 𝐺(𝑦).
□
This constructive refinement converts the LGGR negative obstruction into a deterministic recipe for identifying exactly
which boundary distinctions must be retained. increase_formula verifies the class-increase identity for nonempty
verdict fibers. compute_minimal_verdict_refinement is the shipped checker, and test_minimal_verdict_refin
ement_derivation calls it. The coarsest refinement sentence above is this prose argument. It is not a theorem of
lean4/FiniteAuthority.lean.
5. Imported Fifteen-Theorem LLM Spine
The following is an imported theorem map from the archived LLM-spine companion files. This paper uses it as a
dependency map, not as a self-contained proof ledger. Republication of theorem-grade claims requires either bundling
those files or migrating them into the canonical encyclopedia.

ID                                      Result                                  Role in this paper
T1                                      Proposal Non-Authority                  generation does not authorize
T2                                      Self-Critique Non-Verification          model critique is still proposal
T3                                      Scaling Non-Transfer                    scale moves proposal mass
T4                                      Benchmark Packet Non-Transfer           scores are packet-local
T5                                      Prompting as Perturbation               prompts change proposal distribution
T6                                      Tool Use as Path Extension              tools extend trace space
T7                                      Agent Boundary Non-Composition          local green does not compose
T8                                      Boundary Sufficiency                    handoffs need evaluator-relevant
                                                                                preservation
T9                                      Retry Saturation                        blind retry has diminishing returns
T10                                     Answer Fiber Terminalization            unique accepted answer required
T11                                     Replay Authority                        certification requires replay
T12                                     Leakage-Free Evaluation                 visible-input derivation matters
T13                                     Counterfeit Descent                     forged authority signs must be detected
T14                                     Finite Authority Closure                complete gate stack is required
T15                                     Finite Terminalization Dominance        terminalized local solvers can dominate
                                                                                under measured conditions



The dependency shape is:
graph TD
    T1["T1 Proposal Non-Authority"]
    T10["T10 Answer Fiber Terminalization"]
    T12["T12 Leakage-Free Evaluation"]

      T2["T2 Self-Critique Non-Verification"]
      T3["T3 Scaling Non-Transfer"]
      T5["T5 Prompting Perturbation"]
      T6["T6 Tool Path Extension"]
      T8["T8 Boundary Sufficiency"]
      T11["T11 Replay Authority"]

      T4["T4 Benchmark Non-Transfer"]
      T7["T7 Agent Boundary Non-Composition"]
      T9["T9 Retry Saturation"]



                                                          9
     T13["T13 Counterfeit Descent"]
     T14["T14 Finite Authority Closure"]
     T15["T15 Finite Terminalization Dominance"]

     T1 --> T2
     T1 --> T3
     T1 --> T5
     T1 --> T6
     T1 --> T8
     T1 --> T13
     T1 --> T14

     T3 --> T4
     T3 --> T9
     T8 --> T7
     T10 --> T11
     T10 --> T14
     T11 --> T13
     T11 --> T14
     T12 --> T13
     T12 --> T14
     T13 --> T14
     T14 --> T15

6. Finite Authority Closure
For an LLM output 𝑎 on input 𝑥, certified authority relative to a declared packet 𝐷 requires the complete gate stack:

                                                                             8
                                       CertifiedAuthority𝐷 (𝑥, 𝑎) ⟺ ⋀ 𝐶𝑖 .
                                                                         𝑖=1


The equivalence is definitional. The stronger minimality claim — that removing each gate admits a concrete counterfeit
or failure mode — is open until the per-gate witness catalog PL-027-1 is supplied.

Gate                                     Condition                               Failure terminal
C1                                       proposal generated                      ProposalFailure
C2                                       parseable output                        ExtractionFailure / ParserInsufficient
C3                                       canonicalization succeeds               CanonicalizerFailure /
                                                                                 CanonicalizerAmbiguity
C4                                       verifier accepts                        VerifierRejected / VerifierFailure
C5                                       unique answer fiber                     NoAccepted / AmbiguousAnswerFiber
C6                                       replay confirms                         ReplayHashMismatch /
                                                                                 EnvironmentMismatch
C7                                       leakage/provenance boundary clean       LeakageDetected / ProvenanceUnknown
C8                                       terminal gate accepts                   NonAuthorityTerminal /
                                                                                 TerminalMismatch



Failure of any single gate blocks packet-local certification:


                                ∃𝑖 ∈ {1, … , 8} ∶ ¬𝐶𝑖 ⇒ ¬CertifiedAuthority𝐷 (𝑥, 𝑎).

This is the contrapositive of the definition above and carries nothing beyond it. Two further steps are not discharged
here, and earlier revisions of this section elided both by writing Authority𝐷 where CertifiedAuthority𝐷 was meant:


                                                           10
                                                                     8
 • Necessity — declared, not proved. Authority𝐷 (𝑥, 𝑎) ⇒ ⋀𝑖=1 𝐶𝑖 is a {[}POLICY\RULE{]}: it is what a compliant
   packet 𝐷 is required to enforce, not a theorem of this paper. Only under that declared rule does a failed gate refuse
   the §0 authority object rather than solely refusing this paper’s certificate.
                                8
 • Sufficiency — refused. ⋀𝑖=1 𝐶𝑖 ⇒ Authority𝐷 (𝑥, 𝑎) is not claimed and is refused here. Authority𝐷 is the
                                                                                             ♯
   Finite Descent Verification dependent object of §0: it requires a terminal 𝑡 with Π𝐷 (𝑥, 𝑎) = inl(𝑡) and a proof of
   IsAuth𝐷 (𝑡). A conjunction of eight Boolean gates does not construct that dependent pair, and no theorem in this
   paper or its Lean module constructs it. CertifiedAuthority is a packet-local certificate name; the token “Authority”
   inside that name carries no authority. Granting to a conjunction of predicates what §2.1, §7, §8 and §13 deny to
   generation, self-critique, scaling and halting would be the same category error this paper exists to refuse.
   OBSTRUCTION. The following cannot be derived from what is available at this degree: a route from the gate conjunction
   ⋀𝑖 𝐶𝑖 to Authority𝐷 (𝑥, 𝑎). What would have to be admitted: a Finite Descent Verification descent packet with a constructed
   terminal 𝑡, an IsAuth𝐷 (𝑡) witness, a DetectorAdequacy certificate for each gate’s detector, and an ExhaustionWitness for C5.
   What is lost if it is admitted without those: the gate stack becomes a counterfeit-descent surface — eight green Booleans that
   look like a terminal seal and are not one.

The C1–C8 conjunction of this section is not a Lean theorem of this deposit. An external DescentGateVector with
fields hasRepresentation, hasEvaluator, hasVerifier, hasReplay, hasLeakageBoundary, hasResidualLedger,
hasTerminalizer, and terminalAccepts is a different eight-tuple, and that file is not bundled here. The names
certified_iff_all_gates_true, full_descent_gate_vector_certified, and the missing_*_refuses_certification lemmas are
absent. PL-027-1, the per-gate removal catalog, stays open.

6.1 Worked Example: One Row Through the Gate Stack {[}WORKED\EXAMPLE{]}
Declared packet 𝐷 for the task 𝑥 = “compute 17 × 23; return the integer only”: 𝐾 = decimal integer strings; parser
= first integer token; canonicalizer = strip whitespace/leading zeros; 𝑉 = independent recomputation (17 × 23 =
391, evaluated outside the proposal process); answer-fiber check on canonical equality; replay = rerun with pinned
environment hash; leakage audit = prompt contains no target; 𝜏 = signed terminal status.
Run 1. Model emits “The answer is 391.” Parser extracts 391; canonical form 391; 𝑉 accepts; fiber ℱ𝑥 = {391},
|ℱ𝑥 | = 1; replay reproduces; leakage clean; terminal accepts. Gate vector (𝐶1 , … , 𝐶8 ) = (1, 1, 1, 1, 1, 1, 1, 1) →
CertifiedAuthority𝐷 (𝑥, 391).
Run 2. Model emits a fluent, self-audited paragraph concluding “…having carefully re-verified each partial product,
the answer is certainly 397.” Gates: 𝐶1 –𝐶3 pass; 𝐶4 fails (𝑉 : 17 × 23 = 391 ≠ 397). Terminal: VerifierRejected.
Gate vector (1, 1, 1, 0, −, −, −, −). The embedded self-verification prose is a 𝑃𝜃 ∘ 𝑃𝜃 trace (§7); it never touches the
gate outcome.
Retry saturation (§10.3, concrete). Assume independent retries under a fixed prompt and fixed evaluator, with per-
sample acceptance probability 𝑝 = 0.3. Then the marginal probability that the (𝑛+1)-th retry is the first accepted
sample is (1 − 𝑝)𝑛 𝑝: retry 1 contributes 0.3, retry 4 contributes ≈ 0.103, retry 10 contributes ≈ 0.012. The packet,
evaluator, and authority object are unchanged throughout — added retries move only proposal mass, with geometrically
decaying returns, which is the §10.3 saturation claim in numbers.
Import note (probability). These numbers import probability semantics: a probability measure over samples, plus an
independence assumption across retries. Neither is constructed at this paper’s declared degree, and no probability
adapter is declared. Read doctrinally, 𝑝 is a declared finite normalized weight — an exhibited acceptance tally
over a declared retry window — and (1 − 𝑝)𝑛 𝑝 is the arithmetic of that weight profile under a declared independence
hypothesis. The saturation conclusion (retries under a fixed packet move only proposal mass) does not depend on the
probabilistic reading; only the decay numbers do. The same import governs §8’s Pr[ ⋅ ] → 1 and §18’s measured error
rates 𝜖𝑇 , 𝜖𝐺 .
7. Self-Critique Is Not Verification
A model-generated critique is another generated trace:


                                                     𝛾2 ∼ 𝑃𝜃 (⋅ ∣ 𝑥, 𝛾1 ).



                                                              11
It may be useful. It may improve the next proposal. But it is not a verifier unless routed through an independent,
deterministic, replayable verification specification.


                               Self-critique is 𝑃𝜃 ∘ 𝑃𝜃 . It does not escape the proposal type.

A self-critique may discover errors. It may be statistically correlated with correctness. It may improve pass rates. None
of that makes it authority. Authority begins only when the critique is terminalized by a declared evaluator external to
the proposal process being judged.
 8. Scaling Does Not Transfer Authority
Scaling changes 𝑃𝜃 . It may improve fluency, coverage, candidate quality, benchmark survival, and probability of
hitting an accepted answer. It does not define 𝐸 , prove 𝑉 , supply 𝜏 , or generate a replay certificate.


                                Scaling moves proposal mass. It does not create authority.

Even if:


                                                Pr   [𝑉 (extract(𝛾)) = Accept] → 1,
                                         𝛾∼𝑃𝜃𝑛 (⋅∣𝑥)


the authority still comes from the verifier and terminalizer, not from the scale curve.
The legitimate scaling claim is narrower:
   Larger models may increase the probability of proposing traces that survive a declared finite packet.

That is useful. It is not authority transfer.
 9. Benchmarks Are Packet-Local
A benchmark score is a terminal value inside a benchmark packet:


                                                 𝐷𝐵 = (𝑋𝐵 , 𝐸𝐵 , 𝑉𝐵 , 𝜏𝐵 , Λ𝐵 ).

It certifies survival under that packet. It does not certify general intelligence, general reasoning authority, or authority
on another task packet 𝐷𝑇 .
A transfer claim requires a declared transport map:


                                                         𝜒 ∶ 𝐷𝐵 → 𝐷𝑇

and a justified bound 𝛿(𝜒). Only then may one assert a relation such as:


                                                     𝑠𝑇 (𝜃) ≥ 𝑠𝐵 (𝜃) − 𝛿(𝜒).

The existence of 𝜒 alone does not supply 𝛿 .
Without 𝜒, benchmark transfer is authority laundering.


                             A benchmark score is packet-local. Transfer without a declared
                                            transport map is counterfeit authority.

10. Prompting, Tools, and Retry




                                                               12
10.1 Prompting
Prompting changes the proposal distribution:


                                                𝑃𝜃 (𝛾 ∣ 𝑥) → 𝑃𝜃 (𝛾 ∣ 𝑥, 𝑝).

It does not change the verifier, terminalizer, replay rule, or authority object. A prompt can help the model find better
proposals. It cannot make a failed answer authoritative.

10.2 Tool Use
Tools extend the trace space:

                                                        Γ → Γtool .

A calculator, search engine, code interpreter, database, proof assistant, or solver may introduce new candidate traces.
If the tool is a verifier, then the packet must declare it as such. Otherwise, tool use remains proposal-path extension.

10.3 Retry Saturation
Retry samples additional traces from the same or modified proposal geometry. Blind retry under a fixed prompt and
fixed evaluator eventually saturates. Packet-changing retry can be useful when it changes the representation, parser,
verifier, search space, or repair path.


                                  Retry is justified only when it is information-bearing or
                                                     packet-changing.

11. Boundary Sufficiency and Agentic AI
Agentic workflows often treat local validator success as global task success. The invalid inference is:


                                  𝐸𝐴 (𝛾𝐴 ) = 1,     𝐸𝐵 (𝛾𝐵 ) = 1 ⇏ 𝐸𝐺 (𝛾𝐵 ⋆ 𝛾𝐴 ) = 1.

Local acceptance certifies global success only when the boundary object preserves evaluator-relevant information or
the global evaluator factorizes across the handoff.
Let:


                                                        𝑏 = 𝜋(𝛾𝐴 )

be the boundary object passed from Agent A to Agent B. Boundary sufficiency requires:
 1. the downstream trace depends on Agent A only through 𝑏;
 2. 𝑏 preserves everything needed by the global evaluator;
 3. dropped information is recorded as residual/loss;
 4. global evaluation is performed on the composed trace or validly factorized.
The evaluator gluing defect is:


                                      Δ𝐸 (𝛾) = 𝐸𝐺 (𝛾𝐵 ⋆ 𝛾𝐴 ) − 𝐸𝐴 (𝛾𝐴 )𝐸𝐵 (𝛾𝐵 ).

The safety-critical case is:


                                             𝐸𝐴 = 1,     𝐸𝐵 = 1,      𝐸𝐺 = 0,

                                                             13
so:


                                                       Δ𝐸 = −1.

This is local green / global red.


                             Local green is not global authority unless the projections glue.

Section §4.3 gives the quotient theorem behind this engineering rule. Local validation can be a well-defined quotient
observation while the global verdict fails to factor through the same quotient. In that case the handoff has not preserved
evaluator-relevant information; it has hidden the obstruction.
12. Answer Fibers, Replay, and Leakage

12.1 Answer Fibers
Let 𝐴𝑥 be the accepted canonical-answer set:


                            𝐴𝑥 = {canon(extract(𝛾)) ∶ 𝑉 (canon(extract(𝛾))) = Accept}.

Authority requires |𝐴𝑥 | = 1.
For the unique accepted answer 𝑎 ∈ 𝐴𝑥 , the fiber ℱ𝑥 (𝑎) may contain many traces. Multiple traces supporting the
same canonical answer are not ambiguity; multiple distinct accepted canonical answers are ambiguity.
Exhaustion is required, and this paper does not supply it (ExhaustionWitness). The set-builder above ranges
over all traces 𝛾 . So |𝐴𝑥 | = 1 is a claim about the entire trace space — for a proposal law 𝑃𝜃 , a claim about every
generation the model could emit. It cannot be read off a run. Gate C5 is therefore not finitely checkable as stated:
discharging it requires either an ExhaustionWitness over a declared finite enumeration of Γ𝑥 , or a declared property
of 𝑉 that fixes uniqueness independently of sampling. §6.1’s Run 1 recovers |𝐴𝑥 | = 1 only because its 𝑉 is an
independent recomputation accepting exactly one value — a property of that verifier, never stated as a requirement,
and not a property of the gate. Absent one of those two routes, C5 is a sampling claim wearing an unbounded quantifier,
and a green C5 is a DetectorAdequacy failure in disguise.

12.2 Replay
Replay is the independent rerun of the descent path:


                                         𝑥 → 𝛾 → 𝑎 → 𝑉 (𝑎) → 𝜏 (𝐷(𝑥, 𝑎)).

A replay certificate records the environment, parser, canonicalizer, verifier, inputs, outputs, hashes, and terminal status.
If replay cannot reproduce the terminal, authority fails.

12.3 Leakage and Provenance
Leakage-free evaluation requires more than runtime isolation. It also requires provenance discipline: hidden labels,
leaderboard tuning, private targets, contaminated examples, and rules learned from the test set must not enter the
authority packet.
Runtime leakage is easier to check than provenance leakage. This remains a hard boundary.
13. Non-Terminal Computation




                                                            14
Turing computation is a correct abstraction of formal symbolic procedure. The overclaim begins when syntactic halting
is promoted into evidential authority.
A Turing machine may halt with output 𝑜. That means it reached a halt state under the transition rules. It does not
mean 𝑜 is physically valid, semantically correct, resource-appropriate, externally verified, or authority-bearing.
Layered Authority Framework refines computation into:


                Computation𝐿𝑎𝑦𝑒𝑟𝑒𝑑𝐴𝑢𝑡ℎ𝑜𝑟𝑖𝑡𝑦𝐹 𝑟𝑎𝑚𝑒𝑤𝑜𝑟𝑘 (Process, Bound, Verifier, Evidence, Terminal).


Turing model                                                  Layered Authority Framework refinement
infinite tape idealization                                    finite carrier / declared resource envelope
transition rules                                              Kleisli process with typed refusals
halting state                                                 terminal evidence object
computable function                                           verified descent relation
general machine                                               representation transport, not autonomous authority
divergent execution                                           refusal / timeout / evidence-ceiling terminal



The durable claim is:


                                          Formal Computability ⇏ Authority.

halt_alone_not_authority states that evalHalt\true\none\none is nonAuthorityHalt. gates_without_witness_no
t_authority states that gates without a witness are checklistCertified. gates_and_witness_authority requires both
flags. These are equalities of HaltStatus. halted is a Bool, not a halting predicate, and HaltStatus.authority is not
Authority𝐷 . The Python checker is evaluate_halted_trace. This is not a theorem about Turing machines.
This is not a theorem about computability. It is a typing boundary: halting supplies a syntactic terminal, while authority
requires an evidence terminal in a declared packet. This does not diminish Turing. It prevents the illegal promotion of
symbol motion into evidence terminalization.
14. Counterfeit Descent
The main modern risk is not just that generative systems produce false text. It is that they imitate the signs of authority:
  • citations;
  • proof style;
  • JSON certificates;
  • audit logs;
  • chain-of-thought rationales;
  • institutional prose;
  • legal tone;
  • peer-review language;
  • benchmark tables;
  • “verified” badges.
residual_surface_counterfeit states that a halted flag, a positive residual flag, and a surface flag yield counterfeitRef
usal. zero_residual_no_gates yields nonAuthorityHalt. The Python checker is detect_counterfeit_descent. These are
equalities of CounterfeitStatus, not a theorem that surface signs never imply Authority𝐷 .
A counterfeit descent packet claims terminal authority while carrying missing, malformed, or inconsistent descent
evidence.
The basic contradiction is:


                                                            15
                                   ClaimedTerminal = Exact         ∧    Φ([𝛿𝐶 ]) > 0.

The packet claims exact authority, but replayed obstruction accounting shows nonzero residual. That is not a style
defect. It is a structural contradiction.
Conditionality hedge (v1.1). This detection test is conditional on the Layered Authority Framework v1.3 Known
Gate: the gauge Φ is declared, not proved, positive-definite on nonzero quotient classes. If Φ vanishes on some nonzero
residual class, a counterfeit packet carrying that residual passes the Φ-test undetected. The test is therefore sound for
refusal (a positive Φ reading is a real contradiction) but complete only under the declared separation hypothesis. The
hypothesis is tracked at its home (Layered Authority Framework v1.3, Open Check #1), not re-registered here.

14.1 Counterfeit Packet Asymmetry
Generative systems lower the cost of producing authority-looking artifacts faster than institutions can scale verifica-
tion. In the simplest no-prioritization backlog model, if generated authority-looking artifacts arrive at rate 𝑟𝐺 and real
verification clears them at rate 𝑟𝑉 , then whenever:


                                                       𝑟𝐺 > 𝑟𝑉 ,

the unresolved authority backlog grows. This is a pressure model, not a full queueing theorem.
This is an institutional verification-pressure problem. It cannot be solved by asking the same proposal systems to certify
themselves.

14.2 Defense Rule
                         No proposal process may serve as the terminal authority for its own
                          output unless the verifier and terminalizer are separately declared,
                                   replayable, and included in the explicit trust root.

The defense stack is:
1. external verifier;
2. replay record;
3. signed terminal status;
4. obstruction ledger;
5. leakage/provenance boundary;
6. typed refusal;
7. terminal consistency check.
8. Evaluator Sovereignty
Alignment is not model virtue. It is governed terminal evaluation.
A model may propose. It may be helpful. It may be powerful. It may route work, call tools, and generate candidate
certificates. But it may not own the terminal gate for the authority claim being judged.
Evaluator sovereignty means:


                         The evaluator and terminalizer must be declared outside the proposal
                                               authority being evaluated.

This does not require metaphysical certainty. It is an engineering reduction of trust surface. The claim is not:




                                                           16
   we solved truth absolutely.

The claim is:
   we moved trust from an opaque generative system over arbitrary outputs to a declared, inspectable, replayable finite predicate
   over a specific packet.

That reduction is valuable even though verifier soundness remains a load-bearing assumption.
The evaluator-sovereignty witness named self_owned_evaluator_boundary_witness is not in this deposit. Section 15
does not record that witness as a proved theorem.
16. Red-Team Boundary
This framework is conditional. It fails or loses usefulness under predictable conditions.
Falsifiability. This framework fails if a sound counterexample to gate minimality is exhibited — a gate 𝐶𝑖 whose
removal admits no counterfeit or failure mode (§6) — or if a verifier-independent route to transferable authority is
demonstrated: a proposal system whose un-terminalized outputs achieve the declared authority predicate on a packet
it does not own. Verifier unsoundness does not falsify the framework (it is the declared trust root, §0.1); it bounds it.

Attack                                      Severity                                   Status
Verifier unsoundness                        fatal                                      known load-bearing assumption
Parser insufficiency                        serious                                    coverage must be measured
Canonicalizer collapse                      serious                                    false uniqueness / false multiplicity
Hidden label leakage                        serious                                    runtime isolation easier than provenance
                                                                                       proof
Routing error                               moderate/serious                           first-class error term
Non-deterministic replay                    moderate                                   typed failure via environment mismatch
Boundary information loss                   serious                                    must be measured or refused
Benchmark overfitting                       serious                                    packet-local scores only
Evaluator mismatch                          moderate                                   authority is evaluator-relative
LLM-as-evaluator circularity                fatal                                      proposal cannot terminalize itself
Verifier regress                            philosophical/foundational                 trust surface reduction, not absolute truth
Practicality cost                           serious                                    certified partition may be small



The honest formulation is:


                            We do not eliminate the authority problem. We reduce it to visible
                                 finite descent and expose every place where descent can fail.

17. Engineering Protocol
A compliant runtime must log:
task_id
input_packet_hash
model_id / proposal_source
trace_hash
parser_id
canonicalizer_id
verifier_id
evaluator_version
candidate_answer
canonical_answer
fiber_size
replay_environment_hash




                                                               17
replay_trace_hash
leakage_status
provenance_status
residual_vector / obstruction summary
terminal_status
terminal_signature
failure_terminal_if_any

A minimal runtime flow is:
raw input
  -> input packet handler
  -> proposal engine
  -> parser
  -> canonicalizer
  -> verifier
  -> answer fiber checker
  -> replay logger
  -> leakage/provenance audit
  -> residual ledger
  -> terminalizer
  -> signed authority/refusal/lift certificate

Any skipped stage must either be justified by a declared equivalence certificate or produce a typed refusal. Silent
skipping is not allowed.
18. Residual-First Row Terminalization
For finite task distributions such as benchmark rows, the practical pattern is:
row
  -> family route
  -> parser
  -> deterministic solver / constrained proposer
  -> verifier
  -> answer fiber
  -> replay
  -> leakage audit
  -> terminal status

Each row must end in one of three classes:
 1. terminalized;
 2. residualized / lifted;
 3. fallback-handled without authority claim.
Nothing is trusted because it sounds right.
The finite terminalization system dominates an unmanaged global proposal model only under measured conditions:


                                                       𝜖𝑇 < 𝜖𝐺 ,

where 𝜖𝑇 and 𝜖𝐺 are measured error rates on the same task distribution, under the same scoring rule and deployment
constraints.
A poorly engineered terminalizer can lose to a strong raw model. The dominance theorem is conditional and empirical,
not guaranteed by doctrine.

18.1 Kaggle/Sweeper Evidence Reading
The Kaggle/Nemotron evidence review gives the paper a concrete LGGR warning. In the current evidence folder,
firewall and replay checks can be green for the local artifact spine while global deployability remains yellow or red


                                                           18
until the label-free submission, release paths, and policy gates also close.
The relevant evidence files read in this pass are:
  • omega_engine/products/omega_engine_kaggle/evidence/current_kaggle_situation_review.md
  • omega_engine/products/omega_engine_kaggle/evidence/kaggle_claim_to_test_matrix.md
  • omega_engine/products/omega_engine_kaggle/evidence/kaggle_mechanization_boundary.md
  • omega_engine/products/omega_engine_kaggle/evidence/yellow_to_green_lock_gate_report.md
  • omega_engine/products/omega_engine_kaggle/evidence/evidence_residual_authority_reconciliation.md
The local facts are valuable: forged certified metadata is rejected, residual and score lanes cannot teach or certify,
training export is separated, and replay/audit artifacts are checked. The global inference is narrower: those local
gates do not prove private/test-time deployability or full Rust/Lean/ENC authority. This is exactly the §4.3 theorem in
operational form. Local green certificates are admissible evidence only for the quotient they actually preserve.
19. Measured Intelligence and Soft Claims
Note: This paper does not address consciousness, personhood, or private experience. Public claims about such matters
require their own finite packets.
20. Non-Claims
This paper does not claim:
 1. all truth is finite;
 2. LLMs cannot be useful;
 3. LLMs cannot improve;
 4. self-critique is useless;
 5. benchmarks are meaningless;
 6. Turing computation is false;
 7. formal computation lacks value;
 8. proof-assistant results with declared kernels and replay contracts are solely proposals;
 9. authority is absolute semantic truth;
10. verifier soundness is automatic;
11. every domain has a clean verifier;
12. this framework fully solves AI safety.
The claim is narrower and harder to evade:


                             No generated output, formal trace, benchmark score, or halted
                          computation has authority without declared finite terminal descent.

21. Conclusion
LLMs propose. Programs compute. Agents route. Tools extend traces. Benchmarks score. Self-critiques generate.
Turing machines halt.
None of these facts alone creates authority.
Authority begins only when a claim descends through a declared finite packet and reaches an authority-bearing terminal
under an evaluator that is not owned by the proposal process being judged.


                                               A proposal is not authority.


                                                 A halt is not authority.


                         When authority signs can be forged, only replayable descent remains.


                                                           19
22. Finite Obstruction Calculus / Layered Authority Framework Compliance Note
Role: Layered Authority Framework companion / application paper. Consolidates four private drafts into one
publication-facing treatment of finite authority for LLM proposal systems and formal computation. It applies the
authority spine; it does not constitute it.
Degree: Packet-relative, finite. This paper operates at two declared layers: (i) the quotient/factorization layer — a
PrimitiveDifference object with a zero-relation ∼𝑃 and residual quotient 𝑄𝑃 (§4.3); and (ii) the Layered Author-
ity Framework terminal layer — packets, verifiers, terminalizers, typed refusals. It does not operate a cochain
complex. No 𝐶 𝑘 , no 𝑑𝑘 , and no 𝑑𝑘+1 ∘ 𝑑𝑘 = 0 certificate is declared or used anywhere, and none is claimed. The
LGGR result is a factorization/gluing obstruction through a residual quotient, not a coboundary obstruction; in
Finite Obstruction Calculus classification terms it is an ActiveClosureFailure shape — local sections exist, the global
section does not glue.
Consumes: the Finite Descent Verification authority object Authority𝑆 /Authority𝐷 and the IsAuth guard (§0); Lay-
ered Authority Framework v1.3 terminalization discipline, non-promotion rules, terminal taxonomy, and the Φ gauge
with its declared Known Gate (§14); the EPK (Papers 020/023/025); the PrimitiveDifference primitives (Lean); the
LLM-spine T1–T15 (PROVED‑PROSE, unmigrated — PL-027-2).
Produces: the consolidation and LLM/computation-facing exposition; the packet schema 𝐷 = (𝐾, 𝐸, 𝑉 , 𝜏 , Λ) (def-
inition); the C1–C8 gate stack (definition); the finite LGGR split, halt-status separation, counterfeit-status separation,
and class-increase identity in lean4/FiniteAuthority.lean; the §17 engineering protocol and Appendix B terminal
taxonomy. It does not produce the quotient-modulo generalization.
Does not produce: authority of any kind; semantic truth; a limitation theorem about Turing computability; a probability
adapter; a benchmark-transfer theorem; gate minimality (PL-027-1); a DetectorAdequacy certificate; an Exhaustion
Witness; a construction of IsAuth; any route from a gate conjunction to Authority𝐷 (§6, refused).
Authority status: This paper mints no authority. It is an authority-theory paper, not an authority source — the
distinction §2 draws between proposal and terminal applies to this paper as much as to its objects. Scoped per §0.2:
ContractAuthority and VerifierScopedAuthority are available only relative to a declared packet 𝐷 and a named verifier
𝑉 , and inherit every unsoundness of 𝑉 . SemanticAuthority is UNAVAILABLE — no semantic adapter is declared
at any degree of this paper. No theorem, gate vector, Lean witness, worked example, or conjunction of predicates
in this paper authorizes anything. Any authority-bearing use requires a separate Finite Descent Verification/Layered
Authority Framework descent packet, terminalizer, evidence ceiling, replay witness, DetectorAdequacy certificate,
and IsAuth guard (§0.3).
Declared imports: probability semantics (§6.1, §8, §18 — no adapter declared; see the import boundary below);
independence across retries (§6.1); a rate/backlog pressure reading (§14.1, already hedged as “not a full queueing
theorem”); Turing computation as the abstraction of formal symbol motion (§13, used as a boundary, never derived);
the Φ gauge’s positive-definiteness (§14, Layered Authority Framework v1.3 Known Gate — declared, not proved).
OracleNeeded / Q-gated items: none claimed. This paper makes no Hilbert-space, Born, phase, continuum, entan-
glement, physical-realization, or quantum claim; §4.2 explicitly fences the EPK against exactly those readings (“not
quantum mechanics, not a Born rule, not a physical path integral”). The 𝑒−𝜆𝐶−𝜇𝑅 weighting is a declared scalar
suppression, not a path integral.
Layered Authority Framework boundary: Finite Obstruction Calculus diagnoses and routes; it mints nothing. Finite
Descent Verification owns the Authority type, IsAuth, and descent-packet data. Layered Authority Framework owns
the governance capstone, terminalization discipline, and non-promotion rules. This paper owns none of the three —
it consolidates and applies them (§0, ownership split).
Mechanization status: D1, D5, D6, and the class-increase identity D16 are proved in lean4/FiniteAuthority.lean and
checked by the Python tests that call code/mod_finite_authority_core.py. A 2026-07-17 receipt for lake\build\Pap
erAF003 names files that are not in this archive. Those names are not proofs of this package. The coarsest refinement
sentence, the quotient-modulo generalization, evaluator sovereignty, and the EPK lift lemmas are not theorems here.
Remaining open obligations: PL-027-1 — per-gate minimality witness catalog (§6, OPEN). PL-027-2 — verify
and migrate the LLM-spine T1–T15 homes from encyclopedia/archived_research/ into the indexed canonical



                                                           20
encyclopedia with statuses (§0, §5). Further gaps opened by this compliance pass, not yet registered with global
ledger IDs: (a) the necessity direction Authority𝐷 ⇒ ⋀𝑖 𝐶𝑖 is a declared {[}POLICY\RULE{]}, not a theorem (§6); (b)
no DetectorAdequacy certificate for any gate (§0.3); (c) no ExhaustionWitness for gate C5 (§12.1); (d) no probability
adapter for §6.1/§8/§18; (e) SpecificationIdentity unsupplied — §9’s transport map 𝜒 remains an obligation, not an
object.
Formalization-status firewall. Any Lean or Python artifact cited here supports only the exact finite statement it
checks. It does not discharge continuum, physical-realization, or Layered Authority Framework authority obligations.
HaltStatus.authority and CounterfeitStatus.authority are enumeration constructors. They are not Authority𝐷 . This
Lean file has no IsAuth and no descent packet.
Import / Oracle boundary. Any use of Hilbert space, Born uniqueness, phase, continuum, probability semantics,
dynamics, physical interpretation, tensor composition, or empirical realization is an imported representation structure
unless explicitly constructed at this paper’s declared degree. Imported structures are not finite cochain operations and
do not produce authority. This paper’s live imports are probability semantics and retry independence (§6.1, §8,
§18) and the Φ separation hypothesis (§14). A later probabilistic adapter may read this paper’s unit-sum acceptance
profiles as probability distributions; this paper does not supply that adapter, and none of its structural conclusions
depends on one.
References
 • Necula, G. C. (1997). Proof-Carrying Code. POPL.
 • DeMillo, R. A., Lipton, R. J., & Perlis, A. J. (1979). Social Processes and Proofs of Theorems and Programs.
   CACM.
 • Zheng et al. (2023). Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena. NeurIPS Datasets & Bench-
   marks.
 • Huang et al. (2024). Large Language Models Cannot Self-Correct Reasoning Yet. ICLR.
 • Internal: Layered Authority Framework v1.3 preprint, Layered Authority Framework math spine, Papers 020, 023,
   024, 025, 026.
Appendix A — Source Consolidation Notes
This paper consolidates four overlapping source drafts:
1. 021_Finite_Authority_Reasoning_Theory.md
2. 022_A\Theory\of\Finite\Authority\of\Large\Language\Models.md
3. 003_Layered\Authority\Framework_and_the_Authority_Boundary_of_Formal_Computation.md
4. 005_Finite_Authority_Reasoning_Theory.md
Numbering-bridge note (v1.1). The four source-draft titles above are pre-renumber draft names. In the current
repository numbering, papers 003, 005, 021, and 022 are unrelated works (see published/number_crosswalk_20260
609.md); the drafts listed here were absorbed into this paper and do not exist as separate published papers.
The Layered Authority Framework documents are imported as controlling references (paths current as of v1.1; the
paper was drafted against Layered Authority Framework v1.2):
1. 999_Layered\Authority\Framework/v1.3_preprint.md (controlling preprint; contains the Layered Authority
   Framework theorem ledger tables — there is no separate theorem_ledger.md in 999_Layered\Authority\Framew
   ork/)
2. 999_Layered\Authority\Framework/math_spine.md
3. omega_engine/research/encyclopedia/archived_research/encyclopedia_anomalon/ files 08–37 (LLM-spine
   T1–T15 companion theorem files; Status:\PROVED‑PROSE at home). Path corrected this pass: earlier revisions
   cited research/archive/encyclopedia_anomalon/, which does not exist in the repository. The files do exist, at the
   path above. Migration into the indexed canonical encyclopedia remains PL-027-2.
Material intentionally not duplicated here:
 • Layered Authority Framework soundness axioms A0–A7 in full;
 • Layered Authority Framework role tower proof ledger in full;
 • full fifteen-theorem proof files;


                                                          21
 • long red-team monograph;
 • full engineering protocol;
 • detailed Kaggle/Nemotron execution logs;
 • full qualia/consciousness packet discussion.
Those belong in companion files or Foundational Research Archive entries.
Appendix B — Minimal Failure Terminals

Failure terminal                                             Meaning
NoRepresentation                                             input or claim has no declared carrier
ParserInsufficient                                           parser cannot extract required structure
CanonicalizerFailure                                         canonical form missing or inconsistent
VerifierRejected                                             verifier rejects candidate
VerifierFailure                                              verifier crashes or cannot decide
AmbiguousAnswerFiber                                         more than one accepted canonical answer
ReplayHashMismatch                                           replay does not reproduce terminal
EnvironmentMismatch                                          replay environment changed
LeakageDetected                                              hidden/prohibited information entered
ProvenanceUnknown                                            ruleset or example source cannot be trusted
BoundaryInsufficient                                         handoff loses evaluator-relevant information
TerminalMismatch                                             claimed terminal disagrees with replayed state
CounterfeitPacket                                            authority-looking packet lacks valid descent evidence
NonAuthorityTerminal                                         packet terminalizes, but not as authority
BudgetUnknown                                                finite budget exhausted before authority/refusal
LiftRequired                                                 current packet cannot decide without declared lift



Appendix C — Single-Paper Kernel


                        Formal systems, LLMs, and agents produce traces.
                        Traces are proposals until terminalized.
                        Terminalization requires declared finite descent.
                        No proposal process may serve as the terminal authority for its own
                         output unless the verifier and terminalizer are separately declared,
                                 replayable, and included in the explicit trust root.
                        Authority signs are now forgeable.
                        Therefore authority must be replayable, typed, and packet-bound.

Appendix D — Claim-Type Ledger
Claim types per paper_hygiene_standard.md Part B. This is a consolidation/companion paper: it imports its formal
objects and theorems; the standalone companion ledger lives in this paper’s directory (003_finite_authority_claim_led
ger.md).




                                                         22
#     Claim (location)                            Type
D1    Authority object, kernel chain, descent    {[}DEFINITION{]} — imported. Finite
      packet 𝐷 = (𝐾, 𝐸, 𝑉 , 𝜏 , Λ) (§0, §3)      Descent Verification owns the Authority
                                                 type and IsAuth; Layered Authority
                                                 Framework owns
                                                 terminalization/non-promotion discipline.
                                                 This paper owns neither (attribution
                                                 corrected this pass)
D2                                               {[}NEGATIVE\BOUNDARY{]} — the cited
      𝑃𝜃 (𝛾 ∣ 𝑥) > 0 ⇏ Authority𝐷 (𝑥, 𝑎)         homes are prose outside this deposit. H1
      (§2.1) and the claims of §7, §8            and H2 are not discharged here
D3    Halt-status separation (§2.2, §13)         {[}PROVED{]} + {[}SCOPE\FENCE{]} —
                                                 halt_alone_not_authority,
                                                 gates_without_witness_not_authority,
                                                 gates_and_witness_authority. Equalities
                                                 of HaltStatus. Not a theorem about
                                                 Turing machines, and not Authority𝐷
              𝜆,𝜇
D4    EPK 𝑍𝜃 (§4)                                {[}DEFINITION{]} — imported (Papers
                                                 020/025); explicitly not an authority
                                                 source (§4.2)
D5    Finite LGGR split (§4.3, §11)              {[}PROVED{]} — lggr_has_global_split,
                                                 two_point_lggr, three_point_not_lggr.
                                                 The quotient-modulo names are not in
                                                 this deposit
D6                                               {[}DEFINITION{]} — definitional, as §6
      CertifiedAuthority𝐷 ⟺ ⋀ 𝐶𝑖 (§6)            states. The external
                                                 certified_iff_all_gates_true name is not in
                                                 this deposit.
                                                 CertifiedAuthority𝐷 ⇒ Authority𝐷 is
                                                 refused (§6); Authority𝐷 ⇒ ⋀ 𝐶𝑖 is a
                                                 {[}POLICY\RULE{]}, not a theorem
D7    Gate minimality — removing any 𝐶𝑖          OPEN — asserted with named failure
      admits a known counterfeit/failure mode terminals but no per-gate witness catalog
      (§6)                                       in this paper; obligation PL-027-1
D8    Worked example (§6.1)                      {[}WORKED\EXAMPLE{]}
D9    Benchmark transfer schema 𝜒,               {[}POLICY\RULE{]} — states what a
      𝑠𝑇 ≥ 𝑠𝐵 − 𝛿(𝜒) (§9)                        transfer claim must supply; not a transfer
                                                 theorem. The SpecificationIdentity this
                                                 would require is unsupplied (§0.3)
D10                                              {[}DEFINITION{]} + the finite split in D5
      Δ𝐸 gluing defect; local green / global red + inherited Paper 020/023 cases. Those
      (§11)                                      inherited cases are not re-proved here
D11   Counterfeit-status separation (§14)        {[}PROVED{]} + {[}SCOPE\FENCE{]} —
                                                 residual_surface_counterfeit,
                                                 zero_residual_no_gates. Equalities of
                                                 CounterfeitStatus, not Authority𝐷
D12   Counterfeit contradiction test             {[}DEFINITION{]} (the typed
      ClaimedTerminal = Exact ∧ Φ([𝛿𝐶 ]) > contradiction). Detection-completeness is
      0 (§14)                                    {[}NEGATIVE\BOUNDARY{]}: the Φ
                                                 separation is an open gate, not a check in
                                                 this deposit
D13   Evaluator sovereignty witness (§15)        {[}NEGATIVE\BOUNDARY{]} —
                                                 self_owned_evaluator_boundary_witness
                                                 is not in this deposit
D14                                              {[}INTERPRETIVE{]} — elementary rate
      𝑟𝐺 > 𝑟𝑉 ⇒ backlog grows (§14.1)            argument; no queueing model is claimed


                         23
#                                             Claim (location)                           Type
D15                                           Dominance 𝜖𝑇 < 𝜖𝐺 (§18)                    {[}NEGATIVE\BOUNDARY{]} — the cited
                                                                                         home is prose outside this deposit. Finite
                                                                                         family cover is a modelling assumption,
                                                                                         not a theorem here
D16                                           Kaggle/sweeper evidence reading (§18.1)    {[}INTERPRETIVE{]} — a reading of
                                                                                         evidence files, not a result. Local
                                                                                         firewall/replay checks do not imply
                                                                                         global deployability
D17                                           Non-claims (§19, §20)                      {[}SCOPE\FENCE{]}



Appendix E — External Lean4 Design Inventory & Scope Fence
    SCOPE FENCE — External names are not proofs of this deposit. The table below lists developmental names from omega_
    engine/lean4/PaperAF003. Those files are not in this package. The proved statements of this deposit are in lean4/FiniteAuth
    ority.lean, and the Python checks call code/mod_finite_authority_core.py.


Theme                                         Name cited from outside this deposit       Status
local dashboard factorization                 local_dashboard_factor_iff                 {[}NEGATIVE\BOUNDARY{]} — file
                                                                                         absent
paired local/global factorization criterion   joint_dashboard_factor_iff                 {[}NEGATIVE\BOUNDARY{]} — file
                                                                                         absent
ordinary LGGR names                           lggr_nonpromotion,                         {[}NEGATIVE\BOUNDARY{]} — file
                                              lggr_witness_and_obstruction               absent. The finite split proved here is
                                                                                         lggr_has_global_split
quotient-modulo LGGR                          joint_dashboard_mod_requires_global_co {[}NEGATIVE\BOUNDARY{]} — file
                                              ngruence, lggr_mod_nonpromotion            absent
minimal finite LGGR witness                   minimal_lggr_witness                       {[}NEGATIVE\BOUNDARY{]} — file
                                                                                         absent
finite gate stack                             certified_iff_all_gates_true, missing-gate {[}NEGATIVE\BOUNDARY{]} — file
                                              refusal lemmas                             absent. Not the §6 C1–C8 stack
halted-computation name                       halting_does_not_imply_authority           {[}NEGATIVE\BOUNDARY{]} — file
                                                                                         absent. The finite statement proved here
                                                                                         is halt_alone_not_authority
counterfeit-surface name                      surface_signs_do_not_imply_terminalize {[}NEGATIVE\BOUNDARY{]} — file
                                              d_authority                                absent. The finite statement proved here
                                                                                         is residual_surface_counterfeit
evaluator sovereignty                         self_owned_evaluator_boundary_witness {[}NEGATIVE\BOUNDARY{]} — file
                                                                                         absent
EPK lift-candidate requirements               licensed_epk_lift_requires_all_fields,     {[}NEGATIVE\BOUNDARY{]} — file
                                              carrier_change_alone_refuses_epk_lift      absent



A 2026-07-17 note that lake\build\PaperAF003 passed is not re-checked here, because those sources are not in this
deposit.
Verification command:
py -3.12 verify_deposit.py --test code/tests/test_finite_authority.py --lean

Revision Notes
Version Note: v1 Pre-Print (June 2026).** Initial public pre-print after consolidation and release-hygiene review. Con-
solidates earlier private drafts on finite authority, LLM proposal systems, evaluated path kernels, boundary sufficiency,
counterfeit descent, and the authority boundary of formal computation. External Lean names from that draft are not files
in this deposit. The Lean in this deposit is lean4/FiniteAuthority.lean. No generated trace, formal halt, benchmark


                                                                 24
score, self-critique, tool call, or agent-local validation is claimed to carry authority without declared finite terminal
descent.
Claim-ID body index (packaging)

ID                                                           Home
A1                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
A2                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
A3                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
A4                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
B1                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
B1a                                                          sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
B2                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
B3                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
B4                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
C1                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
C1a                                                          sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
C2                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
C3                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D1                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D2                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D3                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D3a                                                          sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D3b                                                          sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D3c                                                          sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D4                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D5                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D6                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D7                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md
D8                                                           sibling 003_finite_authority_and_non_terminal_computation_cl
                                                             aim_ledger.md



                                                           25
ID                                 Home
D9                                 sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
D10                                sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
D11                                sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
D12                                sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
D13                                sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
D14                                sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
D15                                sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
Theme                              sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md
Layered\Authority\Framework‑T15    sibling 003_finite_authority_and_non_terminal_computation_cl
                                   aim_ledger.md




                                  26

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/render_receipt.json`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/docs/render_receipt.json`
- sha256: `04b58559168fb7b8107f8d6a226466cb8fce5615956afd0192de29513492a323`
- words: 5

```json
{"artifacts":{"finite_authority_and_non_terminal_computation_monograph.md":"a7af57ec39e56b87c1a9c4a8b4a44d52219931055bb0874c67947e92d6c9bd2b","finite_authority_and_non_terminal_computation_monograph.pdf":"1f63680c506d36c982c25cd5b291ff39044f15aee6ed3601058f5356d6f1480c","finite_authority_and_non_terminal_computation_monograph.tex":"318269f983e63ba8210b68a6b1dba24caa57b4727c0eba2709fee3898e1ce4ea","finite_authority_and_non_terminal_computation_monograph.txt":"2906a93718c22c20858a3ce8216bae0888810ee890ba845c4942bef31bf5c153"},"builder_sha256":"d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f","formula_occurrences":272,"manuscript_sha256":"a7af57ec39e56b87c1a9c4a8b4a44d52219931055bb0874c67947e92d6c9bd2b","mathematical_truth":"not_assessed","md_tex_math":"ordered_structural_match","md_txt_math":"ordered_structural_match","missing_glyphs":0,"overfull_hboxes":0,"pandoc":"pandoc 3.7.0.2","paper_id":"44da2d7a-9f04-4abc-b183-3491a0745fd7","pdf":"fresh_compilation_bound_to_bytes","pdf_symbolic_equivalence":"not_established","preamble_sha256":"6a84cb5c9b615b71fbb657a6abdffe030db34bafeef389460560351282e7794d","registry_sha256":"44d211c9f260f754422ce474dc182a675a88ba3d1feb2a8c3e115e1bca244482","schema":"omega.render.v1","source_date_epoch":1792713600,"spine_sha256":"2e2ddab64ca0b6d487cab39e09658aec7b563c8648ae189ac4c3994c11a84bcd","xelatex":"MiKTeX-XeTeX 4.16 (MiKTeX 25.12)"}

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/axiom_report.txt`
- sha256: `18a5afc49d18d5a6466c299c74b9efd5e1c21e9b621d9d976919b064c75f8445`
- words: 182

```text
'FiniteAuthority.allB_false' depends on axioms: [propext]
'FiniteAuthority.allB_mem' depends on axioms: [propext]
'FiniteAuthority.mem_rangePairs' depends on axioms: [propext, Quot.sound]
'FiniteAuthority.beq_false_ne' depends on axioms: [propext]
'FiniteAuthority.beq_true_eq' does not depend on any axioms
'FiniteAuthority.lggr_has_global_split' depends on axioms: [propext, Quot.sound]
'FiniteAuthority.two_point_lggr' does not depend on any axioms
'FiniteAuthority.two_point_has_split' does not depend on any axioms
'FiniteAuthority.three_point_not_lggr' does not depend on any axioms
'FiniteAuthority.distinct_pos' depends on axioms: [propext, Quot.sound]
'FiniteAuthority.sum_sub_one' depends on axioms: [propext, Quot.sound]
'FiniteAuthority.increase_formula' depends on axioms: [propext, Quot.sound]
'FiniteAuthority.demo_fibers_nonempty' does not depend on any axioms
'FiniteAuthority.demo_increase' does not depend on any axioms
'FiniteAuthority.demo_refined' does not depend on any axioms
'FiniteAuthority.demo_formula' depends on axioms: [propext, Quot.sound]
'FiniteAuthority.demo_split_verdicts' depends on axioms: [propext]
'FiniteAuthority.halt_alone_not_authority' does not depend on any axioms
'FiniteAuthority.gates_without_witness_not_authority' does not depend on any axioms
'FiniteAuthority.gates_and_witness_authority' does not depend on any axioms
'FiniteAuthority.witness_mismatch_refuses' does not depend on any axioms
'FiniteAuthority.unhalted_is_proposal' does not depend on any axioms
'FiniteAuthority.residual_surface_counterfeit' does not depend on any axioms
'FiniteAuthority.residual_plain_refuses' does not depend on any axioms
'FiniteAuthority.zero_residual_no_gates' does not depend on any axioms
'FiniteAuthority.zero_residual_gates_checklist' does not depend on any axioms
'FiniteAuthority.zero_residual_witness_authority' does not depend on any axioms
'FiniteAuthority.unhalted_counterfeit_is_proposal' does not depend on any axioms

```

## `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/lean4/lake-manifest.json`
- sha256: `ecd70424df3fc80468a9e8af89333402b19274cc395b2f47e55296e81314e2f7`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "finite_authority",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```
