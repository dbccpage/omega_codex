# Grok Master Integration Prompt: `ana_001` Everettian QM, Finite QM WDP, and Double-Slit into `010_theory_of_finite_quantum_mechanics`

**AuthorityEffect:** None.  
**Target Package:** [`atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/`](010_theory_of_finite_quantum_mechanics/README.md) (Edition `1.1.0` -> next consolidated revision)  
**Source Experiment Packages:**
1. [`experiments/ana_001_to_everettian_qm/`](../../../experiments/ana_001_to_everettian_qm/README.md) (`30` non-cache files)
2. [`experiments/ana_001_to_finite_qm_wdp/`](../../../experiments/ana_001_to_finite_qm_wdp/paper.md) (`9` non-cache files)
3. [`experiments/ana_001_to_double_slit/`](../../../experiments/ana_001_to_double_slit/paper.md) (`12` non-cache files)

**Literature & Memory Audit Basis:** Live read-only inspection of `apps/codex_search` (`omega_library` PG vector/FTS database: `11,493` works, `547,378` spans, `BAAI/bge-small-en-v1.5`; `omega_memory` snapshot `27fd981d06bc7ea03b2a2c638846dbaf33e18a87`; `codex_studio`).

---

## Copy-Pasteable Master Prompt for Grok

````markdown
# TASK: Complete, Standalone Integration of `ana_001_to_everettian_qm`, `ana_001_to_finite_qm_wdp`, and `ana_001_to_double_slit` into `010_theory_of_finite_quantum_mechanics`

You are integrating ALL mathematical derivations, formal proofs, countermodels, referee-remediated arguments, audit findings, exact Python controls, Rust tests, and pedagogical/provenance notes from three experiment directories into the canonical deposit monograph [`atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/`](atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/README.md):

1. `experiments/ana_001_to_everettian_qm/` (`30` non-cache files)
2. `experiments/ana_001_to_finite_qm_wdp/` (`9` non-cache files)
3. `experiments/ana_001_to_double_slit/` (`12` non-cache files)

Currently (Edition `1.1.0`), `010_theory_of_finite_quantum_mechanics` (`010_`) absorbs only a thin summary (`paper.md` §5.3/§9.5, `TFQM-54`, `TFQM-63`, `TFQM-65`, `TFQM-67`, the 39-line `docs/sources/u0_to_everettian_qm.md`, and the 79-line `docs/sources/u0_to_finite_qm_wdp.md`) while STILL pointing outward into `experiments/ana_001_*` for Python code (`stages.py`, `test_everettian_derivation.py`, `check_everett.py`, `check_conjugate_measure.py`, `test_measurement_boundaries.py`, `check_math.py`) and omitting the deep Deutsch–Wallace algebraic classification, Lamperti isometry separation, Sakana referee remediation, DeepSeek draft/GenesisDerivation equivocation audits, full double-slit literature & `QM_094` (`DS-QM094`) downgrade, and standalone Lean 4.35.0 / Rust / Python self-containment.

Your job is to make `010_theory_of_finite_quantum_mechanics` **complete, source-first, internally self-contained for standalone release**, Lean/Rust/Python verified, and cross-linked to live repository proofs and literature in `omega_library` and `omega_memory`.

---

## 1. Constitutional Governance, Claim Mode & Protection Fences

### 1.1 `Terms` Discipline (Decided 2026-11-17)
- Every result holds **only on `Terms`**: use `Terms`, `holds_on`, `supplies_terms`, and `Receipt`.
- NEVER use `"admission"`, `"presupposition"`, `"known condition"`, `"first principles"`, `"transcendental"`, or certainty-claiming phrasing in new prose. Keep existing code/DAG identifiers that historically say `admission` untouched unless editing a dedicated rename PR.
- Prefix all governance/meta notes with `AuthorityEffect: None.` Structural coherence NEVER mints physical or ontological authority (`FQ-FIREWALL`: `StructureDerived(F, c) ⊬ IsAuth(t)`, `W ∉ args(Pred)`).

### 1.2 Claim Hygiene & Evidence Tags
- Tag every claim accurately using ONLY the observed scope:
  - `Derived [Lean 4]` (cite exact `.lean` module and declaration, core Init-only axioms),
  - `Derived [prose]` (explicit conditional hypotheses cited),
  - `Witnessed [Rust]` or `Witnessed [Python]` (exact finite inputs/domains stated; never extrapolate a finite check to a general theorem),
  - `Supplied` (named external input/`Terms`),
  - `Refuted` (named countermodel or audit refutation),
  - `Open` (unpaid debt retained explicitly).
- FORBIDDEN HYPE WORDS (enforced both by `code/tests/test_finite_qm_package.py::BANNED_HYPE_WORDS` and prose review — zero occurrences in prose across `paper.md`, `paper_claim_ledger.md`, `README.md`, `docs/*.md`, `docs/sources/*.md`):
  `"proves"`, `"guarantees"`, `"mathematically verifies"`, `"fundamentally"`, `"true intelligence"`, `"impossible"`, `"universal"`, `"flawless"`, `"perfectly"`, `"clearly"`, `"obviously"`, `"simply"`, `"merely"`, `"weaponized"`.
  *(Watch `"universal"` carefully: even when discussing `"universal wave function"` or `"universal QC"`, phrase as `"global wave function"`, `"unitary state of system + environment + observer"`, `"world-level"`, or `"general"` in unquoted prose!)*

### 1.3 Standalone Package & Safety Fences
1. **Self-Contained Release Envelope (`verify_deposit.py` + `scripts/build_deposit_zip.py`):**
   - `010_` is verified both in-monorepo and as a standalone extracted `SHA256SUMS`-pinned ZIP (`pyproject.toml` has `dependencies = []`).
   - Internalize all mathematical Python code needed by `TFQM-63` and new `TFQM-68+` claims inside `010_/code/python/` using **pure Python 3.12 standard library only** (`int`, `fractions.Fraction`, exact quadratic/Gaussian carriers `QSqrt2`, `QSqrt5`, `GaussianRational`).
   - Do **NOT** import `experiments.*`, `finite_qm.*` external unmounted layouts, `numpy` (quarantine or replace with exact `Fraction` arithmetic), `unittest.mock` / `MagicMock` (banned in `010_` tests), `float` for exact claims, or `assert` statements in runtime library modules (use typed `ValueError`/`TypeError` refusals with boolean-subclass guards `isinstance(x, bool)`).
   - Remove runtime dependencies on external `experiments/ana_001_to_dynamics/code/dynamics_derivation` by porting only the minimal pure-stdlib primitives (`U0Comparison`, `GaussianRational`, `QuarterTurnStructure`, `SignedCompletion`, `TermsRecord`) cleanly inside `010_/code/python/` (matching `u0_comparison.py` and `observer_pairing_and_j.py`), keeping `experiments/ana_001_to_dynamics/` **strictly read-only**.
2. **File & Path Discipline (`verify_deposit.py` & `paper_preflight.py`):**
   - Relative paths inside `010_` MUST stay `<= 250` characters (`MAX_RELATIVE_PATH_LENGTH = 250`) and have zero Win32 case collisions.
   - Zero absolute host paths (`C:\...`, `/home/...`) anywhere in committed files.
   - Do NOT put forbidden tool/agent names (`Omega Engine`, `.agents`, `.codex`, `.grok`, `.claude`, `omega_engine` raw links) in `paper.md` (Gate G6/G7 of `apps/codex_papers/use_cases/paper_iteration/paper_preflight.py`).
   - Never delete files from `experiments/` (`AGENTS.md`: no unrequested file deletions or cleanup sweeps). Only update archival cross-reference notices in the three `experiments/ana_001_*` `README.md` / `paper_change_log.md` files AFTER all `010_` verification checks pass cleanly.
3. **1-to-1 Claim Bijection (`code/tests/test_finite_qm_package.py`):**
   - Preserve existing `TFQM-01`..`TFQM-67` IDs without renumbering.
   - Every new claim ID `TFQM-68`..`TFQM-N` MUST match 1-to-1 across:
     - `[TFQM-NN]` anchors in `paper.md`,
     - `` | `TFQM-NN` | `` rows in `paper_claim_ledger.md` Part 1,
     - `- id: "TFQM-NN"` entries in `docs/claim_code_map.yaml`.
   - Update the hardcoded `67` count assertions in `code/tests/test_finite_qm_package.py` (lines 141, 143, 145, 149) to `N`.

---

## 2. Exact Source Inventory & Gap Audit (What You Must Absorb)

Every file below was verified on disk. Account for every single one explicitly:

### A. `experiments/ana_001_to_everettian_qm/` (30 non-cache files)
| File(s) | Key Content Missing or Only Shallowly Summarized in `010_` v1.1.0 | Target Disposition in `010_` |
|---|---|---|
| `README.md`, `ana_001_to_everettian_qm.md`, `paper.md` (`EVE-00`–`EVE-07`), `paper_claim_ledger.md`, `paper_change_log.md` | Full 7-stage narrative `EVE-00`–`EVE-07` (`S0`–`S5`), strict separation of mathematical relative-state structure from world ontology (`W ∉ args(Pred)`). | Fully integrate into `docs/sources/u0_to_everettian_qm.md`, `paper.md` §5.3/§5.4, `paper_claim_ledger.md` (`TFQM-63` + `TFQM-68+`). |
| `everett_from_weights_math_only.md` | Eqs `(0.1)`–`(5.6)`, `(E1)`–`(E3)`: **Lamperti (1958) / Li–So (1994) $\ell^q$ linear isometries (`EW(1.6)`)** (only $q=2$ permits non-permutation isometric mixing with interference), Holevo (1973), Wallace (2012), Carroll–Singh (2021), JSV (1995), Englert (1996), plus the **20+ Lean declaration evidence table** (`PhaseFiber`, `QuotientFiber`, `Superposition`, `InterferenceDeficit`, `InterferenceNonDescent`, `PhaseBlindFiber`, `ReportFiberDescent`, `FrontierDistinguishability`, `BornRedundancy`, `RationalSector`, `FiniteQFTAndGravity`, `GleasonTheorem`). | Add dedicated §3.2/§4.1/§5.3 integration + full Lean declaration table in `docs/sources/u0_to_everettian_qm.md` & `docs/lean_claim_map.md` (separating `010_/lean4/finite_qm_core/` local standalone kernel vs repo `fm/lean/` imports). |
| `referee_report_2026-11-02.md` (Sakana `run_u-ultra-v2`) & `refuting_everett_assessment.md` & `where_to_contest_multiverse_realism.md` | **Conditional Lemma 0** + observer-selection kernels $p(o \mid \Psi, \mathrm{data})$; **Route B2 Deutsch–Wallace field-dependent algebraic classification over conjugation-closed $K \subseteq \mathbb{C}$ without continuity** (Witt extension + rational fine-graining forces Born on $\mathbb{Q}$ and $\mathbb{Q}(i)$; order squeeze forces Born on real-closed fields; **$\mathbb{Q}(\sqrt{2})$ Galois conjugate $\sigma(\sqrt{2}) = -\sqrt{2}$ yields non-Born counterexample $a = (-3 - 8\sqrt{2})/17$, $\sigma(a^2) = 137/289 - (48/289)\sqrt{2} \in [0, 1]$**, pinpointing branching indifference / measurement neutrality + embedding choice as load-bearing rather than continuity); Godsil–Zaks, Meyer, Kent, Clifton–Kent, Havlíček, Pitowsky, CFMR; **Route A** (CSL Itô term + Bassi 2013 scaling, Diósi–Penrose $R_0 \gtrsim 0.54\text{ Å}$ Donadi 2021, Fein 2019 ~25 kDa, Oppenheim PRX 2023 postquantum classical gravity, Frauchiger–Renner vs Bong et al. 2020 Local Friendliness vs non-equilibrium Bohm); **Route B1** (exact vs emergent branches, Dowker–Kent 1996, Cotler–Penington–Ranard 2019 quantum mereology, Schwindt 2012); **Route B3 & C** (St. Petersburg decision bounds, personal identity, **Steane 2003 vs Deutsch $10^{500}$**, **`QM_091` Appendix A** begging-the-question audit). | **Core new material!** Add subsection in `paper.md` (§4.2/§5.4), formalize $\mathbb{Q}(\sqrt{2})$ DW countermodel in `010_/lean4/finite_qm_core/` + `010_/code/rust/finite_qm/`, document all Routes A/B1/B2/B3/C & five contestation loci in `docs/sources/u0_to_everettian_qm.md` & `TFQM-68+`. |
| `everett_draft_audit.md` | Critical audits of DeepSeek Drafts 1–3: **Stueckelberg (1960) & Renou et al. (2021)** refuting invalid "double-slit forces $\mathbb{C}$" claims; CCR trace obstruction; Stone group-law/continuity; CSL Itô + Bassi 2013; WDP `CH00`–`CH22` lookup; `lean4/Imported/GenesisDerivation/Derivation/{PrimDiff,PrimitiveCore,Apartness,Pigeonhole,Basic,Inertia}.lean` (24 decls); **refutation of `"transcendental internal-observer"` equivocation**; `qm_020`, `qm_060`, `qm_122`. | Integrate audit verdicts and equivocation firewall into `docs/sources/u0_to_everettian_qm.md`, `paper.md` §5.3–§5.4, and §9.2/§9.3. |
| `marbles_to_everett.md`, `threads_many_worlds.md` | Exact discrete marble-to-relative-state explanatory ladder and public discussion claim boundaries. | Synthesize pedagogical boundary notes in `docs/sources/u0_to_everettian_qm.md`. |
| `review.md`, `response.md`, `review_2026-11-02.md` | PR #497 / #506 review findings, factual fixes, and author responses. | Record closed audit items in `paper_change_log.md` and `docs/sources/u0_to_everettian_qm.md` (zero regression). |
| `code/everettian_derivation/{__init__.py, stages.py, exact_fields.py, cross_references.py}`, `code/tests/test_everettian_derivation.py`, `check_everett.py`, `check_conjugate_measure.py`, `test_measurement_boundaries.py` | **Important defects in current source scripts:** `stages.py` and `exact_fields.py` `sys.path.insert` `../ana_001_to_dynamics/code`, `exact_fields.py`/`stages.py` mix exact `Fraction`/`QSqrt2`/`QSqrt5` with NumPy floating-point checks. `test_measurement_boundaries.py` is already partially mirrored in `code/rust/tests/tfqm_everett/measurement.rs` (6 Rust tests). | Port & refactor into **pure-stdlib exact modules** under `010_/code/python/` (zero `sys.path` hacks, zero `numpy`, exact `QSqrt2`/`QSqrt5`/`GaussianRational`/`Fraction`) + pytest tests under `010_/code/tests/`, registered in `code/deposit_paths.py`. |
| `count_many_worlds.py`, `count_threads_safe.py`, `test_post_counters.py`, `render.py`, `pictures.png`, `two_sheets.pdf` | Social thread-counting scripts (`test_post_counters.py` uses `unittest.mock.patch`) and LaTeX cheat-sheet renderer. | **Exclude** mock-using post counters and social scripts from `010_` runtime/test suite; document them as out-of-deposit auxiliary scripts in `docs/sources/u0_to_everettian_qm.md` provenance table. |

### B. `experiments/ana_001_to_double_slit/` (12 non-cache files)
| File(s) | Key Content Missing in `010_` v1.1.0 | Target Disposition in `010_` |
|---|---|---|
| `ana_001_to_double_slit.md`, `paper.md` (`DS-01`–`DS-07`), `paper_claim_ledger.md`, `paper_change_log.md` | Complete standalone `DS-01`–`DS-07` chain (phase-blindness, overlap-weighted interference, $V^2+D^2=1$, rational dilation, three non-establishments). Currently only compressed into 2 lines inside `u0_to_everettian_qm.md`. | Create dedicated `docs/sources/u0_to_double_slit.md` + dedicated subsection in `paper.md` (§5.3/§5.4) + `TFQM-68+` ledger rows. |
| `double_slit_measurement_and_interpretation.md` | Generalized unequal-prior complementarity $V = 2\sqrt{w_1 w_2}|\gamma|$, $D = \sqrt{1 - 4 w_1 w_2 |\gamma|^2}$, $V^2+D^2=1$ (pure markers) and $\le 1$ (mixed detectors); $(9/10, 1/10)$ witness $V=3/5$; **Jaeger–Shimony–Vaidman (1995) & Englert (1996)**; **Scully–Englert–Walther (1991) vs Storey–Tan–Collett–Walls (1994)** (entanglement without large momentum kicks vs momentum-transfer debate); **Kim et al. (2000) delayed-choice quantum eraser** (`P(k\|E_+)+P(k\|E_-)=2f_U(w)_k`, no retrocausality); strict non-establishments `DS-05` (consciousness), `DS-06` (simulation), `DS-07` (many worlds). | Integrate full mathematical proof & literature synthesis into `paper.md`, `docs/sources/u0_to_double_slit.md`, `docs/references.md`, and new Lean 4 / Rust / Python witnesses. |
| `double_slit_research_receipt.md` | **Crucial Claim Hygiene Audit:** `QM_094` (`DS-QM094`) status downgrade (separating what finite relative states show from ontological/interpretive overclaims) and the explicit **`QM_091` retagging obligation**. | Record explicitly in `paper_claim_ledger.md`, `docs/sources/u0_to_double_slit.md`, and §9.3 open/reconciliation table! |
| `check_math.py`, `count_replies.py`, `threads_replies.md` | `check_math.py` verifies exact double-slit ratios, rational dilation $U = I_2 \oplus \frac{1}{5}\begin{psmallmatrix}3 & -4 \\ 4 & 3\end{psmallmatrix}$, 3-step dephasing $1/2 \to 3/10 \to 9/50 \to 27/250$, eraser marginals. | Internalize exact `check_math.py` checks into `010_/code/python/double_slit_complementarity_control.py` + `010_/code/tests/`. Keep `count_replies.py` / `threads_replies.md` documented out-of-deposit. |

### C. `experiments/ana_001_to_finite_qm_wdp/` (9 non-cache files)
| File(s) | Key Content Missing or Externalized in `010_` v1.1.0 | Target Disposition in `010_` |
|---|---|---|
| `ana_001_to_finite_qm_wdp.md`, `paper.md` (`FQW-01`–`FQW-07`), `paper_claim_ledger.md`, `paper_change_log.md` | `docs/sources/u0_to_finite_qm_wdp.md` reconciles `FQW-01`–`FQW-07`, but still uses 8+ external relative links (`../../../../../../experiments/ana_001_to_*`) and omits the full assumption/refutation crosswalk of `WDP §17.7–17.9`, `WDP §19A.6` / `Proofs §4.3`, `FQM §11.2–11.3`, `WDP §8.5`, `QM_035`, `QM_061`, `QM_062`, `QM_080` (**Paper 080 two-issue resolution**), `QM_122`, `09_finite_qm_and_wdp_source_connections.md`, `virtual_work_from_difference.md`, and `math_sheet_v5.md`. | Make `docs/sources/u0_to_finite_qm_wdp.md` self-contained (internalizing the `FQW-01`–`FQW-07` ledger, Paper 080 two-issue resolution, `delta = -i[H_0, .]` vs classical symplectic flow separation, and $(3/5)^p+(4/5)^p=1$ vs Busch tomography check into `010_/code/python/`), linking external experiments strictly as historical origin notes without runtime dependency. |

---

## 3. Reviewed `apps/codex_search` pgvector & `omega_memory` Evidence Map (Cite & Connect Cleanly)

A live audit of our PostgreSQL pgvector databases (`omega_library` 11,493 works / 547,378 spans + `omega_memory` snapshot `27fd981d06bc7ea03b2a2c638846dbaf33e18a87`) surfaced the following verified primary works, repository theorems, and coverage gaps. **Cite exact `LIB-*` / `DER-*` / `OWE-*` IDs where observed below, and DO NOT reinvent already-mechanized theorems:**

### 3.1 Existing Live Repository Lean 4 & Rust Theorems to Cross-Link (Zero Duplication)
- **Already in `010_`:**
  - `lean4/EverettForkingTree.lean`: `HilbertWalk.EverettForkingTree` (`sorkin_3slit_fixture_vanishes`, `sorkin_3slit_pythagorean_vanishes`, `measure_decoupling_2branch`, `pythagorean_measure_decoupled`, `everett_branch_non_signaling`, `chsh_classical_bound`, `chsh_pythagorean_quantum_value`, `cabello_parity_obstruction`). (Note: not yet cross-listed cleanly in `docs/lean_claim_map.md` / `TFQM-63` — wire it in!)
  - `lean4/finite_qm_core/FiniteQM/ObserverQM.lean` (`11` decls) & `Witnesses.lean` (`16` decls).
  - `docs/finite_quantum_mechanics_claim_ledger.md` (`SRC-091` `QM-091-C3..C16`, `SRC-092` `QM-092-C23` `BranchRepresentation ⊬ OntologyTerminal`, `SRC-094` `QCE-C1..C12`).
- **Already in Monorepo `fm/lean/`, `omega_memory`, and `code/rust/` (cite cleanly from `paper.md` §5.3/§8 & `paper_claim_ledger.md`):**
  - `DER-24425` (`ESTABLISHED`, discharging `OWE-4425`): `QuantumMechanics.DerivationDagQMClosure.ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation` (`fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean:1525`) — establishes in Lean 4 that orthogonal records kill off-diagonal $c_0 c_1 r$, isometric refinement $p^2+q^2=s^2$ conserves parent weight, and global swap expectation $4 \ne 2$ separates coherent state from collapsed mixture.
  - `DER-24440` (`ESTABLISHED`, discharging `OWE-4440`): `ds_qm094_everett_relative_state_and_qm101_threshold_five_obligations` (`DerivationDagQMClosure.lean:820`) — checks $(3,0,0,4)$ branch norms $9+16=25$, $1\cdot 25 \ne 2\cdot 9$, and `qm101ThresholdCertificate`.
  - `DER-12410` (`ESTABLISHED`): `BornPresentationBridge.lean` (quarter-turn, $H_2$, phase-erasure 1-step ambiguity, Mermin–Peres).
  - `DER-14601` (`DERIVED_CONDITIONALLY`): `BornReadoutCharacterization.lean` (three-pillar Born characterization).
  - `fm/lean/Math/QuantumInfo/RationalSector.lean` (`EverettCountingStatus.REFUSED_BEYOND_RATIONAL_SECTOR`, `conductors_with_real_q_yield_rational_finegraining`) and `fm/lean/Math/Tfqm/PromptDynamics.lean` (`QuantumMechanics.PromptDynamics.everett_finegraining`, `everett_no_rational_root : 5*x^2 - 5*x + 1 ≠ 0` over full `ℚ`, `embedding_interval`, `embedding_mixed` over `ℝ`) — Mathlib-backed Lean modules on the repo host; cite them distinctly from core Init-only `010_/lean4/finite_qm_core/`.
  - `DER-262` (`DropOneImports.lean`), `DER-263` (`ShadowPhaseBlindDescent.lean`, `qm_122`), `TFQ-0579` (`Wdp Born Rule Nonselection`), `TFQ-0620` (`sorkin_I2_cross`, `sorkin_I3_biadditive`).
  - `code/rust/sciences/physics/quantum_physics/histories/everett.rs` (`EverettForkingNode::measure_decoupling_theorem`, `sorkin_3slit_i3`), `code/rust/sciences/physics/quantum_physics/verification/campaigns/{everett.rs, everett_tree.rs}`, `code/rust/tests/tfqm_everett/measurement.rs` (6 exact rational tests).
- **LIVE `OPEN` Obligations in `omega_memory` Directly Connected to This Merge (Surface in §9.3 / Ledger & Address Where Standalone Scope Fits!):**
  - **`OWE-3885` (`OPEN`) — Directly Parallel to DW Route B2:** At conductor 8, $\rho$ with off-diagonal $\sqrt{2}-1$ is PSD under $\sqrt{2} > 0$, yet under Galois conjugation $\sigma(\sqrt{2}) = -\sqrt{2}$, $\operatorname{tr}(\sigma(\rho) P_+) < 0$ (Born positivity is embedding-relative for mixed states). Pair this directly with the Route B2 $\mathbb{Q}(\sqrt{2})$ Deutsch–Wallace Galois counterexample $a = (-3 - 8\sqrt{2})/17$!
  - **`OWE-3008` (`OPEN`):** Gleason $d \ge 3$ frame-function theorem mechanistic gap (`QM_020` Thm 6.2).
  - **`OWE-3067` (`OPEN`):** Power-law $p \in \{1, 3, 4\}$ exclusion vs $p=2$ context independence (`test` exists only in legacy notes / Python).
  - **`OWE-3135` (`OPEN`):** Hadamard-symmetric channel rival $(E,\rho) \mapsto \operatorname{Tr}(E \mathcal{N}(\rho))$ passing finite operational checks without matching Born.
  - **`OWE-3513` & `OWE-4851` (`OPEN`):** Holonomy/interference censuses & Sorkin $I_3 = 12\beta abc(a+b+c)$ for $\alpha t^2 + \beta t^4$.
  - **`OWE-3353` (`OPEN`):** Four-effect tomography vs 3x3 minor countermodel (`det = -4`).

### 3.2 Relevant Works Confirmed in `omega_library` PG Vector DB (Cite Verified Works & Address DB Gaps)
Integrate and cite relevant literature cleanly across the four themes:

1. **Everettian QM, Deutsch–Wallace Decision Theory, Branching & Objectivity (`omega_library`):**
   - `LIB-000626` / `LIB-000313` (*The Many-Worlds Calculus: Representing Quantum Control*, LMCS 21(2) 2025 / HAL-03654190, Chardonnet, Lemay, Valiron, Vilmart) — typed graphical calculus using compact categories with biproducts for quantum branching/control; contrast biproduct syntax cleanly with TFQM's refusal to equate formal branching with world ontology (`FQ-FIREWALL`).
   - `LIB-020023` (André L. G. Mandolesi, `arXiv:1504.05259v3`, *Analysis of Wallace's Proof of the Born Rule in Everettian Quantum Mechanics: Formal Aspects*) — direct formal audit of Wallace's axioms, directly complementing Route B2's algebraic subfield classification without continuity!
   - `LIB-001060` / `LIB-013127` (David Deutsch, `arXiv:1508.02048v3`, *The Logic of Experimental Tests, Particularly of Everettian Quantum Theory*) — constructor-theoretic defense of Everettian testability; contrast cleanly with TFQM's `QM-091-C5..C8` (`formal admissibility ⊬ physical repair-capacity certificate`).
   - `LIB-015467` (Ladyman & Ross, *Every Thing Must Go*, ch. 3 spans `15467:305-306`), `LIB-014166` (*Realism and Ontology in Quantum Mechanics and String Theory*, span `14166:10` discussing Cotler–Penington–Ranard 2019 quantum mereology asymmetry between composing vs decomposing Hilbert space), `LIB-020730` (Korbicz, `arXiv:2007.04276`, *Roads to objectivity: Quantum Darwinism, Spectrum Broadcast Structures, and Strong Quantum Darwinism*), `LIB-014579` (Timpson, `arXiv:quant-ph/0611187`, *Philosophical Aspects of Quantum Information Theory*, discussing Steane's one-universe vs Deutsch parallelism critique), `LIB-015074` (Dowker & Kent, `gr-qc/9608066v4`, *On the Classification of Decoherence Functionals*, plus `LIB-015085`/`015087`/`015090`/`015099` consistent-histories decoherence representations), and `LIB-012515` (Dunne 2018 PhD thesis citing Wallace 2003 / categorical QM).

2. **Double-Slit, Complementarity, Quantum Eraser & Sorkin $I_3$ (`omega_library`):**
   - `LIB-000574` (*Constructor-Theoretic Optical Time: Delay, Phase, and Fisher Distinguishability*, Eq. (31)–(32) Fig. 6 double-slit distribution `sinc^2 cos^2` as phase-delay task).
   - `LIB-014517` (Markus P. Müller, *SciPost Phys. Lect. Notes 28 (2021)*, Fig. 4 & §3 spans `14517:19-21`, $M$-slit arrangement, density cubes `Dakić et al. 2014`, Sorkin $I_3 = 0$ decomposition $\rho_{123} = \rho_{12} + \rho_{13} + \rho_{23} - \rho_1 - \rho_2 - \rho_3$).
   - `LIB-000508` (`arXiv:2505.22834v1`, *Counterfactuals in Macroscopic Quantum Physics: Irreversibility, Measurement and Locality*) & `LIB-014468` (Salih, *Counterfactual quantum erasure: spooky action without entanglement*, noting entanglement/which-path eraser vs Landauer erasure bounds in `LIB-014609`/`LIB-014461`).
   - `LIB-014482` (`arXiv:1203.4988v2`, *Strong Complementarity and Non-locality*), `LIB-016634`/`015957` (`arXiv:2004.11586`, Wu et al. *Coherence and complementarity based on modified generalized skew information*), `LIB-014937` (Vershynina, `arXiv:2102.13142v2`), `LIB-021034` (`arXiv:2204.03452`, citing Jaeger–Shimony–Vaidman & Englert complementarity).

3. **Finite / Discrete / Real QM, Gleason–Busch & Contextuality (`omega_library`):**
   - `LIB-016887` / `LIB-014887` / `LIB-015839` (J. Tolar, `arXiv:1411.6390v1`, *A classification of finite quantum kinematics* — number-theoretic classification of composite-$N$ discrete Weyl systems on $\mathbb{Z}/N$).
   - `LIB-017218` / `LIB-015950` (Tom Banks, `arXiv:2001.07662v2`, *Finite Deformations of Quantum Mechanics* — critiques replacing $\mathbb{C}$ by $\mathbb{Q}(i)$ or finite fields vs finite group sequences approximating $U(N)$!). **Crucial point to engage directly in TFQM!** Banks (`17218:1`) remarks that replacing $\mathbb{C}$ by $\mathbb{Q}(i)$ is "dense" approximation; TFQM does the sharper exact thing: isolates algebraic vs continuum obstructions (rational Gleason failure, Cayley half-step obstruction, Stone branch non-uniqueness, $\mathbb{Q}(\sqrt{2})$ Galois conjugate sign flip) so $\mathbb{Q}(i)$ is NOT treated as equivalent to $\mathbb{C}$!
   - `LIB-016707` / `LIB-016110` (Dušan Popov, `arXiv:2303.08212`, discrete calculus infinite well) and `LIB-016874` (Floratos & Tsohantjis, `arXiv:2210.04263v3`, discrete Heisenberg $HW_{2^s}$ irreps).
   - `LIB-001090` / `LIB-014586` (Stefano Gogioso, `arXiv:1709.09772v1`, *Categorical Quantum Dynamics*, Ch. 2.8: `R[Z2]` real quantum theory with $\{\pm 1\}$ interference vs semiring wavefunctions, plus `LIB-016263`/`017201` `arXiv:2505.08374` rebit channels) + `LIB-017620` (*Quaternionic foundations: bibliographic verification*, verified Crossref metadata for **Renou et al. 2021** `DOI:10.1038/s41586-021-04160-4` vs Stueckelberg).
   - `LIB-001061` (Ben-Zvi, Ma, & Reyes, `arXiv:1509.03618v3`, *A Kochen-Specker Theorem for Integer Matrices*, directly cited alongside Meyer 1999 & Godsil–Zaks 1988!), `LIB-001128` / `LIB-013666` (Budroni, Cabello, Gühne, Kleinmann, Larsson, `arXiv:2102.13036v5`, *Kochen-Specker Contextuality*, citing Clifton–Kent & Godsil–Zaks), `LIB-014746` (*No-go theorem for quantum realization of extremal correlations* with POVMs), `LIB-014624` (Bhowmik & Parashar reviewing Gleason–Busch on product effects), `LIB-016536`/`014524` (Tull, *A Categorical Reconstruction of Quantum Theory*).

4. **Wigner's Friend, Collapse Models, Gravity & Final Theory of TFQM (`omega_library`):**
   - `LIB-015578` / `001341` (*GrokRxiv:2026.02.open-problems-qp*), `LIB-015464` / `001285` (*GrokRxiv:2026.02.entanglement-complementarity-measurement*), `LIB-000665` / `015591` (*GrokRxiv:2026.02.philosophical-implications-qp*) — "Quantum Perspectivism" (presheaf-over-contexts failure of temporal sheaf gluing = non-classicality). **Important Synthesis Distinction:** Explicitly contrast Quantum Perspectivism's Yoneda/topos framing with TFQM's strict operational-vs-ontology discipline (`FQ-FIREWALL`, finite exact cochain repair $\Phi_1([x])$, and refusal to reify context presheaves into physical laws without explicit `Terms`).
   - `LIB-013326` (Dennis Dieks, `arXiv:1801.09307v2`, *Quantum Mechanics and Perspectivalism* — analyzing Frauchiger–Renner), `LIB-014673` (Ormrod & Barrett, `arXiv:2401.18005v1`, *Quantum influences and event relativity* — Local Friendliness Theorem 8), `LIB-020802` (`arXiv:2012.01441`, no-go beyond quantum gravity vs collapse/Schrödinger–Newton), `LIB-001165` / `014702` (Marletto & Vedral, `arXiv:2410.07262v1`, interference + gravitational entanglement witness), `LIB-000503` (Deutsch & Marletto, June 2026, *Constructor theory of time* — §8 comparing Page–Wootters 1983 & Wheeler–DeWitt), `LIB-021066` (Favalli & Smerzi `arXiv:2207.01005v3`, discrete Page–Wootters quantum spacetime), `LIB-020948` (de la Hamette et al. `arXiv:2110.13824`), `LIB-021219` (Chataignier–Kiefer–Moniz `arXiv:2306.14948`), `LIB-017537` / `022356` (Manvir Jaswal 2026, *Triplets of mutually unbiased bases in dimension six* — explicitly citing `dbccpage, Theory of Finite Quantum Mechanics, 2026`), and internal proof archives `LIB-012587` (*ID-Calculus*), `LIB-012589` (*Proof Obligations Catalog*), `LIB-012593` (*Finite Obstruction Calculus — Proof Archive*).
   - **Verified `omega_library` Missing Full-Text Gaps (flag honestly in `docs/references.md`):** Primary full-text PDFs for Deutsch (1999), Wallace (2012 monograph), Sebens & Carroll (2018), Busch (2003 PRL 91 120403), Englert (1996 PRL 77 2154), Scully–Englert–Walther (1991 Nature 351), Storey et al. (1994 Nature 367), Kim et al. (2000 PRL 84), Lamperti (1958), Li & So (1994), Renou et al. (2021 Nature 600 full text — only Crossref/abstract metadata is in `LIB-017620`), and Donadi et al. (2021 Nature Physics) are NOT ingested as standalone works in `omega_library` (only cited secondarily inside survey/review works). Any claim relying on those external theorems must cite them accurately as external literature (`Supplied`) rather than pretending local library copies were re-verified line-by-line, unless retrieved separately.

---

## 4. Phased Implementation Plan (Execute Sequentially, Verify Every Gate)

### Phase 1: Standalone Python Consolidation (`010_/code/python/` & `010_/code/tests/`)
1. Create pure-stdlib (`int`, `Fraction`, `GaussianRational`, `QSqrt2`, `QSqrt5`) control modules inside `010_/code/python/` (register ALL new `.py` files in `code/deposit_paths.py`):
   - `everettian_deutsch_wallace_control.py`:
     - Port minimal self-contained `U0Comparison`, `SignedCompletion`, `TermsRecord`, `GaussianRational`, `QuarterTurnStructure` (from `ana_001_to_dynamics` — zero imports from `experiments/`!).
     - Port the full `S0`–`S5` chain (`stages.py`), `QSqrt2` and `QSqrt5` exact arithmetic (`exact_fields.py`), and `EVE-00`–`EVE-07` cross-reference ledger (`cross_references.py`).
     - Replace NumPy floating-point checks in `stages.py` / `exact_fields.py` / `check_everett.py` with **exact rational/quadratic-field matrix arithmetic** (keeping a clear boundary note where any optional interval enclosure checks irrational square-root values such as $V = 2\sqrt{w_1 w_2}|\gamma|$ via squared exact polynomial identities!).
     - Implement **Route B2 Deutsch–Wallace field classification & Galois conjugate witness**: exact verification in `QSqrt2` that $a = (-3 - 8\sqrt{2})/17$ yields $a^2 \in [0, 1]$ under identity embedding yet $\sigma(a^2) = 137/289 - (48/289)\sqrt{2}$ under $\sigma(\sqrt{2}) = -\sqrt{2}$ gives a non-Born additive normalized assignment over $\mathbb{Q}(\sqrt{2})$, plus golden-angle irrationality $(5 \pm \sqrt{5})/10 \notin \mathbb{Q}$ (`5x^2 - 5x + 1`) and `check_conjugate_measure.py` mixed-signature flips.
     - Mirror all 6 `test_measurement_boundaries.py` controls (partial trace = Kraus map, 3-step dephasing $1/2 \to 3/10 \to 9/50 \to 27/250$, coherent reversal vs record discard, partial marker overlap).
   - `double_slit_complementarity_control.py`:
     - Consolidate `check_math.py` (`DS-01`–`DS-07`): $V^2 + D^2 = 1$ (equal and unequal priors including $w=(9/10, 1/10) \implies V=3/5, D=4/5$), noisy mixed detector $V^2 + D^2 < 1$, rational unitary dilation $U = I_2 \oplus \frac{1}{5}\begin{psmallmatrix}3 & -4 \\ 4 & 3\end{psmallmatrix}$, quantum eraser marginal identity $P(k|E_+)+P(k|E_-)=2f_U(w)_k$, Sorkin $I_3 = 0$ on 3 slits, and typed non-establishment boundaries (`DS-05`..`07`).
   - `wdp_generator_crosswalk_control.py`:
     - Consolidate `ana_001_to_finite_qm_wdp` executable checks (`FQW-01`–`FQW-07`): $\delta(AB)=\delta(A)B+A\delta(B)$ reconstructing $\delta = -i[H_0, \cdot] \bmod \mathbb{Q}I$, mixing row-sparsity non-descent, $(3/5)^p+(4/5)^p=1$ exponent check, rational Bell $14/5$ vs Tsirelson $2\sqrt{2}$ SOS certificate.
2. Add comprehensive pytest tests in `010_/code/tests/test_everett_double_slit_wdp.py` (zero `unittest.mock`, zero `MagicMock`, zero `sys.path.insert`, importing strictly from `code.python.*` and covering failure/refusal/mutation cases).
3. Update `code/deposit_paths.py` so every added Python file and test is registered cleanly.

### Phase 2: Standalone Lean 4.35.0 & Rust Parity Additions (`010_/lean4/finite_qm_core/` & `010_/code/rust/finite_qm/`)
1. **Lean 4.35.0 (`lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean`, imported from `FiniteQM.lean`):**
   - Use Core Lean 4.35.0 Init ONLY (`import` free except local `FiniteQM.*` modules; zero `sorry`; minimize axioms cleanly to `propext`/`Quot.sound` or pure `decide`/`rfl`/`omega`).
   - Mechanize:
     1. Exact $\mathbb{Z}[\sqrt{2}]$ arithmetic (`re + sq2 * √2`) and conjugation homomorphism $\sigma(a, b) = (a, -b)$ proving $\sigma(xy) = \sigma(x)\sigma(y)$, $\sigma(x+y)=\sigma(x)+\sigma(y)$, fixing rationals $(q, 0)$;
     2. Explicit cleared-denominator Deutsch–Wallace $\mathbb{Q}(\sqrt{2})$ Galois counterexample witness: `dw_countermodel_norm_sum` ($17^2 = 289$, squared conjugate weights sum to $1$ yet disagree with Born evaluation of $(-3 - 8\sqrt{2})/17$);
     3. Cleared-denominator double-slit duality theorem for all integers (`4 * w1 * w2 * g + (W * W - 4 * w1 * w2 * g) = W * W`, `slit_visibility_duality_polynomial`) plus concrete Pythagorean witness `(w1, w2, W, g) = (9, 1, 10, 1) => 36 + 64 = 100` (`V = 3/5, D = 4/5`) and noisy attenuation strict gap;
     4. Quantum eraser marginal sum theorem (`eraser_marginals_sum_flat`) and coherent reversal vs discard separation (`coherent_reversal_restores_offdiag`).
   - Run `py -3.12 tools/replay_lean_axiom_census.py` to regenerate `lean4/finite_qm_core/axiom_report.txt` and update `lean4/finite_qm_core/claim_join.json` + `docs/lean_claim_map.md` + `docs/sources/fq_derivation_dag.json` (adding clean nodes or updating `FQ-INTERP` / Everett-slit witness links without disturbing `FQ-INERT` / `FQ-FIREWALL` fences!).
2. **Rust (`code/rust/finite_qm/`):**
   - Add exact rational/quadratic-integer witnesses (`dw_galois_counterexample`, `double_slit_visibility_duality`, `quantum_eraser_flat_sum`) and unit tests inside `010_/code/rust/finite_qm/`, keeping exact parity with `code/rust/sciences/physics/quantum_physics/histories/everett.rs` and `code/rust/tests/tfqm_everett/measurement.rs` (cited in §8 as connected live monorepo tests, while `010_/code/rust/finite_qm/` stays standalone).

### Phase 3: Deep Source Monographs in `010_/docs/sources/`
1. Expand `docs/sources/u0_to_everettian_qm.md` to full archival completeness (absorbing all of `everett_from_weights_math_only.md`, `referee_report_2026-11-02.md` Lemma 0 + Routes A/B1/B2/B3/C, `refuting_everett_assessment.md`, `where_to_contest_multiverse_realism.md`, `everett_draft_audit.md` Drafts 1–3 & `GenesisDerivation` equivocation audit, `marbles_to_everett.md`, and `review.md`/`response.md`/`review_2026-11-02.md` disposition table).
2. Create `docs/sources/u0_to_double_slit.md` absorbing all of `ana_001_to_double_slit` (`DS-01`–`DS-07`, `double_slit_measurement_and_interpretation.md`, `double_slit_research_receipt.md` including `QM_094` `DS-QM094` status downgrade & `QM_091` retagging obligation, JSV/Englert, Scully vs Storey, Kim et al.).
3. Expand & decouple `docs/sources/u0_to_finite_qm_wdp.md` absorbing all remaining `ana_001_to_finite_qm_wdp` (`FQW-01`–`FQW-07`), `WDP §17.7–17.9`, `§19A.6`/`Proofs §4.3`, `FQM §11.2–11.3`, `WDP §8.5`, Paper 080 two-issue resolution, `QM_035`/`QM_061`/`QM_062`/`QM_122`, and pointing code references to `010_/code/python/` rather than external `experiments/`.

### Phase 4: Monograph, Claim Ledger, Crosswalk, References, Spine & Metadata Sync
1. Update `paper.md`:
   - Expand `§4.2` (rational Gleason failure + Deutsch–Wallace $\mathbb{Q}/\mathbb{Q}(i)/\mathbb{Q}(\sqrt{2})$ field classification + Banks `arXiv:2001.07662` engagement + `OWE-3885` bridge);
   - Expand `§5.3` and add `§5.4` (Double-slit $V^2+D^2=1$, quantum eraser, Scully–Storey–Kim, Lamperti $\ell^q$ separation, Sakana Lemma 0 + Routes A/B1/B2/B3/C, Steane vs Deutsch + `QM_091` App. A, Stueckelberg/Renou vs false double-slit $\mathbb{C}$ proofs, `GenesisDerivation` equivocation firewall, Everettian `DER-24425`/`DER-24440`, Quantum Perspectivism `GrokRxiv` contrast, and `DS-QM094` downgrade);
   - Update `§8.1`–`§8.2` (self-contained Python/Rust/Lean modules inside `010_` + connected monorepo `fm/lean` & `code/rust` references, keeping `experiments/` out of runtime dependencies);
   - Update `§9.1`–`§9.5` (open `OWE-*` obligations from `omega_memory`, verified `omega_library` DB coverage vs uningested primary PDFs, updated five-pillar synthesis);
   - Keep `## Mechanism inventory`, 4-line centered header, Claim Hygiene, and `paper_preflight.py` rules intact.
2. Add normalized claims `TFQM-68`..`TFQM-N` consistently across `paper.md`, `paper_claim_ledger.md` Part 1 (and update Part 4 open obligations with `QM_091` retagging, `OWE-3885`, `OWE-3008`, `OWE-3067`, `OWE-3135`, `OWE-3513`), and `docs/claim_code_map.yaml`.
3. Update `docs/references.md` with full bibliographic citations for all literature introduced (Lamperti 1958, Li–So 1994, JSV 1995, Englert 1996, Scully–Englert–Walther 1991, Storey et al. 1994, Kim et al. 2000, Dowker–Kent 1996, Cotler–Penington–Ranard 2019, Bong et al. 2020, Donadi et al. 2021, Bassi et al. 2013, Oppenheim 2023, Stueckelberg 1960, Renou et al. 2021, Mandolesi 2017 `arXiv:1504.05259`, Steane 2003, Deutsch 2016 `arXiv:1508.02048`, Banks 2020 `arXiv:2001.07662`, Tolar 2014 `arXiv:1411.6390`, Gogioso 2017 `arXiv:1709.09772`, Chardonnet et al. LMCS 2025, Müller 2021, Ormrod–Barrett 2024 `arXiv:2401.18005`, Marletto–Vedral 2024 `arXiv:2410.07262`, Deutsch–Marletto 2026, Jaswal 2026, Ben-Zvi–Ma–Reyes 2017 `arXiv:1509.03618`, Budroni–Cabello et al. 2022 `arXiv:2102.13036`).
4. Update `code/tests/test_finite_qm_package.py` (`67` -> `N`), `docs/descriptions.md`, `docs/keywords.md`, `README.md`, `zenodo_metadata.json`, and `paper_change_log.md`.
5. Run `py -3.12 scripts/paper_spine.py sync` and `py -3.12 scripts/paper_spine.py check` to assign `## E0849+ {#uuid}` headers in `paper_math_spine.md` and `paper_math_spine.json`.

### Phase 5: Manifests, Verification Gates & Source Consolidation Notices
Run ALL of the following from `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/` and report exact outputs:
```powershell
py -3.12 tools/replay_lean_axiom_census.py --replay .
py -3.12 -m pytest -q
cargo test --offline --manifest-path code/rust/finite_qm/Cargo.toml
py -3.12 scripts/paper_spine.py sync
py -3.12 scripts/paper_spine.py check
py -3.12 scripts/regen_sha256sums.py
py -3.12 verify_deposit.py
```
Plus from repo root:
```powershell
py -3.12 -m apps.codex_papers.use_cases.paper_iteration.paper_preflight --paper atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/paper.md
cargo test --offline --manifest-path code/rust/tests/tfqm_everett/Cargo.toml
cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_quantum_physics everett
```
ONLY AFTER every check above returns exit code `0`, add a concise `Status: CONSOLIDATED INTO 010_theory_of_finite_quantum_mechanics` pointer block at the top of `README.md` / `paper_change_log.md` in each of the 3 `experiments/ana_001_*` directories **without deleting any files**.

---

## 5. Required Output & Claim-Hygiene Summary from Grok
When done, output:
1. Changed/created file summary with exact `file://` or repo paths and symbol names,
2. Exact command invocations, exit statuses, and pass/fail counts (no extrapolation),
3. Claim Hygiene 4-part closing block:
   - What the integrated revision supports,
   - What it does not support (`W ∉ args(Pred)`, unpaid Gleason/Stone/`I_3`/continuum debts, external non-ingested library PDFs),
   - Narrowest defensible claim,
   - Next test or Lean/Rust discharge needed (`OWE-3885`, `OWE-3008`, `OWE-3067`, `OWE-3135`, `OWE-3513`).
````

---

## Modular Execution Subprompts (If Running Phase-by-Phase in Grok)

If context or turn limits call for iterative execution instead of a single run, invoke the four focused subprompts below in order, pasting Section 1 (Governance & Fences) at the top of each:

### Subprompt A — Pure-Stdlib Python Consolidation & Decoupling (`code/python/` & `code/tests/`)
> Extract and unify `experiments/ana_001_to_everettian_qm/code/everettian_derivation/{stages.py, exact_fields.py, cross_references.py}`, `check_everett.py`, `check_conjugate_measure.py`, `test_measurement_boundaries.py`, `experiments/ana_001_to_double_slit/check_math.py`, and the executable checks of `ana_001_to_finite_qm_wdp` into `010_theory_of_finite_quantum_mechanics/code/python/{everettian_deutsch_wallace_control.py, double_slit_complementarity_control.py, wdp_generator_crosswalk_control.py}` and `code/tests/test_everett_double_slit_wdp.py`. Replace `sys.path` hacks importing `ana_001_to_dynamics` with local pure-stdlib `U0Comparison`/`GaussianRational`/`QuarterTurnStructure` helpers, replace any NumPy float usage with exact `Fraction`/`QSqrt2`/`QSqrt5` arithmetic (checking irrational visibility/concurrence formulas via cleared squared polynomials), zero `unittest.mock`, register all files in `code/deposit_paths.py`, and verify `py -3.12 -m pytest -q`.

### Subprompt B — Standalone Lean 4.35.0 & Rust Parity Proofs (`lean4/finite_qm_core/` & `code/rust/finite_qm/`)
> Author `lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean` (imported by `FiniteQM.lean`, Core Lean 4.35.0 Init-only, zero `sorry`) mechanizing: (1) $\mathbb{Z}[\sqrt{2}]$ ring conjugation invariance and the Deutsch–Wallace $\mathbb{Q}(\sqrt{2})$ Galois conjugate counterexample $a = (-3 - 8\sqrt{2})/17$ (`17^2 = 289`); (2) the cleared-denominator double-slit duality polynomial $4w_1 w_2 g + (W^2 - 4w_1 w_2 g) = W^2$ plus $(9,1,10,1) \mapsto 36+64=100$ and noisy mixed-detector inequality; and (3) quantum-eraser flat marginal sum & coherent reversal vs record discard separation. Add matching exact rational witnesses in `010_/code/rust/finite_qm/` and `test_everett_double_slit_wdp.py`. Run `lake build`, `cargo test --offline --manifest-path code/rust/finite_qm/Cargo.toml`, and `py -3.12 tools/replay_lean_axiom_census.py --replay .`.

### Subprompt C — Deep Source Monographs (`docs/sources/`)
> Expand `docs/sources/u0_to_everettian_qm.md`, create `docs/sources/u0_to_double_slit.md`, and harden `docs/sources/u0_to_finite_qm_wdp.md` so 100% of mathematical derivations, Lamperti $\ell^q$ separation, Sakana Lemma 0 & Routes A/B1/B2/B3/C, DeepSeek draft audits & `GenesisDerivation` equivocation firewall, Steane vs Deutsch & `QM_091` App. A, JSV/Englert/Scully/Storey/Kim double-slit synthesis, `DS-QM094` downgrade, Paper 080 resolution, and PR review reconciliation live inside `010_/docs/sources/` with zero runtime reliance on `experiments/` and zero banned hype words.

### Subprompt D — Monograph, Ledger, Crosswalk, Spine & Release Verification
> Integrate Phases 1–3 into `paper.md`, append `TFQM-68`..`TFQM-N` in `paper.md` + `paper_claim_ledger.md` + `docs/claim_code_map.yaml`, update `docs/references.md` (with verified `omega_library` works and honest external-PDF boundaries), `docs/lean_claim_map.md`, `docs/descriptions.md`, `docs/keywords.md`, `README.md`, `zenodo_metadata.json`, `paper_change_log.md`, and `code/tests/test_finite_qm_package.py`. Run `paper_spine.py sync/check`, `regen_sha256sums.py`, `verify_deposit.py`, `paper_preflight.py`, and add non-destructive consolidation banners to the three source `experiments/ana_001_*` directories.

---

## Verification of Prompt Authoring Prerequisites (Self-Check Record)
- Verified baseline `py -3.12 atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/verify_deposit.py` passes (`OK: Manifest and two-way sweep checks passed`, `Verification PASSED`).
- Verified all `30 + 9 + 12` source files across the three experiment directories exist on disk, `EverettForkingTree.lean` exists in both `010_/lean4/` and `fm/lean/Math/QuantumInfo/`, `ds_qm094_*` exists in `DerivationDagQMClosure.lean`, and all cited `LIB-*` works and `DER-*`/`OWE-*` claims match live `apps/codex_search` PostgreSQL outputs.
- Kept `010_theory_of_finite_quantum_mechanics/` manifests untouched by placing this prompt in parent [`atlas/papers/006_quantum_mechanics_and_gravity/`](.).
