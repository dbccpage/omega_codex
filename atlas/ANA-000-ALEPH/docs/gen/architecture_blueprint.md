# Omega Codex Cosmos Atlas — Chunk 0 Architecture Blueprint

**AuthorityEffect:** None.
**Status:** Chunk 0 Blueprint (`PLANNED`; zero edits to existing legacy subtrees, zero deletions).
**Baseline Revision:** `origin/main` at `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`).
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`lean-toolchain`).

---

## 1. Objective & Steady-State Layout (`atlas/papers/000_genesis/`)

This blueprint governs the phased recomposition of the Omega Codex Genesis arc — from `Unpointed` and Primitive Difference through Pre-Genesis, `Genesis` Genesis, `S(n)` / `MSS-N`, Finite Obstruction Calculus, Authorization Incompleteness, and the typed handoff into the Witnessed Difference Programme (WDP) — into one unified, receipt-backed paper package at `atlas/papers/000_genesis/`.

- **Historical Path Note:** Prior to PR `#1019`, this folder was `atlas/archive/000_genesis/`. `GENESIS.md` (formerly `atlas/archive/GENESIS.md`) moved to `GENESIS.md` (historical path, retired/not in current tree) in PR `#1022`. All recomposition branches start from `origin/main` and never recreate `atlas/archive/`.
- **Steady-State Directory Contract (Enforced Only at Chunk 5 Cutover):**
  - Top level: `README.md`, `paper.md`, [claim_ledger.md](../claim_ledger.md), `change_log.md` (historical path, retired/not in current tree).
  - `code/` (historical path, retired/not in current tree): self-contained finite executable controls, countermodels, and mutation-sensitive regression tests (zero mocks/stubs).
  - `docs/`: [architecture_blueprint.md](architecture_blueprint.md), `provenance_crosswalk.md` (historical path, retired/not in current tree), `provenance_crosswalk.tsv` (historical path, retired/not in current tree), `refuted_and_open_register.md` (historical path, retired/not in current tree), `caller_impact_audit.md` (historical path, retired/not in current tree), and consolidated worked appendices.
  - `lean4/` (historical path, retired/not in current tree): unified `Init`-only (or explicitly audited) Lean 4 formalization compiled under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true`, `0 sorry`, `0` custom `axiom` declarations, and a 100% `#print axioms` census across every public theorem.
- **Preservation Rule (Chunks 0–4):** Existing legacy subtrees (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, `README.md`, `.gitkeep`) remain byte-untouched until Chunk 5 cutover after PRs #1–#5 are merged.

---

## 2. Authorized Source Corpus Census (`10` Roots)

Counts below reflect tracked files on `origin/main` (`10f3346a48`) computed by `chunk0_census.py` (excluding `education/9_omega_engine_documentation/`, `0` files counted):

| # | Source Root | Total Tracked | `.lean` | `.md` | `.py` | `.rs` | Role in Recomposition |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | experiments/0_u0_u1_genesis_results/ (`../../../../experiments/0_u0_u1_genesis_results/README.md`, historical path, not in current tree) | `385` | `15` | `177` | `7` | `0` | Unified `GENESIS.md` (historical path, retired/not in current tree), `FINDINGS_AND_ROADMAP.md` (historical path, retired/not in current tree), reading path (`00`–`06`), `01`–`08` trials, `authorization_incompleteness/`, `0_jeremys_insanity/` (`gemini/` `v0.9`, `glm/` `v2`, `ASI/` + `OpenTerms.lean`, `genesis_original/` chain, `audio/`, `grok/`), `02_genesis_original_open/` |
| 2 | documentation/grok_passes/ (`../../../../documentation/grok_passes/grok_passes_0-4_results.md`, historical path, not in current tree) | `3` | `0` | `3` | `0` | `0` | Mandatory anti-inflation & drift firewall (`grok_passes_0-4_results.md` (historical path, retired/not in current tree), `grok_passes_5_plus_results.md` (historical path, retired/not in current tree), `slice_1_tfq_0581_covering_bound.md` (historical path, retired/not in current tree), committed verbatim) |
| 3 | [dag/derivations/01_pregenesis/](../../../../dag/derivations/01_pregenesis/claim_ledger.md) | `334` | `0` | `204` | `0` | `0` | Rungs 0–1 claim ledger (`522` primary claims), `<>` grammar, mirror non-identification, zero equivalence, torsor, minimal separation, retention |
| 4 | [dag/derivations/02_genesis/](../../../../dag/derivations/02_genesis/README.md) | `120` | `0` | `107` | `0` | `0` | Stage 02 transition algebra, regime tuples, erasure/replay (`TFQ-0377..0449`), `genesis_proofs.md` |
| 5 | [dag/derivations/03_finite_obstruction/](../../../../dag/derivations/03_finite_obstruction/README.md) | `263` | `0` | `94` | `0` | `0` | Rung 3 carrier residuals, observer gauge, CHSH / Bell fragment reconstruction, signed negative-mass bounds (`91` primary claims) |
| 6 | [dag/derivations/04_authorization/](../../../../dag/derivations/04_authorization/README.md) | `15` | `0` | `15` | `0` | `0` | Authority firewall, proposal-vs.-reporting separation, seven-flag / terminalization dossiers (`TFQ-0327..0332`, `TFQ-0505..0509`) |
| 7 | [dag/derivations/05_mssn_sn/](../../../../dag/derivations/05_mssn_sn/README.md) | `36` | `0` | `35` | `0` | `0` | `S(n)` presentations & `MSS-N` grammar (`TFQ-0333..0342`, `TFQ-0510..0535`, licensed lift depth `0` firewall) |
| 8 | [dag/derivations/06_wdp/](../../../../dag/derivations/06_wdp/README.md) | `641` | `0` | `258` | `0` | `0` | WDP entry interface (`151` primary claims): `WD2` quotient horizon, cochain repair, observer readout, bridge gates (`TFQ-0555`, `0566`, `0570`, `0581`) |
| 9 | atlas/papers/000_genesis/ (`../README.md`, historical path, not in current tree) *(legacy target)* | `2,537` | `29` | `1,001` | `62` | `15` | Existing `000_u0_eschaton` (`156`), `001_pregenesis_mssn` (`71`), `002_sn_mssn` (`12`), `003_u1_genesis` (`255`), `004_genesis_ongoing` (`2,022`), `code` (`5`), `docs` (`7`), `lean4` (`4`), `paper` (`3`), `README.md` (`1`), `.gitkeep` (`1`) |
| 10 | `education/` (excl. `9_omega_engine_documentation/`) | `1,226` | `30` | `781` | `23` | `0` | `000_u0_eschaton` (`13`), `001_pregenesis` (`22`), `002_sn` (`166`), `003_mssn` (`346`), `004_u1_genesis` (`348`), `8_witnessed_difference_programme` (`329`) |

Active cited Lean modules under `fm/lean/` and node entries in `dag/derivation_dag.json` are read-only verification targets where needed to check theorem statements and `#print axioms` boundaries.

---

## 3. Target Unified Paper Outline (`paper.md`, `8` Chapters)

Each claim in `paper.md` carries a five-field header (`Claim ID`, `Status`, `Holds On (Terms)`, `Lean / Code Receipt`, `Obstructed Inference / Countermodel`), separating formal distinction, structural obstruction, operational specification, and performed witnessing, and stating **(task, comparison class, cost measure)** on every lower bound:

1. **Chapter 1 — The Containerless Ground, `Unpointed` Cut & Primitive Difference `(X, D, Z)` (Chunk 1):**
   `<>` byte-vs.-grammar four-state boundary (`OWE-05` open), six separating verbs vs. historical labels, local diagonal zero (`noSameness_ne` without ambient carrier quantification), non-transitive 3-point indiscernibility (`G3` / sandcastle / `near 10 11` blocking single-label quotients), Black-Wall 5-mode boundary table, `S2` $C_2$-torsor vs. pointed initial `D2`.
2. **Chapter 2 — Pre-Genesis Report Fibers & `Genesis` First Separation (Chunk 1):**
   Fiber-constant descent vs. `no_decoder_of_collision` (choice-free forward / witnessed collision; explicit `Classical.choice` boundary noted on historical `history_report_criterion`), homological erasure vs. chain-retraction injectivity, `Genesis` 5-field `(D, F, I, U, Q)` regime, cost-2 unary mark minimum `(2,1)` vs. symmetric endpoint exchange `(3,2)`, and `BypassContact` occasion-bound credit vs. orbit coverage.
3. **Chapter 3 — `S(n)` Witness Tower, `MSS-N` Grammar & Sharp Capacity (Chunk 2):**
   Strict three-way separation of Sense (a) wire section–retraction (`sectionLift`/`retr`/`retract_iff`/`.nonDescent`, `AnswerTransport` $|Q|^{|B|-|A|}$), Sense (b) symmetric group actions, and the witness-tower glyph inventory `g(m)` — preserving `MSS-2 ≠ S(2)`, Postnikov refutation (`snPi0 0 ≠ snPi0 1`), `SnCarrier` mismatch against `1 + g + 3g^2`, inert `snImport`/`mssnImport`, constructive finite pigeonhole + sharp capacity `capSum`, `LawfulLift` / `zeroCost_surj` anti-cheat against `E ⊕ (E × Y)`, and external `Resolves`.
4. **Chapter 4 — Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement (Chunk 2):**
   One-step and bounded-depth lookahead decoder obstructions (`SameReportTree` ↔ `obsTrajectory`), one-copy bit-erasing complementarity (`disturb_no_xor_recovery`), and internal instrument revision separating present-arrangement limits (lifted via legal build/calibrate moves) from structural limits surviving all internal revisions (including mirror reflection parity pooling vs. transverse channel).
5. **Chapter 5 — Finite Obstruction Calculus, Multi-Observer Gluing & Monodromy (Chunk 3):**
   Three-way distinction between local satisfiability and global gluing, constructive quotient equivalence `faithful_iff_noDrift` for `BundleTerms`, `PartialMatching`, `JointAdequate`, 3-patch cyclic monodromy (`no_faithful_carrier` vs. flat control) and cover-refinement invariance (`cover_refinement_preserves_drift`), sender-view conflict chromaticity (`K = 2` needing `3` tags), and discrete $H^1$ / $\ell^1$ repair cochain exactness vs. triangle obstruction.
6. **Chapter 6 — Signed Bell Reconstructions & Negative-Mass Bounds (Chunk 3):**
   Integer CHSH bound (`S ≤ 2` on nonnegative global tables), PR-box non-existence of global distributions, tight signed negative-mass lower bound (`W ≤ 2·N` with constructive tightness witness), and explicit separation of the five distinct `14/5` CHSH objects (Q2 receipt `(3/5, 3/5, 4/5, −4/5)`, isotropic `14/5`, §19.11 `(4/5, 4/5, 4/5, −2/5)`, cleared `decide` inequalities `14*14 < 8*25` & `14 > 2*5`, and Wigner `[3/5, 4/5, 4/5, −3/5]`).
7. **Chapter 7 — Authorization Incompleteness, Capability Triad & Open-Terms Depth (Chunk 4):**
   `split_fiber_blocks_total_authorization` & `AIT-G5c` terminalization boundary (preserving `OWE-4264` open), finite-memory agent access and replay bounds (`agent_exact_boundary`, `agent_replay_no_grant`), step-indexed open-terms execution (`persistent_inability`, `no_finite_certificate_of_open_alternatives`, addressable witness exhaustion `witness_exhaustion_by_D_iff`), and the `Know / Accomplish / Certify` separation (steering without recovery; honest access without injection-safe certification; action-coupled vs. inert self-certification).
8. **Chapter 8 — Direct Typed Interface into the Witnessed Difference Programme (`06_wdp`) (Chunk 4):**
   Clean typed handoff from Rungs 0–5 into `WD2` Moore-machine horizon stabilization, the 4 disjoint FOC pillars, observer completion row counts, `GEN-WDP-73` (`29,771` bounded arena), `TFQ-0581` affine covering inequality `L ≤ N·(2·eps)`, `TFQ-0570` constant-true firewall boundary, and the explicit open-frontier register (`GEN-WDP-O01..O05`, `TFQ-0555`, 15 partial pin `e38945d` seeds, `OWE-05`, `OWE-350`, `R7`/`IMG-10`).

---

## 4. Target `lean4/` (historical path, retired/not in current tree) & `code/` Architecture

### 4.1 `lean4/` (historical path, retired/not in current tree) Module Dependency DAG (Pinned `leanprover/lean4:v4.33.0`, Zero `sorry`, Zero `Classical.choice`)

```mermaid
flowchart TD
    G01["Ch01_GroundAndDiff.lean (Rung 0-1: (X,D,Z), G3, S2/D2, Unpointed)"] --> G02["Ch02_FibersAndU1.lean (Pre-Genesis fibers, Genesis (2,1) minimum)"]
    G02 --> G03["Ch03_SnMssnCapacity.lean (Sense a/b/tower split, pigeonhole, LawfulLift)"]
    G03 --> G04["Ch04_HorizonAndEndogenous.lean (Lookahead, disturbance, self-revision, mirror)"]
    G02 --> G05["Ch05_ObstructionAndGluing.lean (BundleTerms quotient, monodromy, H1/L1)"]
    G05 --> G06["Ch06_SignedBell.lean (CHSH, PR negative mass W<=2N, tightness)"]
    G04 --> G07["Ch07_AuthTriadOpenTerms.lean (Auth, Know/Accomplish/Certify, OpenInterface)"]
    G05 --> G07
    G06 --> G08["Ch08_WdpInterface.lean (WD2/CH11-15/O01-O05 typed boundary export)"]
    G07 --> G08
    G08 --> AUD["Audit_AllAxioms.lean (100% #print axioms census)"]
```

### 4.2 `code/` (historical path, retired/not in current tree) Suite Layout

- `code/controls/` (historical path, retired/not in current tree): deterministic Python controls verifying every finite table, countermodel, capacity packing, monodromy check, CHSH negative-mass witness, replay/open-terms witness, and WDP handoff boundary (including recomposed coverage from existing `code/replay.py` and `0_jeremys_insanity/genesis_original/chain.py`).
- `code/tests/` (historical path, retired/not in current tree): mutation-sensitive `unittest` suite covering positive witnesses, negative controls, claim-ledger 1-to-1 binding checks, link resolution, and Term / Claim Hygiene checks.

---

## 5. Multi-Chunk Execution & Review Cadence

| Chunk | Branch Name (off `origin/main`) | Scope | Blocking Gate Before Human PR Review |
| --- | --- | --- | --- |
| **Chunk 0 / 0.1 (current)** | `genesis-cosmos-atlas-chunk-0` / `-corrections` | Inventory, blueprint, provenance crosswalk (`2,537` rows), per-file caller TSV (`419` rows), refuted/open register (`PGM-031` split), custody verifier, committed Grok rejection records; **zero deletions** | `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers`, zero broken links, zero Claim Hygiene / `Terms` violations, existing Python tests passing |
| **Chunk 1** | `genesis-cosmos-atlas-chunk-1` | `lean4/Ch01..Ch02` + `code/` Rung 0–1 controls + `paper.md` Ch. 1–2 + ledger | Lean `v4.33.0` `-DwarningAsError=true`, 100% `#print axioms`, `code/` tests green, Red-Team audit *(historical path, retired/not in current tree)* |
| **Chunk 2** | `genesis-cosmos-atlas-chunk-2` | `lean4/Ch03..Ch04` + `code/` `S(n)`/capacity/endogenous controls + `paper.md` Ch. 3–4 | Lean `v4.33.0` `-DwarningAsError=true`, 100% `#print axioms`, refutation parity, Red-Team audit *(historical path, retired/not in current tree)* |
| **Chunk 3** | `genesis-cosmos-atlas-chunk-3` | `lean4/Ch05..Ch06` + `code/` gluing/monodromy/CHSH controls + `paper.md` Ch. 5–6 | Lean `v4.33.0` `-DwarningAsError=true`, 100% `#print axioms`, five `14/5` distinction check, Red-Team audit *(historical path, retired/not in current tree)* |
| **Chunk 4** | `genesis-cosmos-atlas-chunk-4` | `lean4/Ch07..Ch08` + `Audit_AllAxioms.lean` + `code/` Auth/OpenTerms/WDP controls + `paper.md` Ch. 7–8 | Lean `v4.33.0` `-DwarningAsError=true`, 100% `#print axioms`, open-row audit, Red-Team audit *(historical path, retired/not in current tree)* |
| **Chunk 5** | `genesis-cosmos-atlas-chunk-5` | Final `README.md`, `paper.md`, `claim_ledger.md`, `change_log.md`; caller retargets; authorized removal of legacy subtrees under `atlas/papers/000_genesis/` | Clean full Lean build + `code/` tests + `check_slices.py` + `test_verify.py` + zero broken active callers *(historical path, retired/not in current tree)* |

---

## 6. Claim Hygiene Summary

1. **What it supports:** Exact pre-Chunk-0 baseline file census across all `10` authorized source roots (`10f3346a48`) together with the `3` mandatory `documentation/grok_passes/` rejection records committed verbatim, defining the 8-chapter architecture and 6-chunk PR sequence.
2. **What it does not support:** Any new mathematical theorem, Lean compilation claim for planned `Ch01`–`Ch08` modules, or completion of open obligations listed in `refuted_and_open_register.md` (historical path, retired/not in current tree).
3. **Narrowest defensible claim:** Chunk 0 / 0.1 establishes the complete file-level map (`2,537` legacy files under `atlas/papers/000_genesis/`), per-file caller census (`419` matched files, `354` editable active paths across `28` areas), and scoped recomposition plan without mutating or deleting any baseline artifact.
4. **Next test needed:** Review and merge Chunk 0 PR #1 on `main`, then execute Chunk 1 (`Ch01_GroundAndDiff.lean`, `Ch02_FibersAndU1.lean`, Rungs 0–1 finite controls, and Chapters 1–2 of `paper.md`).
