# Omega Codex Cosmos Atlas — Canonical Claim Ledger

**AuthorityEffect:** None.
**Status:** Chunk 0 Schema & Reserved Slot Skeleton (`0` new `DERIVED` claims asserted in Chunk 0).
**Baseline Revision:** `origin/main` at `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`).

---

## 1. Five-Field Canonical Claim Record Schema

Every substantive claim added to `paper.md` across Chunks 1–4 MUST have a matching entry below with all five fields populated:

1. **`Claim ID` & `Status`:** Unique band ID (`GCA-C<chapter>-<index>`) and verified status (`DERIVED_CONSTRUCTIVE`, `DERIVED_WITH_DECLARED_CHOICE`, `FINITE_CONTROL`, `STRUCTURAL_OBSTRUCTION`, `REFUTED`, `OPEN`, or `WITHDRAWN`).
2. **`Holds On (Terms)`:** Explicit caller/party supplies (`Terms`, `holds_on`, `supplies_terms`) required for the statement to count, plus `(task, comparison class, cost measure)` whenever stating a minimum or lower bound.
3. **`Lean / Code Receipt`:** Exact Lean 4 module + theorem symbol (with `#print axioms` dependency tuple under `leanprover/lean4:v4.33.0`) and/or `code/` test symbol.
4. **`Obstructed Inference / Countermodel`:** Concrete witness or countermodel showing which stronger reading fails when a term is dropped.
5. **`Provenance & Boundary Link`:** Upstream DAG node IDs, paper claims, or explicit fences in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

Formal distinction, structural obstruction, operational specification, and performed witnessing remain separated in every row.

---

## 2. Reserved Chapter Claim Bands (Chunks 1–4)

| Chapter & Band | Target Chunk | Status in Chunk 0 | Scope & Mandatory Boundary Cross-Link |
| --- | --- | --- | --- |
| `GCA-C1-*` (Ground, `<>` Grammar, `(X, D, Z)`, `G3`, `S2`/`D2`) | `Chunk 1` | `PLANNED_CHUNK_1` | Must keep `U0` quiet `"I am"` prose-only and `OWE-05` open per [refuted_and_open_register.md](docs/refuted_and_open_register.md). |
| `GCA-C2-*` (Pre-Genesis Fibers, Homology, `U1` `(2,1)` Min, `BypassContact`) | `Chunk 1` | `PLANNED_CHUNK_1` | Must record `Classical.choice` vs. choice-free split and keep `(3,2)` exchange separate. |
| `GCA-C3-*` (`S(n)` Sense a/b/Tower, `MSS-N`, `capSum`, `LawfulLift`) | `Chunk 2` | `PLANNED_CHUNK_2` | Must enforce `MSS-2 ≠ S(2)`, Postnikov refutation (`TFQ-0520`), and inert import fences. |
| `GCA-C4-*` (Dynamic Lookahead, Disturbance, Endogenous Self-Improvement, Mirror) | `Chunk 2` | `PLANNED_CHUNK_2` | Must separate internal build/calibration limits from structural limits surviving all internal moves. |
| `GCA-C5-*` (FOC Cochain Exactness, `BundleTerms`, Cyclic Monodromy, Chromaticity) | `Chunk 3` | `PLANNED_CHUNK_3` | Must keep local vs. global gluing, `cover_refinement_preserves_drift`, and disjoint FOC pillars honest. |
| `GCA-C6-*` (Signed Bell, PR Negative Mass `W ≤ 2·N`, Five `14/5` Separation) | `Chunk 3` | `PLANNED_CHUNK_3` | Must distinguish the five `14/5` CHSH objects; no Hilbert/Tsirelson overclaim. |
| `GCA-C7-*` (Auth Incompleteness, `Know / Accomplish / Certify`, `OpenInterface`) | `Chunk 4` | `PLANNED_CHUNK_4` | Must preserve `OWE-4264` and `TFQ-0330` open boundaries alongside finite `agent_exact_boundary` / `OpenInterface`. |
| `GCA-C8-*` (Direct WDP Handoff Interface: `WD2`, `GEN-WDP-73`, `O01..O05`) | `Chunk 4` | `PLANNED_CHUNK_4` | Must preserve `GEN-WDP-O01..O05`, `TFQ-0581` linear `L ≤ N·(2·eps)`, `TFQ-0570` constant-true firewall, and `15` partial seeds open. |

---

## 3. Baseline Registry (Chunk 0 Pre-Audit)

- **Legacy Claims Tracked Without Modification:** Existing [paper/paper_claim_ledger.md](paper/paper_claim_ledger.md) (`E-01..E-08`, `WDP-P000-*`, `WDP-P001-*`, `PGM-*`, `SN-*`), [dag/derivations/01_pregenesis/CLAIM_LEDGER.md](../../../dag/derivations/01_pregenesis/CLAIM_LEDGER.md) (`522` primary claims), [dag/derivations/03_finite_obstruction/CLAIM_LEDGER.md](../../../dag/derivations/03_finite_obstruction/CLAIM_LEDGER.md) (`91` primary claims), and [dag/derivations/06_wdp/README.md](../../../dag/derivations/06_wdp/README.md) (`151` primary claims) remain untouched in Chunk 0.
- **Open Obligations Pinned Before Recomposing:** All withdrawn/killed items, refutations, and `OPEN` obligations are catalogued in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

---

## 4. Claim Hygiene Summary

1. **What it supports:** Establishes the mandatory 5-field claim schema, separates the `GCA-C1..C8` chapter bands across Chunks 1–4, and links the recomposed ledger directly to the anti-inflation register in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).
2. **What it does not support:** Any `DERIVED` claim status in Chunk 0, or discharge of any open obligation inherited from legacy directories.
3. **Narrowest defensible claim:** Zero claims are promoted or retired in Chunk 0; the ledger skeleton locks the schema and open-obligation fences before Chunk 1 implementation starts.
4. **Next test needed:** Populate `GCA-C1-*` and `GCA-C2-*` rows in Chunk 1 with verified Lean `v4.33.0` `#print axioms` footprints and passing `code/` test names.
