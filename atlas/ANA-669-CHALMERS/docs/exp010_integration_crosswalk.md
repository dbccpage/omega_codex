# Integration Crosswalk — experiments/010 → ANA-669-CHALMERS

**Date:** 2026-12-27. **AuthorityEffect:** None.
**Source:** `experiments/010_the_hard_problem_of_consciousness` at commit `93d98e043548a863be4b022872452cf936c27265` (Jeremy's pin). Verified byte-identical to live `main` at integration — first at `0e3066fb5ddbaa72ed1f488d4c1c80f54a7659c6`, re-verified at `c2a123b100d84480ef08ddc8ba6c42b3b649f075`, and again at the integration branch point `237f66dc1cdf0f3e42d2f230bfdcf3c7f964ba47`: every blob SHA below matches at all four revisions.
**Destination:** `atlas/ANA-669-CHALMERS` (pin `c9831c5b5666d69a645b4fd673ab6c44e5500010`, likewise byte-identical to live main at integration; the three edited destination files re-verified by blob SHA at the PR base).
**Disposition:** the source folder is deleted in the same PR that lands this integration. Every source file is accounted for exactly once in the census below: 20 files carried byte-identical into the new source package, 2 empty files completed at their new home. No credit, attribution, or license file exists in the source folder (checked: the census is the full folder; the only attribution material is author/title frontmatter inside the carried texts, preserved unmodified).

## 1. Census — every source file, read in full in this pass

| # | Source path (under `experiments/010_the_hard_problem_of_consciousness/`) | Bytes | Blob SHA (short) | Disposition in ANA-669 |
| --- | --- | ---: | --- | --- |
| 1 | `paper.md` | 12,109 | `99586be24ec5` | Carried byte-identical → `sources/007_ana000000004_hard_problem/paper.md` |
| 2 | `question.md` | 8,865 | `c87854f1b796` | Carried byte-identical → `sources/007_…/question.md` |
| 3 | `paper_change_log.md` | 0 | `e69de29bb2d1` (empty) | Completed at new home → `sources/007_…/paper_change_log.md` (integration entry) |
| 4 | `paper_claim_ledger.md` | 0 | `e69de29bb2d1` (empty) | Completed at new home → `sources/007_…/paper_claim_ledger.md` (rows HC-01..HC-35) |
| 5 | `code/consciousness.py` | 43,979 | `8128d0cdf6e1` | Carried byte-identical → `sources/007_…/code/consciousness.py` |
| 6 | `code/consciousness_v2.py` | 32,590 | `1860641f96a5` | Carried byte-identical → `sources/007_…/code/consciousness_v2.py`; re-run in this pass (§3) |
| 7 | `code/predict_sign_wall.py` | 1,466 | `6b5a3f90f296` | Carried byte-identical → `sources/007_…/code/predict_sign_wall.py` |
| 8 | `code/proof_engine.py` | 37,130 | `6760caedb9f2` | Carried byte-identical → `sources/007_…/code/proof_engine.py` |
| 9 | `code/quantum_presheaf.py` | 34,717 | `1262cafb95e6` | Carried byte-identical → `sources/007_…/code/quantum_presheaf.py` |
| 10 | `code/run_bound_test.py` | 2,784 | `b93362c8c310` | Carried byte-identical → `sources/007_…/code/run_bound_test.py` |
| 11 | `code/run_classification_test.py` | 1,002 | `870e32b93632` | Carried byte-identical → `sources/007_…/code/run_classification_test.py` |
| 12 | `code/run_cptp_test.py` | 5,582 | `2eeafcc477a1` | Carried byte-identical → `sources/007_…/code/run_cptp_test.py` |
| 13 | `code/run_interaction_test.py` | 3,074 | `e5bf04fc1d30` | Carried byte-identical → `sources/007_…/code/run_interaction_test.py` |
| 14 | `code/run_proof.py` | 1,400 | `18d7c5dbf8e7` | Carried byte-identical → `sources/007_…/code/run_proof.py` |
| 15 | `code/tests/test_consciousness.py` | 35,501 | `667a212bd2cb` | Carried byte-identical → `sources/007_…/code/tests/test_consciousness.py` |
| 16 | `docs/20261227_repair_audit.md` | 18,763 | `fc96a6ce31fe` | Carried byte-identical → `sources/007_…/docs/20261227_repair_audit.md` |
| 17 | `docs/consciousness-cohomological-obstruction.md` | 21,979 | `92e3faece7af` | Carried byte-identical → `sources/007_…/docs/consciousness-cohomological-obstruction.md` (RETRACTED paper, unmodified) |
| 18 | `docs/edge-inconsistency-functional.md` | 15,273 | `71b90933986a` | Carried byte-identical → `sources/007_…/docs/edge-inconsistency-functional.md` |
| 19 | `docs/global-compatibility-filtration-dags.md` | 6,881 | `c1ab30468d14` | Carried byte-identical → `sources/007_…/docs/global-compatibility-filtration-dags.md` |
| 20 | `docs/h1_monotonicity_theorem.md` | 26,323 | `481199efda65` | Carried byte-identical → `sources/007_…/docs/h1_monotonicity_theorem.md` |
| 21 | `docs/sign_problem_sheaf_formulation.md` | 6,160 | `1d3ebca8f066` | Carried byte-identical → `sources/007_…/docs/sign_problem_sheaf_formulation.md` (provenance only; HC-34) |
| 22 | `docs/solution.md` | 12,337 | `0695169a61cf` | Carried byte-identical → `sources/007_…/docs/solution.md` (duplicate body of source `paper.md` with frontmatter, as in the source) |

**Totals reconciled:** 22 source files = 20 carried byte-identical + 2 empty files completed. Carried bodies total 313,554 bytes (sum of the non-empty rows). Every file body above was read in full during this integration; the claim-level mapping is the package ledger (`HC-01..HC-35`).

**Path note:** inside the carried texts, cross-references use the ANA000000004 folder layout of the original problem set (`SOLUTIONS/consciousness_code/…`, `REPAIR-AUDIT-2026-12-27.md`). In this package the corresponding paths are `code/…` and `docs/20261227_repair_audit.md`. Carried texts are unmodified; this note is the path map.

## 2. What was integrated where

- **Source package** (`sources/007_ana000000004_hard_problem/`): the full carried corpus plus its completed claim ledger (HC-01..HC-35) and change log, following the destination's own sources pattern (cf. `sources/006_hard_problem_of_consciousness_v004/` with its paper + ledger + change log).
- **Manuscript** (`paper.md` §8, new appendix): provenance summary, the fence set, and the zombie hypothesis preserved in brief with its label (HC-01/HC-02), pointing here and to CH-11.
- **README** entry table: one row for this package and this crosswalk.
- **Canonical claim register** (`paper_claim_ledger.md`, 62 rows), `capstone_manifest.json`, all receipts, Lean modules, and existing Python suites: **unchanged**. The HC rows live in the package ledger, so no canonical count, anchor, manifest parity, or receipt is disturbed. (`verify_capstone_recertification.py` pins the register at exactly 62 rows against a historical revision; adding canonical rows was therefore rejected in favour of the sources-package ledger the destination already uses for preserved sources.)

## 3. Verification performed in this pass

- `python3 code/consciousness_v2.py` (staged byte-identical copy, Python 3.12, numpy 1.26.4, scipy 1.11.4): **exit 0**, stdout identical to the repair audit's recorded receipt — all six adversarial suites passed (Theorem 1R witness; H¹_quot tree/exact = 0, twisted loop = 1/3; Specker CF(η) = max(0, 1 − 1.5η) at B = 1; CHSH CF = √2 − 1; QMI 0 / 2 bits; Φ_dyn FF = 0, recurrent > 0, split global = 0; non-tautological I₃; comonad laws).
- All 11 carried `.py` files parse-checked (`py_compile`): OK. The remaining modules were **not** executed: they import the external `anomalon_kernel` package, absent from this repository (source audit environment finding, confirmed by inspection of every import line in this census).
- Carried files verified blob-identical to the source pin at staging (git hash-object equality for all 20), and the source and destination trees verified unchanged between Jeremy's pins and live main.
- Destination regression spot-check: the edits to ANA-669 `paper.md`, `README.md`, and `paper_change_log.md` are additive (one appendix, one table row, one change-log entry); no existing claim text, anchor, or count was modified.

## 4. Collisions and existing owners (checked before integrating)

- **CH-11 / CH-08..CH-10 / `sources/chalmers_v1/chalmers_no_zombie.md`** — ANA-669's canonical zombie/bridge material (pointwise pullback route). The experiments/010 zombie argument is a different, earlier route (cohomological functoriality), refuted as a proof in its own audit. It is preserved as HC-01/HC-02 and does not duplicate, discharge, or contradict CH-11.
- **`sources/006_hard_problem_of_consciousness_v004/`** — an earlier hard-problem paper using a genuine H¹ of an activity presheaf under an explicit scope fence. The experiments/010 code's "H¹" is Δ₀ (HC-28); the two functionals are different objects and neither paper's results transfer to the other. Name-collision risk is recorded here so the two are not conflated later.
- **ANA-320 (sign problem)** — canonical owner of the sign-problem material. `docs/sign_problem_sheaf_formulation.md` and `code/predict_sign_wall.py` are carried for provenance only (HC-34), not integrated into ANA-669's claims.
- **ANA000000004 problem set** (`experiments/.anomalon_problem_sets/ANA000000004-…`) — the same corpus in its original layout, repaired 2026-12-27; experiments/010 is the standalone copy integrated here. This integration does not touch the problem-set folder.
- Open PRs at integration time (#1776, #1777, #1778): no overlap with either path (file lists checked).

## 5. What was NOT integrated, and why

- **Sign-problem claims** — not ANA-669 material; owner ANA-320 (HC-34). Carried byte-identical only.
- **The monotonicity §6 computational table as evidence** — not reproducible in this repository (`anomalon_kernel` absent); ledgered SUPPLIED (HC-27), not promoted.
- **`test_consciousness.py` as verification** — not runnable here and internally inconsistent at one test (HC-32); carried as provenance, parse-checked only.
- **No Lean** — the source contains no Lean; none was invented. No row in the package ledger is kernel-checked.
- **No new canonical-register rows** — see §2: the 62-row register, manifest, and receipts are a pinned capstone surface; the package ledger carries the HC rows instead.
