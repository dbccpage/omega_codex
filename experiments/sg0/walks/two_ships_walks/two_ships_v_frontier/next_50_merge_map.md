# Next-50 Merge Map & Legacy Provenance (`two_ships_v_frontier`)

**AuthorityEffect:** None.
**Date:** 2027-01-02.

This document records the merge of all 50 steps (`TS-NEXT-001..050`) from the deleted
`004_next_50.yaml` plan into `frontier_prompt.md` as **17 appended triplets (`100–150`)**,
moving the final `SYNTHESIS` step from `100` to **`151`** (151 total scheduled steps).
Original scheduled IDs `001–099` remain unchanged.

## Consolidated loose files (deleted after merge)

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `001_research_record.md` | 27938 | `8a7a765ec5ff6e741e1adc4cf13c418f7ec8235392e28b335589978a3540add1` |
| `002_claim_ledger.json` | 79977 | `dfa7126d32e237c7b9629c9ec38a92c3021dba9db5f2817e802c4eb437bcb507` |
| `003_next_50.md` | 145313 | `247912f19921a89839be7a502c38320fe0893bf25174ba9aff95d61bf8bde5ea` |
| `004_next_50.yaml` | 142618 | `de640567c0ce1774cefe64fe2d73e2ac4bd9d5845601bcede6ba8342056e37f8` |
| `005_source_consolidation.json` | 24807 | `9e31885b9ac37cf110fef40ee0ae897459efae28d22c4409172d65d9b8b1e445` |
| `006_prerequisite_resolution.json` | 74214 | `20dc682c76c1d4979cd53d4eabe5d7655f6c2922a1c613a08cf04be07a7bc46e` |
| `007_review_disposition.md` | 6959 | `5f52edb97f707f86afb0e0c7bd8ed7d352e3dbbc009011d1612f734dd57ed3a8` |
| `d1_spec_and_receipt.md` | 13280 | `fd8f5897687272f1d1d6c666bc8691ca31e3bc76a3a19a8b7820172c9c008733` |
| `validate_and_render_next_50.py` | 42900 | `63fc9a7f1174710cef59da63738185f54dc1e6f7c5d1c75c675a4b024c2378e0` |

## Historical baseline (from `001_research_record.md`)

- Recorded six local replay scripts and a finite `D1` underdetermination witness.
- Identified a 30-round finite-circuit refinement basin.
- Limits: lacks comparable per-step costs, review scores, and a matched control.

## Residual defects carried forward (from `007_review_disposition.md`)

- **Defect A:** CRLF-pinned SHA-256 hashes failed on LF Linux checkouts (8 mismatches in validator).
- **Defect B:** `nano_execution_adapter.py` referenced by `003_next_50.md` §5 did not exist in tree.
- **Defect C:** No regression test suite for `validate_and_render_next_50.py`.
- **Defect D:** Claim-state vocabulary mismatch (`pr2015-compatible-v1` vs `omega_engine_nano/code/claims.py`).
- **Defect E:** No machine-readable adaptive outcome / stride-record schema or owner-level promotion ledger.

## Triplet mapping (`100–150` ← `TS-NEXT-001..050`)

| Steps | Construct | Attack | Ascend | Cards |
| --- | --- | --- | --- | --- |
| 100–102 | TS-NEXT-001: Construct minimal primitive-difference ledger for Two Ships without implicit ambient containers | TS-NEXT-002: Attack D1 leg-split obstruction beyond Nat^4 (TRC-S08); construct countermodel to k=2-only closure | TS-NEXT-003: Ascend to unified trial-ID join combining D1, OP-07, and OP-10 on shared trials | R, K |
| 103–105 | TS-NEXT-004: Audit behavioral quotient vs finite memory sufficiency (RN-029) across Models I, II, III | TS-NEXT-005: Block 1 milestone attack challenging starting sufficiency assumptions | TS-NEXT-006: Ascend by mapping exact Phi_1, Gamma_2, and Xi functionals onto Two Ships obstructions (ANA003-SOLVER-GAP) | R, A |
| 106–108 | TS-NEXT-007: Separate removable defects, residuals, intrinsic obstructions, and unperformed comparisons | TS-NEXT-008: Build family-level lift elimination dual obstruction certificates (attack ad-hoc single counterexamples) | TS-NEXT-009: Ascend by formalizing Obstruction Zeno's Paradox executable refinement-basin detector | R, A |
| 109–111 | TS-NEXT-010: Block 2 milestone: define obstruction-density adaptive stride policy | TS-NEXT-011: Attack additive L1 representations via minimal departure tests (TFQM-05..07, REF-09) | TS-NEXT-012: Ascend by pricing all 7 named terms of the L1-to-L2 Parseval Phase Bridge (TFQ-0006) | R, J |
| 112–114 | TS-NEXT-013: Construct CHSH forcing test (2 vs 2*sqrt(2) vs 4) without Hilbert import (TS-017..019) | TS-NEXT-014: Attack branching capability partial order: Epistemic L1, Boxworld, R-L2, C-L2 (REF-12) | TS-NEXT-015: Block 3 milestone ascent: verify forced quantum capability nucleus | R, J |
| 115–117 | TS-NEXT-016: Compare obstruction shapes: TFQM vs Majorana GF(2) residuals (ANA-300-TFQM vs ANA-311-MAJORANA) | TS-NEXT-017: Connect MUB6 non-existence obstruction (ANA-310-MUB6, N(6)=3) to compositional incompatibility | TS-NEXT-018: Ascend to Fermion Sign Problem (MSP-21, FSP-SWITCHING-NORMAL-FORM) vs L1-to-L2 phase obstruction | J |
| 118–120 | TS-NEXT-019: Construct quantum computation limits under composition (ANA-302-QM-COMPUTATION, QC-ROOT-01, M-R6) | TS-NEXT-020: Block 4 milestone attack: unified vs distinct finite quantum obstructions | TS-NEXT-021: Ascend to relative duration and event correspondence without ambient time (TS-V-05, REF-11) | J, R |
| 121–123 | TS-NEXT-022: Compare observational trace equivalence vs Mazurkiewicz commutation (XZ != ZX) | TS-NEXT-023: Attack OP-10 with adjustable flat transport (holonomy vs curvature pricing) | TS-NEXT-024: Ascend to Lorentzian discrimination and dynamical propagation vs internal memory (REF-06) | R, K |
| 124–126 | TS-NEXT-025: Block 5 milestone: retain flat and nongeometric rivals explicitly | TS-NEXT-026: Attack Action Bridge via Schwinger-Keldysh 4-cycle obstruction C_square (TS-C-08..10) | TS-NEXT-027: Ascend by extracting and checking quartic associator reconstruction G(a,b) in standalone scope | K, A |
| 127–129 | TS-NEXT-028: Resolve mixed compatibility inside Jordan algebras and non-FiniteResponse dressing (tilt_defect, REF-17/18) | TS-NEXT-029: Attack joint separation test: Permitted(flat) U Permitted(circuit) U Permitted(classical) (TS-012, TS-V-10) | TS-NEXT-030: Block 6 milestone ascent: joint QM-GR verdict and Two Ships reconciliation | J, K |
| 130–132 | TS-NEXT-031: Construct standalone witness separating static algebra from dynamical drift Hamiltonian H (TS-ACQ-17) | TS-NEXT-032: Attack exchange-rank universality and curved ADM constraint closure (C != 0) | TS-NEXT-033: Ascend via Lemma 2.2 off-diagonal half-density transport handoff and Lemma 2.3 scope | P, J |
| 133–135 | TS-NEXT-034: Separate removable trace defects from intrinsic anomalies in nonlinear/infinite constraints | TS-NEXT-035: Block 7 milestone attack: forced laws vs supplied empirical constants (alpha, REF-22) | TS-NEXT-036: Ascend by classifying finite-only failures: no_finite_pair and trace-cyclicity loss | P, J |
| 136–138 | TS-NEXT-037: Test refinement-limit compatibility: discrete Regge/lattice (P16/P27, ANA-200) vs continuum closure | TS-NEXT-038: Attack descent compatibility under coarse-graining and continuum closure (TS-ACQ-06) | TS-NEXT-039: Ascend to five-way classification of continuum mathematics in Two Ships | P, K |
| 139–141 | TS-NEXT-040: Block 8 milestone: map finite-to-continuum boundary and open Apeiron obligations | TS-NEXT-041: Attack Symbol Game and Aleph IR modeling inside the Two Ships obstruction calculus | TS-NEXT-042: Ascend via normal forms, operad composition and antibody formation as presentation repair | R, A |
| 142–144 | TS-NEXT-043: Model Woland 22-role retinue and Debt A-J taxonomy as adaptive prompt-family dispatch | TS-NEXT-044: Attack Algorithm Prime, epistemic authority and unresolved obligations (CODA-18 self-hosting, CODA-23) | TS-NEXT-045: Block 9 milestone ascent: does one calculus cover subject and process? | R, All |
| 145–147 | TS-NEXT-046: Compress surviving Block 1-9 findings into smallest defensible generative nucleus | TS-NEXT-047: Attack six-way foundational classification (A through F) of QM, GR, and Computation | TS-NEXT-048: Ascend via uncharted frontier probe: alternative non-Anomalon generative container (ANA-999-FRONTIER) | All |
| 148–150 | TS-NEXT-049: Adversarial challenge to the Anomalon program's foundational assumptions across all blocks | Cross-audit residual PR #2017 defects (CRLF hash portability, nano_execution_adapter gap, PR #2015 claim-state mapping) | TS-NEXT-050: Prepare unified synthesis handoff: impossibility boundaries, open debts and Atlas integration dispatch | All |
