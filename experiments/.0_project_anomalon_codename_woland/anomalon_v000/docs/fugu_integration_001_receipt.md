# Anomalon Adversarial Mathematical Integration 001 — Receipt

AuthorityEffect: None.

This receipt summarizes the Lean 4.35.0 (`Init`-only) integration of the six Fugu derivations (`001`–`006`) into `AnomalonV000` on branch `anomalon/fugu-integration-001` (base commit `f2e940037de9a574fc492dc567696a96999b3783`). The full machine-readable declaration ledger (all 343 source declarations) lives in [`fugu_integration_001_receipt.json`](fugu_integration_001_receipt.json).

## Source Files (Preserved Untouched)

| Source | Lines | Declarations | SHA-256 | Epistemic Note |
|---|---:|---:|---|---|
| `001_monotone_acquisition.lean` | 602 | 43 | `CD5B00A7A43A8576E328889099C06C6DC51E016C752ED1C272868377E0FA1C48` | `SUPPLIED` — Monotone acquisition, clutter/blocker duality, minimal obstructions. Source contains 5 elaboration errors (lines 337, 366, 368, 370, 468) yielding 4 sorryAx theorems, plus monolithic Mathlib import and 7 Mathlib duplications. |
| `002_optimal_counterexample_acquisition.lean` | 686 | 61 | `2C6D2904C5779AD75F0665CA0768EA14EE60C165CCAE69A0A46A7D2688A361F5` | `SUPPLIED` — Optimal counterexample-guided acquisition (CEGAR). Source uses noncomputable Finset.toList in allCandidates and leaves upward-closure of ObstructionOracle implicit. |
| `003_protected_repair_cuts.lean` | 475 | 45 | `58C0F095FEB850AC7CE32CC1848AA5EDE545F87695C1F09732E4D35811DC883E` | `SUPPLIED` — Protected reachability, negative obstructions, and capability cuts. Source is truncated at line 475 mid-statement of protectedRepair_singleton_iff_path; multi-initial/multi-target tail incomplete. |
| `004_adversarial_repair.lean` | 790 | 76 | `05E5B39B771600F9185D0BB7FA349D8CCF16A136B4A1CE6E98CEE80422A11684` | `SUPPLIED` — Finite two-player adversarial reachability/safety arenas. Source imports Mathlib and omits explicit infinite-branching separation from omega-iteration winning region. |
| `005_acyclic_globalization.lean` | 649 | 90 | `839F229DB40447FBB956E3A972C3FE3B79E67AB5C3FE56CD892096380BA9FE64` | `SUPPLIED` — Relational join, projection, running intersection, and acyclic globalization. Source omits classical on line 154 (gluedAssignment), uses noncomputable Finset.toList in allAssignments, and lacks a multi-node ScopeTree globalization theorem. |
| `006_obstruction_hypergraph_realization.lean` | 312 | 28 | `89186FEC7D63C452438D872A211479F7B126845819E7198A1D7560AAF43C85BB` | `SUPPLIED` — Obstruction hypergraph realization and minimum assignment-space cardinality. Source imports Mathlib, imposes a vacuous positive-weight assumption in weightedRealizes_iff, and restricts minimalIncompatible_iff_mem to clutters. |

## Verification Summary (`CHECKED`)

- **Toolchain:** Lean `4.35.0`, `Init`-only, `autoImplicit = false`, zero Mathlib.
- **Codex overlap:** Draft PR #1803 (`origin/codex/anomalon-completion`, `54c21ca0cd5cac6eafa7dfe3fd8495775cc0a439`) touches separate modules; zero overlap with the four new integration modules or `Core.lean`/`Acquisition.lean` additions.
- **Build:** `lake build` exited `0` (21 jobs, 0 errors, 0 warnings across 18 library modules + root + `AxiomAudit`).
- **Forbidden-construct scan:** `LIB_MODULES=18`, `FORBIDDEN_HITS=0` (zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `import Mathlib`).
- **Axiom audit:** `lake env lean AnomalonV000/AxiomAudit.lean` exited `0`; `347` audited declarations, `0` disallowed axioms, `0` error lines.

### Grouped Axiom Counts

| Axiom Set | Count |
|---|---:|
| `Classical.choice, Quot.sound` | 4 |
| `Classical.choice, Quot.sound, propext` | 92 |
| `NONE` | 83 |
| `Quot.sound` | 8 |
| `Quot.sound, propext` | 114 |
| `propext` | 46 |

## Source Declaration Dispositions (343 Total)

| Classification | Count |
|---|---:|
| Existing canonical definition | 6 |
| Existing equivalent definition | 16 |
| Existing theorem | 22 |
| Genuine generalization | 3 |
| Independent new result | 167 |
| Redundant representation | 10 |
| Specialization of an existing theorem | 119 |

## Integrated Modules

- `AnomalonV000/Core.lean` — computable list/injectivity combinatorial lemmas (`allSubsets_length`, `allSubsets_nodup`, `list_length_le_of_inj`, `list_surj_of_inj_eq_length`).
- `AnomalonV000/Acquisition.lean` — `002` CEGAR completeness over computable `BitSet.allSubsets`, upward-closure characterization, exponential complement-oracle separation, and unsound/suboptimal countermodels.
- `AnomalonV000/GeneralRepairAndGames.lean` — completed `003` cut hierarchy, `004` adversarial arenas via `InfiniteFixedPoints.kleene_lfp_eq`, `detArena` embedding, and infinite-branching separation.
- `AnomalonV000/GeneralGlobalization.lean` — repaired `005` Running Intersection, `ScopeTree` globalization, `TDNode` bridge, and computable leaf extension.
- `AnomalonV000/ObstructionRealization.lean` — `006` executable realization, non-clutter minimal-edge theorem, sharpened weighted lower bound, `001`–`006` complement duality, rigidity vs non-uniqueness, `2^m` matching-clutter lower bound, restriction/disjoint-product laws, and quotient-failure countermodel.
- `AnomalonV000/CrossDerivationSynthesis.lean` — obstruction vs repair separations, acquisition pipeline separations, composition laws, packing vs transversal gap, weighted budget gap, `ProtectedPath` category laws, non-RIP non-associativity, and six-way origin separation.

## Antibodies & Open Obligations

- Ten scoped antibodies (`FUGU-AB-01` through `FUGU-AB-10`) are recorded in the JSON receipt alongside their Lean declarations and minimal countermodels.
- Four unresolved obligations (`OPEN-FUGU-01` through `OPEN-FUGU-04`) remain `OPEN` (transfinite ordinal arena ranks, asymptotic complexity separations, general-carrier partial-observation synthesis, and non-acyclic hypergraph decomposition).

## Claim Hygiene Summary

1. **What this supports:** Under Lean 4.35.0 (`Init`-only) terms, all 18 `AnomalonV000` modules compile without errors, warnings, `sorryAx`, or custom axioms, and all 343 declarations from Fugu `001`–`006` have explicit dispositions backed by finite Lean theorems and countermodels.
2. **What this does not support:** It does not establish empirical claims about real language models, asymptotic Turing-machine complexity bounds, transfinite winning-rank characterizations, or general-carrier partial-observation synthesis beyond the stated finite definitions.
3. **Narrowest defensible claim:** The six supplied Fugu derivations have been audited, repaired where finite Lean terms allow, unified with existing `AnomalonV000` primitives, and checked by Lean 4.35.0 with zero disallowed axioms across 347 audited declarations.
4. **Next test needed:** Review and integrate PR against `main` (checking interaction with Codex Draft PR #1803 once ready), then formalize `OPEN-FUGU-01` (ordinal ranks for unbounded branching) or `OPEN-FUGU-04` (minimal auxiliary distinctions for non-acyclic hypergraphs).

## Git and PR Metadata

- Code commit: `94e327b74690af3ed8b7bf6713c02f0b6a19938a`
- PR: `#1809` — https://github.com/dbccpage/omega_codex/pull/1809 (not merged)
