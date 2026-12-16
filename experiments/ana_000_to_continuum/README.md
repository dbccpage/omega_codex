# Finite to Continuum in Omega Codex (`ANA-000` to Continuum)

**[Read the monograph](paper.md)** or start with the [program reading line](ana_000_to_continuum.md). Follow either the [actual-state question](paper.md#owe-10) or the [source of an error bound](paper.md#answer-gap). The [claim ledger](paper_claim_ledger.md) connects each proof and countermodel (`P01`–`P38`) to its sources and 11 Lean receipts, and the [DAG chapter](../../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md) records where the original eight results landed.

## Contents

- [ana_000_to_continuum.md](ana_000_to_continuum.md) — program reading line synthesizing the monograph, terms, counterexamples, and `OWE-10` / `OWE-48` bounds.
- [paper.md](paper.md) — Parts I–VI monograph (*What can two marks on a page determine?*).
- [paper_claim_ledger.md](paper_claim_ledger.md) — claims `P01`–`P38`, inline Lean 4.33.0 replays, DAG records, and 22 witness bindings.
- [circle_haar.lean](circle_haar.lean) — Mathlib `UnitAddCircle` / `AddCircle.haarAddCircle` character and Laurent-polynomial bridge (3 defs, 10 theorems, 1 instance; `OWE-48` remains open for internal reconstruction).
- [meron_source_response.py](meron_source_response.py) — exact `Fraction` and `RationalInterval` transfer traces and three-point finite-difference response enclosures (`authority_effect="None"`).
- [meron_wilsonian_bridge.py](meron_wilsonian_bridge.py) — `WilsonianExtrapolator` in $(1/L)^2$ on canonical meron partition traces (`authority_effect="None"`).
- [check_monograph.py](check_monograph.py) & [test_monograph.py](test_monograph.py) — monograph navigation, DAG/receipt checker, 6 worked-example tests, and 11 edition-control tests.

## Condensed Revision & Inventory Summary

- **Source baseline & discovery scan:** Mathematical source revision `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`; historical discovery checkout `03c9a30c1000621b2a5cae345fd5bdacc988d81e` scanned 958 paths (904 Markdown, 15 primary Lean, 16 Lean context, 23 edition additions: 154 reviewed, 804 incidental pending). The 520 KB raw inventory/TSV dump was condensed into this summary upon moving from `experiments/finite_to_continuum/` into `experiments/hamilton_noether_sources/ana_000_to_continuum/`.
- **2026-11-21 Edition & PR #503 (Rounds 1–3):**
  - Consolidated `OWE-08`, `OWE-10`, `DER-177`, `Q-T1`/`Q-T3`, `PC-1`, `LE-2`, `LE-4`, `P01`–`P24`, and added `P25`–`P38` (primitive dyadic roots `DER-16216` / `OWE-49`, sharp axis square budget `DER-16203` / `OWE-50`, `F5`–`F8`, `circle_haar.lean`, and harmonic tail counterexample `DER-9700`).
  - Scoped `P13` to uniformly continuous extension equivalence and `P27` to rings without zero divisors; bound all 22 claim witnesses and `G1`–`G4` extension edges; excluded fenced code blocks from navigation/evidence tables.
  - `OWE-10` (realized common state on the parties' carrier) and `OWE-48` (internal circle Haar reconstruction) remain `OPEN`.

## Check or Revise

Run from the repository root with Python 3.12 (standard library only):

```text
python experiments/ana_000_to_continuum/check_monograph.py
python -m unittest discover -s experiments/ana_000_to_continuum -p test_monograph.py -v
```

For a change of claim, edit its proof or countermodel in [paper.md](paper.md), keep its permanent claim ID in [paper_claim_ledger.md](paper_claim_ledger.md), and update this edition summary.

## ONE → Aleph → Continuum (Q): retention review

AuthorityEffect: None. Review of the source tree at `63c6241779e5ea6fc88753941f42a98f6f31be05`; no fresh Lean or Python replay.

ONE remains a boundary of admission, not a source of a carrier or arithmetic. The [ONE/Aleph research contract](../one_and_aleph/RESEARCH_CONTRACT.md) and [Aleph claim ledger](../../atlas/papers/000_anomalon_cosmos/ANA-668-ALEPH/paper_claim_ledger.md) govern the post-admission interpretation. Here Q is the rational target; an ordinary real completion is a separate step, not an identification of Q with R or with a dyadic thread space.

| File | Disposition | Reason |
| --- | --- | --- |
| [paper.md](paper.md) | KEEP until Lean coverage | P09–P30, P38 and the realization tests supply the main mathematical spine; not all prose has a current Lean equivalent. |
| [paper_claim_ledger.md](paper_claim_ledger.md) | KEEP | P01–P38, 22 witness bindings, scoped assumptions and countermodels; historical receipts are not fresh builds. |
| [ana_000_to_continuum.md](ana_000_to_continuum.md) | RETIRE AFTER HARVEST | Reading-line synthesis overlaps the paper and ledger; preserve any unique links and open terms. |
| [completion_and_realization.md](completion_and_realization.md) | KEEP for now | Compact statement of the four different completions and the inverse-of-three obstruction; central historical crosswalk points here. Fold into the eventual Lean-backed closure note. |
| [circle_haar.lean](circle_haar.lean) | KEEP SEPARATE | Actual Mathlib circle/Haar bridge, not internal construction and not required for rational closure. Imported `CharacterOrthogonality` and the Mathlib environment need reconciliation; OWE-48 stays open. |
| [circle_haar_import.md](circle_haar_import.md) | RETIRE AFTER HARVEST | Dependency warning only; retain it beside the Lean bridge or in its header. |
| [canonical_aleph_crosswalk.tsv](canonical_aleph_crosswalk.tsv) | RETIRE AFTER HARVEST | Pointer only, no new claim register. The central register's historical paths/revisions are unchanged. |
| [check_monograph.py](check_monograph.py) | RETIRE AFTER REPLACEMENT | Edition/navigation/DAG/receipt audit, not a realization proof; already has broken historical citations and unused inventory routines. Preserve provenance checks in the replacement. |
| [test_monograph.py](test_monograph.py) | HARVEST THEN RETIRE | Six worked examples and eleven edition controls; preserve countermodels and evidence rejection checks before retiring the harness. |
| [meron_source_response.py](meron_source_response.py) | DOWNSTREAM ARCHIVE CANDIDATE | Exact finite-response interval arithmetic; obsolete external imports, not needed for Q closure. Preserve conditional response/error formulas before retirement. |
| [meron_wilsonian_bridge.py](meron_wilsonian_bridge.py) | DOWNSTREAM ARCHIVE CANDIDATE | Three finite traces and extrapolation, not a certified limit; obsolete imports. Preserve the polynomial non-identifiability control and explicit absent remainder bound. |
| [01_refinement.svg](01_refinement.svg) | RETIRE | Restates refinement/residual distinction. |
| [02_thread_and_integer.svg](02_thread_and_integer.svg) | RETIRE | Restates inverse-of-three countermodel. |
| [03_inverse_of_three.svg](03_inverse_of_three.svg) | RETIRE | Same countermodel with exact prefixes. |
| [04_two_names_for_one_half.svg](04_two_names_for_one_half.svg) | RETIRE | Restates thread/value distinction. |
| [05_four_completions.svg](05_four_completions.svg) | RETIRE | Restates comparison-dependent completion table. |
| [paper_change_log.md](paper_change_log.md) | RETIRE AFTER HARVEST | Historical provenance, not mathematical premises; retain commit/receipt references. |
| README.md | KEEP | Minimal index and retirement record; eventually replace with Lean-backed index. |

### Existing Lean seats to reuse

- [ReachableDyadicGrowth.lean](../../fm/lean/Math/FiniteToContinuum/ReachableDyadicGrowth.lean): `reached_iff`, `selected_tower_and_bonds`, `competing_bond_at_order_four`; explicit lift and walk hypotheses, not unconditional dyadic selection.
- [DyadicDualThreads.lean](../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean): `third_thread_not_integer`, `prefix_agrees_with_natural`; compatible prefixes do not realize an integer.
- [SourceRealizationBoundary.lean](../../fm/lean/Math/FiniteToContinuum/SourceRealizationBoundary.lean) and [OriginalStateCriteria.lean](../../fm/lean/Math/FiniteToContinuum/OriginalStateCriteria.lean): source growth, finite refutations, completeness/continuous readings/shrinking fibres; keep the hypotheses explicit.
- [CyclotomicCharts.lean](../../fm/lean/Math/FiniteToContinuum/CyclotomicCharts.lean): `RationalHost`, `Rationalized`, `rationalInclusion`, `rational_injective`, `rational_maps`; Q is supplied by the host, not generated from ONE.
- [EnclosureAlgebra.lean](../../fm/lean/Math/FiniteToContinuum/EnclosureAlgebra.lean): finite enclosure and extrapolation controls; general signed products and transcendental enclosures are not all carried by this module.

### Closure target

1. Specify which source-admitted operations construct the integer and rational carriers; prove the quotient/equality, ring/field operations and their preservation, including nonzero-denominator admission. Check existing Lean before adding anything.
2. Distinguish the constructed rational carrier from the host rational embedding in `CyclotomicCharts.lean`. Identify the missing construction or correspondence rather than declaring Q derived.
3. For an actual analytic continuum, specify a comparison/uniformity and a completion; prove density and the extension/realization obligations separately. Keep the inverse-of-three, mixed-tower, noncommuting lift and topology countermodels. OWE-10 and OWE-48 remain OPEN.

Do not delete substantive sources until the relevant statements, hypotheses and countermodels have explicit elaborated Lean coverage or are deliberately excluded as downstream applications. The retirement classifications above are recommendations, not proof of redundancy or authorization to erase evidence.
