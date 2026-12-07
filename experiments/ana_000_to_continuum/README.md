# Finite to Continuum in Omega Codex (`ANA-000` to Continuum)

**[Read the monograph](paper.md)** or start with the [program reading line](ana_000_to_continuum.md). Follow either the [actual-state question](paper.md#owe-10) or the [source of an error bound](paper.md#answer-gap). The [claim ledger](paper_claim_ledger.md) connects each proof and countermodel (`P01`–`P38`) to its sources and 11 Lean receipts, and the [DAG chapter](../../../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md) records where the original eight results landed.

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
python experiments/hamilton_noether_sources/ana_000_to_continuum/check_monograph.py
python -m unittest discover -s experiments/hamilton_noether_sources/ana_000_to_continuum -p test_monograph.py -v
```

For a change of claim, edit its proof or countermodel in [paper.md](paper.md), keep its permanent claim ID in [paper_claim_ledger.md](paper_claim_ledger.md), and update this edition summary.

