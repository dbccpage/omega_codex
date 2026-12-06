# Slice #1 recommendation: TFQ-0581 covering sentence

Status: applied 2026-12-05 to `dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md` §1.2 only. No Lean file was created. No archive file was edited.

This is the one change recommended for author sign-off before any further Pass 5–7 edit. The two review deposits beside this note are `grok_passes_0-4_results.md` and `grok_passes_5_plus_results.md`. Those deposits are read-only inventories. They are not claim cards, and they do not discharge a register row.

## Target

`dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md`, section 1.2, the last sentence of the formal statement. Keep `PROVED_LEAN`. Do not retarget the citation. The cited module is present:

`fm/lean/WitnessedDifference/WdpBatch6.lean`

Carrier of `classifyThickenedAffine`: `Int`. Theorem `thickened_affine_dyadic_covering_bound` is at lines 126–129.

## Defect

Section 1.2 currently ends:

> The number of dyadic intervals required to cover the support is bounded by $2 + \lceil (c_1 - c_0)/\varepsilon \rceil$.

No copy of `thickened_affine_dyadic_covering_bound` states that ceiling. The proved conclusion is

```lean
theorem thickened_affine_dyadic_covering_bound (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps) (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps)
```

## What stays

Leave the separated-case classifier and the open-gap abstain. Under the paragraph’s hypothesis $c_0 + \varepsilon < c_1 - \varepsilon$, which is the same separation as `c0 + 2 * eps < c1`, those two sentences match the `if`. The overlap interval $[c_1 - \varepsilon, c_0 + \varepsilon]$ is empty in that regime. It is the abstain set only when separation fails (`thickened_affine_boundary_abstains`, lines 86–88).

Do not rewrite section 1.5. Do not add a $k > 1$ sentence or a Lebesgue or Gaussian sentence. Section 1.3 already admits only rational 1D intervals and dyadic subdivision bounds. Do not call the `Int` module a rational classifier. The phrase “rational threshold centers” in the same paragraph names the Rat and Rust carrier and is outside this sentence. Do not retarget the card onto `fm/lean/Archive/WdpBatch6.lean` or onto `atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch6.lean`. Those Rat twins agree on the branches. They are not the cited file.

The missing Python path `code/python/src/wdp/discrete_gauge_and_topology.py` is a separate defect. It is not this slice.

## Replacement sentence

Delete only the ceiling sentence and put this in its place:

> If a segment of length $L$ is covered by $N$ cells of width $\mathrm{cellWidth}$, with $N \ge 0$, $\mathrm{cellWidth} \le 2\varepsilon$, and $L \le N \cdot \mathrm{cellWidth}$, then $L \le N \cdot (2\varepsilon)$.

The sentences before it stay, including the open-gap abstain.

## Dependency, size, risk

Dependency: none. Size: one sentence. Risk: low while `PROVED_LEAN` stays and the classifier sentences stay. Editing the archive conjecture file, creating a Lean file, or opening `tfq_0582`, `tfq_0583`, `tfq_0584`, or `tfq_0587` is outside this slice.

## Verification and negative control

After sign-off, diff that one sentence against `fm/lean/WitnessedDifference/WdpBatch6.lean:126-129`. Compare the Rat twins only as agreement of the inequality, not as the cited carrier. No Lake build and no Cargo run is required for this prose sentence.

Negative control: the proved conclusion contains no ceiling. Under `c0 + 2 * eps < c1`, a reading far to the left of $c_0 + \varepsilon$ is `DECIDE_0`, and the overlap interval is empty.
