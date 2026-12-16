# Aleph to dynamics

**AuthorityEffect:** None.

Reading order is not a proof dependency. This package does not own a second cosmos.

## Reading order

1. Witnessed difference, before a trajectory. See `_images/ascent/00_admission.svg` and `01_second_report.svg`. Those two plates use no geometric arrows.
2. [Virtual work](virtual_work_from_difference.md), where variation, a fixed background, and a signed response are supplied.
3. [Program note](ana_001_to_dynamics.md) and [Hamilton–Jacobi note](ana_001_to_hamilton_jacobi.md).
4. [Manuscript](paper.md) and [claim ledger](paper_claim_ledger.md).
5. Picture record in `_images/v5/`. The v5 manifest at the package root still pins the byte hashes of those files. This pass moved them and did not rerender them.

## Verification boundary

`lean4/HamiltonJacobi.lean` is Init-only. The new theorems are the cleared integer defect, its nonnegativity for `m ≥ 0`, the equality criterion when `m ≠ 0`, the endpoint collision `2` versus `4`, and a call to the existing `best_append` on those two supplied costs.

The rational cost `K(u,h) = m u^2 / (2 h)` is not constructed inside the Lean file. A continuum is not imported. Quadratic action is supplied. Composition alone does not select it. The free-particle Hamilton–Jacobi equation is recovered only after a scalar clock, a quadratic action, and a smooth completion are recorded as supplied terms.

`best_append` minimizes a supplied edge cost. It does not say that the least cost between reported endpoints is the history that occurred.

## Relational clocks

Action here is read from comparisons between changes, not from a trajectory inside a supplied time coordinate. `fm/lean/Aleph/0.4.1.2.0.RelativeClocks.lean` already has `no_common_clock`. That theorem is not this defect identity. A variational form with an extra parameter remains a candidate.

The claim rows live in `atlas/papers/000_anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv`. `docs/canonical_aleph_crosswalk.tsv` is a pointer, not a second register.

## Checks

From `lean4/`, with Lean 4.33.0:

```text
lean HamiltonJacobi.lean
```

This README does not report that command. Run it and keep the output.
