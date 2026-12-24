# DER-16204: Integer and rational potentials on a graph forest

- **Statement** If each edge occurrence can be cut off from its other endpoint while preserving the sides of all remaining edges, every weighting is a potential difference over the integers and the rationals. The cited no-return-walk handoff also establishes both specializations directly. The Rust census checks edge lists of length 0 through 2 on vertices 0 through 2, with integer weights from -2 through 2 and reduced rational weights whose numerator is from -2 through 2 and whose denominator is 1 or 2: every such list that meets the cut condition has a potential, built by the same recurrence as the Lean proof, whose edge differences recover those weights; that census does not decide the claim for every forest or every weighting.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-3022 is the historical obligation discharged on its stated terms by the Lean module. This note records the finite census. It does not replace `potential`, `integer_exact`, or `rational_exact`.
- **Counterexamples / Excluded Scope** countermodel: a vertex other than 0, 1, or 2. obstructs: reading the census as every graph. countermodel: an edge list of length 3 or greater. obstructs: reading the census as every forest. countermodel: an integer weight outside -2 through 2. obstructs: reading the census as every integer weighting. countermodel: a rational pair other than the seven reduced weights -2/1, -1/1, -1/2, 0/1, 1/2, 1/1, and 2/1, including the unreduced spelling 2/2. obstructs: reading the census as every rational weighting. countermodel: a loop, a repeated direction, and a digon. obstructs: reading a failed cut as a potential row.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/ForestCutPotential.lean) · [Rust census](../../../code/rust/math/information_theory/succession/forest_cut_potential.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/ForestCutPotential.json)

## Census

An edge is a triple `(u, v, w)`. A list meets the cut condition when each occurrence `(u, v, w)` has a side `s` with `s(u) = false`, `s(v) = true`, and `s(x) = s(y)` for every other occurrence `(x, y, _)`. The side in this census is the least mask on `{0, 1, 2}`.

The recurrence is the one in `potential`. The empty potential is `0`. For a head `(u, v, w)` with tail potential `p` and cut `s`,

\[
t = w - (p(v) - p(u)),
\]

and the new potential is `p(i) + t` when `s(i)` is true and `p(i)` otherwise. On a list that meets the cut condition, the resulting value `q` satisfies `q(v) - q(u) = w` on every edge.

The endpoint pairs on `{0, 1, 2}` number `9`. Lists of length `0` through `2` number

\[
\sum_{k=0}^{2} 9^k = 91.
\]

The cut condition holds for `31` of them: `1` empty list, `6` non-loops, and `24` ordered pairs of non-loops on distinct unordered endpoint pairs. The three loops fail, and so do the `12` ordered pairs that repeat an unordered pair.

Integer weights `-2` through `2` give `45` edges and

\[
\sum_{k=0}^{2} 45^k = 2071
\]

lists, of which

\[
1 + 6 \cdot 5 + 24 \cdot 25 = 631
\]

meet the cut condition. The census checks `1230` edge differences on those `631` lists. Each difference equals the stored weight.

The seven reduced rational weights give `63` edges and

\[
\sum_{k=0}^{2} 63^k = 4033
\]

lists, of which

\[
1 + 6 \cdot 7 + 24 \cdot 49 = 1219
\]

meet the cut condition. The census checks `2394` edge differences on those `1219` lists. Each difference equals the stored weight. The subtraction is exact. The potential of the path with weights `1/2` then `1`, using the least mask, is `0` at vertex `0`, `1/2` at vertex `1`, and `3/2` at vertex `2`. The coordinate `3/2` is not one of the seven edge weights.

The receipt `ForestCutPotential.json` records Lean 4.33.0 and allows `propext` and `Quot.sound` on `potential`, `integer_exact`, and `rational_exact`. This note does not add a theorem. The claim on every forest and every weighting remains the Lean proof.

## Atlas summary

Source: [der_16204_forest_cut_potential.md](atlas_summaries/der_16204_forest_cut_potential.md).

The Lean module `WitnessedDifference.ForestCutPotential` is unchanged. `potential` builds a value on the vertices by induction on the edge list. The empty list is the zero potential. On a nonempty list the tail potential is already a difference for the tail, a side cuts the head off from the tail, and the true side is translated by the head weight minus the tail difference. `integer_exact` and `rational_exact` are that statement for integer subtraction and for rational subtraction. The receipt allows only `propext` and `Quot.sound`.

The Rust census is `code/rust/math/information_theory/succession/forest_cut_potential.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. It uses checked integers and reduced rational pairs. No floating quotient is built.

- Task: check the cut condition and the potential recurrence on a finite set of edge lists. Comparison class: vertices `0` through `2`, and ordered lists of length `0` through `2`. Cost: one search over the eight sides of `{0, 1, 2}` at each occurrence. There are `91` endpoint lists. The empty list, the `6` non-loops, and `24` ordered pairs of non-loops on distinct unordered endpoint pairs meet the cut condition (`31` lists). A loop does not. A repeated direction and a digon do not. Vertex `3` is not a row. Length `3` is not a row.
- Task: check integer weights on those lists. Comparison class: weights `-2` through `2`, so `45` edges and `2071` lists. Cost: the cut search at each of the `4095` occurrences, then the recurrence and a difference check on each edge of each list that meets the cut (`631` lists, `1230` differences). Each of those differences equals the edge weight. An integer outside `-2` through `2` is not a row.
- Task: check reduced rational weights on those lists. Comparison class: numerator `-2` through `2` and denominator `1` or `2`, in lowest terms: `-2/1`, `-1/1`, `-1/2`, `0/1`, `1/2`, `1/1`, `2/1`. That is `63` edges and `4033` lists. Cost: the cut search at each of the `8001` occurrences, then the recurrence and a difference check on each edge of each list that meets the cut (`1219` lists, `2394` differences). Each of those differences equals the edge weight. The unreduced spelling `2/2` is not a row. Denominator `3` is not a row. A potential coordinate may leave the weight table: the least-mask potential of the path with weights `1/2` and `1` is `0`, `1/2`, `3/2`.

The dossier is `dag/derivations/08_spine/der_16204_forest_cut_potential.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/ForestCutPotential.json`. The claim for every forest and every weighting remains the Lean proof.
