# What can the grid's two reported costs tell us?

AuthorityEffect None

## Statement

A report can answer one question exactly and leave a second question undecidable from the same data. In the eight-square grid construction, knowing how many rectangles carry each digit gives the two total bandwidths. Knowing those totals suffices to choose the cheaper of the two supplied networks. Even the pair of totals can lose the contribution of a particular pattern to the final integer sum.

## Holds On (Terms)

Use the ETH proof package's construction with three rows, three columns and three-bit edge words. There are three unordered row pairs and three unordered column pairs, hence nine rectangles. Read the digits in row-pair-major order. At width three there is one three-bit block, so each rectangle has digit 0 or 1. The two choices of *network* are a single row decomposition and its transpose. The cost below is total incident bandwidth, in bits. The signed value below is a summand for fixed input tables.

| Digit | Row capacity | Column capacity |
| --- | ---: | ---: |
| 0 | 4 | 6 |
| 1 | 6 | 4 |

These numbers use the supplied clipped widths with $t=1$. Straight edges contribute 54 bits. Each rectangle capacity is charged twice. For a pattern with $k$ ones, the two totals are $126+4k$ and $126+4(9-k)$. Thus the cheaper whole network costs $126+4\min(k,9-k)$. Choosing the cheaper cut separately in each rectangle gives 126 for every pattern. At four ones that understates the cheaper supplied network by 16 bits. A mixed construction would need its own interface and evaluation proof. [Source definitions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/statements/EightSquareStatement.lean#L76-L98) · [Source network choice](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/Level/Defs.lean)

## Discharges / Extends

Compare patterns with ones at rectangle indices `{0,1,2}` and `{0,4,8}`. Each has three ones. Each reports 138 row bits and 150 column bits. Their three row-pair loads are respectively `[27,21,21]` and `[23,23,23]`. The first row pair sees three straight three-bit words and, respectively, three six-bit cuts or one six-bit cut and two four-bit cuts.

Here is a question those identical totals cannot answer even when the input tables are fixed. At each grid point take a node table that is one on one specified list of half-edge labels and zero elsewhere. Assign zero to every straight port and every ordinary rectangle port. On rectangle 1 alone assign the ordered ports $(x,y,u,v)=(0,0,b,b)$, where $b=(1,0,0)$. Each diagonal pair belongs to one rectangle, so these prescriptions define simultaneous node tables. Only the selected setting contributes in the grid sum. The ordinary rectangles have $R=C=1$. At rectangle 1 the row piece has $R=-1$, from $\sigma(0,0)\sigma(b,b)$, and the column piece has $C=+1$, from $\sigma(0,b)\sigma(b,0)$. Digit 0 takes the constant coefficient $R$ and digit 1 takes $C$.

| Pattern | Row total | Column total | Digit at rectangle 1 | Signed contribution |
| --- | ---: | ---: | ---: | ---: |
| First three positions | 138 | 150 | 1 | +1 |
| Main diagonal | 138 | 150 | 0 | −1 |

For these tables, exactly 256 contributions have each sign. Their sum is zero, as the special ports violate the crossing equality. Changing the special ports to all zeros makes all 512 contributions one. Dividing their sum by the supplied normalization $2^9$ returns one. This illustrates the question in Jeremy H. Carroll's projection paper in a different setting. If two allowed inputs have the same record, can the requested answer differ? Here the answer depends on whether one asks about total bandwidth, the load on a named pair or a signed term. [Carroll's projection paper](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Source block identity](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/SecCrossing_Blocks.lean)

## Counterexamples / Excluded Scope

The mixed-digit cost gap obstructs interchanging a sum and a minimum. The opposite-sign pair obstructs any decoder from the two totals to individual signed terms on the stated tables. The normalized sum uses every pattern. Its exactness can coexist with information loss on individual summands. Neither finite example settles the complexity of 3-SAT or reconstructs the supplied construction from U0. Its integers, signs, Boolean blocks, fixed ordering, node tables, direction choice, costs and normalization are imported terms. The source's exponent limit quantifies over positive target exponents. Its per-level selection uses a classical existence witness, and its step bounds price specified query operations.

## Lean / Rust / Receipt Pointers

The local Lean proof gives the width-three table, the global minimum for arbitrary counts, the two costs, a named load, the signs and the impossibility of a cost-only decoder on nine-digit patterns. Rust independently sums over each of the eight shared labels, checks all 4,096 four-block inputs and enumerates every pattern, including moving the exceptional rectangle through all nine positions. The source packet records the 26 module readings and their imports individually. The paper and the upstream proof package are credited to Claude (Anthropic) and Anthropic, PBC. The comparison of patterns, fixed-table example, Lean proof and Rust checks here are local work. [Lean](../../lean/ComputationReview/GridPatterns.lean) · [Rust](../../rust/src/grid_patterns.rs) · [Source readings, term routes and native results](grid_patterns.json)
