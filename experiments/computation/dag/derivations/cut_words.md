# When does a prefix determine the whole word?

AuthorityEffect None

## Statement

A word ends with a marker bit `1` and then zero padding. A reader receives the first `u` slots of width `w > 0`. Each slot is either absent or contains its bits. Consider every binary word of length at most `m`. Two words with the same report must be equal exactly when

```text
m = 0  or  m < u · w.
```

Thus the minimum number of slots for this fixed-prefix reader is zero for the singleton domain containing the empty word, and `floor(m/w) + 1` for positive `m`. To recover a complete word, find the last `1` in the present slots and keep everything before it. When the domain is the singleton, the empty word can be returned without reading a slot.

## Holds On (Terms)

The comparison fixes a positive width, the permitted words, the marked encoding, an origin at slot zero and a charge of one per requested slot. It supplies binary words, natural-number indices and an ordered sequence of slots. The external alphabet additionally requires an injective code. Its labeled blocks have a fixed label width and a payload length determined by the label. Independent choices of label widths or a data-dependent read schedule give different cost questions.

## Discharges / Extends

The local result connects continuation sufficiency (CMP-008), cost and encoding (CMP-013), boundary readout (CMP-022), and the external VP/VNP comparison (CMP-028). Equal prefix records can conceal distinct future reports. This is the same test used in Jeremy H. Carroll’s projection paper. Fix the report and exhibit two words giving different answers to the proposed task. [Projection obstruction and its computation examples](projection_obstruction.md) In the source construction, preserving agreement about shared units also matters when reassembling a weighted sum. For instance, with two shared assignments and weights `L=(1,0)` and `R=(0,1)`, the agreed-index sum is zero. Summing each group independently and multiplying gives one.

Claude (Anthropic) supplied the external development under Apache-2.0 at revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`. The source proves a sufficient unit budget for its structured side strings. The exact minimum above is the local result for **all** bounded binary words. The receipt identifies each upstream module and direct import, including the pinned Mathlib target. [External cut modules](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cut)

| Source module | What it supplies |
| --- | --- |
| `Blocks` | Expands a product of K transition matrices over intermediate states, including the identity at K = 0. It splits a run into K blocks of T steps and aggregates bounded words over a commutative ring. A zero total can hide cancelling paths. |
| `Codes` | Recovers B labels and their payloads in order from injective fixed-width label codes and known payload length per label. With label width λ and maximum payload m, floor(B(m+λ)/ub)+1 units suffice for positive unit width ub. |
| `Defs` | Defines parties for the K automaton blocks and K input pieces, a distinguished input tape, separator tokens between tapes, staircase row metadata, and labeled side strings. The natural-number parameter spelled U0 carries no witnessed-relation structure. |
| `Exact` | The declaration groupVal_ne_none uses current units contained in seen units and a presence condition on nonzero table weights to show that a nonzero group value supplies a current cross-group unit. |
| `Facts` | Bounds the sum of floor quotients by the floor of the summed numerators. The total unit budget for A recipients includes per-recipient tape separators and end markers, giving floor(((T+A(\|S\|+1))c)/ub)+A. |
| `Groups` | Rewrites the sum over assignments as a sum over shared current units and a product of group weights conditioned on the same assignment. Moving the boundary requires disjoint new units and extension stability. The coefficient identity is required at nonzero old weight. |
| `Play` | Distinguishes previously seen, current, and newly introduced units. Nonholders receive empty entries. The assignment extension bijection requires new units disjoint from seen units and agreement between holders. |
| `Rows` | Recovers first and last occupied columns for each nonempty row and carries prior metadata through empty rows. Staircase support gives unique valid metadata. A separate delimiter per tape makes concatenation recoverable and charges (payload letters + \|S\| + 1)c bits. |
| `Slp` | Defines the finite-alphabet straight-line rows allowed by the cost comparison. Each row may project a coordinate, return a constant, or apply an arbitrary binary operation to two earlier rows. |
| `StartA` | Rejoining K input chunks of length ℓ returns the first Kℓ symbols. For nonzero summands, matching tape concatenations and staircase support uniquely determine the common segmentation used to reindex the sum. Reconstructing the full input requires the stated length bound. |
| `StartB` | Proves two finite-sum lemmas for commuting guarded sums and combining zero branches. These support the later reindexing argument. |
| `Units` | Encodes a word by appending a true bit and padding with false. Unit k is present for k < floor(length/ub)+1. Positive unit width recovers indexed bits by quotient and remainder. Word decoding also uses an injective fixed-width alphabet code. |

## Counterexamples / Excluded Scope

With two slots of width two, both `000` and `0001` report `00, 01`. The final visible `1` serves as the marker for the shorter word and as data for the longer word. A third slot reports absence for the shorter word and `10` for the longer one. For any positive capacity `C ≤ m`, take `C−1` zeros and append `1` to obtain the same obstruction. With zero capacity and positive `m`, the empty word and a one-bit word coincide on all observations.

The minimum for a restricted language depends on which words it permits. The open reconstruction obligations include deriving the ordered bit interface from witnessed irreflexivity and carrying the external ring, machine, and circuit terms through the full VP/VNP development. Reading the twelve modules establishes source coverage. The kernel replay here covers the local word model.

## Lean / Rust / Receipt Pointers

Lean proves the cutoff identity, recoverability, the collision and the exact budget using the pinned core prelude. Rust checks all words of length at most eight for widths one through four, the explicit collision, and the shared-index sum for all 81 pairs of two-entry weights from `{-1,0,1}`. The replay records dependencies per public Lean theorem and exact input hashes. [Lean proof](../../lean/ComputationReview/CutWords.lean) · [Rust checks](../../rust/src/cut_words.rs) · [Replay](../../code/claims/cut_words.py) · [Receipt](cut_words.json)
