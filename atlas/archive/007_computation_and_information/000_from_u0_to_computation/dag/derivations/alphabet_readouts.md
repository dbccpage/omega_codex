# Which vertex does the observer see?

AuthorityEffect None

## Statement

Take the directed chain (0 → 1 → 2 → 3 → 4) and try to identify a vertex using radius one. An observer that reports the distance to each visible endpoint can identify all five. An observer that reads a window of three vertex labels returns exactly the same list at 0 and 1. Both observations occur in the same Omega Codex source. The choice of observation changes whether the identity of a vertex can be recovered. This is the fiber test in Jeremy H. Carroll’s *Projection Obstruction for Factorized States* applied to a concrete step from witnessed differences toward a readable alphabet. [Profile definitions and endpoint theorem](../../../../../../lean4/ProfilePreorderAndGenerator.lean) · [Projection analysis](projection_obstruction.md)

## Holds On (Terms)

The supplied state after (n) rounds has vertices 0 through (n), directed edges from each vertex to its successor, and a tag on each positive vertex. Its basic label has three Boolean fields for the presence of a tag, an incoming edge and an outgoing edge. The ordered window reads (2d+1) consecutive labels, starting at the natural-number subtraction (i-d), which stops at zero. A position beyond the chain has three false fields. The endpoint observer reports the ordered pair of visible distances to the start and end, with a separate missing value on either side. The ordering, chain growth, tags, endpoints, arithmetic and readout rule are all supplied terms. The original two presentations to `stepM` establish a particular off-diagonal witness. Its `bridge_facts_not_law` exhibits why that witness alone leaves global irreflexivity open. [Profile and generator source](../../../../../../lean4/ProfilePreorderAndGenerator.lean)

## Discharges / Extends

| Vertex | Ordered window, listed by position read | Distances to start and end within radius one |
| --- | --- | --- |
| 0 | 0, 1, 2 | 0, absent |
| 1 | 0, 1, 2 | 1, absent |
| 2 | 1, 2, 3 | absent, absent |
| 3 | 2, 3, 4 | absent, 1 |
| 4 | 3, 4, 5 | absent, 0 |

The positions in the middle column specify which labels the implementation reads. Asking for the index from those labels fails on the first two rows. Every positive radius starts both of their windows at zero. At radius zero only the basic label remains, and all interior vertices carry the same label. Consequently the ordered window identifies every vertex **exactly when** (n=0), or (d=0) and (n≤2). The endpoint report identifies every vertex exactly when (n≤2d+2), as proved in the source. The claimed agreement of a radius-one window with `profile2` assumes that both vertices are interior. The new proof uses the actual ordered-window and endpoint declarations. [Lean proof](../../lean4/AlphabetReadouts.lean) · [Rust comparison](../../code/src/alphabet_readouts.rs)

The other full source read, `GenesisComputation.lean`, illustrates a different choice of observation. Its canonical regime separates (n) supplied marks with (n-1) unary forms and one positive instance per form. The file supplies a concrete event history for two marks. In its event semantics `supply` leaves the regime intact and each `admitDatum` increases the count by one. The source then constructs substring replacements in a context, bounded search and a block encoding. An injective relabeling reflects a step under the corresponding mapped rules. A forward map may merge letters, which can enable a match that the original alphabet disallows. A bounded negative reachability result uses a closed reachable frontier and a start within the bound. A finite witness path supplies its own sufficient length bound. The existence of such a bound per witness leaves the search for a negative verdict open. [Genesis computation source](../../../../../../lean4/GenesisComputation.lean)

## Counterexamples / Excluded Scope

The source proves `decodeWord (encodeWord w) = w` using a finite alphabet, a supplied host enumeration and blocks of width `Nat.clog 2 (Fintype.card α) + 1`. For two letters this width is two. In least-significant-first order the valid blocks are `00` and `10`. The streams `00` and `00 01` both decode to the single letter at index zero. The second block of the latter stream has no matching index. The decoder keeps the prefix and ends at that block. A consumer that needs to detect corruption must also observe whether the input was fully consumed or prove that the input came from the encoder. Importing an abstract `Fintype.equivFin` also leaves the construction and price of an executable enumeration open. [Source equations](../../../../../../lean4/GenesisComputation.lean) · [Decoder replay](../../code/claims/alphabet_readouts.py)

## Lean / Rust / Receipt Pointers

The profile replay compiles the five frozen source modules in their import order under Lean 4.33.0. For the binary example it uses the source’s verbatim `decodeFuel` recursion and instantiates the width and two-index enumeration in core Lean. The full Genesis file imports ten Mathlib modules. Its other statements here come from reading the source. Rust constructs the chain labels from edges for all 775 combinations of (0≤n≤24), (0≤d≤30), and checks all 2,047 bit streams of lengths zero through ten. The receipt identifies both source files, their Git revision, the historical profile receipt, the direct Mathlib imports and the dependencies reported by Lean for each local result. [Verifier](../../code/claims/alphabet_readouts.py) · [Receipt](alphabet_readouts.json)
