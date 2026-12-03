# How many point images determine a relabeling?

AuthorityEffect None

## Statement

For an unknown permutation of an explicitly enumerated \(n\)-element set, a deterministic reader that can request the exact output at a chosen input needs exactly \(\max(0,n-1)\) such queries in the worst case to determine the permutation. In the source, each input-output claim about a finite swap word can be tested by an existential replay certificate. This result counts an exact point image as one query. Finding or checking a certificate for a particular proposed image has its own cost. [Finite swap words](../../../../fm/lean/Math/Computation/FiniteRelabelingWords.lean) · [Native point tests](../../../../fm/lean/Math/Computation/R7NativeBoundary.lean)

## Holds On (Terms)

The carrier, the meaning and direction of the map, its bijectivity, equality of complete output names, and the ability to query selected inputs are supplied. Size zero and size one both need zero queries. The host proof uses a type, forward and inverse maps with their two laws, decidable equality and decidable membership of the observed subset. The mathematical characterization works without a finite enumeration. The numerical query count additionally uses that enumeration. The starting atlas packet distinguishes the supplied off-diagonal witness and the formal host. Neither that witness nor the inscription chooses a relabeling interface. [Atlas packet](../../docs/packets/from_u0_to_computation_packet.json) · [Binary names relative to an endpoint](cmp-004.md)

## Discharges / Extends

Let \(S\) be the observed inputs. All permutations agreeing on \(S\) agree everywhere exactly when at most one input lies outside \(S\). For the forward implication, if \(a,b\) are unseen, transposing them and doing nothing give identical observations. For the reverse implication, given permutations \(p,q\) agreeing on \(S\), put \(y=q^{-1}(p(x))\). When \(x\) is unseen, \(y\) must also be unseen, since agreement on an observed \(y\) would force \(y=x\) by injectivity of \(p\). Thus \(y=x\) and \(p(x)=q(x)\). On a finite carrier, the last unmatched output gives the final image. The lower bound applies to adaptive deterministic readers: on the identity run, transposing two inputs never visited gives the same successive answers and hence the same query sequence. For a fixed compatible record omitting \(u\) inputs there are \(u!\) completions. [Lean characterization](../../lean4/Relabeling.lean) · [Rust completion counts](../../code/src/relabeling.rs)

| Source read in full | What the program can infer |
| --- | --- |
| [Presentation transport](../../../../fm/lean/Math/Computation/PresentationTransportBoundary.lean) | With one fixed loop rule and fixed endpoints, accepted move lists are unary spells. An interpretation sending the generator to a flip and one sending it to identity both compose. The parity interpretation requires the extra two-step cancellation law. A malformed move of odd length fails the checked entry point. |
| [Finite words](../../../../fm/lean/Math/Computation/FiniteRelabelingWords.lean) | Given finite enumerations, the encoder realizes a supplied bijection using at most \(n\) swaps. A checked isomorphism preserves the binary observation table and tests zero on every readout label, including labels outside the table image. Point certificate soundness covers arbitrary rewrite offsets on well-formed compiled words. |
| [Word equations](../../../../fm/lean/Math/Computation/FiniteRelabelingCongruence.lean) | Deleting a loop, reversing the names of a swap, cancelling a double swap and sliding a swap through its neighbor with its names transported generate exactly pointwise equality. The proof removes one label at a time. Overlapping swaps can change the answer when reordered. |
| [Native boundary](../../../../fm/lean/Math/Computation/R7NativeBoundary.lean) | Native tests retain the input as well as the claimed output. Testing every pair of exact points characterizes the generated word equation. One successful rewrite can induce two distinct transport maps when the readout may also be renamed. A diagonal flip shows that every partial finite-wire decoder misses some full action on the supplied infinite observer. |
| [Disjoint interchange](../../../../fm/lean/Math/Computation/R7DisjointInterchange.lean) | Two disjoint occurrences of the length-preserving rule \(12\to21\) can be exchanged in either order inside arbitrary contexts. Reusing a changed offset fails. For the word 1212, the archived checker reports first terminal steps 969 and 971 for the two accepting orders and 518 for the repeated offset. |

## Counterexamples / Excluded Scope

If a reader reports only whether the output is zero, fixing label zero on four labels leaves all six permutations of the other three labels indistinguishable, even when every input is queried. If bijectivity is dropped, knowing all but one input of an arbitrary binary function leaves the last output free. If an observation is only a yes/no answer to a proposed image, discovering an exact image may take several tests. Equality of the resulting permutation also loses the number of swaps and the actual cost of the replay. [Projections](projection_obstruction.md) · [Cost and encoding](cmp-013.md)

The diagonal counterexample uses the full function space from finite wires to Booleans. A universal machine ranges over effectively presented programs. That distinction matters on the route to a Ruliad: a claim that a universal enumeration includes every set-theoretic interpretation would require a coding argument and fails on the paired-wire presentation in this source. What a particular enumeration can simulate, and how an observer reads it, remain explicit obligations. [Ruliad research target](cmp-021.md)

## Lean / Rust / Receipt Pointers

The local kernel check covers involutivity of a swap, the criterion for exact observations, and invariance of a coarser report under a swap inside one fiber. Rust groups permutations by actual observations for every input subset through seven labels, checks the six hidden permutations and replays the two selected offsets in 3,375 triples of contexts. The Rust replay operates on the inner rule table. The 969, 971 and 518 counts come from the historical outer checker. The source ledger records the five reviewed modules, their transitive imports at the guide revision, and the local replay separately. [Source and check record](stage_and_relabeling_evidence.json) · [Archived native checks](../../../../dag/derivations/owe_350_r7_presentation_paths/disjoint_interchange.md)
