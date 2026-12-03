# How much of a binary stream must a machine remember?

AuthorityEffect None

## Statement

Ask whether the third bit from the end of an input is one. Both `010` and `000` answer no. Append the same zero to each. Now `0100` answers yes and `0000` answers no. A machine that stored only its last answer has already lost something it will need.

For any fixed positive integer $k$, a deterministic machine reading a Boolean word once from left to right needs **exactly $2^k$ states** to say whether the $k$th bit from the end is one. A short word answers no. On the same streams, deciding whether any bit is one needs **exactly two states**. These are classical finite-automaton statements. The local proof extends the repository's third-from-last example to every positive distance and gives both minima in the same comparison class. [Central proof and example](../../../../fm/lean/math/Computation/SeparatedWordsStateBound.lean) · [Local proof](../../lean/ComputationReview/SuffixMemory.lean)

## Holds On (Terms)

The parties supply a Boolean alphabet with a designated true value, ordered finite input, a fixed start state, a total deterministic update for each bit, and a Boolean output available after any prefix. Every finite Boolean suffix is permitted. A competing machine must answer correctly on every word. The cost is its number of persistent states. The theorem allows free choice of transitions and accepting states. It charges neither processing time nor the physical cost of storing one bit. The route from the witnessed relation to labels, repeatable inputs, storage and composition still needs its own constructions. [Relative binary naming](cmp-004.md) · [Supply and copying](cmp-005.md) · [Cost and encoding](cmp-013.md)

Let $F$ be the required output and $r$ the record after a prefix. Deterministic continuation from that record requires, for all legal histories and suffixes,

$$r(u)=r(v)\quad\Longrightarrow\quad F(uz)=F(vz)\quad\text{for every suffix }z.$$

Jeremy H. Carroll's *Projection Obstruction for Factorized States* motivates the choice of test. On the five-site Ising ring one can retain every pair marginal and lose a three-site prediction. Here one can retain the correct answer at the current stopping point and still lack a sufficient state for the next input. The physical preparation and observable in the ring have their own terms. [Carroll, §7.8](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Exact ring calculation](stack_projection.md#exact-check-on-the-ising-cycle)

## Discharges / Extends

**Upper bound.** Store the most recent $k$ bits, padding the beginning with zeros. Append the new bit and drop the oldest. Reading the oldest retained bit answers the question. This uses $2^k$ states and works on the empty word as well.

**Lower bound.** Feed each of the $2^k$ length-$k$ words. For two different words choose a position $j$ where they differ, numbering from the oldest as $1$ to the newest as $k$. Append $j-1$ zeros to both. That original position becomes the $k$th bit from the end, so the answers differ. A deterministic machine that merged those two words could never give both correct answers. Every one of the $2^k$ histories therefore needs a distinct state. The construction attains this minimum with $k$ binary storage cells. [Continuation sufficiency](cmp-008.md)

**A cheaper question on the same input.** For “has any one appeared?”, remember a single yes/no value. On a one switch to yes and stay there. The empty word and the word `1` already give different answers, proving that one state fails. In the external ETH package the final `anyBit` reads this same predicate on a binary count. If the count fits its $n+1$ slots, zero versus nonzero decides satisfiability. For a two-bit truncated count, zero and four both present `00`. Recovering an ambient count after renaming also requires the number of unused variables. [Count transport](external_paper_routes.md#recovering-the-count-after-variables-have-been-forgotten) · [External ETH node](cmp-029.md)

**What the external enumeration passes on.** The sparse-leaf procedure's stronger premise assigns each satisfying assignment to exactly one leaf. In `Enumerate.Enumeration.sat_iff_of_exactlyOne` the proof drops the leaf index and uniqueness to obtain the existence field of `Enumerates`. A list with two copies of the single clause $x$ meets that existence equivalence for $x$. Summing the two counts yields two for a formula with just one satisfying assignment. The local counterexample tests what the weaker interface alone permits. The package proves a stronger property of its own sparse-leaf list. The named printer additionally fixes the output order, a finite-alphabet machine and the time charged to print that list. The depth-first deciding procedure retains a polynomial-size stack. [Anthropic source and credit](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5) · [Counting and cancellation](cmp-018.md)

## Counterexamples / Excluded Scope

The central word-rewriting source exhibits a failure one step earlier. A constant symbol map identifies `[true]` and `[false]`. In the image the word reaches itself in zero steps, even when the original rewrite relation is empty. Reflecting reach requires additional terms such as an injective symbol map. A bounded negative search needs a complete alphabet and a valid length boundary. The source also constructs an event history of length $n+2(n-1)$ for $n$ distinguishable data (natural subtraction). Its events explicitly supply the data, forms and incidences. Their construction supplies an upper bound. [DER-186](../../../../dag/derivations/29_computation/der_186_word_rewriting.md) · [Rewriting and reach](cmp-007.md)

An exponential number of states here takes $k$ bits to encode. Turning that statement into a circuit, time or physical lower bound would require a new comparison class and cost argument. The existence of the bit alphabet, the availability of arbitrary continuations and the ability to keep $k$ cells are open at the U0 boundary.

## Lean / Rust / Receipt Pointers

The central DFA reconstruction credits the PFP challenge `c056_dfa_minimization_equivalence` at revision `8050c66900899771766f33e8f5fdd200b7dd9120`. Its state bound imports the behavioral run and the finite pigeonhole theorem. The local proof adds the general shift register, its separating suffix and a minimal OR reader. The native replay rebuilds the central DFA module and its three-source closure from pinned Git blobs. The receipt records the eight local declarations, their individual axiom reports, the explicit and transitive central imports, and four independent Rust controls. Word rewriting has its own archived verification. The fourteen external Lean files received source review at the pinned Anthropic revision. Their statement lines and direct imports are recorded individually. Their upstream packages were not built in this replay. [Lean](../../lean/ComputationReview/SuffixMemory.lean) · [Rust](../../rust/src/suffix_memory.rs) · [Source and replay receipt](suffix_memory.json)

Run `python -B experiments/computation/code/review_corpus.py replay` from the repository root.
