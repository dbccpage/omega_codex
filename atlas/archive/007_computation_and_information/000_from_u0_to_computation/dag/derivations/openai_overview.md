# OpenAI manuscript catalog and the computation DAG

AuthorityEffect None

## Statement

OpenAI’s November 24, 2026 overview lists **375 result families and 730 distinct manuscripts**. It includes 127 families without a numbered file in the 248-document Lean scope directory. Ten of those 127 had a numbered entry in our earlier paper index. **117 appeared in neither place.** This is a gap between collections at the same revision. The earlier index and the Lean directory overlap on 78 families. The family IDs have gaps and the overview groups entries by subject. [Pinned overview](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex) · [Manuscript map](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md) · [Earlier paper routing](paper_routing.md) · [Lean document readings](openai_math_documents.md)

The [375-row table](openai_overview.tsv) follows the overview’s order. Each row gives the family ID, subject, original title, source line, manuscript count, presence in the Lean directory, earlier index row, earlier node routes and the routes selected here. To find other candidates, filter the scope column to `no` and the earlier-index column to the dash (no row). Earlier membership is by family ID. The [earlier crosswalk](paper_routing.md) records 13 cases where that index chose a different manuscript directory from the family’s scope document. A dash in the selection column means this review assigns the family no new local work. The source line opens the family’s summary and all its linked papers in the pinned overview.

## Holds On (Terms)

Each comparison requires the input, permitted operation, observation and cost named below. The external article supplies a question or mathematical construction. The proposed local check has its own statement, inputs and authorial responsibility. A future proof from U0 must also account for the host types, choice, measure, resource model or physical readout it uses. The original 248 readings retain their scope.

## Discharges / Extends

Two independently formatted indexes agree on every family’s set of manuscripts. The pinned Git tree contains all 730 linked PDFs. The [comparison record](openai_overview.json) identifies nine selected manuscripts by PDF path, manuscript citation key, credit file, statement source, line numbers and Git blob IDs. OpenAI credits its internal model for the collection. Each of these nine manuscripts names OpenAI in its own citation. The record preserves those credits and the note identifies earlier contributions relevant to the ideas used here. [OpenAI collection credits](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/README.md)

### Three families absent from both earlier lists

<a id="family-056"></a>

#### 056 · Termination of a rewrite branch

The fourfold paper studies the termination of permitted geometric flips. Counting disappearing divisors fails because a flip need not remove one. The authors build on Shokurov’s difficulty measure and analyze the remaining cases separately. For our rewrite rules, the transferable question is which quantity decreases on which transitions.

**Local control.** Give a root one legal successor for every natural number $n$. From $n>0$ the only move goes to $n-1$, and zero has no successor. Every run ends. For each proposed bound $B$, choosing $n=B$ gives a run of $B+1$ moves from that same root. The root has infinitely many successors. Anyone applying this example to a finite branching system must supply a different witness. This isolates termination, branching and the existence of a uniform length bound before we ask about prediction shortcuts.

[CMP-007](cmp-007.md) · [CMP-019](cmp-019.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Termination-of-generalized-log-canonical-flips-on-compact-Kahler-fourfolds-October-7-2026/build/sections/01-introduction.tex#L25-L62) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Termination-of-generalized-log-canonical-flips-on-compact-Kahler-fourfolds-October-7-2026/README.md)

<a id="family-153"></a>

#### 153 · From finite branches to a law on infinite histories

The paper defines sets of algebraic numbers that can each be enumerated by finite computations. In the difficult parameter range its criterion asks for one degree multiplier that works at every crowding level at arbitrarily large scales. A completed finite enumeration settles one of those inner questions. Garsia’s finite-sum entropy approach is part of the earlier work the manuscript credits.

**Local control.** Let independent fair bits $B_k$ choose the branches and observe $\sum_{k\ge1} B_k\lambda^k$. At every finite depth the distribution has finite support for both $\lambda=1/2$ and $\lambda=1/3$. At $1/2$ each dyadic cylinder of length $2^{-n}$ receives mass $2^{-n}$, giving the uniform law on $[0,1]$. At $1/3$ the $2^n$ prefix intervals have total length at most $(2/3)^n/2$, which tends to zero, while carrying the whole probability. Recording just “finite support at every tested depth” loses this distinction. A probability law on a proposed Ruliad needs a specified branching law, observation and passage to the limit.

[CMP-020](cmp-020.md) · [CMP-021](cmp-021.md) · [CMP-031](cmp_031.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/build/classification.tex#L11-L65) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/README.md)

<a id="family-239"></a>

#### 239 · A copied sign and an independent sign

The biased symmetric-matrix paper draws independent signs on and above the diagonal and mirrors them below it. Its claimed asymptotic concerns this joint law. It discusses earlier independent-entry work by Jain, Sah and Sawhney, among others.

**Local control.** Give each independent sign probability $3/4$ of being positive. In a symmetric two-by-two matrix with rows $(a,b),(b,d)$ the determinant vanishes exactly when $a=d$, with probability $5/8$. If all four entries are independently drawn with the same marginals, the two diagonal products are independent. Each product is positive with probability $5/8$, so equality has probability $(5/8)^2+(3/8)^2=17/32$. The [local checker](../../code/claims/openai_overview.py) also enumerates the 8 and 16 weighted inputs. This finite calculation tests the difference between copying a bit and drawing a second bit. The manuscript’s asymptotic remains an external claim.

[CMP-005](cmp-005.md) · [CMP-018](cmp-018.md) · [CMP-031](cmp_031.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-singularity-rate-for-biased-symmetric-sign-matrices-October-4-2026/build/sections/01-introduction.tex#L2-L26) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-singularity-rate-for-biased-symmetric-sign-matrices-October-4-2026/README.md)

### Six earlier leads with specific reconstruction checks

<a id="family-243"></a>

#### 243 · Choosing a name on a symmetric input

The companion paper uses Lichter and Schweitzer’s witnessed symmetric choice. A computation on an unordered structure may choose from an orbit when it can exhibit the relevant automorphisms. For binary naming, record who supplies the reference endpoint and what changes under exchange. The test is whether the final answer to an invariant task survives the exchange while the relative bit names complement. This comparison already had a route in the earlier review. Its finite structures and automorphisms are additional terms beyond the primitive witnessed difference.

[CMP-004](cmp-004.md) · [CMP-014](cmp-014.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Witnessed-symmetric-choice-is-strictly-stronger-than-choiceless-polynomial-time-with-counting-September-24-2026/build/sections/00-introduction.tex#L3-L50) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Witnessed-symmetric-choice-is-strictly-stronger-than-choiceless-polynomial-time-with-counting-September-24-2026/README.md)

<a id="family-137"></a>

#### 137 · Predicting a machine outcome with bounded memory

The one-writable-tape simulation receives a binary time cap $T$ and an accessor for initial symbols. It recovers halting and finite control up to that cap, allowing unrestricted simulator time. The paper builds on work by Williams and on Cook–Mertz tree evaluation. Use it to sharpen our irreducibility question. Can a predictor return the requested observation in a cheaper resource? Run the comparison once for the final control state and once for the entire tape. The stated result covers the first observation. A speedup in elapsed time needs a time bound.

[CMP-008](cmp-008.md) · [CMP-010](cmp-010.md) · [CMP-019](cmp-019.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026/build/source/sections/introduction.tex#L23-L75) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026/README.md)

<a id="family-136"></a>

#### 136 · A locally accepted assignment must yield a search witness

The PCP-for-PPAD manuscript addresses the conjecture of Babichenko, Papadimitriou and Rubinstein. A source and succinct predecessor/successor circuits specify an End-of-Line search task. The reduction must decode an endpoint from a finite rational assignment even when some local constraints fail. For the DAG, write down the witness format, precision, allowed fraction of failed checks and decoder. Feed the decoder a locally damaged assignment and check its output against the original circuits. This tests the distinction between observing local acceptance and recovering an answer to the original search problem.

[CMP-009](cmp-009.md) · [CMP-015](cmp-015.md) · [CMP-016](cmp-016.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-PCP-for-PPAD-conjecture-a-quasilinear-reduction-September-25-2026/build/sections/01-introduction.tex#L125-L177) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-PCP-for-PPAD-conjecture-a-quasilinear-reduction-September-25-2026/README.md)

<a id="family-283"></a>

#### 283 · Who supplies the target-dependent oracle?

The manuscript addresses Aaronson and Kuperberg’s synthesis question. One classical generator receives $1^n$ and produces the quantum circuit. For each target unitary $U$ a Boolean oracle may then be chosen to approximate the target channel within diamond distance $1/2$. The size or classical construction cost of that target-specific truth table is unrestricted. Our circuit record should identify the oracle supplier, the table or algorithm that describes it, and the costs of preparing an address and answering it. The paid-oracle tape example already distinguishes address construction from a single query instruction. [Local oracle cost comparison](oracle_costs.md)

[CMP-013](cmp-013.md) · [CMP-024](cmp-024.md) · [CMP-025](cmp-025.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-Time-Unitary-Synthesis-from-a-Boolean-Oracle-October-5-2026/build/sections/01-introduction.tex#L46-L65) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-Time-Unitary-Synthesis-from-a-Boolean-Oracle-October-5-2026/README.md)

<a id="family-284"></a>

#### 284 · What a query separation actually measures

The paper reports a family of total Boolean functions approaching the fourth-power separation between bounded-error randomized and quantum queries. It credits the quartic upper bound to Aaronson, Ben-David, Kothari, Rao and Tal. The new claim concerns sharpness. The error ceiling is $1/3$ on every input, and the cost unit is one bit query. In our comparison keep the total function and allowed error fixed, then report query count, address preparation and computation between queries separately. A query exponent alone leaves the machine-time exponent open.

[CMP-013](cmp-013.md) · [CMP-025](cmp-025.md) · [CMP-031](cmp_031.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/build/sections/01-introduction.tex#L29-L75) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/README.md)

<a id="family-376"></a>

#### 376 · When a physical readout means that a machine halted

The fixed-particle manuscript compiles the machine and input into a finite force prescription for a fluid starting at rest. The particle and detector are fixed across inputs. The construction draws on Moore’s encoding of symbolic dynamics and Bennett’s reversible retention of history. It addresses exact trajectories with increasingly fine spatial scales. For the program-to-world node, record the compiler, the readout event, the duration and the resolution of the instrument. A finite observation with no detector hit through its horizon supplies a bounded observation. The historical local two-pulse comparison already tests retained and erased history. [Local two-pulse comparison](two_pulse_evidence.json)

[CMP-011](cmp-011.md) · [CMP-012](cmp-012.md) · [CMP-026](cmp-026.md) · [Manuscript statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fixed-Particle-Test-for-Computation-in-a-Forced-Viscous-Flow-September-27-2026/build/main.tex#L87-L175) · [Manuscript and citation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fixed-Particle-Test-for-Computation-in-a-Forced-Viscous-Flow-September-27-2026/README.md)

The existing review also covers three central targets. Family 378 reports a counted fixed-width SAT result, family 379 links tensor geometry to algebraic complexity, and family 279 specifies an exact, uniform quantum factoring task. Their input encodings, permitted operations and output obligations are already recorded. The separate Google and Anthropic manuscripts retain their original credits. [OpenAI scope and comparison targets](openai_math_documents.md) · [ETH terms](cmp-029.md) · [VP/VNP terms](cmp-028.md) · [Factoring](cmp_030.md)

## Checks

The [catalog checker](../../code/claims/openai_overview.py) matches the overview against the independent manuscript map by exact family ID and decoded PDF path. It reconstructs the table from those sources and the two earlier local lists, verifies the selected statement and credit files, and checks the links from the DAG cards. Run `python -B experiments/computation/code/review_corpus.py replay --check-pdf-blobs` to hash all 730 local PDFs against the digest of their paths and Git blobs in the pinned upstream tree.

## Unresolved questions

Start with family 243 on the way from witnessed difference to naming, then family 137 when stating irreducibility, and family 283 before charging a quantum algorithm for an oracle call. The three new families supply counterexamples to tempting inferences along those routes. The review screened the overview and reconciled its manuscript links. The targeted readings concern the cited sections. The nine external theorems remain open for independent reconstruction in prose, math, Lean and Rust, and none changes a node’s proof status.
