# Two routes from Boolean witnesses to counts

AuthorityEffect None

## Statement

A Boolean witness can contribute a natural-number count, a term in a field, or a yes/no answer. Passing between those outputs requires a proof about the chosen aggregation. This review connects Omega Codex DER-193 and CMP-018 to the counting problems in two papers credited to Claude (Anthropic). The papers, formal source, notices and earlier Omega Codex dissections retain their separate provenance. [External source revision](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5) · [Evidence and file bindings](external_complexity_evidence.json)

## Holds On (Terms)

**ETH and the counting machine.** MainResults.lean encodes a literal using a bounded variable index and a sign. Clauses are ordered lists. They may contain repeated literals, complementary literals, or no literals. The list of clauses has no repeated identical clause. The decision input starts with unary n and a delimiter. Each clause contributes k fixed-width slots with zero padding and little-endian bits. The counting problem also prefixes unary k and a delimiter. Its output is the count in n+1 bits. The Mathlib machine uses finitely many stacks with finite alphabets. Its terminal contract restores its initial state, clears the other stacks and leaves the result on the output stack. [Statement, lines 22–48 and 58–180](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean)

In the counting theorem one machine and one constant C precede every k, n and formula. It promises a running time bounded by the floor of 2 raised to C times the smaller of km/√log₂(m) and k²n log₂(log₂(n))/√log₂(n). The domain requires k ≥ 1, n ≥ 4, m ≥ 2 and occurrence of every declared variable. In the decision statement, the machine and the multiplicative constant in InTime may depend on δ. The proof wrapper goes further. It constructs a wrapper N first, then bounds N for each positive δ using a possibly δ-dependent constant. Its front end pads and renames, its final step tests whether the count has any set bit, and the time analysis pays a polynomial overhead. The paper identifies formula conversion and the simulation on a word RAM as further arguments outside its Lean statements. [Counting route](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/maintheorem/CountedRoute/Main.lean) · [Uniform decision wrapper](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/Wrap/Main.lean) · [Paper, pp. 1–2 and 44](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/paper.pdf)

**VP and VNP.** Computes counts input variables and field constants as gates along with sums and products of earlier entries. It requires equality of formal multivariate polynomials. VNP sums a polynomial family over Boolean witness vectors using field addition. The exact and approximate lower bounds have one positive constant followed by a threshold for each characteristic and then all fields of that characteristic. The Hamiltonian-cycle bound includes characteristic two. The permanent bound has the explicit term p ≠ 2. Approximation checks every monomial coefficient as a formal Laurent series, with its negative powers zero and its constant coefficient equal to the target. [Statement, lines 20–96](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean)

The approximate proof replaces finitely many Laurent-series constants by Laurent polynomials that preserve the needed product coefficients through order zero. It transports the flat and contracting cases via a closed field of the same characteristic. Its final proof supplies c = 1/1600² and chooses a threshold using the two prior thresholds. The stated theorem exposes their existence. The cost model pays for arithmetic gates, with field constants available as inputs to those gates. A Boolean machine would also need representations of those constants, coefficient recovery, uniformity and bit costs. [Paper.Approximate, lines 98–140 and 229–302](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean)

## Discharges / Extends

DER-193 constructs a CNF whose models count the zeros of a polynomial over the two-element field. A cubic monomial can produce a four-literal clause. To pass that clause into a width-three counter, let a, b, c, d denote the truth values of its literals under one original assignment and introduce a fresh z. Use these four clauses.

~~~text
(¬a ∨ z) ∧ (¬b ∨ z) ∧ (a ∨ b ∨ ¬z) ∧ (z ∨ c ∨ d)
~~~

The first three require z = a ∨ b. The last checks the old clause. Each satisfying old assignment has exactly one extension, and each falsifying one has none. For a list of wide clauses at a fixed old assignment, giving each row its own fresh coordinate makes the unique auxiliary list the row-by-row choices of a ∨ b. The original cubic fixture has five variables and seven clauses. After replacing its one wide clause it has six variables, ten distinct clauses, maximum width three, every variable occurring, and seven satisfying assignments. The signed sum uses the three original polynomial variables, giving 2×7−2³ = 6. [Local Lean statements](../lean/ComputationReview/CountingBridges.lean) · [Rust enumeration](../rust/src/counting_bridges.rs)

## Counterexamples / Excluded Scope

- The split (a ∨ b ∨ z) ∧ (¬z ∨ c ∨ d) answers the decision question correctly. If a and c are true, either z works. Enumeration gives 24 extensions across the 15 satisfying four-literal assignments. This split overcounts.
- As a negative control, removing (¬b ∨ z) lets z be false at (a,b,c,d) = (false,true,false,true). Lean rejects the resulting uniqueness statement on this input.
- Counting two equal contributions gives 2 in the natural numbers and 0 in the two-element field. A nonzero formal polynomial X²+X also vanishes at both elements of that field. In the local degree-at-most-two representation, exactly two of the eight coefficient vectors give the all-zero table. These controls pinpoint why an arithmetic separation cannot be read through the Boolean truth table alone.
- Replacing t wide clauses adds t variables and 3t clauses before any duplicate removal. DER-193 already introduces two variables per monomial. A subexponential rate in the target number of variables needs a bound in the original parameter before it yields a rate for the original problem. Removing unused variables also changes a model count by a power of two.
- The OWE-51 packet supplies the model and class-equivalence terms from OWE-54 and OWE-62. The open P-versus-NP node has no discharging result. Its countermodel for reasoning from abstract cost laws alone is a model in which every decidable language has a polynomial decider. A subexponential upper bound supplies no polynomial bound by itself. The packet used 2,962 of 3,000 estimated tokens and records 20 omissions. Its DAG statement was checked at the recorded revision, blob digest and line 38,593. [Source inventory](../source_inventory.jsonl)

## Lean / Rust / Receipt Pointers

The source inventory now distinguishes reading a proof body from resolving its imports. The [package import map](external_package_imports.jsonl) records package, module, source ID and each written import with its line and resolved destination. A local edge stays within its own package. External edges point to the pinned package revision or Lean toolchain. The standard prelude is identified separately. Both packages use Lean 4.33.1 and the same Mathlib revision, 0df444a360eaa60ab8c11dca51a86af692955474. A dependency's own internal imports still need their own review.

The ETH Solution reaches 810 of 1,052 local Lean files. VP/VNP reaches 321 of 324. The Challenge files contain placeholder proposals used by Comparator and are outside both Solution closures. Each package configures Comparator for propext, Quot.sound and Classical.choice and requests nanoda. This records the settings and the authors’ reported verification. The local control results have their own toolchains, source hashes and axiom reports. [Checks and provenance](external_complexity_evidence.json)

The VP/VNP dissection's statement about a missing checkout describes the earlier review. Both external source trees are now present and their files match the pinned upstream commit. The ETH dissection also calls its eight-square test 4,096 triples in one place. Its actual Lean definitions enumerate four 3-bit blocks, giving 8⁴ = 4,096 quadruples. Its review refers to Solution.ethIsFalse, while the published declaration lives in the MainResults namespace. Keep these historical records intact when citing them. The two intake manifests match all 119 original PDF page numbers, raw extracted text lengths and image counts. The ETH text anchor contains control characters from equation extraction. The source reader escapes these characters and keeps the original bytes. The layout receipts bind the source and output bytes of the dissection PDFs. Their glyph and overflow reports concern presentation. [Source and check inventory](../source_inventory.jsonl)

## Work remaining

CMP-029 still needs a count-preserving compiler for the full local CNF representation with a fresh-index allocation proof, canonical handling of repeated and unused variables, a bit encoder, and a time bound in the intended parameter. CMP-028 still needs the referenced lower-bound lemmas audited on their own terms, together with any proposed representation and cost transfer to the program. The external sources and the local results all carry AuthorityEffect None.

## The finite-stack wrapper

The eight Wrap modules, the output-word host and the finite tableau have individual source reviews. The comparison gives the two different host bounds, explains how the old stack tails survive a step, and identifies the local compiler segment that already has a measured transition bound. [Machine and cost comparison](stack_projection.md)
