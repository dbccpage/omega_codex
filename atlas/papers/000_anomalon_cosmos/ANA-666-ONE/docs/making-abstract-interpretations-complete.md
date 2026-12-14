# Making Abstract Interpretations Complete

Source PDF: [`_ow/p/Making Abstract Interpretations Complete.pdf`](../../../../../_ow/p/Making%20Abstract%20Interpretations%20Complete.pdf).

Giacobazzi, Ranzato, and Scozzari, *Making Abstract Interpretations Complete*, Journal of the ACM 47(2), March 2000, pp. 361–416. This note paraphrases named results and cites section titles. It does not reconstruct proofs, and it does not audit every proof in the paper. The reading below stopped at the stated definitions, the constructive characterizations, and the counterexamples those sections name.

Status of this note: external to [ANA-666-ONE](../paper.md) and to [ANA-668-ALEPH](../../ANA-668-ALEPH/paper.md). No row is a host-checked theorem of the saying "There is simply One." No row is a theorem of the Aleph aggregate. The host reading of ONE stays: nothing further follows. Carried sentences in ONE stay `UNCOMPILED_EXTERNAL`.

## Match frame

The frame is [`_ow/one.md`](../../../../../_ow/one.md). Its construction table is an analogy, not a formal equivalence. Its \(S^n\) table is not a derivation. The bet is not a denotation of the saying, and it is not a denotation of a complete shell or a complete core.

Five candidates, in the order `one.md` ranks them:

| Rank | Candidate | Activity named there |
|---:|---|---|
| 1 | Lift and forget | Introduce and erase distinctions |
| 2 | Obstruction and descent | What survives a change of presentation |
| 3 | Composition and coherence | Combine operations and compare results |
| 4 | Context and transport | Which claims survive a change of conditions |
| 5 | Witness and distinction | What can be differentiated |

`one.md` suspects that lift and forget, governed by a witnessed obstruction, might generate the other three. That suspicion is not a theorem.

Lift and forget are not inverses. A section \(F \circ L = \mathrm{id}_Y\) need not give \(L \circ F = \mathrm{id}_X\). Fibers of \(F^{-1}(y)\):

| Fiber | Consequence named in `one.md` |
|---|---|
| Empty | Lift obstructed |
| Singleton | Unique lift |
| Many | Extra selection |
| Many but equivalent | Unique modulo an equivalence the note admits |
| Unknown | Insufficient evidence |

On a fixed carrier, forgetting merges classes (\(\sim_0 \subseteq \sim_1\)) and lifting by refinement splits classes (\(\sim_1 \subseteq \sim_0\)). Limit stated there: partition refinement cannot create objects absent from the original carrier. A generative calculus must also account for carrier extensions, new operations, and new comparisons.

\(S^n\) as `one.md` labels it, not a derivation. The repository working rule uses "terms" for the idea that file labels \(S^0\). This note keeps that file's label when citing the row.

| Level | Activity named in `one.md` |
|---|---|
| \(S^0\) | Admission |
| \(S^1\) | Witnessed difference |
| \(S^2\) | Comparison and identification |
| \(S^3\) | Lift and forget |
| \(S^4\) | Composition of lifts and forgettings |
| \(S^5\) | Comparison of compositions |
| \(S^6\) | Coherence between those comparisons |

Bet recorded there, as a research conjecture: witnessed difference, lift, and forget, governed by "Lift when compelled. Forget when permitted."

A later reading, recorded with this note and not identified with the PDF, pairs names as correspondences:

| Name in that reading | Name in these papers | How this note uses the pair |
|---|---|---|
| Forget | Abstraction | Correspondence. Sentence S is a greatest stable restriction of a kernel. A complete core is a different construction. |
| Lift | Concretization, or domain refinement | Correspondence. A shell adds abstract elements. Partition refinement on a fixed carrier does not. |
| Projection obstruction | Failure of completeness | Correspondence. Aleph `O` is equal report and unequal need. Completeness failure is loss on an operation. |
| Obstruction removal | Complete shell | Correspondence. A shell is not an Aleph decoder. |
| Erasure of unnecessary structure | Complete core | Correspondence. Sentence Q is erasure of reports. A core is erasure inside a domain lattice. |
| Presentation | Abstract domain | Correspondence. ONE refuses to treat the saying as a presentation. |
| Admitted comparison | Precision ordering | Correspondence. The paper assumes the order. |
| Operational adequacy | Completeness | Correspondence. Completeness is the paper's name for no loss on the chosen domains. |
| Stable representation | Fixpoint of domain refinement | Correspondence. Not Sentence S. |
| Minimum necessary distinction | Most abstract complete domain | Correspondence. Aleph `joint_least` is separation, and the manuscript says it is not an order-theoretic terminal property. |
| Local preservation | Strong preservation relative to a language | Belongs to the second paper. Not this paper's pointwise completeness. |

The same reading distinguishes objectives. The paper starts from a concrete domain, an abstract domain, a partial order, a complete lattice, given semantic operations, a Galois connection, and a completeness demand. The question recorded beside it is how any of those is forced. That difference is not evidence of a new theorem.

A proposed layer list in that reading (admission and witnessed difference, then comparison, lift and forget, obstruction and preservation, orders and adjunctions, abstract interpretation, shells and cores, operational equivalence, domain-specific constructions, Lean) is not a proved dependency chain. Each step would need an erasure test. It is not incorporated here as a derivation, for the same reason \(S^n\) is not.

`one.md` §3 says shells and cores are "introduce distinctions required" and "remove distinctions unnecessary." That sentence is the analogy. It is not Theorem 5.3.

## Copied remainder of `one.md`

The block below is copied from [`_ow/one.md`](../../../../../_ow/one.md) §§2–3 and §§7–8 so this note keeps that material if the source file is removed. The tables are the source's construction analogies and named relatives. They are not formal equivalences. They are not theorems of the saying "There is simply One." They are not theorems of Aleph. Fibers, the carrier limit, the \(S^n\) labels, and the bet are already in the match frame above.

### Construction table

The source lists these pairs and says they are analogies at the level of mathematical architecture, not claims that the constructions are formally equivalent.

| Mathematical construction | Lift | Forget |
|---|---|---|
| Quotient | Consider representatives | Forget distinctions within a class |
| Group | Equip a carrier with operations and laws | Forget the operations |
| Vector space | Introduce linear structure | Retain only additive structure |
| Covering space | Distinguish sheets | Project to the base |
| Fiber bundle | Introduce local fiber structure | Project onto the base |
| Homology | Consider cycles | Forget boundaries through quotienting |
| Cohomology | Consider compatible cochains | Identify differences by coboundaries |
| Type theory | Introduce dependent information | Project or erase selected information |
| Probability | Introduce a joint distribution | Marginalize |
| Quantum mechanics | Introduce amplitudes or joint states | Retain selected observable information |
| Abstract interpretation | Refine an abstract domain | Discard irrelevant concrete information |
| Compiler IR | Introduce explicit intermediate structure | Erase unnecessary representational details |

The source adds that mathematics repeatedly introduces structure to make something possible and subsequently removes structure that is no longer necessary.

### Shells and cores, as the source's analogy

The source names Giacobazzi, Ranzato, and Scozzari (2000) and writes this pair as the component it sees there:

- Introduce distinctions required by an operation.
- Remove distinctions unnecessary to that operation.

That pair is the source's analogy. It is not Theorem 5.3 of that paper, and it is not a host theorem.

### Relatives

The source names these fields and says it has not established that any of them provides the whole generative calculus under construction. This note does not turn any row into a separate paper note.

| Existing field | What the source says it already captures |
|---|---|
| Free–forgetful adjunctions | Canonical introduction and forgetting of algebraic structure |
| Universal coalgebra | Behavioral equivalence, observation and bisimulation |
| Categorical lifting properties | Existence of compatible lifts |
| Institution theory | Preservation of satisfaction across changes of mathematical language |
| Dependent type theory | Contextual judgments, substitution and transport |

### Five candidate instructions

The source names five instructions and asks whether they can be eliminated one at a time:

```text
WITNESS
FORGET
LIFT
COMPOSE
COMPARE
```

- Can `COMPARE` be constructed from `WITNESS`?
- Can `COMPOSE` emerge from successive admitted transformations?
- Can `LIFT` and `FORGET` be expressed through a single calculus of distinction?
- Can coherence be generated when comparisons of compositions fail?
- Can types emerge as stable conditions governing admissible operations?

The source says a successful elimination would compress the mathematics, and that this is different from compressing source code.

### Closing investigation

The source says the witness determines when either operation is justified. It would investigate whether algebra, types, categories, topology, and portions of logic can be reconstructed as stable, reusable patterns of these activities. It asks whether the mathematical structures Lean takes as inputs can be generated by a smaller calculus. It says the ranking is a research conjecture, and that it does not yet claim that lift and forget constitute the ultimate mathematical compression, or that the necessary mathematics has never been developed elsewhere.

## Table 1. Pointwise completeness and fixpoint completeness

The abstract and §1.2–§1.3 state both notions. §3.1–§3.2 and Definition 3.2 give the closure form. In the columns, "comparable shape" means the manuscript already states a similar pattern. It does not mean the PDF result is that statement.

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Pointwise completeness | For domains \(A, B\) and an abstract operation \(f^\sharp\), completeness is \(\alpha_D \circ f = f^\sharp \circ \langle \alpha_C, \ldots \rangle\). Relative to the properties the domains encode, abstract computation does not add a further loss. | Abstract; §1.2; Definition 3.2(i): \(\eta \circ f = \eta \circ f \circ \langle \rho, \ldots \rangle\) | Comparable shape to Sentence D: a report that agrees on a pair while a transformed report separates them blocks descent. Completeness is the case where that collision is absent for the operation. Sentence D is `UNCOMPILED_EXTERNAL` and is not this equation. The user's comparison with \(F \circ T = \widehat{T} \circ F\) is the same pattern comparison, with extra order structure on the PDF side. | Comparable shape to ALEPH-C03: `O pi need a b` is equal report and unequal need, and `O_blocks_factors` rules out a decoder. A completeness failure is a loss between the concrete operation and the abstract operation. `O` is not completeness. | external |
| Fixpoint completeness | For \(f : C \to C\), \(\alpha(\mathrm{lfp}(f)) = \mathrm{lfp}(f^\sharp)\). The loss test is on the least fixpoint, not on each application. | Abstract; §1.2; Definition 3.2(ii): \(\rho(\mathrm{lfp}(g)) = \mathrm{lfp}(\rho \circ g)\) | Unmatched. Sentence D is a collision on a pair, not a least-fixpoint equation. | Unmatched. No Aleph claim states least-fixpoint completeness. | external |
| Completeness implies fixpoint completeness | The paper states the implication, and states that the converse fails. | §1.2; §3, before Example 3.4 | Unmatched as an implication. ONE-EXT-RING keeps several obstruction formulations apart and does not collapse them. That separation is not this implication. | Unmatched. | external |
| Converse fails on a loop operator | Sign is not complete for the loop operator \(p_2\), and it is fixpoint complete for \(p_2\), because the abstraction of the least fixpoint agrees while a single application does not. | Example 3.4 | Unmatched. The example is a separation inside abstract interpretation. It is not Sentence N. | Unmatched. ALEPH-C08 blocks one demand at bounded depth. That is not Sign versus \(p_2\). | external |
| Converse fails for the square | In the lattice of abstractions of Sign, every closure except \(r_5 = \{\mathbb{Z}, \mathbb{Z}_{\leq 0}\}\) is fixpoint complete for \(\mathrm{sq}(X) = X \cdot X\). Also \(r_9 \sqcup r_{10} = r_5\), so the fixpoint-complete closures are not a complete sublattice. | Example 3.4 | Unmatched. The failure of a join to stay inside the complete family is not Sentence G. | Unmatched. ALEPH-C05 says `joint_least` is a separation consequence and that the file defines no report-kernel preorder. | external |
| Best correct approximation | \(f^b_{A,B} = \alpha_D \circ f \circ \langle \gamma, \ldots \rangle\) is sound, and it is the most precise sound abstract operation for those domains. A complete operation on those domains exists if and only if this best correct approximation is complete. The same holds for fixpoint completeness. | §1.3; §3.1 | Unmatched. Sentence I says `Good` is an extra input and that an obstruction does not pick a unique repair. That is a different selection. The best correct approximation is determined once the domains are fixed. | Unmatched. ALEPH-C05 obstructs reading `joint_least` as an order-theoretic terminal property. The best correct approximation is an order-theoretic minimum among sound operations. | external |
| Domain property | Completeness and fixpoint completeness depend on the domains only. The paper therefore speaks of the domains as complete, meaning their best correct approximations. | §1.3; §3.1; Definition 3.2 | Unmatched. ONE does not state that a completeness demand is fixed by a pair of domains. | Unmatched. ALEPH-C01 keeps NormalForms and ANA-667 outside the Aleph aggregate. An abstract-domain lattice is not that layering. | external |
| Soundness is weaker than completeness | Soundness implies fixpoint soundness. Fixpoint soundness does not imply soundness. The paper's example is the abstract operation that returns the abstraction of the concrete least fixpoint: it is fixpoint sound and need not be sound. | §3, before §3.1 | Unmatched. A global witness that does not witness each step is not a host refusal and not an Aleph obstruction. | Unmatched. | external |

## Table 2. Least complete extensions and greatest complete restrictions

§1.4 states problems (i), (ii), and (iii). Under continuity, §4 and §5 answer (i) and (ii). For monotone operators, §5.3 answers the core half of (iii) and gives the shell half a counterexample.

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Relative complete shell | The most abstract domain extending the input domain \(A\) so that the pair with a fixed output domain \(B\) is complete. The paper calls it the complete shell of \(A\) relative to \(B\). It is a least complete extension: information is added, and no smaller addition is claimed. | §1.4 (i); Definition 5.2(ii) | Comparable shape to DeepSeek Theorem C inside Sentence A: a missing value is answered by a free algebra, and that algebra is not the stable quotient. A shell adds elements the current domain lacks. Theorem C is `UNCOMPILED_EXTERNAL`, uses a signature the saying refuses, and is not a shell. Fiber case: under continuity the shell is the unique most abstract extension, a singleton solution of that extremal problem, not a singleton fiber of a report. | Unmatched. ALEPH-C04 says fiber constancy decodes on `RealizedReportFiber` and does not choose a value of \(R\) outside the image. A shell adds abstract elements. That is a carrier extension of the abstract domain. C04 records the limit that stops the identification. ALEPH-C05 obstructs reading a least separation as an order-theoretic terminal property. | external |
| Relative complete core | The most concrete domain restricting the output domain \(B\) so that the pair with a fixed input domain \(A\) is complete. The paper calls it the complete core of \(B\) relative to \(A\). It is a greatest complete restriction. | §1.4 (i); Definition 5.2(i) | Comparable shape to Sentence S: the largest action-invariant equivalence contained in the report kernel, and to Sentence Q: an erasure that protected reports survive. A core removes abstract elements while keeping completeness. Sentence S does not mention an operation's maximal preimage. Both stay `UNCOMPILED_EXTERNAL`. The bet's "forget when permitted" is `one.md`'s gloss, not this theorem. | Unmatched. ALEPH-C10 distinguishes a one-deletion obstruction from a two-deletion obstruction. Deletion there is not a greatest complete restriction. | external |
| Constructive form under continuity | For continuous operations, the relative core is \(h \sqcup L_F(r)\), the most concrete domain inside both, and under uniform representations the set-intersection. The relative shell is \(r \sqcap R_F(h)\), the reduced product of the input domain and \(R_F\) of the output domain. | Theorem 5.3; §1.4 items (1)–(2) | Unmatched as an algorithm. The shapes in the two rows above are the only ONE contact. \(S^4\) is not this operator. | Unmatched. | external |
| Dual problems | The complete shell of the output domain relative to the input, and the complete core of the input relative to the output, either coincide with the given domain or do not exist. The paper calls those dual problems meaningless. | §1.4, restated before Definition 5.2 | Comparable shape to the empty fiber: a requested extremal object is obstructed. Sentence I says that if no object is `Good`, nothing is initial, and that `Good` is an input. The dual shell is not `Rvac`. | Comparable shape to ALEPH-C03: the empty source has no `O` pair and still has no `Factors` witness, because a decoder into `Empty` is missing. Absence of an obstruction does not supply the missing map. The dual shell is not that countermodel. | external |
| Absolute shell and absolute core | When input and output domains coincide, the absolute complete shell and the absolute complete core are the greatest and least fixpoints of operators on the lattice of abstract interpretations. | §1.4 (ii); Definition 5.8; Theorem 5.10 | Unmatched as fixpoints. The shell and core shapes are the rows above. ONE does not state a greatest fixpoint on a lattice of domains. Sentence A states an adjunction when every object has an initial repair. That hypothesis is not continuity of \(F\). | Unmatched. ALEPH-C05 again obstructs an order-theoretic reading of `joint_least`. A greatest fixpoint of a domain operator is that kind of reading. | external |
| Adjunction of the two operators | For continuous operations, the maps \(L_F\) and \(R_F\) form an adjunction. Completeness of \(\langle \rho, \eta \rangle\) is equivalent to \(\rho\) being concrete enough for \(R_F(\eta)\) and to \(\eta\) being abstract enough for \(L_F(\rho)\). | §1.4; Theorem 4.3; Corollary 4.7 | Comparable shape only to the adjunction sentence in Sentence A: an initial repair of every object extends to a left adjoint, and the unit and counit need not be isomorphisms. Continuity is not that hypothesis. ONE-C02 points at the adjunction sentence only. The Galois insertion of the paper is assumed, not derived. The question of deriving \(\alpha(c) \leq a \iff c \leq \gamma(a)\) from presentations, comparison, lift, and forget is open in the reading recorded above. Neither manuscript answers it. | Unmatched. Aleph states no Galois connection for reports. ALEPH-C07 says restriction transport is not a sheaf. | external |
| Continuity is a hypothesis | If the operations are not continuous, Theorem 4.3 does not hold in general. The paper gives a counterexample on the ordinal \(\omega+2\). Additive operations let the maximal-element formulation become a join. | Theorem 4.3; Example 4.4 | Unmatched. No ONE sentence states continuity. | Unmatched. | external |
| Fixpoint complete core | For a monotone operator, the greatest fixpoint-complete restriction exists and is the least fixpoint of an operator that removes elements which witness the fixpoint failure. | §1.4 (iii); Definition 5.15(i); Definition 5.17; Theorem 5.18 | Comparable shape to Sentence S as a greatest restriction the sketches say exists inside the kernel. The operator of Theorem 5.18 is not that equivalence. "Forget when permitted" is not this least fixpoint. | Unmatched. ALEPH-C07 transports an obstruction along a commuting restriction and does not build a greatest restriction. | external |
| Least fixpoint-complete extension need not exist | Even for strong hypotheses, a least fixpoint-complete extension need not exist. For \(\mathrm{sq}\) on \(\wp(\mathbb{Z})\), \(r_5\) is not fixpoint complete, \(r_9\) and \(r_{10}\) are, and their join is \(r_5\), so the fixpoint complete shell of \(r_5\) does not exist. | Abstract; §5.3; Example 5.16 | Comparable shape to Sentence I: a requested canonical repair need not exist. `Rvac` makes neither Boolean initial. Two resolutions select `true` and `false`. The \(r_5\) shell is an empty fiber of the least-extension problem. Sentence I does not mention \(\mathrm{sq}\). The reading recorded with this note draws the consequence that an obstruction does not supply a unique least repair. That consequence is the user's reading of Example 5.16. It is not a host theorem and not Sentence I. | Comparable shape to the empty-fiber limit and to ALEPH-C04: fiber constancy does not fill a value outside the image. The missing shell is a missing extension, not a missing image point of a report. ALEPH-C07 `lower_obstruction_need_not_lift` is a different non-lift: an obstruction on a larger carrier need not appear on the image of a restriction. | external |
| The core still exists in that example | The fixpoint complete shell of \(r_5\) for \(\mathrm{sq}\) does not exist. Theorem 5.18 supplies the fixpoint complete core. The only proper abstraction of \(r_5\) is \(\{\mathbb{Z}\}\), and the operator removes \(\mathbb{Z}_{\leq 0}\). | Example 5.19, using Theorem 5.18 | Same shape limit as the previous row. The core's existence is the greatest-restriction row, not a repair of the missing shell. | Unmatched beyond the previous row. | external |
| A second nonexistence example | On a five-element chain, with an additive and co-additive monotone operator, two fixpoint-complete closures have a join that is not fixpoint complete, so that join has no fixpoint complete shell. | Example 5.16, second paragraph | Same empty-fiber shape as Sentence I. The finite chain is not `Rvac`. | Unmatched. ALEPH-C06 gives minimum report width 2 for one edge and 3 for the five-cycle. A five-element chain of closures is not that width. | external |

## Table 3. Applications the paper computes

These are results the paper states about particular domains. They show the shell and core constructions on examples. They have no counterpart in either manuscript. `one.md`'s abstract-interpretation row is the analogy already marked above.

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Integer intervals | The absolute complete shell of Sign for integer addition is the domain of integer intervals. | §1.5; §6.1 | Unmatched. | Unmatched. | external |
| Refinement can add unused cost | A refinement step can add information the analysis does not need. Completeness is used to cut that step back. | §1.5; §6.2 | Unmatched. Sentence Q talks about reports that survive an erasure. It does not tune a precision/cost tradeoff. | Unmatched. ALEPH-C06 states a minimum width for a named task, comparison class, and cost. It does not refine Sign or a groundness domain. | external |
| Def and Pos | For a bottom-up least-fixpoint semantics, the absolute complete shell of Def relative to the disjunctive completion \(\mathcal{P}(\mathrm{Def})\) coincides with Pos. Pos is complete for that completion and is exponentially smaller. | §1.5; §6.3 | Unmatched. | Unmatched. | external |
| Finite settings | The constructions yield terminating algorithms when the relevant lattices are finite. | Abstract; end of §1.4 | Unmatched. | Unmatched. ALEPH-C06 and ALEPH-C10 are finite instances of other claims. | external |
| CPO relaxation | The conclusion says the concrete domains could be directed-complete partial orders, with heavier order-theoretic detail, citing Ranzato 1999. | §8 | Unmatched. | Unmatched. | external |

## What stays unmatched, and what was not identified

Unmatched rows are the ones marked unmatched above: fixpoint completeness as a separate equation, the failed converse, the best correct approximation, the domain property, the soundness gap, the reduced-product formula, absolute shells as greatest fixpoints, continuity, the Def/Pos and interval applications, and the CPO remark.

Identifications refused:

- A complete shell is not the saying, not Sentence A, and not ALEPH-C04.
- A complete core is not Sentence S and not "Forget when permitted."
- Example 5.16 does not by itself become the sentence "obstruction does not imply a unique least repair" inside ONE or Aleph. The user's reading may keep that sentence as a consequence they draw. The PDF states nonexistence of one least fixpoint-complete extension.
- The Galois connection is part of the paper's framework. Deriving it from admitted presentations, comparison, lift, and forget is not a theorem of this PDF.
- Partition refinement's carrier limit in `one.md` §5 is why a shell, which adds abstract elements, is not the same operation as splitting classes on a fixed carrier. The second note takes up partitions.

ANA-667 is not edited by this note. The reading that asked to keep these papers as reference material for that IR is recorded here as a pointer, not as a change to ANA-667.
