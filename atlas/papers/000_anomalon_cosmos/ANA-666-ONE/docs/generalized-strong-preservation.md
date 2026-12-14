# Generalized Strong Preservation by Abstract Interpretation

Source PDF: [`_ow/p/Generalized Strong Preservation by Abstract Interpretation.pdf`](../../../../../_ow/p/Generalized%20Strong%20Preservation%20by%20Abstract%20Interpretation.pdf).

Ranzato and Tapparo, *Generalized Strong Preservation by Abstract Interpretation*, arXiv:cs/0401016v3, 14 March 2006. This note paraphrases named results and cites section titles. It does not reconstruct proofs, and it does not audit every proof in the paper.

The companion note is [making-abstract-interpretations-complete.md](making-abstract-interpretations-complete.md). This paper cites that 2000 work as the standard, backward, notion of completeness and studies the forward dual.

Status of this note: external to [ANA-666-ONE](../paper.md) and to [ANA-668-ALEPH](../../ANA-668-ALEPH/paper.md). No row is a host-checked theorem of the saying "There is simply One." No row is a theorem of the Aleph aggregate.

## Match frame

The frame is [`_ow/one.md`](../../../../../_ow/one.md). Short form, with the same limits as the companion note:

| Piece | What `one.md` says | How a match may use it |
|---|---|---|
| Five candidates | Lift and forget; obstruction and descent; composition and coherence; context and transport; witness and distinction | A row may name the candidate. Naming it does not make the PDF result that candidate. |
| Fibers | Empty, singleton, many, many-but-equivalent, unknown | Used when a requested extension or selection exists, fails, or is not unique. |
| Carrier limit | Partition refinement does not create objects absent from the carrier | Used when the paper leaves the lattice of partitions. |
| \(S^n\) | \(S^0\) through \(S^6\), labeled admission, witnessed difference, comparison, lift and forget, composition, comparison of compositions, coherence | Not a derivation. The repository working rule uses "terms" where that file writes admission. |
| Bet | "Lift when compelled. Forget when permitted." | A conjecture in `one.md`. Not a denotation of forward completeness or of the saying. |
| Construction table | Includes abstract interpretation and universal coalgebra | Analogy, not formal equivalence. This note does not write a separate coalgebra note. |

A later reading, recorded here and not identified with the PDF, pairs "local preservation" with strong preservation relative to a language, and pairs "stable representation" with a fixpoint of domain refinement. It also records that preservation under forgetting need not be preservation under lifting. The PDF's statement of that last point is the orthogonality row below, not the user's sentence.

The same reading's layer list is not a proved chain. The question whether a Galois connection can be derived from admitted presentations, comparison, lift, and forget is open. This paper assumes Galois connections.

`one.md` §3 points at this paper through arXiv cs/0401016 as later work on correctness kernels and counterexample-guided abstraction refinement. That citation is not a formal equivalence between CEGAR and the forward complete shell. Section 8 of the PDF discusses spurious counterexamples as a lack of standard completeness. This note keeps that discussion in the related-work row.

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

That pair is the source's analogy. It is not Theorem 5.3 of that paper, and it is not a host theorem. The companion note records the same limit beside the 2000 theorems.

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

## Table 1. Generalized strong preservation

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Standard strong preservation | For an abstract Kripke structure induced by a surjection \(h\), a formula of \(L\) holds of \(h(s)\) if and only if it holds of \(s\). | Abstract; §1 | Unmatched as model checking. Comparable shape only at Sentence G's pattern of agreement: a family of observations and a relation constrain each other. Sentence G is `UNCOMPILED_EXTERNAL` and is not satisfaction of a temporal formula. | Unmatched. ALEPH-C03 is equal report and unequal need for one report and one demand. A language of formulas is not that pair. | external |
| Generalized strong preservation | For an abstract domain \(A\) and an abstract semantics, \(\alpha(S) \leq_A \llbracket \varphi \rrbracket^\sharp\) if and only if \(S \subseteq \llbracket \varphi \rrbracket\), for every formula and every set of states. | Definition 5.2; §1 | Comparable shape to the non-collision direction of Sentence D: the concrete report and the descended report agree. Definition 5.2 quantifies over a language and uses the order of a Galois connection. Sentence D is one operation and one report. | Comparable shape to ALEPH-C03's blocking direction: disagreement of the demand under agreement of the report rules out a decoder. Strong preservation is agreement of satisfaction, not `O_blocks_factors`. | external |
| It is a domain property | An abstract semantics on \(A\) is strongly preserving if and only if the best-correct-approximation semantics on \(A\) is. Lemma 5.4 says that strongly preserving semantics on one domain coincide, while different interpretation maps may still induce that semantics. When \(L\) is closed under infinite conjunction, Theorem 5.9 says a strongly preserving interpretation on \(AD_L\) equals the best correct approximation. | Lemmas 5.3 and 5.4; Definition 5.5; Theorem 5.9 | Unmatched. ONE does not state that a preservation property depends only on the domain. | Unmatched. ALEPH-C05 obstructs reading `joint_least` as determining a unique map by an order. | external |
| Most abstract strongly preserving domain | \(AD_L\) is the Moore closure of the concrete semantics of the formulas. A domain is strongly preserving if and only if it is at least as precise as \(AD_L\). So \(AD_L\) exists for any language of the paper's inductive kind. | §5.2; Theorem 5.8 | Unmatched as a Moore family. Comparable shape to Sentence S only in that both name a largest relation or domain with a closure property. \(AD_L\) is generated by formula semantics, not by an action-invariant kernel. | Unmatched. ALEPH-C05 `joint_least` separates pairs and is not a greatest fixpoint in a lattice of domains. | external |
| Standard preservation is the partitioning case | A partition is strongly preserving if and only if the corresponding partitioning domain is. Generalized preservation can hold for a domain when no abstract Kripke structure on the associated partition strongly preserves the language. | §1; the discussion after Definition 5.5; Examples 5.12 and 6.10 | Comparable shape to the carrier limit in `one.md` §5: moving classes on a fixed partition does not create the sets the domain uses. The examples are that limit inside this paper. They are not a ONE theorem. | Comparable shape to ALEPH-C07 `lower_obstruction_need_not_lift`: a property on a larger carrier need not be carried by a commuting restriction onto an image. The PDF's loss is from a domain to a partition, not from `Bool` to `Unit`. | external |
| Partitioning needs negation | If \(L\) is closed under infinite conjunction, \(AD_L\) is a partitioning domain if and only if \(L\) is closed under negation. Without negation, abstracting \(AD_L\) to its partition loses sets. | Proposition 5.10(3); the paragraph after it | Unmatched. ONE does not discuss negation or partitions of a state space. The user's three-point illustration, a Moore-closed family \(\{X,\{a,b\},\{b,c\},\{b\}\}\) on a three-element set that is not the set of unions of blocks of a partition, is an illustration of this row. It is not a theorem stated in the PDF, and it is not a reason recorded in ONE. | Unmatched. Aleph uses quotients by report kernels in ALEPH-C04. A quotient is a partition of the source. Proposition 5.10 is why that shape does not exhaust the domains this paper uses. The manuscript does not state Proposition 5.10. | external |
| Coarsest preserving partition | \(P_L = \mathrm{par}(AD_L)\). A partition is strongly preserving if and only if it refines \(P_L\). | Proposition 5.10(1)–(2) | Unmatched. Sentence S maps a finer invariant equivalence into the stable quotient. That is a map of quotients, not \(\mathrm{par}\). | Unmatched. | external |

## Table 2. Forward completeness and the forward complete shell

The abstract and §6 state the correspondence. Forward completeness is the direction \(f \circ \gamma = \gamma \circ f^\sharp\). The 2000 paper's completeness is the other direction, \(\alpha \circ f = f^\sharp \circ \alpha\), which this paper calls backward completeness.

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Forward completeness | \(A\) is forward complete for \(f\) when \(f(\gamma(a)) = \gamma(\alpha(f(\gamma(a))))\). For a closure, \(f \circ \mu = \mu \circ f \circ \mu\). For a set of operations, the closure is closed under their images. | §1; §2; §6.1 | Comparable shape to a lift that preserves the operation: the concretization is taken first, then the concrete operation, and the result is already represented. Sentence D's sufficiency direction uses a section and fiber-constancy. Forward completeness does not assume a section. The user's sentence that preservation when forgetting need not be preservation when lifting is the next row, not this definition. | Comparable shape to ALEPH-C04's positive half: a demand factors through realized fibers when it is constant on report fibers. Forward completeness asks the image of a concretized abstract element to be represented exactly. Fiber constancy does not add the missing sets. | external |
| Orthogonal to backward completeness | The paper states that backward and forward completeness are orthogonal. Sign addition is not backward complete and is forward complete. The square on Sign fails forward completeness. Neither direction implies the other in general. | §2, the Sign comparison | Unmatched as a theorem of either manuscript. This is the PDF statement the later reading asked to keep: the two preservation directions come apart. ONE-EXT-RING lists collision and other obstructions as separate formulations. It does not state this pair. | Unmatched. The distinction is not ALEPH-C03. It should not be entered into Aleph by this note. The manuscript would have to state it on its own terms. | external |
| Forward completeness yields greatest-fixpoint agreement | If \(A\) is forward complete for a monotone \(f\), then \(\alpha(\mathrm{gfp}(f)) = \mathrm{gfp}(f_A)\). | Lemma 2.1 | Unmatched. The 2000 paper's implication from completeness to least-fixpoint completeness is the dual shape. ONE has neither. | Unmatched. ALEPH-C09 is period zero on one 3-cycle, and the manuscript says that is not an \(H^1\) class. | external |
| The forward complete shell exists | For any domain \(A\) and any set of operations \(F\), the most abstract domain that refines \(A\) and is forward \(F\)-complete exists. It is the join of all such refinements. The paper calls it the forward complete shell. | Lemma 6.1; §1 | Unmatched against Sentence I. Sentence I says a requested initial need not exist. Lemma 6.1 says this shell does exist. Those must not be relabeled as one result. The existence is also not "Lift when compelled." | Unmatched. ALEPH-C04 does not construct a least Moore-closed family containing a given image. | external |
| The shell is a greatest fixpoint | \(S_F(A) = \mathrm{gfp}(\lambda \rho.\, \mu_A \sqcap \mathcal{M}(F(\rho)))\). The lower iteration adds the images of \(F\) and then Moore-closes. | Lemma 6.2; abstract | Unmatched as a fixpoint formula. Comparable shape to lift by adding distinctions the operation forces, which is `one.md`'s lift, and the shell is the most abstract such refinement. `one.md` §5 still applies: the added elements are subsets, a carrier extension of the abstract domain relative to a partition. | Unmatched. ALEPH-C05 says `joint_least` is not an order-theoretic terminal property. A greatest fixpoint in \(\mathrm{Abs}(\wp(\Sigma))\) is that kind of property. | external |
| Forward completeness implies strong preservation | If \(A\) is forward complete for the atoms and the operators, then \(A\) is strongly preserving. | Lemma 6.5 | Comparable shape to Sentence D's sufficiency half: a hypothesis about fibers or images restores a descended reading. Lemma 6.5 has no section. | Comparable shape to ALEPH-C04 `demand_descends_to_realized_fibers` under fiber constancy. The PDF hypothesis is forward completeness for a language, not constancy on a report kernel. | external |
| The converse fails | Strong preservation does not imply forward completeness. The paper's example is a partitioning domain that strongly preserves a small language and is not forward complete for the predecessor. | Example 6.6 | Unmatched. The failed converse is parallel to Example 3.4 in the 2000 paper and is not Sentence N. | Unmatched. | external |
| Strong preservation corresponds to the shell | If the language determined by a domain \(A\) and operators \(F\) is closed under infinite conjunction, the most abstract strongly preserving domain for that language is the forward \(F\)-complete shell of \(A\). | Theorem 6.7; §6.2 | This is the correspondence the abstract states. It is not an identification with Sentence A or Theorem C. Theorem C adjoins a free algebra for a missing value. Theorem 6.7 closes a domain under operators inside a powerset. | Unmatched. No Aleph claim equates a preservation property with a greatest fixpoint of a domain operator. | external |
| Shell of the top, or of the atoms | \(AD_L\) is the forward complete shell, for atoms and operators, of the most abstract domain \(\{\Sigma\}\). Equivalently, it is the forward complete shell for the operators of the Moore closure of the atoms. | Corollary 6.8; §6.2.2 | Unmatched beyond the previous row. Starting from \(\{\Sigma\}\) is a greatest abstraction, not ONE's fieldless carrier. | Unmatched. ALEPH-C02 says the mark is `Unit` and the empty carrier is `Empty`, and that they are not interchangeable generators. \(\{\Sigma\}\) is neither. | external |
| Partition algorithms are a further abstraction of the shell | For a language closed under infinite conjunction, the coarsest strongly preserving partition is the partition image of the operator shell of the Moore closure of the input partition. If the language is also closed under negation, the partitioning domain of that partition equals the shell. If not, the partitioning domain is strictly coarser: the partition refinement is not optimal in the lattice of abstract domains. | Corollary 6.9; the remark after it; Example 6.10 | Comparable shape to the carrier limit: partition refinement stays inside partitions. The shell may leave them. `one.md` states the limit as a reason a generative calculus needs carrier extensions. Corollary 6.9 is one theorem in that direction. It is not a derivation of \(S^n\). | Unmatched. A Myhill–Nerode refiner is not stated in the Aleph claims opened in the manuscript. The user's conclusion that partition refinement is one instance of a broader calculus is a reading of Corollary 6.9 and Proposition 5.10. It is not ALEPH-C04. | external |

## Table 3. Bisimulation, simulation, and stuttering

§7 characterizes three behavioural equivalences as forward completeness of a predecessor transformer. `one.md` lists universal coalgebra as a neighbouring field. That list entry is not these theorems.

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Bisimulation | On a Kripke structure, a partition \(P\) is a bisimulation if and only if the partitioning domain \(\mathrm{adp}(P)\) is forward complete for the atomic propositions and the predecessor \(\mathrm{pre}_\to\). | Theorem 7.2; abstract | Unmatched. Witness-and-distinction is the candidate `one.md` would reach for. The theorem is not that candidate. No ONE sentence mentions bisimulation. | Unmatched. | external |
| Bisimulation and CTL, finitely branching | For finitely branching \(K\), the most abstract strongly preserving domains of CTL and of finitary Hennessy–Milner logic with existential next coincide with \(\mathrm{adp}(P_{\mathrm{bis}})\). Forward completeness for the CTL operators reduces to forward completeness for complement and predecessor. A bisimulation algorithm is the partition image of that shell. The Paige–Tarjan algorithm is included. | Lemma 7.1; the display after it | Unmatched. Composition of operators reducing to a smaller set is \(S^4\) only as an analogy. | Unmatched. | external |
| Divergence-blind stuttering | A partition is a divergence-blind stuttering partition if and only if \(\mathrm{adp}(P)\) is forward complete for the atomic propositions and the existential until operator \(\mathrm{EU}_\to\). | Theorem 7.3 | Unmatched. | Unmatched. ALEPH-C09 is exactness on one three-edge cycle when the period is zero. The manuscript obstructs reading that as a cohomology class. It is not stuttering. | external |
| Stuttering on a finite state space | For finite \(\Sigma\), the divergence-blind stuttering partition equals the logical partition of the propositional language with existential until. The Groote–Vaandrager algorithm is the partition image of the shell for complement and \(\mathrm{EU}_\to\). | Corollary 7.4; the display after it | Unmatched. | Unmatched. | external |
| Simulation preorder | A preorder \(R\) is a simulation if and only if the disjunctive domain \(\mathrm{add}(R)\) is forward complete for the atomic propositions and the universal predecessor. | Theorem 7.8 | Unmatched. Sentence N's symmetry with no fixed repair is a different selection failure. A simulation preorder is not that symmetry. | Unmatched. | external |
| Simulation equivalence and ACTL | For finitely branching \(K\), the most abstract strongly preserving domain of ACTL equals that of the sublanguage with atoms, negated atoms, conjunction, disjunction, and universal next. Lemma 7.5 reduces forward completeness for the ACTL operators to union and the universal predecessor \(\widetilde{\mathrm{pre}}\). The sentence after the lemma says a simulation-equivalence algorithm is the partition image of that shell. One displayed formula on that page writes the shell with an unmarked predecessor. Theorem 7.8 and the lemma both use the universal predecessor, and this row follows them. | Lemma 7.5; Theorem 7.8 | Unmatched. The reduction is a PDF calculation. | Unmatched. | external |
| Preorders as domains | The paper represents preorders by disjunctive abstract domains, with an adjunction between preorders and abstract domains. The disjunctive shell is disjunctive completion. | §7.3.1; Lemma 7.6; Theorem 7.7 | Unmatched. Sentence A states an adjunction from initial repairs. Theorem 7.7 is an adjunction already inside the powerset framework. | Unmatched. | external |

## Table 4. Related constructions the paper places beside its own

| Result | What the PDF states | Where | Match in ONE | Match in Aleph | Status |
|---|---|---|---|---|---|
| Partitioning and complement | A domain is partitioning if and only if it is forward complete for complement. | Corollary 3.3 | Unmatched. | Unmatched. | external |
| Spurious counterexamples | Giacobazzi and Quintarelli relate a spurious ACTL counterexample on a partition to a lack of standard completeness of the partitioning domain, and they use the 2000 shell construction to refine it. The paper records that relationship. It does not adopt CEGAR as the definition of forward completeness. | §8 | Unmatched. `one.md`'s pointer to cs/0401016 is this literature, still an analogy. | Unmatched. ALEPH-C03 blocks a decoder. A spurious path is not `O`. | external |
| Languages outside the paper | The conclusion restricts the results to state formulas. Linear-time languages, fairness, and a generalized Paige–Tarjan procedure are named as further work or as a later algorithm in the author's reference [45]. | §9 | Unmatched. | Unmatched. | external |

## What stays unmatched, and what was not identified

Unmatched against both manuscripts: the behavioural equivalences, the greatest-fixpoint formula, the existence of the forward shell, the orthogonality of the two completeness directions as a theorem of ONE or Aleph, Proposition 5.10's negation criterion, and the related-work rows.

Identifications refused:

- Forward completeness is not Sentence D and not ALEPH-C04.
- The forward complete shell is not the saying, not the bet, and not Sentence I. Sentence I is a nonexistence result. Lemma 6.1 is an existence result. Example 5.16 of the 2000 paper is the nonexistence result for a different extension problem, the least fixpoint-complete extension.
- A partition quotient \(X/{\sim}\) is one case. Proposition 5.10 states when the most abstract strongly preserving domain is that case. The three-point overlapping family in the later reading is an illustration, not a PDF theorem and not an Aleph theorem.
- Universal coalgebra, named in `one.md`, is not written up here.
- This note does not edit ANA-667. Treating the paper as reference material for that IR is the user's recorded intention.
