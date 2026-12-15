# Aleph — Canonical Ideas and Expansion Questions

**Working thesis:** mathematics develops through explicitly admitted distinctions, operations, obligations, and witnesses. Resolve a demand within admitted resources; when that is impossible, justify a structural extension or record the remaining obstruction.

The durable contribution is a discipline of construction and preservation. The supplied models establish conditional results and sharp counterexamples. They do not yet derive a productive generator from the bare mark.

This revision integrates the earlier condensation with the new WolandFoundation and WolandGenesis materials. Definitions and theorem statements take precedence over broader report prose. **Source-inspected** below means the Lean declaration and proof body were read; compilation receipts remain source-reported, not replayed here.

## 1. Admission, availability, and interpretation are different

An inscription can be supplied without being admitted. An admitted expression can become unavailable without becoming false. An interpretation can assign enormous structure to one glyph without constructing that structure.

Keep four statuses distinguishable: currently available, withdrawn, prohibited, and never admitted. Genesis supplies a finite example showing that the availability bit alone loses the difference between withdrawn and never admitted. Its general status specification does not enforce that all status predicates are mutually exclusive.

WolandFoundation supplies an event model:

\[
h=[e_1,\ldots,e_n],\qquad \operatorname{avail}(h,x)\in\{\mathrm{false},\mathrm{true}\}.
\]

Availability requires an admission event. Under the revival policy, the last admission or withdrawal concerning an expression decides its availability. Under the permanent-withdrawal policy, any withdrawal blocks later revival. Both satisfy the final-withdrawal law; neither policy is uniquely forced.

**Keep:** admission, erasure, prohibition, and negation have different consequences. **Expand:** define their laws and dependency receipts before identifying any of them.

Owners: `Genesis.availability_alone_loses_history`; `Woland.admissionSource`, `sharedWithdrawalLaw`, `policyUnderdetermined`.

## 2. Sameness is a declared reading

Use comparison and criterion-indexed sameness:

\[
C:X\times X\to V,\qquad S_\alpha:V\to\mathrm{Prop},
\qquad a\sim_\alpha b\iff S_\alpha(C(a,b)).
\]

WolandFoundation realizes this through a bare relation on host-presented frames:

\[
R:\operatorname{List}(\Gamma)\times\operatorname{List}(\Gamma)\to\mathrm{Prop}.
\]

Its commitments must be stated precisely:

| Commitment | Actual content |
|---|---|
| K1: reflexivity | \(R(x,x)\) |
| K2/K3 | Symmetry and transitivity |
| K4a: singleton faithfulness | \(R([a],[b])\implies a=b\) |
| K5: empty-frame separation | \(x\ne[]\implies\neg R([],x)\); reverse direction needs symmetry |
| K6: multiplicity preservation | Related frames have equal occurrence counts for every glyph |
| K7: full presentation faithfulness | \(R(x,y)\implies x=y\) as host lists |

From K1 and K4a,

\[
R([a],[b])\iff a=b.
\]

This characterizes singleton sameness relative to supplied glyphs and host equality. It does not create glyphs or prove an absolute minimum foundation.

K7 is stronger than merely preserving order: it already forbids identifying any unequal lists. With K1 it makes the reading exactly list equality. The commitments are therefore not all independent; for example, K7 implies K4a, K5, and K6.

Owners: `Woland.Reading.*`, `minimalDistinction`, `faithfulUnique`, `quotientCoherence`.

## 3. Preserve the countermodels to automatic structure

| Frames | Reading that identifies them | Reading that separates them | Lesson |
|---|---|---|---|
| \([A]\), \([A,A]\) | Set reading | Faithful reading | Repetition need not retain multiplicity |
| \([A,B]\), \([B,A]\) | Multiset reading | Faithful reading | Multiplicity does not determine order |
| \([A,A]\), \([A,B]\) | Special merge reading | Multiset reading | Singleton faithfulness does not determine composite content |
| \([]\), \([A]\) | Special bridge reading | Faithful reading | Empty-frame separation is an extra commitment |

Each pair of models agrees on the specified shared assumptions while disagreeing on the target question. Withholding a commitment leaves possibilities open; it does not force every weaker reading to collapse the distinction.

Reflexive, transitive readings can fail symmetry; reflexive, symmetric readings can fail transitivity. The universal relation satisfies equivalence laws while distinguishing nothing. The empty relation satisfies implication-shaped restrictions while supplying no positive sameness verdict.

**Keep:** study which distinctions a commitment preserves, using paired models. **Expand:** recover the implication structure between commitments rather than calling the whole inventory independent.

Owners: `Woland.multiplicityUnderdetermined`, `orderUnderdetermined`, `contentUnderdetermined`, `voidUnderdetermined`, `vacuous_negative_commitments`.

## 4. Difference, comparison, and availability require separate evidence

An irreflexive relation with a witnessed edge certifies distinct endpoints:

\[
(\forall x,\neg r(x,x))\land r(a,b)\implies a\ne b.
\]

Genesis supplies a different sufficient certificate:

\[
r(a,b)\land\neg r(b,a)\implies a\ne b.
\]

This uses asymmetry at the witnessed pair, not global irreflexivity. Neither certificate alone generates another object or another obligation.

An unavailable comparison is neither a positive comparison result nor a witnessed difference. More precisely, failure to obtain a sameness witness must not be identified with a successful comparison returning “different.”

Owners: earlier Aleph WIR declarations; `Genesis.witnessed_distinction_endpoints_distinct`, `absent_has_no_decision`.

## 5. The core obstruction is incompatible answers behind one report

For supplied report \(\pi:X\to R\) and demand \(\nu:X\to Q\),

\[
O_{\pi,\nu}(a,b):\iff\pi(a)=\pi(b)\land\nu(a)\ne\nu(b),
\]

\[
O_{\pi,\nu}(a,b)\implies\nexists d:R\to Q:\nu=d\circ\pi.
\]

Deterministic postprocessing preserves the collision. A relational version requires a decoder that respects the declared relations.

Positive constancy on fibres gives descent through the kernel quotient. Constructively, absence of an obstruction pair yields only double-negated answer equality unless equality is stable or decidable. A total decoder on all reports also needs justified values outside the realized image. A bare nonfactorization proposition does not automatically supply a stored counterexample certificate.

One sufficient refinement is

\[
J=(\pi,\nu),\qquad\ker J=\ker\pi\cap\ker\nu.
\]

Both old report and demanded answer are recoverable from it. Every report retaining both factors to \(J\). This is leastness of retained distinctions, not minimum glyph cost or a unique representation. Repeating the same demand adds no new distinction.

Owners: earlier Aleph `O_blocks_factors`, `RelWitness`, `Joint`, `joint_least`.

## 6. Current failure and impossibility are different

For a fixed reading and permitted changes,

\[
\operatorname{ObstructedAt}(R,h,q)
:\iff\neg\exists e:\operatorname{Satisfied}(R,h\mathbin{++}e,q).
\]

An unsatisfied demand may still have an admitted repair. For example, withdrawal resolves an absence demand about an available frame. Calling this a “removable obstruction” must not erase the distinction from certified impossibility under the same change class.

**Important limit of the present model:** every finite event suffix is permitted. The displayed reduction lemmas give, for every history,

\[
\begin{aligned}
\operatorname{SatisfiableFrom}(R,h,\mathrm{Same}(x,y))&\iff R(x,y),\\
\operatorname{SatisfiableFrom}(R,h,\mathrm{Diff}(x,y))&\iff\neg R(x,y),
\end{aligned}
\]

and absence is always satisfiable by withdrawal. For these requirements, individual reachability is independent of the starting history. It does not require the extension to preserve all other demands or remain coherent.

**Expand:** constrain admissible repairs by retained commitments, dependencies, and budgets. This is needed before individual satisfiability can support the intended history-sensitive obstruction calculus.

Owners: `Woland.Satisfied`, `SatisfiableFrom`, `satFrom_reqSame`, `satFrom_reqDiff`, `satFrom_reqAbsent`.

## 7. Certificates have dependencies and a scope of validity

Genesis proves a concrete support example: withdrawing root \(0\) removes support for dependent \(1\), while independent \(2\) survives. WolandFoundation proves that a witnessed distinction survives admission with a fixed reading but can lose standing when an endpoint is withdrawn.

Its `coherent R h` checks every recorded claim against the **current complete history**, not the prefix at which the claim was recorded. A retained sameness record can therefore become uncertified after withdrawal.

**Keep:** distinguish “this was certified then” from “this is usable now.” **Expand:** retain historical receipts while separately tracking current support, retraction, and readmission. The present coherence predicate is not yet a proof that every event was justified when made.

Owners: `Genesis.dependent_lost_independent_survives`; `Woland.evCertified`, `coherent`, `withdrawalBreaksCoherence`.

## 8. Local success needs a composition theorem

A demand for available self-sameness and a demand for absence of the same frame are individually satisfiable and jointly impossible.

With a fixed reading, same/different requirements retain satisfaction under admission-only extensions. `reqSameCompose` explicitly constructs a joint witness for two same requirements. This supports a scoped composition result; it is not a theorem for arbitrary policies or repairs.

Coherence and task completion also differ. A quiescent history is coherent and satisfies every recorded demand. Admission preserves coherence; it preserves quiescence for absence-free histories. Admitting a frame required absent can break quiescence. The sources prove this sufficient condition and a counterexample, not the reported unrestricted “if and only if.”

The earlier chord-square summaries add a useful distinction: equal optimal repair costs need not give a common successful repair. Observation cost, repair cost, and admission cost measure different work.

Owners: `Woland.localNotGlobal`, `reqSameMonotone`, `reqDiffMonotone`, `reqSameCompose`, `quiescencePreservedUnderAbsenceFreeAdmission`.

## 9. Glyph stock, expressive capacity, and minimum cost are separate

Record glyph inventory \(\Gamma_h\), count \(g(h)\), rules \(\Lambda_h\), constructible expressions, active demands, and retained receipts separately.

The current `glyphCount` counts available **canonical singleton frames**, not glyphs occurring anywhere in available content. Admitting only \([A,B]\) makes that frame available while this count remains zero. Its repertoire is fixed at two glyphs.

Retention implies

\[
g(h')=g(h)+k\quad(k\ge0).
\]

Withdrawal can reduce live stock. An equal or larger count does not prove retention of the same glyphs. The additive theorem provides accounting, not minimum-cost certification.

For a declared task, admissibility class, and cost, minimum repair requires both an attaining construction and exclusion of cheaper alternatives. The new `MSS` structure stores a reading, history, and coherence proof; it contains no minimum-cost field. Its name alone does not certify minimality.

Two exact repertoire controls are worth keeping: three pairwise-distinct **single-glyph frames** need three glyph kinds; a frame containing two different glyph kinds needs two. These bounds concern the stated tasks, not general expressive power or multi-glyph encodings.

Owners: `Woland.MSS`, `glyphAdmitted`, `additiveAccountingLaw`, `S_not_monotone`, `twoGlyphsBoundDistinctSingles`, `threeGlyphsAttainDistinctSingles`.

## 10. Counting depends on what repetition preserves

For tally frames \(t_n=A^n\), the faithful reading gives

\[
R(t_n,t_m)\iff n=m,\qquad t_{n+m}=t_n\mathbin{++}t_m.
\]

The set reading identifies every positive-length tally. This demonstrates that glyph repetition alone does not force counting. It does not show that every reading without the full K6 contract loses counting, nor that two glyphs under the set reading lose all distinctions: their singleton frames remain distinct.

These theorems present host natural numbers through tallies; `Nat`, list recursion, and addition remain host supplies. Under separately supplied multiplication-only arithmetic and atomic naming, least missing multiplicative generators are primes. That is an application of relative irreducibility, not a derivation of arithmetic from the bare mark.

Owners: `Woland.countingEmerges`, `countingDoesNotEmergeWithoutMultiplicity`, `appendPresentsAddition`; earlier arithmetic discussion.

## 11. Continuation has several different meanings

| Established result | Exact scope |
|---|---|
| Admission preserves coherence | Given a coherent history, any frame can be admitted; repetition is allowed |
| Two continuations differ | At the empty history, admitting A and admitting B give different availability |
| Quiescence exists | Recorded demands can all be satisfied; further events remain possible |
| A fixed recurrence has a unique trace | Uniqueness is conditional on the supplied origin and recurrence; Genesis report only |
| Successor iterates grow unboundedly | Under the supplied step law on host `Nat`, finite iterates exceed every bound |

Existence of two allowed successors refutes uniqueness in that setting. It does not refute deterministic selection after adding a policy. Quiescence is not absence of successors, and coherence-preserving repetition is not productive growth.

Genesis exhibits stationary, cyclic, absorbing, and strictly growing total transitions. Totality alone selects none of these behaviors. Its report also preserves three controls: an empty-state anti-saturation example supplies no realization; a carrier with zero/successor operations can contain unreachable elements; and a coarse observation need not select between two supplied continuations. The corresponding modules are not supplied here.

**Derived finite bound:** on a fixed finite carrier \(X\), every distinction-preserving strict report refinement increases the number of realized report classes. Starting from \(b_0\) classes,

\[
N_{\mathrm{strict\ steps}}\le|X|-b_0.
\]

This bounds that refinement process, not every possible carrier extension or evolving rule system.

**Expand:** determine what licenses a genuinely new argument, demand, or operation after a distinction has been witnessed. Typed reuse of comparison results is a candidate mechanism; an idempotent singleton model prevents automatic novelty.

Owners: `Woland.continuationPossible`, `continuationUndirected`, `terminationPossible`; `Genesis.renewal_profiles_distinct`, `successor_growth_necessary`; earlier finite-refinement argument.

## 12. Keep the strongest downstream controls

**Residual preservation differs from continued impossibility.** An injective embedding preserves an old nonzero residual but can admit new candidates satisfying the task. In the earlier cyclotomic example, no element of \(\mathbb Z[\zeta_6]\) has squared modulus six, while

\[
z=(1+i)(\zeta_{12}+\zeta_{12}^{-1})\in\mathbb Z[\zeta_{12}],
\qquad z\bar z=6.
\]

This resolves an individual norm requirement, not the full fourth-MUB problem. Likewise, changing a reading to identify two previously distinct frames can satisfy a sameness demand while sacrificing protected information. Any proposed repair must say what it preserves.

**Finite evidence needs a limit bridge.** Positive defects on every finite grid need not have a positive uniform lower bound. The earlier normalized MUB residual has the stated estimate

\[
\delta_m-4\pi/m\le\delta\le\delta_m.
\]

Its use requires the same complete search domain, residual, and certified rounding bound. No qualifying computed minimum is supplied. Recover existing WDP/CODA transport, repair, and completion owners before implementing replacements.

**Removing generators leaves admitted rules.** In a unital complex algebra, empty generation still retains \(\mathbb C1\). The Monster-to-unit poem makes this hidden admission memorable; its final erasures remain literary, not a universal mathematical descent. Preserve the insight: “The unit was never among the generators. It was included in the price of admission.”

## Expansion priorities

| Priority | Question | Evidence that would constitute progress |
|---|---|---|
| 1 | What is a lawful repair of an accumulated construction? | An admissibility contract preserving named obligations, plus a repair witness or exclusion certificate |
| 2 | What survives withdrawal? | Separate historical validity from current support; handle dependent loss, independent survival, and readmission |
| 3 | Which commitments force which distinctions? | A reconciled implication map and countermodels; distinguish sufficient assumptions from necessary ones |
| 4 | What does a minimum symbol extension cost? | A declared inventory policy, task, grammar, operations, cost, attainment, and lower bound |
| 5 | What makes continuation productive? | Typed novelty and preservation witnesses; controls for repetition, cycles, quiescence, and genuine extension |

For an exclusion of all finite admitted constructions, a useful certificate remains an invariant containing the starting admissions, closed under every admitted rule, and disjoint from the target. Budget exhaustion without that evidence remains unknown. None of these priorities requires inventing a replacement for existing Aleph, WDP, or CODA owners.

## Source and verification boundary

The consolidation covers the nine earlier inputs and twenty new attachments. The new Genesis reports are byte-identical copies; the two newly supplied Foundation reports are also byte-identical. These duplicates contribute no independent evidence.

| Source group | What was available |
|---|---|
| New WolandFoundation | All ten module sources plus the aggregate entry point: Glyph, Reading, Distinction, Counting, History, Obstruction, Continuation, MSS, Extension, Audit |
| New WolandGenesis | Admission, Comparison, Distinction, Renewal, the aggregate entry point, and the report |
| Missing Genesis implementation | Core, AntiSaturation, Extension, Counting, Obstruction, and Audit; their results remain report-only |
| Earlier synthesis inputs | Three ChatGPT archives, two Muse/debate documents, foundational review, RGB review, old Foundation report, and import stub |

Upload suffixes do not identify project versions: for example, `Counting(1).lean` belongs to **WolandFoundation**, while `Comparison(1).lean` belongs to **WolandGenesis**. Imports and namespaces resolve ownership.

Foundation reports a Lean 4.36.0 build; Genesis reports Lean 4.14.0. Source bodies were inspected, but neither build was rerun. `#print axioms` commands alone are not a fresh audit output. Primary WDP/ANA manuscripts and the wider repository remain outside this source review.

“Containerless” remains a research discipline about declared admissions and dependence. These formalizations still use host types, equality, lists, natural numbers, and ordered histories. They neither derive that metatheory from `<>` nor prove a universal impossibility of a different foundation.
