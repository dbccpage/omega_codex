# What lies under Aleph, and what one acquisition buys the next

AuthorityEffect: None. Review of PR #1926, starting at `d6034c92`, 2026-12-31.
Sections J and K were added later the same day: a review of the newest Lean files and [the next fifteen derivations](#k-the-next-fifteen-derivations).

## A. Minimal defensible vocabulary

**INTERPRETATION.** Keep the terms of a judgment, its cases, comparisons, reports, demands,
operations, evidence, costs and grants explicit. Define the rest locally. The table gives the
smallest useful instances here. Each row is an interpretation unless marked otherwise.

| Word and decision | Meaning and minimum input | Limit or test case |
| --- | --- | --- |
| Presence, retain outside the calculus | Occurrence as acknowledged | A token can record it. A singleton establishes neither occurrence nor persistence. |
| Sensation, retain outside | Felt quality, with attribution left open | Recording a bit does not establish feeling. Whether a subject is indispensable is a further philosophical question. |
| Awareness, retain outside | Availability to experience, possibly without an identified object | Access to a register proves nothing about awareness. |
| Attention, split | Selectivity can use a mask on alternatives. Intention requires independent evidence. | A filter selects even when nobody intends the selection. |
| Experience, retain outside | Articulation within awareness | A sequence of reports supplies order only. Empirical links to experience need independent validation. |
| Terms and presentation, retain | Terms specify what must hold. A presentation supplies particular cases, observations and allowed moves. | Two presentations can share a table and permit different moves. |
| Relation, comparison, sameness, distinguish | A relation is a predicate on tuples. A comparison can give a result to which a sameness criterion is applied. | Distance at most one on 0,1,2 fails transitivity. A quotient needs equivalence. |
| Difference and distinction, split | A positive edge, a denial of equality and an available test separating cases are distinct judgments. | A one-way edge cannot be inequality of labels. Absence from a log supplies none of them. |
| Report and demand, retain | A report gives available information. A demand specifies a required value or acceptable answers per case. | A refusal can itself be an output. Missing evidence still leaves the verdict open. |
| Witness, record and evidence, distinguish | A witness exhibits a claim. A record stores data. Evidence connects data to a claim by a warranted method and provenance. | A pair may witness a collision. A saved green flag alone cannot witness execution. |
| Recognition and identity, split | Recognition warrants a match by a stated criterion. Separate equality, identity across occasions and matching reports. | A repeated name can refer to different declarations. Substitution requires invariance in the allowed contexts. |
| Structure and construction, retain | Structure supplies incidences, operations or laws. A construction applies allowed operations to inputs. | A binary edge forgets parallel occurrences. Two operations can have identical carriers. |
| Fact and necessity, qualify | Relative to a nonempty set of compatible states, a forced fact holds in each. Necessity quantifies over the alternatives allowed by the terms. | A miscalibrated sensor can give the same stable error on every reading. |
| Obstruction and residual, split | An obstruction excludes a specified success. A residual is what remains under a stated comparison or quotient. | A failed search need not prove impossibility. A nonzero difference may represent the zero class. |
| Compression and repair, retain | A compression reduces a stated cost subject to preservation. A repair changes a presentation to meet a violated constraint. | Erasing the witness can reduce storage and leave the violation intact. |
| Acquisition and learning, distinguish | Acquisition installs usable evidence, a construction or a rule. Learning is the state or policy update across encounters. | A new file need never be used. A selector can change with the same store. |
| Fertility, retain as a profile | Future tasks made possible or cheaper for a specified interface, solver and budget | A new instruction can help one task and slow another. |
| Understanding and intelligence, qualify | Test transfer, explanation and adaptive selection on a named task family, possibly jointly. | One correct answer does not establish any general capacity or human understanding. |
| Authority, retain separately | A valid grant from a party with standing, for this act and scope | A sound proof grants no permission to act. |

## B. A positive working position

**INTERPRETATION.** State a claim from a specified position and say how it can be carried to a
second position. Use local quantification. Carrying a result across presentations requires a map or a fresh argument.
This discipline needs no completed domain of everything. A universe of objects with a global clock,
or a single case with a complete table, also permits it. It cannot decide which account of what exists is true.

**ASSUMED.** Separate the metalanguage (Lean types, equality, logic), a presentation (ports,
gluing, tests), what follows there (a collision or a factorization), and an interpretation of that
result. A definition introduces notation, an axiom changes the terms, a construction can prove
formal existence, and an executable implementation needs an effective method. Physical existence
and empirical adequacy need observations. None follows just from discovering a proof.

**PROVED.** Recurrence needs a repeat criterion. Retention needs a later readout of an earlier
record. Persistence adds a criterion connecting occasions. A directed cycle of length three is
asymmetric but fails transitivity. Reachability on a directed acyclic graph gives a partial order
after adjoining reflexivity. Assigning durations 1 and 7 to the same edge leaves that order
unchanged. Clocks count selected recurrences and require calibration to compare. Causation needs
further laws or interventions. Incomparability fixes no simultaneity. **CHECKED.**
`no_duration_decoder` excludes recovery of the specified duration segments from the final rung
regime. The learning proofs below use only the order of requests.

## C. Dependencies and the extra structure they cost

**ASSUMED.** Brackets mark supplied terms. These are sufficient routes, with no universal order
among the roots. **PROVED.** Each arrow follows by the construction indicated.

```text
[tuples] + [predicate] → relation
[pair comparison] + [criterion] → sameness → quotient if equivalence
[cases X, report π, equality] → kernel pair k, realized image im π, quotient X/k
[total demand q, equality] → ker q
k + ker q → inclusion test, collision test, repair k ∩ ker q
[acceptable answers] + fibers → common-answer test
[operations] + [observable tests] → context equivalence
[oriented cells] + [free abelian generation] → chains
[incidence with ∂∂ = 0] + chains → boundary complex → homology
[coefficient group] + chains → cochains → coboundary by precomposition with ∂
[homomorphism] → cokernel → residual modulo its image
cochains + coboundary → cocycles modulo coboundaries → cohomology
[finite cases, honest feedback, query interface] → interval → forced verdicts and call budget
```

**PROVED.** For total maps, inclusion means every merged pair has equal answers. Send a realized
report to that common answer. Conversely any decoder gives inclusion by substitution. The map
`[x] ↦ π(x)` is injective and onto the image. The Lean quotient eliminator works on classes.
The image-subtype proof in `ker_le_iff` uses choice. A section, or a lookup with a fallback,
can extend the decoder when supplied. Take X and the answer type empty and R a singleton for
failure of extension. Extracting a collision from failed inclusion uses classical reasoning or
effective search. The intersection is the greatest relation below both kernels, hence the
least additional refinement among unrestricted partitions. A relational demand instead requires
a common acceptable value on each fiber, with choice or a procedure to select them.

**PROVED.** Under total deterministic actions, agreement after every allowed word including
the empty word is stable by prefixing an action. Every stable equivalence preserving observations
lies inside it by induction. For many-input operations use every one-hole context and replace
arguments one at a time. Definedness, typed slots and coherence laws need their own terms.
For example, one of two merged states can admit a move while the other cannot. Agreement on
jointly defined results then says nothing. **CHECKED.** Apeiron `Words.suffixAB` separates
right from left stability. The empty word and b agree under every continuation for the suffix
ab, yet prefixing a separates them. The operad crosswalk checks rejection on a colour mismatch.

**PROVED.** Finite formal sums of oriented cells are chains. A boundary sends each cell to
its signed faces and extends additively. Homology divides cycles by boundaries. Cochains are
homomorphisms out of the chain groups. Precomposition gives d² = 0 from ∂² = 0. For a map f
of abelian groups the cokernel is the target modulo im f, so a residual there vanishes exactly
when it has a preimage.

**PROVED.** A family of ordered pairs always gives a graph complex by retaining the occurrences
as generators and sending an edge to target minus source. A proposed next boundary is allowed
exactly when its image consists of cycles. Edge values in an abelian group give a cochain.
They represent an H¹ class exactly when closed. They are differences of vertex values exactly
when all signed cycle sums vanish (integrate from a root in each finite component).
For a global demand, `d⁰q(a,b) = q(b) − q(a)` on kernel edges. A nonzero such cochain is exact,
so its absolute class vanishes. Relative to the vertex subcomplex, degree-zero cochains vanish,
so that same nonzero cocycle survives. A triangle with odd binary edge sum gives a nonzero class
on the unfilled loop and fails closedness when filled. In Čech descent the analogous H¹ test
needs a cover, compatible restriction maps and cocycle data, for example translation differences
between local choices. Arbitrary gluing failures need not have this form.

**PROVED.** Free generation with a marked basis retains the occurrences. Dropping the basis,
summing opposite contributions or taking a quotient can lose them. Differences recover vertex
values only up to component constants. Linearization constructs a new language and may also
compress it. An arbitrary homomorphism already has a cokernel in abelian groups. Neither a
chain complex nor a comparison of reports is required to define it.

**SOURCE READING.** [Interface modes](../lean4/InterfaceModes.lean) add a cost to a
specified product interface. A mode is a product of slot predicates contained in a demand;
a cover collects such modes, and its cost is their number. The zero and one criteria, the
pairwise clash lower bound, and the finite search are stated in
[ANM-167–173](../paper_claim_ledger.md#anm-167). Equality of n-bit inputs costs 2ⁿ modes,
while four-value inequality shows that pairwise clashes do not always certify the minimum.
A disjoint cover may cost more than an overlapping one. A composite cover comes from the
outer demand and the inner demands it induces, but optimal local covers can still give a
nonminimal global cover. The finite search needs an enumerated carrier and a complete codec;
no efficiency bound follows. This source was not independently built in this update.

**INTERPRETATION.** A new interface or operation may change the mode cost of a named demand;
that cost alone does not establish acquisition, transfer, intelligence or a benefit on other
tasks. Compare the same demand and account for the permitted slots and operations before
calling a change a saving. For partial maps, an undefined result does not satisfy the demand.

## D. Compression, obstruction and fertility

**PROVED.** The coarsest report preserving a family of total demands has the intersection of
their kernels. A new feature changes nothing at the kernel level iff the old kernel is contained
in the feature kernel. Allow all Boolean tests and a singleton indicator detects each lost pair
(classically). For a finite fiber, a spanning tree suffices to test constancy by transitivity.
For linear maps on finite-dimensional spaces it suffices to check that the demand kills a basis
of the report kernel. These savings use different supplied operations.

**INTERPRETATION.** Compare four sets under a common budget and interface. Expressive capacity
counts formulable demands, generative capacity counts constructible objects, computational
capacity counts solved tasks, and acquisitional capacity counts feasible updates and what they
enable later. The last becomes computational reachability if tasks include constructing and
installing a successor state with the same costs. On an answer-only interface the two can differ.

**PROVED.** Add a question token with no solver to expand expression alone. Add a constructor
for an unobserved second bit to expand generation alone. Replace a two-step path by a verified
one-step shortcut to expand unit-budget reach with unchanged closure. Give identical answer
tables to two systems but allow only one to retain a discovered shortcut across calls.
Their current answers agree and their attainable next stores differ. A bijective reorder can
move the desired rule from second to first under a one-inspection budget. Appending a valid
rule at the front can undo the gain. This last loss concerns a fixed scanning policy. An optimum
with free access to the old policy can ignore the addition. These are the mechanisms in the
[Discovery Wager](../../../omega_engine/alephir/docs/experiments/the_aleph_ir_discovery_wager.md).
The supplied S8 timings are excluded from the evidence here.

**PROVED.** For a fixed union menu, buying a subset changes present reach and remaining cost.
Exceeding the union requires a changed menu or composition rule. Failure can prune all candidates
sharing the witnessed defect. A witness alone installs no new operation. Parity gives increasing
returns, since either bit alone has value zero and the pair has value one. For finite lists with
arbitrary nonnegative integer weights, universal dominance is exactly inclusion of settled sets.
Use unit weight on a single missing task for necessity and sum for sufficiency. Incomparable sets
therefore defeat any single ranking that must respect every strict preference. Counts and worst-case
ceilings remain valid scalars for their own objectives. **INTERPRETATION.** Replace “ultimate
compression” with amortized cost at fixed correctness, including the cost of improving the selector.
Record length, proof length, retrieval effort and acquisition cost can move independently.

## E. What a paid discovery buys later

**Statement** · **PROVED.** Each paid answer to an open total demand decreases the remaining
call bound by at least one. Its effect on a particular later bill can have either sign.

**Holds On (Terms)** · **ASSUMED.** Order partitions by inclusion of merged pairs. During a block the unknown report
kernel k is fixed. A query asks whether `k ≤ a`. A failure returns honest `w ≤ k` with `w ≰ a`.
All candidates consistent with these constraints are allowed. The witness selection policy carries
no additional information. Calls, local order tests and report evaluations have different prices.

**Discharges / Extends** · **CHECKED.** ANM-126 specializes the chain argument of ANM-023.
ANM-127 separates feedback and selection rules. ANM-128 tests the boundaries.

**Counterexamples / Excluded Scope** · **REFUTED.**
countermodel: On the four cases in F, skipping a settled test suppresses a useful witness.
obstructs: A smaller gap need not reduce the number of calls on a fixed continuation.

**Lean / Rust / Receipt Pointers** · **CHECKED.** [SettledDemands](../lean4/SettledDemands.lean) and the
[finite-learning bridge](../lean4/AnomalonV000.lean) give the following results.

- The join lo of witnesses and meet hi of confirmations, including prior bounds, describe exactly
  the compatible kernels. The endpoints themselves show why `hi ≤ a` forces yes, `lo ≰ a` forces
  no, and otherwise both answers remain possible.
- On any finite stream the algorithm pays at most `rank(k) − rank(lo)` failures and
  `rank(hi) − rank(k)` confirmations. Rank plus the number of least representatives equals n.
  From scratch the total is at most n − 1 for n ≥ 1. A descending chain splitting off one
  case per request leaves each next verdict open to an always-correct passive learner.
- During repairs on the same ranked order, let G be the upper rank minus the lower rank.
  `history_calls_le` gives **calls + final G ≤ initial G + Σ max(0, G after repair − G before repair)**.
  Each block must establish containment again. Revalidation work is separate. A refinement of k
  preserves the old upper bound, a coarsening preserves the old lower bound, by transitivity.
  A complete reset adds at most n − 1 to the budget. **PROVED** by hand, arbitrary resets admit
  no bound in n alone. On two cases a new unconstrained report can require another call every round.
- A transcript of arbitrary partition queries with only yes/no replies that forces rejection of
  every nonconstant Boolean cut on a constant report needs at least **2^(n−1) − 1** queries.
  Each unasked cut itself remains a candidate. Fixing the colour of case zero removes complements.
  **PROVED** by hand, asking each cut attains the bound. This is a certainty requirement. A learner allowed mistakes
  can predict the majority of compatible partitions and discard at least half on each mistake,
  hence at most ⌊log₂ Bell(n)⌋ mistakes by hand. Computing that majority may be costly.

**PROVED. Exact active cost with one pair per failure.** Start ignorant on n ≥ 1 cases. To identify
a report with c classes, using only the stated oracle, **n − c + 𝟙[c > 1] calls are necessary and
sufficient** for certainty against arbitrary honest pair replies. Every failure edge joins two
vertices of the same true class. If those edges leave more than c components, their component
partition also fits all confirmations and witnesses. Thus at least n − c edges are needed. For
c > 1 the constant report also fits every failure, so some confirmation is necessary. Ask for
lo itself whenever the interval is open. Each failure merges exactly two components. A confirmation
closes the interval, and reaching one component closes it for free. This proves optimality by hand.
Lean checks the rank and the at-most-one-confirmation parts. A witness containing many edges
can beat the pair lower bound. The exact-learning precedents are Angluin (1988), *Queries and
Concept Learning*, and Helmbold, Sloan and Warmuth (1990), *Learning Nested Differences of
Intersection-Closed Concept Classes*.

**CHECKED. Finite transfer.** Write a partition as its labels in case order. Start with verified
indicator and pairing operations. Hidden k is 0012. Asking 0111 fails with edge 01. Five of the
15 partitions merge that pair, so the edge rules out ten demands, including
four of seven proper cuts. Replace the explicit candidate list by two six-bit pair masks.
The lower mask now describes 0012. Asking this constructed demand confirms it. Its class labels
supply a reusable decoder for every coarser demand, and a split of 01 rejects every other one.
On subsequent requests 0011, 0010, 0110, 0012 the active learner pays zero further calls.
The passive learner pays for the first two confirmations, whose meet is 0012. Even excluding
the active query itself, the first three requests test transfer. Enumeration over partitions
through five cases also checked the active count for every possible sequence of returned pairs.

**ASSUMED prices, PROVED totals.** For this four-case example use fixed-size word operations.
Charge 2 to retrieve and validate the starting library, 15 to generate the candidate masks, 15
to store them, 15 to filter them after the first failure, 2 to convert to endpoints and 2 to store
these. Charge 5 per incoming request (fetch, applicability, two order tests, output). Charge
10 for each oracle search including a failed search, 2 for checking its reply, 1 for a receipt,
1 for maintenance. The active selector also pays 3 to construct, validate and submit its extra
question. Thus active costs 51 + 25 + 28 + 3 = **107**, passive 51 + 25 + 42 = **118**.
A competent baseline can initialize the two endpoints directly, omit the enumeration and filtering,
and run the very same active policy. No separation survives against that baseline. These tariffs
are illustrative, with storage charged per written word. They are not timings.

**PROVED.** For T requests and m calls, compare `mD + T·O + M` with `nE + T·L + N`,
where D is the oracle price, O includes both order tests, E evaluates one report, L tests against
the recovered kernel, and M,N include setup, conversion, indexing, storage, checking and upkeep
outside those prices. Either side can win. A complete normal form must decide exactly the target
relation. The exponential separation concerns feedback under certainty. It gives no asymptotic
gain over a baseline with the same witness oracle, incremental closure and query selection.

## F. Counterexamples that change the verdict

**REFUTED.** The first pass tried to use kernels for everything, to price future work by settled
sets and to choose repairs by maximizing those sets. The following tests delimit the surviving
claims in C–E.

| Inference under attack | Finite counterexample and consequence |
| --- | --- |
| An assertion supplies a witness, or incidence supplies difference | True holds over the empty type with no point. A loop on one point has incidence. An empty relation on two points is irreflexive and exhibits no edge. |
| A witnessed irreflexive edge gives symmetry or an orientation of time | The sole edge 0→1 is asymmetric. Add its reverse and exchange preserves the unpointed pair. Pointing both ends forbids that exchange. Irreflexivity does imply unequal endpoints by substitution. |
| Symmetry plus irreflexivity gives apartness, or apartness gives identity | On three points connect only 0 and 1 both ways. The bystander defeats cotransitivity. The empty apartness on two points fails tightness. With cotransitivity, negated apartness is transitive by applying it to the middle point. |
| Present agreement implies updatability | Merge 0 and 1 and isolate 2. Send 0 to 0 and 1 to 2. A decoder for today's output gives no next-state rule. |
| Every failure has a pair or a least repair | With three cases and three answers, accept a precisely when a ≠ case. Every pair succeeds but the triple fails. For the requirement 0 apart from 1, both 02/1 and 0/12 work. Their join fails. With just two cases the same requirement *is* a total kernel query. |
| Knowing more always reduces the bill | Constant report, tests for membership in {1,3}, {3}, {2}, witnesses 23, 03, 02. A fresh learner pays once and reuses 23. Knowing 01 skips the first call and costs two later. Lean counts the failures. |
| Current dominance persists | A knows 01, B knows nothing. Ask whether 0 is isolated. A skips. If the oracle supplies the whole constant kernel to B, B settles everything and A does not. This reversal uses a multi-edge witness. A single edge 02 instead makes the two states incomparable. |
| Give priority to a repair settling the most demands | The discrete report answers all total demands when available. Keeping all distinctions can violate a storage or privacy constraint. Changing the demand, deleting a witness and repairing the report are separate acts. |
| Reaching a goal means reaching it safely | The only path s→b→g visits forbidden b. A new move can also break stability of a previously valid quotient, as in the three-state update above. |
| Sharing data is always sufficient for cooperation | Two parties each hold one bit and have one unit of work each. Pooling the bits suffices for parity. Now require two distinct scoped endorsements of that parity. With identical pooled data and two actions, one party acting twice cannot supply the other grant. Coordinated signing succeeds. The separation depends on nontransferable permissions. If all actions and data can be pooled, a central simulator can replay both local policies. |
| Stability proves truth or grants authority | Two stuck sensors always read 0 when the reference reads 1. Two local green verdicts coexist with a red joint verdict. Set evidence true and grant false. A refusal observed in one state and an answer in another can separate states even when the returned value alone cannot. |

**INTERPRETATION.** A demand and protected constraints must precede repair selection. Test feasibility,
preservation and authority, then compare cost and transfer on the declared tasks. Changing a demand
requires its own warrant. Joint task success can be attributed to a team under those terms. It
establishes no claim about consciousness, care, forgiveness or compassion.

## G. What the Lean sources actually support

**CHECKED.** Lean 4.35.0 ran the listed local targets. The declaration names distinguish the
result from its interpretation. The checked Aleph files are under [fm/lean/Aleph](../../../fm/lean/Aleph).
The separate `WitnessedDifference` import root uses files in that directory.

| Source | Result and boundary |
| --- | --- |
| MinusOne, Mark, Relation, MarkReports, PointedRelations, PointedInitiality | `singleWitness_coherent_not_total`, `pi_erases_occasion`, `irrefl_witness_ne`, `swap_is_S2_automorphism`, `d2_initial` concern different terms. The last uses pointed relation-preserving maps. These roots do not form a compulsory sequence. |
| BooleanDifference, Apartness, ApartFirst, ApartnessSchemaPrices | `edge3Sym_not_cotrans`, `cotransitive_pair_can_fail_tightness`, `cotrans_schema_iff_wlem`, `stability_schema_iff_dne`. The last two are unrestricted schemas for the specified observations. Decidable zero tests avoid the uniform logical price. |
| FiberObstruction, DiscreteDescent, [AnomalonTransfer](../lean4/AnomalonTransfer.lean) | `realized_fiber_decode_iff`, `empty_source_no_factors`, `obstructionO_iff_d0_nonzero`, `g3Loop_H1_nonzero`, `g3Filled_defect_not_cocycle`, `uniform_iff_common`, `pairwise`, `no_uniform`. The relative calculation in C is by hand. |
| [Apeiron](../../000-APEIRON/lean4/Apeiron.lean), [symbol game](../../ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean), [operads](../../ANA-005-OPERADS/lean/Crosswalk.lean) | `Words.product_iff` gains the explicit suffix counterexample. `finite_fixed` and Aleph `quotient_refinement_from_one` already use finite stabilization. `check_graft_none_of_mismatch` is a typed composition test. |
| [Projection](../../ANA-021-PROJ-OBS/000_projection_obstruction/lean4/ProjectionFactor.lean), [LGGR](../../ANA-090-LGGR/lean4/LGGR/DescentAndTransport.lean), Aleph AuthorityFirewall | `leftover_with_still_picture`, `local_green_global_red`, `binary_defect_cancellation`. Aleph's `asserted_guards_not_evidence` pairs green flags with 1 ≠ 2. `no_guard_truth_decoder` quantifies over unconstrained truth bits. Neither certifies an execution. |
| [CertifiedLearning](../lean4/CertifiedLearning.lean) and ANM-126–128 | `finite_learning_bound` counts increases in classified bits. `known_add_gap` identifies the unclassified count with G using redundancy at lo and nonredundancy at hi. `interval_learning_bound` applies that earlier theorem. Endpoint sufficiency, split call counts, transcript lower bound, active confirmation bound and repair accounting are the additional statements here. |

**CHECKED.** Mark's `representation` evaluates a natural reader at the identity. Its
`yoneda_nat_roundtrip` covers the supplied Type-valued setting. MinusOne's
`functionalDiagonalFixedPoint` needs a row representing the transformed diagonal.
`magmoidal_lawvere_fixed_point` assumes diagonal structure and weak row surjectivity on points.
Two rows 0 and 1 on a single independent column cover all Boolean columns without self-application.

**PROVED.** A fixed-point-free transformation excludes such a represented diagonal. A learner
can display a missing split given two equal reports and distinct required outcomes, even without
a replacement feature. If it has only identical accessible records, any deterministic judgment
from those records agrees. There is no general bar here on recursive improvement or a proof of
global completeness. Tarski needs internal syntax, substitution and truth adequacy. Gödel needs
effective axiomatization, sufficient arithmetic, encoded provability and suitable consistency
hypotheses. Undecidability needs effective computation and a reduction or a self-input argument.
For background see Mac Lane on Yoneda, Lawvere (1969) on diagonal arguments, Birkhoff on partition
lattices, Ganter and Wille on Galois connections, Berge on hypergraph transversals, and Leinster
on operads. See also Troelstra and van Dalen on constructive apartness, the Stacks Project
on Čech cohomology, and Chvátal (1979) on weighted set cover. No priority claim is made.

**CHECKED.** In [lean4](../lean4), `lake build SettledDemands`,
`lake build AnomalonV000 RetentionAndReconstruction AcquisitionAndCapability` and
`lake env lean AxiomAudit.lean` succeeded. Among the 46 printed SettledDemands declarations
the only dependencies reported were subsets of `propext`, `Classical.choice` and `Quot.sound`.
`forced_iff_settled` and `jointly_enough` use none. Apeiron `Words.suffixAB` uses `propext`.
The standalone [CODA file](../../ANA-100-CODA/lean4/Coda.lean) failed, including a mid-file
import at line 48. Its text distinguishes grants from evidence, but this run cannot verify
its package claims. No full Mathlib or repository-wide census is implied.

## H. Smallest next operation

**CHECKED by source inspection.** [Audit](../../../src/alephir/src/application/audit_op.rs)
selects pairs and requests replay. [Acquire](../../../src/alephir/src/application/acquire_op.rs)
consumes the audit and emits representative edges. Its n − 1 edges per cluster are a choice of
pairs, independent of ANM-126. [Relation classification](../../../src/alephir/src/domain/acquisition.rs)
already supports a bound verified separating counterexample. Failed promotion supplies no such witness.

**INTERPRETATION.** Add one read-only evidence lookup before scheduling a replay. Keep the
existing records and checker. Woland can use the same test when choosing what to recheck.

| Step | Input, output and obligation | Failure and price |
| --- | --- | --- |
| Validate scope | Match the exact judgment, declaration contents, universe alignment, imports, environment, checker, policy and freshness against bound evidence. | On change, revocation or missing provenance return open. Charge hashing and dependency validation. |
| Settle | For a fixed equivalence, return a checked path, a correctly scoped separating witness transported along checked paths, or open. Preserve the original evidence and mark derived results. | Stale or conflicting evidence requires review. Indexing a validated graph costs O(vertices + edges) with adjacency lists. Component lookup is constant after labelling. Charge path retrieval and checking separately. |
| Select | Skip a replay only when the requested artifact permits derived evidence. Otherwise use the existing verifier and record its outcome. | A new receipt, nonce or independent check may require fresh replay. A timeout stays open. Budget each verifier run and index update. |

**PROVED.** For negative edges a scan costs linear time in their count, or build a class-pair
index and charge for rebuilding it after merges. A single negative edge does not propagate
through a second negative edge. On the discrete report, merging just one unchecked pair gives
identical answers elsewhere. Thus pair-only certification can require n(n−1)/2 checks. There
is no partition-query saving to claim for this interface. **CHECKED.** Woland's
`stale_precedes_blocking_and_receipt` already distinguishes stale evidence. **CONJECTURE.**
Reusing eligible evidence reduces elapsed time only when avoided checks outweigh all lookup costs.

**INTERPRETATION.** Use the current replay binding and record schema. Hash matches select
candidates. Validate exact contents and applicability before transporting a proof. If the
relation lacks transitivity, restrict reuse to the identical judgment. The next measurement
should compare identical verdicts and evidence requirements before comparing elapsed times.

## I. Three decisions still requiring evidence

1. **UNRESOLVED.** Which consumers accept a derived path for the exact requested judgment,
   and which require fresh direct replay?
2. **UNRESOLVED.** On a fixed T100 revision and a changed one, how do lookup, verification,
   normal forms, storage and maintenance compare with an indexed incremental baseline?
3. **UNRESOLVED.** Which real repairs supply cheap transport proofs for prior bounds, especially
   when the case set or query language changes?

## J. Review of the files added on 30 and 31 December

Twenty-one Lean files were added to `lean4` in the 24 hours before 19:41 UTC on 31 December 2026. Thirteen had
been read before, in sections A to I, in the [first audit](audit_001.md), or in the [second](audit_002.md).
The other eight are read here. Each ledger sentence was compared with the statement Lean checks, and
doubtful ones were tried on small cases. One agent did this reading, with no second reader.

**CHECKED.** No theorem in the eight files is wrong. Two ledger sentences were false as worded, and others said more
than the theorem or left out a condition. All are corrected in the [ledger](../paper_claim_ledger.md).

| File | Claims | What the reading found |
| --- | --- | --- |
| [CircularContracts](../lean4/CircularContracts.lean) | ANM-134 to 141 | ANM-134, 135 and 137 hold as written. ANM-138 needs a value for every variable. ANM-139 to 141 left out conditions: safety promises, nonempty promises, a nonempty alphabet. A rate in ANM-140 is reached only if its bounds are. |
| [InvariantLanguageCompleteness](../lean4/InvariantLanguageCompleteness.lean) | ANM-142, 143 | ANM-143 was false for arbitrary clopen bases. It holds for languages closed under complement and intersection. “Certify nothing” was too strong: only incompleteness is proved. The search in ANM-142 needs a finite carrier. |
| [AlternationDepthOfGoals](../lean4/AlternationDepthOfGoals.lean) | ANM-144, 145 | The bound on negation in ANM-144 is “at most one”. The cost in ANM-145 is a natural number. |
| [TwoSidedRepairCertificates](../lean4/TwoSidedRepairCertificates.lean) | ANM-146, 147 | ANM-147 was false when there is nothing to meet and the empty set is banned: its condition holds and no repair exists. ANM-146 needs a monotone cost in the natural numbers. |
| [ConsistencyOrderOfAHypergraph](../lean4/ConsistencyOrderOfAHypergraph.lean) | ANM-148, 149 | ANM-148 needs nonempty relations and covers sets of at most k. ANM-149 holds as written. |
| [AnytimeFalseDiscoveryControl](../lean4/AnytimeFalseDiscoveryControl.lean) | ANM-150, 151 | Weights and e-values must be nonnegative, and the exact criterion is about the false share only. |
| [MissingEquation](../lean4/MissingEquation.lean) | ANM-152, 153 | ANM-152 is about one finite carrier and holds up to equivalence. ANM-153 holds as written. |
| [LearningLawsFromRefutations](../lean4/LearningLawsFromRefutations.lean) | ANM-159 to 166 | Recorded the same day in [PR 1935](https://github.com/dbccpage/omega_codex/pull/1935). ANM-162 left out that every target needs a weakest sound law. It does not settle ANM-112. |

**What this changes above.** Section E counts what failures and confirmations buy when the demand is a partition.
There is now an exact condition for learning from failures alone ([ANM-161](../paper_claim_ledger.md#anm-161)): for all
targets, the list of laws must be closed under unions and have no infinite strictly descending sequence. The learner settles but is
never told so, and an engine that must stop needs a confirmation or a budget. Circular contracts allow components
that rely on each other to be checked for safety. They say nothing about whether the loop ever answers
([ANM-136](../paper_claim_ledger.md#anm-136)).

## K. The next fifteen derivations

The order puts AlephIR first, then Woland with the operating system and Moscow, then the rest. Government and CogOps are left
out for now. Everything in this section is **UNRESOLVED** unless a line says otherwise. The repository was searched
by file and declaration name only, and the outside literature by a few searches, so a result may exist that is not named here.

### Before any derivation

**CHECKED.** Woland is held up by missing modules. No theorem will fix that. Collecting `omega_engine_woland/tests` finds
158 tests, and 204 test files fail to load:

| Missing | Files | What was found |
| --- | --- | --- |
| `omega_engine_governance` | 165 | Woland and its tests import 32 of its modules. 13 have a namesake in `omega_engine_government/_contracts`. 19 do not. |
| `omega_engine_operating_system` | 30 | Removed in commit `11bdf6d127` on 19 December. Its parent commit still has it. |
| `omega_engine_epistemic_immune_system` | 4 | Renamed `omega_engine_eis`. 53 of 54 imports match. |
| `omega_engine_prompt_civilization` | 2 | Renamed `omega_engine_pciv`. All 45 imports match. |
| `PacketEnvelopeV2` in `omega_engine_pfp.domain` | 1 | The name is absent. |
| `fastapi`, `blake3` | 2 | Not installed on the machine used here. |

The importers should be rewired to the present names, without forwarding modules. A loaded test is not yet a passing one.

**CHECKED.** AlephIR passed its phase 10.1 gates. It has so far removed no duplicate: 50 families and 55 aliases wait for a certificate
that removal is safe. Its lemma-reuse experiment ended unclear. This is why items 1 and 6 are high on the list.

### AlephIR

1. **Safe removal of duplicates.** Replace each removed declaration by a kept one with the same statement. Prove that the
   result still checks exactly when the redirected dependency graph has no cycle, and find the smallest library that
   can be kept. *By hand:* keeping the earliest member of each family in build order never makes a cycle.
   *Trap:* A is proved from B, and B is replaced by A. Now A rests on itself.
   *Unlocks* the 50 waiting families.
2. **Which receipts survive an edit.** Give the least set of declarations to check again after a change, and prove that a smaller
   set is unsound for some checker. *Trap:* a proof can change with no effect on its users, while a changed definition body
   can break them although its type is the same. *Nearest:* early cutoff in build systems. *Unlocks* cheap re-ingestion.
3. **Universe levels in full.** Prove the soundness of the level step in `normalize.rs`, which covers `imax` only in part, then settle
   renaming of parameters beyond six without trying every order. *Nearest:* Géran,
   [A Canonical Form for Universe Levels in Impredicative Type Theory](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CSL.2026.39)
   (CSL 2026), found by title and not read. Start from it, since the first half may already be done on paper.
   *Trap:* imax u v and max u v differ at u = 1, v = 0.
4. **Merges under binders.** State when an equality found in one context may be used in another, and make every merge in
   `egraph.rs` replay to a kernel proof, dependent arguments included. *Trap:* under a variable of an empty type
   all terms are equal, and that equality must not escape. *Nearest:*
   [Bridging Syntax and Semantics of Lean Expressions in E-Graphs](https://arxiv.org/abs/2405.10188), also not read.
5. **What to ingest next.** Each declaration costs itself and all its imports. Find when the best step leads to the best library
   within a budget, and otherwise a checkable upper bound on what was missed. *Trap:* two facts are each worthless alone and
   valuable together, so greedy choice sees nothing. *Nearest:* target 041, which has prerequisites and no budget. With
   additive values, a fixed price per unit of cost turns the choice into a minimum cut, which gives such a bound.
6. **When a larger library helps.** For a stated search and a fixed budget, give the exact condition on a new lemma: the search depth it
   saves against the extra choices it adds everywhere. *Trap:* one more lemma turns a solved goal into a timeout.
   *Unlocks* a prediction the next lemma-reuse run can refute.
7. **How often a test set may be reused.** Bound the chance of a false pass by the feedback already given. *By hand:* if the
   final model depends on the test set only through k bits and each fixed model passes falsely with chance at most α,
   the chance is at most 2ᵏα. Find when this is sharp, and join it to [ANM-150](../paper_claim_ledger.md#anm-150). *Trap:* reporting accuracy to many digits
   gives away the answers. *Nearest:* [The Ladder](https://arxiv.org/abs/1502.04585). PCIV needs the same bound.

### Woland, the operating system and Moscow

1. **Resuming after a crash.** Prove that a resumed run ends like an uninterrupted one exactly when each step is recorded together with
   its effect or gives the same state when repeated from every state a crash can leave. *Trap:* appending a line, then crashing before
   the record, writes it twice. *Unlocks* resuming a run without starting over.
2. **Loops that must answer.** Add a rule for eventual promises to [ANM-134](../paper_claim_ledger.md#anm-134): each component's
   answer may wait only on answers of lower rank. Find when such a rank exists. *Trap:* two components each wait for the other,
   and every safety promise holds. *Unlocks* a proof that the repair loop does not hang.
3. **Retrying when the state is hidden.** Decide when retries succeed with probability one, and how much memory they need.
    **Answered** on 31 December as target 038 ([ANM-174](../paper_claim_ledger.md#anm-174) to [ANM-181](../paper_claim_ledger.md#anm-181)), beside [ANM-044](../paper_claim_ledger.md#anm-044). *Trap:* a wrong first try locks the door for good,
    and the two cases look the same.
4. **The earliest safe verdict.** Seats report in any order. Deciding early is safe exactly when every completion gives the same
    verdict. Prove it, then find the fewest reports that can force one and the cost of late corrections. *Trap:* “the first two that agree”
    gives different verdicts when two seats say A and two say B. *Nearest:* `forced_iff_settled` in
    [SettledDemands](../lean4/SettledDemands.lean). *Unlocks* fewer paid calls per run.

### Operads, the immune system and Anomalon

 1. **What single-slot contracts lose.** Count how many contracts with one condition per input a composite needs, given the numbers for its parts.
    This is target 036. *Trap:* equality of two n-bit inputs needs 2ⁿ. *Unlocks* a size bound for packet formats.
 2. **Inserting one workflow into another.** Define an operad with typed slots in Lean, prove the laws of insertion, and show that trees give the
    free one. These are gaps G1, G3 and G4 of [ANA-005](../../ANA-005-OPERADS/paper.md). *Trap:* after the first insertion the
    later slots are renumbered, and the law is false if this is forgotten.
 3. **Quorums of dependent detectors.** *By hand:* if n detectors each raise a false alarm with chance at most p, then k of them do so together with
    chance at most min(1, np/k), and some dependence reaches this. Prove it, then find what a measured bound on overlap improves, with
    misses counted as well. *Trap:* two detectors that always fire together give p, not p². *Nearest:*
    [ANM-030](../paper_claim_ledger.md#anm-030) and [ANM-045](../paper_claim_ledger.md#anm-045). *Unlocks* an honest false-alarm rate for the immune system.
 4. **Carrying a learned law to a new problem.** Give the exact condition on a map between problems for a law learned from failures on one to
    be sound and still weakest on the other. This continues target 039 toward [ANM-112](../paper_claim_ledger.md#anm-112), the project's main question.
    *Trap:* a map can keep every success and still hide a failure ([ANM-036](../paper_claim_ledger.md#anm-036)).

### Where to start

Repair Woland's imports first, since items 8 to 11 cannot be tried on it until it loads. For derivations, start with 1 and 2 for AlephIR and 8 for
Woland. All three are finite and small. Items 6, 10 and 15 are the hardest. Targets 034, 042 and 043 can wait, since nothing
above depends on them.

## L. Retrying when the state is hidden (target 038)

[AlmostSureSuccessUnseenState.lean](../lean4/AlmostSureSuccessUnseenState.lean) answers item 10 of section K. The rows are
[ANM-174](../paper_claim_ledger.md#anm-174) to [ANM-181](../paper_claim_ledger.md#anm-181). It was written in one pass and compared
with its statements by its author only.

| Question | Answer | Row |
| --- | --- | --- |
| Does almost sure success depend only on which probabilities are zero? | Yes, for finitely many actions. A fixed strategy with finite memory keeps it, a fixed strategy with infinite memory does not. | ANM-175, ANM-180 |
| Finite system with a fixed point | The singleton of the start is in the greatest fixed point of an operator on families of sets of possible states. Both directions. | ANM-175 |
| Strategy from the current set of possible states | False. A model with 3 states needs 2 memory states. A set with one subset of it, 3^N memory states, always suffices. | ANM-177 |
| Exponential memory | A family with 8n + 4 states needs 2ⁿ. | ANM-178 |
| Almost sure and limit sure differ | 4 states, 2 actions, 1 observation. Success within k shakes has probability exactly 1 − (1/2)^k. No smaller model does it. | ANM-179 |
| Does limit sure success depend only on the zeros? | No. In one family it holds exactly when p > 1/2. | ANM-180 |

**What this changes above.** Retry plans can now be checked with probabilities: success with probability one from a start state
is a question about supports, so the exact numbers are not needed, and the memory a retry plan needs is more than the set of
states it might be in. This does not give a bound on how fast retries succeed; the exact rate is a separate question. The
procedure of [ANM-181](../paper_claim_ledger.md#anm-181) is finite but its time is not analyzed. Decidability of almost sure
reaching under partial observation is in the literature, and only the Lean proof is new.

## M. Separate reports and one common account (target 043)

Three files, [DistanceToACommonAccount.lean](../lean4/DistanceToACommonAccount.lean), [BalancedTablesWithoutK5.lean](../lean4/BalancedTablesWithoutK5.lean)
and [CycleDistanceFormula.lean](../lean4/CycleDistanceFormula.lean), measure how far reports on pairs are from one joint distribution. The rows are
[ANM-182](../paper_claim_ledger.md#anm-182) to [ANM-190](../paper_claim_ledger.md#anm-190), compared with their statements by their authors only.

| Question | Answer | Row |
| --- | --- | --- |
| Is it enough to check cycles? | For all consistent two-valued tables exactly when the graph has no K₄ minor; for balanced ones exactly when it has no K₅ minor. | ANM-183, ANM-187 |
| How far is a table on a cycle from an account? | Two values: a formula over sign choices. Any finite set of values: (1 − c)/n, with c from a linear program and a certificate that is checked by adding. | ANM-182, ANM-189 |
| Is one demand per edge enough to show the distance? | Not in general: on one four-cycle it shows at most 1/24 where the distance is 1/16. | ANM-190 |
