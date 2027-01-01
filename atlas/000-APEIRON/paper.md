# Apeiron I · Comparison without a direction

*Second working draft, corrected after review · Omega Codex*

## Abstract

A lamp is dark after one press and dark after two. Press once more and the answers differ. One witnessed disagreement forbids treating the two histories as one. No finite run of agreements licenses treating them as one without a further choice.

The first draft built a predictive object from this asymmetry. An independent review found that most of that construction already exists in Aleph. We verified the review against the Lean sources, rebased the formalization on Aleph's `BehavioralQuotient`, and kept six results that Aleph does not state. We then dropped the draft's working picture, in which representation moves toward something more basic. Five competing hypotheses take its place: learning is compression; human mathematics is the accessible part of something larger; the world constrains mathematics; there is no privileged global presentation; mathematics begins when substitution fails. Each gets its strongest form, an attack and a verdict.

All five hypotheses remain open. The theorems constrain them without choosing between them. Learning that a pulse misses one flash raises the least deterministic record count from three to $N-1$, while a program for the new sequence grows only by an encoding of $N$. Measures of compression therefore diverge, and none of them can stand in for "compression" as such. On one carrier with jointly performable tests, a common agreement relation and its quotient always exist. A canonical encoding or language does not follow. Failed substitution is exactly the condition for being forced to refine a supplied deterministic system. Whether it governs how concepts are acquired in general is a separate question. A theorem that constrains a hypothesis is not a theorem that refutes it. Everything philosophical in what follows is labelled as such.

## 1. The questions

Apeiron now asks eight questions about comparison.

1. When is a comparison made?
2. What makes a comparison relevant?
3. When is another comparison required?
4. Which distinctions must survive it?
5. Which may be forgotten?
6. When may the comparison itself be forgotten?
7. Can the criteria governing comparison change?
8. Can learning find a comparison that was not available before?

Aleph already answers many questions about preserving **supplied demands**. A demand there is a fixed family of readings, and the theory asks what survives it. Apeiron asks what remains when the demand itself is under examination. Section 6 records how far the present material reaches on each question.

### The running example

One party presses. Another records whether the lamp lights. They start from an agreed reset and can repeat a history. Write $a$ for a press.

| History | Now | After $a$ | After $aa$ |
|---|---:|---:|---:|
| $\epsilon$ | 1 | 0 | 0 |
| $a$ | 0 | 0 | 1 |
| $aa$ | 0 | 1 | 0 |
| $aaa$ | 1 | 0 | 0 |

Rows $a$ and $aa$ differ in a printed column. That is a witness against merging them. Rows $\epsilon$ and $aaa$ agree on the page. That permits merging them only for the printed questions.

## 2. What the instruments bring with them

The first draft opened with

```lean
structure Terms (X A O : Type) where
  step : X → A → X
  read : X → O
```

This brings a carrier, a set of operations, a set of readings, total deterministic dynamics and equality of readings before any question is asked. These are good instruments for a bounded question. None of them is derived, and the revised Lean file no longer gives them a name of their own. It uses Aleph's signature `action : Context → State → State` and `observe : State → Readout` and says so.

The draft also carried a direction. It called Apeiron "Pre-Aleph" and read compression as descent toward something more basic. We drop that picture, and we keep none of the following as silent terms.

- Mathematics advances toward more basic structures.
- Compression moves down a hierarchy.
- Smaller physical scale explains more.
- A complete description exists.
- Every comparison sits inside one global presentation.
- Everything is described by objects, relations, types or categories.

Consider

$$
1+1+1+1+1+1+1+1 = 8 = 2^3 .
$$

The second expression is shorter because it uses an operation the first lacks. Compression has added structure, not removed it. In the formal setting below this is a **revision**: a new operation is offered, and the question is whether the old agreement relation carries it (Theorem R2). Adding an operation, forgetting a distinction and changing language are three different moves. Agreement relations on a carrier are ordered by inclusion, and both refinement and coarsening are moves in that order. The order is not a direction of travel.

## 3. Relation to existing Aleph mathematics

The review compared the draft with three Aleph files at base `8d51e6fb322d66c9c7d160bf23e14cc653405d6e`. None of the three has changed since that commit. The current equivalents are the same paths: [BehavioralQuotient](../../fm/lean/Aleph/1.1.0.0.204.BehavioralQuotient.lean), [ContextualCongruence](../../fm/lean/Aleph/ContextualCongruence.lean) and [DemandRelativeElimination](../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean). We checked every row against the Lean source. Two further Aleph sources turned out to be relevant: [ObservationalAdequacy](../../fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean) and [SeparatedWordsStateBound](../../fm/lean/Math/Computation/SeparatedWordsStateBound.lean).

| Draft construction | Existing mathematics | Review | Our verdict | Action |
|---|---|---|---|---|
| `Terms.run` | `BehavioralQuotient.run`, `DRE.run`, `Aleph.IR.evalWord` | Duplicate | Duplicate. Aleph itself has three copies | Removed. `Agree.run_copies` proves the three agree |
| `Terms.Same` | `BehavioralEq`, `DRE.obsEq`, `equivD` | Duplicate | Duplicate | Removed. `Agree.same_copies` proves the three coincide for one reading |
| `Terms.coarsest` | `greatest_invariant_relation`, `equivD_maximal` | Duplicate | Duplicate | Removed, used directly |
| `Terms.Row`, `row_eq` | `BehavioralState`, `quotient_eq_iff_behavioral_eq` | Duplicate | Duplicate | Removed |
| `Terms.view`, `Terms.act`, `replay` | `quotientObserve`, `quotientAction`, `quotient_word_observation` | Duplicate | Duplicate | Removed |
| `Terms.descends` | `Quotient.lift`; `ObservationalAdequacy.induced_iff_factors` | Not listed | Standard | Removed |
| `Terms.factors` | `comparisonMap` (stable case) | Overlap with demand-relative factorization | Partial overlap with `comparisonMap`. DRE factorizes *instructions* by translations $\rho$, not *records*, so there is no overlap with DRE | Kept as `Agree.factors`, which drops the stability hypothesis |
| `Terms.revision` | `equivD_union` (added reading); `induced_iff_factors` (one map) | Overlap | The reading half is `equivD_union`. The two-condition iff for an added operation under all mixed words is not stated in the files checked | Kept as `Agree.revision`, rebased |
| `Terms.bilingual` | `DRE.Safe` (one carrier, a translation certificate) | Possible extension | Two-carrier analogue of `Safe` with an iff. Vacuous without a matched pair | Kept, with `bilingual_vacuous` and the non-vacuous fixture `Pulse.reset_match` |
| `Words.product_iff` | Two-sided syntactic congruence (Słomiński, noted in `ContextualCongruence`) | Standard | Standard | Kept as a short check for the suffix countermodel |
| `Pulse.first_failure` | `SeparatedWordsStateBound` (separated words force distinct states) | Investigate | Uses the same counting step. New part: a failed fixed-width predictor *produces* the separated family on a unary trace | Kept |
| `Pulse.translations` | none found | AlephIR fixture | Two shortest translations with a separator | Kept, recommended as an AlephIR fixture |

Three other review findings were checked.

- **Vacuity.** Theorem 7 of the first draft holds when no old pair matches, so it then certifies anything. `Agree.bilingual_vacuous` proves this. The worked example is not vacuous, because `Pulse.reset_match` exhibits the matched reset pair for both translations.
- **Cost.** The least record count is not the least description, computation or proof. The draft said so, and Section 7 now separates these quantities.
- **Learning baseline.** Angluin's $L^*$ ([Angluin 1987](https://doi.org/10.1016/0890-5401(87)90052-6)) identifies the minimal automaton of a regular language in polynomially many queries, given a teacher that answers membership and equivalence queries exactly. That is a result about one protocol, not about learning in general. Any Apeiron learning experiment must beat or differ from it. The next experiment (Section 9) uses it as the control.

The review also reported independent reproduction of the finite tables and matching source hashes. Our own runs are in the [change log](paper_change_log.md).

## 4. Retained formal results

All are **PROVED** in [Apeiron.lean](lean4/Apeiron.lean) with core Lean 4.35 and no `Classical.choice`. They are statements about stated instruments. None of them settles a philosophical question.

**R1 (forgetting).** For any record $c$ on positions, a map from records to agreement classes compatible with $c$ exists iff $c(x)=c(y)$ implies agreement after every continuation (`Agree.factors`). The record need not be updatable in place. On a constant lamp the flag "length is two" decodes every answer, yet lengths $0$ and $1$ share a flag while their successors do not.

**R2 (revision).** Add one operation $b$ and one reading $t$. The agreement relation is unchanged under all mixed words iff, for every old agreeing pair, $t$ agrees and $b$ sends the pair to an agreeing pair (`Agree.revision`). In the contrapositive, which needs classical logic and is stated in prose, the relation is strictly refined iff some old agreeing pair is separated by $t$ or broken by $b$.

**R3 (two carriers).** Let two devices implement shared instructions on their own positions. Every old match survives the added pair $(b,c)$ and readings $(t,u)$ iff matches send $t,u$ to equal values and $(b,c)$ to matches (`Agree.bilingual`). The statement is empty without a matched pair (`Agree.bilingual_vacuous`). The lamp example has one (`Pulse.reset_match`).

**R4 (products, standard).** Classes of histories multiply by concatenation iff agreement is preserved by every prefix (`Words.product_iff`). For the report "the word ends in $ab$", the histories $\epsilon$ and $b$ agree after every continuation, while $a$ and $ab$ do not. The quotient exists and the product does not.

**R5 (three records).** Any deterministic realization of the prefix $1001$ has three distinct initial records. With at most three records it repeats with period three (`Pulse.three`, `Pulse.forced`). Without the bound, a device that copies $100100$ and stays dark agrees through index five and differs at six (`Pulse.finite_ambiguity`).

**R6 (cost of departure).** If a rival agrees with the pulse below index $N\ge 3$ and differs at $N$, it needs $N-1$ distinct reachable records, and a missed flash attains this (`Pulse.dissent`, `Pulse.freeze`, `Pulse.first_failure`). Enumeration for one through five records reproduces the finite table (**CHECKED** in [Rust](code/rust/src/main.rs)).

**R7 (two translations).** A right-hand device with involutions $p,q$ implements the left press by $pq$ and by $qp$. Both agree with the left lamp forever, no shorter fixed word does, and the probe "apply $p$, then read" separates them after one use (`Pulse.translations`, `no_shorter`, `separator`). Which one is correct depends on what the parties mean by that probe.

**R8 (incomparable learners).** On the same three-position device, a learner who may press $q$ and reads the lamp cannot tell *early* from *late* but can tell *flash* from *early*. A learner with no instruction who reads "is late" has the opposite pattern (`Pulse.learners_incomparable`). Neither learner's distinctions contain the other's.

## 5. Five hypotheses

Each hypothesis gets three passes. The researcher builds the strongest version, the adversary attacks it and the adjudicator keeps what survives. The labels are **ESTABLISHED** (published mathematics), **PROVED** (Lean here), **CHECKED** (finite computation here), **ASSUMED**, **CONJECTURE**, **REFUTED** and **OPEN**. The hypotheses are not merged into one theory. A theorem that constrains a hypothesis is not taken to refute it: each verdict below is attached to a narrow, stated claim, and the broad hypothesis is judged separately at the end of the section.

### Hypothesis I · Learning and compression are the same thing

**Researcher.** A system learns when it finds a more economical organization of the distinctions that matter. In the lamp setting the most economical exact organization is the coarsest relation preserving the reading under all continuations. Aleph proves it is coarsest (`greatest_invariant_relation`). Under the $L^*$ protocol, a regular target is identified from queries. Compression comes in at least five kinds: of a representation (records), of a computation (native letters per use, R7), of a proof (statement against proof length), of future effort ([prospective compression](docs/papers/full_2605.09985.txt#L36-L50)), and compression that permits new constructions (R4). On this view learning is movement in any of these that keeps the demanded distinctions.

**Adversary.**

- *Learning a fact can enlarge one representation and not another.* Let $P(n)=[n\bmod 3=0]$ and, for $N$ divisible by three, $Q_N(n)=[n<N]\,[n\bmod 3=0]$. Before index $N$ the pulse needs three records. Every deterministic unary realization of $Q_N$ needs $N-1$ reachable records, and one attains it (R6). Yet $Q_N$ has a program made of a fixed expression plus a binary encoding of $N$, so its length is $c+\lceil\log_2(N+1)\rceil$ for a constant $c$ that depends on the programming language. Record count grows linearly while this available description grows logarithmically. This is an upper bound on one description. No lower bound on minimum description length for every $N$ is claimed: for special $N$ the shortest program can be much shorter.
- *Two-part codes do not decide.* Charge the data as well as the model, and both the pulse and the foil code the six observed bits. The data cannot choose between them (R5). Preferring the shorter model is a further choice.
- *Overfitting.* With five records three devices fit $100100$, and two of them predict darkness next (R6 table).
- *Lossy compression is not learning.* Merging $a$ with $aa$ shortens the record and destroys prediction (R1 fails).
- *Short is not tractable.* $2\uparrow\uparrow n$ is a short expression whose expansion is infeasible. [Aksenov et al.](docs/papers/2603.20396.txt#L9-L22) find unwrapped length exponential in definitional depth in Mathlib. [Maruyama and Seya](docs/papers/2612.14016.txt#L16-L30) construct short provable propositions whose every proof exceeds any computable bound in the budget, and a second kind computable with $H$ bits whose certificate is still long.

**Adjudicator.**

- "Every learning event reduces the minimum deterministic record count": **REFUTED** (R6, PROVED).
- "Measures of compression can diverge": **PROVED** for record count against an available program ($Q_N$ above, with R6). Records against proof length: **ESTABLISHED** (Maruyama–Seya).
- "Every learning event reduces description length": **OPEN** as formulated. It needs a fixed description language and a definition of the learning event.
- Myhill–Nerode says when a minimal deterministic representation *exists* and what it is: **ESTABLISHED**. Identifying it from finite data, whether that is computable, what it costs, and whether a given learner terminates are separate questions. $L^*$ answers them for one query protocol on regular targets. Without such terms finite observations do not certify the infinite continuation (R5).
- "Learning and compression are one phenomenon": **OPEN**. The results above rule out identifying compression with any single one of these quantities.

### Hypothesis II · Human mathematics is the accessible part of a larger mathematics

**Researcher.** Model a learner by what it can do: its instructions, its readings, and what it can keep. Its accessible distinctions form its agreement relation. Its accessible constructions are those its quotient supports, such as R4 products. Two learners can reach the same results on shared comparisons with different internal organizations. The two translations of R7 run opposite cycles inside and match outside (`reset_match`). An automated search such as AlephIR could in principle find a representation that is checkable and useful while being long or unstructured to a human reader.

**Adversary.**

- *Inclusion needs an ambient.* "Accessible portion of" assumes one collection that contains every learner's distinctions. R8 gives two learners whose distinctions are incomparable. They have a common refinement only because both act on a carrier we built for them. Without a shared carrier, inclusion between their mathematics is undefined, not false.
- *"Hard to comprehend" has no measure here.* Proof length is a measure (Maruyama–Seya), but proof length is not comprehension. A long but regular proof can be easy and a short one opaque.
- *Equal results are relative to the chosen comparisons.* R7's learners agree until someone applies the probe $p$.

**Adjudicator.**

- "Different learners may have incomparable accessible distinctions": **PROVED** (R8).
- "Different internal representations, identical results on all shared comparisons": **PROVED** (R7, `reset_match`).
- "These are parts of one universal mathematics": **ASSUMED** wherever it is used. It becomes a statement only once a joint instrument is given, and then the "universal" collection is the join of those instruments.
- "AlephIR can find mathematically useful representations that humans find hard": **CONJECTURE**. To become testable it needs a comprehension proxy fixed in advance, for example proof size together with reuse by human-written proofs, on AlephIR's blind-replay outputs.

### Hypothesis III · Regularities in the world constrain mathematics

**Researcher.** Once the parties undertake to predict the lamp, the prefix $1001$ forces three distinct records in *every* notation (R5). Clocks compared after different journeys disagree whatever coordinates are used. Constraints of this kind act on all representations at once.

**Adversary.**

- *A constraint gives lower bounds, not identifications.* The data force at least three records. They never force the cycle: the foil agrees through index five (R5), and any finite run has rivals (R6). The cycle needs a memory bound, which is an economy choice.
- *Which comparisons count is chosen.* A change of language preserves every shared comparison: R7's two translations match on every word of the shared instruction. A different prediction is a word on which they differ. The probe "apply $p$, then read" is such a word only after the parties decide it is a shared comparison.
- *A successful model need not fix what its terms mean.* Heisenberg and Schrödinger pictures, or Lagrangian and Hamiltonian mechanics, agree on predictions and differ in what they make primary. This is **ESTABLISHED** physics and outside our formal reach.

**Adjudicator.**

- "Within a fixed set of shared comparisons, a change of language is a match from the reset pair, and a different prediction is a separating word": **PROVED** (definition of `Match` with R3 and R7).
- "Comparisons supply lower bounds and witnesses against merging. Identifications need an added economy term": **PROVED** in the lamp setting (R5, R6).
- "In the lamp setting, the necessity of the cycle uses both a comparison and a record bound" (R5): **PROVED**. This constrains any account that credits necessity to world constraints *alone*. Whether such an account survives elsewhere is **OPEN**.
- "The set of shared comparisons is fixed by the world": **ASSUMED** in every physical use, **OPEN** as a question.

### Hypothesis IV · There is no privileged global presentation

**Researcher.** R7 gives two equally short translations with no internal reason to prefer either. Aleph's [PairwiseGlobalObstruction](../../fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean) gives three Boolean constraints that are pairwise satisfiable and jointly unsatisfiable. [Abramsky and Brandenburger](docs/papers/10.1088_1367-2630_13_11_113036.txt#L7-L20) show that contextual empirical models have no global section. So local agreement need not glue.

**Adversary.**

- *Inside the Aleph instrument a common quotient is free.* For any family of readings on one carrier with deterministic dynamics, agreement under the joint demand is the intersection of the agreements, $E_{D_1\cup D_2}=E_{D_1}\cap E_{D_2}$ (`ContextualCongruence.equivD_union`). It is the coarsest relation preserving all of them at once. Its quotient is canonical up to isomorphism. The two translations also live together on the product carrier.
- *R7 uses copies.* The separating probe acts on "a copy of the right position". If a test consumed or altered the device, "continue" and "probe" could not both be performed from the same position. That is exactly the setting in which contextuality arises.
- *A canonical quotient is not a canonical presentation.* Five claims need to be kept apart: a canonical equivalence, a canonical quotient up to isomorphism, a canonical encoding, a canonical generative language, and a universally optimal representation. `equivD_union` gives the first two under supplied joint terms. It says nothing about the last three.
- *Ties are not obstructions.* Two minimal translations show that minimality does not select. They do not show that no optimum or no global presentation exists.

**Adjudicator.**

- "No common demand-preserving quotient exists" on one deterministic carrier with jointly performable comparisons: **REFUTED** (`equivD_union`, ESTABLISHED in Aleph).
- "No global section when comparisons are performable only in contexts": **ESTABLISHED** (Abramsky–Brandenburger; Aleph's Boolean instance).
- "Minimum length does not uniquely identify a translation": **PROVED** (R7). This shows the set of minimizers has at least two elements. It does not show that the set is empty, or that no translation is optimal across several demands.
- Whether a canonical encoding, generative language or universally optimal representation exists, even where the common quotient does: **OPEN**.
- What licenses *requiring* a global presentation? A common quotient is free when all comparisons can be performed jointly on one carrier, and is an extra term otherwise. Whether joint performance is the *only* route to it in this setting is **OPEN**. This is narrower than rediscovering [LGGR](../ANA-090-LGGR/paper.md), [CODA](../ANA-100-CODA/paper.md) or the [projection obstruction](../ANA-021-PROJ-OBS/README.md) programmes, and it points at them.

### Hypothesis V · Mathematics begins when substitution fails

**Researcher.** Two histories are treated as interchangeable until a comparison exposes a difference that matters. Then the criterion, the representation, the permitted operations or the question must change. R2 makes this exact for one kind of change: a fixed agreement relation must be refined iff some added reading or operation breaks an old substitution. The lamp's third record is forced by the failure of the substitution $a\leftrightarrow aa$. The same pattern repeats elsewhere: a new test, the concealed switch of the first draft, a new operation.

**Adversary.**

- *Coarsening needs no failure.* Forgetting a distinction is licensed by agreement (R1). Compression of this kind starts from success.
- *New constructions need no failure.* The product of R4 depends on a two-sided condition, which is an existence question. The symmetry that makes $pq$ and $qp$ equally good (`alignment`) was found by noticing a conjugacy, not by a failure. In $8=2^3$ the exponent records a pattern that held. Anti-unification ([Antić](docs/papers/2407.15510.txt#L189-L216)) builds generalizations from agreements among instances.
- *Failure needs a criterion.* A substitution can fail only against an interchangeability criterion already in force. Failure cannot be the beginning, only a step.

**Adjudicator.**

- "When a supplied deterministic system is extended by a reading and an operation, failed substitution is necessary and sufficient for its agreement relation to be refined": **PROVED** (R2 with its classical contrapositive). The theorem is about extending a supplied system and nothing wider.
- "Inside an already supplied language, coarsening, products and symmetries can be found without a prior failure" (R1, R4, `alignment`): **PROVED** for these instances. These are constructions within a language. They do not say how that language was acquired, so they do not settle whether failed substitution is necessary or sufficient for acquiring concepts in general.
- "Failed substitution is necessary, sufficient, both or neither for mathematical concept acquisition": **OPEN**.
- "Failures drive most concept acquisition in practice": **CONJECTURE**, empirical and untested here.

Hypotheses I and V act on opposite moves in the same order of agreement relations: agreements license coarsening, and failures force refinement. This is an observation about the two hypotheses, not a synthesis. In the formal setting here, Hypothesis V gives the exact account of when a distinction becomes *compulsory*, and agreement (R1) gives the account of when one becomes *dispensable*. Neither account yet covers how new operations are found.

### Where the five stand

| Hypothesis | Assessment | What the mathematics did |
|---|---|---|
| I. Learning and compression are connected | OPEN | Compression measures diverge (R6 against $Q_N$'s program) |
| II. Accessible part of a larger mathematics | OPEN | Finite model of incomparable learners (R8) |
| III. Encountered regularities constrain mathematics | OPEN | Comparison necessity shown in restricted settings (R5, R6) |
| IV. No privileged global presentation | OPEN | Common quotients exist under joint terms and do not settle it |
| V. Mathematics begins when substitution fails | OPEN | Exact local refinement criterion (R2) |

All five remaining open is the expected outcome at this stage. The mathematics constrains the hypotheses without yet choosing between them.

## 6. The eight questions, answered as far as the material goes

| Question | What is now known | Status |
|---|---|---|
| 1. When is a comparison made | A comparison is a word followed by a reading. When it is performed is supplied | ASSUMED |
| 2. What makes it relevant | Relevant to a proposed merger iff it separates the pair | PROVED (definition of agreement) |
| 3. When is another required | An added reading or operation changes the relation iff it breaks an old agreeing pair (R2) | PROVED |
| 4. What must survive | Exactly the kernel condition of R1 | PROVED |
| 5. What may be forgotten | Any distinction inside agreement, if the record need not update. Updating adds stability | PROVED |
| 6. When may the comparison itself be forgotten | Read R2 backwards: a reading or operation can be dropped iff the reduced relation already carries it | PROVED |
| 7. Can the criteria change | Observations separate R7's translations but cannot choose which probe the parties mean. Aleph's demands are fixed inputs | OPEN |
| 8. Can learning find an unavailable comparison | In this instrument every comparison is a word over a supplied alphabet. A new letter enters only by revision (R2). Discovering a letter not in the alphabet cannot be stated | OPEN |

## 7. Six properties, separated where possible

[Aksenov et al.](docs/papers/2603.20396.txt#L9-L22) propose that human mathematics is the compressible part of formal mathematics. An alternative reading is that it is what humans can comprehend, and compressibility is one sign of that. We separate six properties. "Comprehensible" has no formal definition here, so every claim involving it is labelled.

| Separation | Example | Status |
|---|---|---|
| Compressible, not computable | Prefixes of the halting set's characteristic sequence have complexity $O(\log n)$ (Barzdin), yet the set is not computable | ESTABLISHED |
| Computable, not compressible | A fixed random finite string. For infinite computable sequences the prefixes compress, so this separation holds only for finite objects | ESTABLISHED |
| Short statement, every proof long | Maruyama–Seya, first construction | ESTABLISHED |
| Short program, long certificate | Maruyama–Seya, second construction: provability cost exceeds computation cost | ESTABLISHED |
| Short expression, infeasible evaluation | $2\uparrow\uparrow n$; unwrapped Mathlib length (Aksenov et al.) | ESTABLISHED |
| Many records, short program | $Q_N$: $N-1$ reachable records (R6), program length at most $c+\lceil\log_2(N+1)\rceil$ in a fixed language. Upper bound only | PROVED (records) / ESTABLISHED (program bound) |
| Exact and minimal, not generative | The suffix-$ab$ quotient is the least exact presentation and supports no product (R4) | PROVED |
| Discoverable only with a new choice | The flash at index 6 is not determined by $100100$ (R5). The intended translation is not determined by any original observation (R7) | PROVED |
| Equal results, different organization | R7, `reset_match` | PROVED |
| Distinguishable by one learner, not another | R8 | PROVED |
| Comprehensible ≠ compressible | Regular long proofs can be easy and short ones opaque | ASSUMED (no measure) |

Comprehensibility and discoverability are relational. Each is relative to a learner's instruments, as R8 shows for distinguishing. Compressibility, computability and provability can be defined without a learner. This is the clearest difference we found between the Aksenov et al. hypothesis and the alternative reading. Testing it needs a learner-relative measure, which is open question O3.

The bundle's [bounded-interaction Myhill–Nerode](docs/papers/2603.21399.txt#L9-L25) makes the agreement relation depend on a probe family. That is a learner-relative version of agreement in a stochastic setting. [Giacobazzi, Ranzato and Scozzari](docs/papers/10.1145_333979.333989.txt) give the abstract-domain version of R2's operation condition. [Morita equivalence](docs/papers/10.1017_jsl.2017.59.txt) is a theory-level equivalence. A match of experiments in R3 does not establish it.

## 8. Unresolved questions

We keep six.

- **O1. Examining a demand.** Give a formal account of when a demand should change, beyond preservation of supplied demands. R7 shows that observations alone cannot choose it.
- **O2. Joint performance and canonical presentation.** In a deterministic setting, is joint performance of comparisons on one carrier the exact condition under which a common quotient exists? Where it exists, is there ever a canonical encoding or language beyond the quotient up to isomorphism?
- **O3. A learner-relative cost.** Fix one proxy for comprehension before testing. Does it separate from record count, letters per use and proof length on AlephIR outputs?
- **O4. Learning and description length.** Fix a description language and a definition of a learning event. Does every learning event reduce two-part description length? Record count has already been separated from description length.
- **O5. New letters.** Can the discovery of an instruction outside the alphabet be stated without supplying the alphabet in advance?
- **O6. Beyond $L^*$.** On families with tied translations such as R7, where do query learners report a unique answer that the data do not support?

## 9. The next experiment

Give two parties several devices with different native instruction sets, and withhold the names and number of the shared operations. Run $L^*$ as the control. Let a search propose a small shared vocabulary and implementations, with the option to decline a match. Before revealing more probes, record the surviving alternatives and which experiments would separate them. Then reveal a separately chosen family of comparisons. Record false mergers, missed matches, native execution length and verification effort separately. R7 is a control case: a method that reports a unique translation from the original lamp alone has failed. R8 is a second control: a method that places two learners in one ambient without a joint instrument has assumed what Hypothesis II asks.

## 10. Apeiron, Aleph and AlephIR

Aleph studies what is preserved once the demands are supplied. AlephIR searches for other encodings and checks what they preserve. Apeiron asks how the demands and instruments themselves come to be supplied or changed. The first draft claimed more distance from Aleph than it had, and the revision removes the duplicate layer. Much of the mathematics needed is already in Aleph. What was missing was the questions about the demand itself.

---

### Formal and computational record

The [Lean file](lean4/Apeiron.lean) imports three Aleph modules and proves R1–R8. The [Rust experiment](code/rust/src/main.rs) enumerates small predictors and native words, and is unchanged. The [claim ledger](paper_claim_ledger.md) gives the status of every claim. The [change log](paper_change_log.md) gives commands, toolchains, results and hashes. A Lean proof here establishes a statement about stated instruments. It does not establish any of the philosophical readings in Section 5.

---

## Two Rules consolidation — 2027-01-01 (TRC)

Source evidence: the 20-round Symbol Game experiment, frozen at
`22e3409a931efa6075da462b3f92f74f60acf1c1`
(`experiments/sg0/the_two_rules/expedition_i/`, PR #1970):
20 settled rounds, 12 parsed responses, 9 executed finite checks,
3 refused checks, 8 rounds without an executed check.
`AuthorityEffect: None` throughout. The experiment did **not**
establish exhaustiveness of the two rules, a third primitive rule,
or the emergence of GR or QM. Exhaustiveness of R1/R2 remains
**OPEN**.

Canonical owner of the shared mathematics consolidated here:
`fm/lean/Aleph/TwoRulesConsolidation.lean`
(`Aleph.TwoRulesConsolidation`, Lean core only), together with the
pre-existing owners it references and does not restate:
`Aleph.Obstruction` (descent to the realized-report quotient),
`Aleph.Refinement` (`Joint`, `joint_kernel_iff_inter`,
`factors_trans`), `AlephCore.RepairMinimality`
(`demand_change_ne_obstruction_removal`),
`AlephCore.ExecutableObstructionSearch`, and
`FutureFaithfulCompression` (future faithfulness for partial
tables).

### Consequences for comparison without an assumed direction

- Witnessed difference, certified absence and incomplete
  observation are three different epistemic states of a comparison
  (W/A/U, owned by ANA-000-ALEPH). Only the first is a mathematical
  witness; only the second licenses "no obstruction"; the third
  licenses neither.
- A representation adequate for today's comparisons may fail
  tomorrow's: the E/R counterexamples in
  `TwoRulesConsolidation` show a demand-preserving quotient can
  lose enabledness or the resulting class of a future move. This
  is the finite shadow of this paper's behavioral quotient
  (`AP-01`) and contextual congruence (`AP-02`) results: future
  comparison demands are exactly what those congruences quantify
  over.
- Naming fence: this paper's ledger labels `AP-01 (R1)` and
  `AP-02 (R2)` are local result labels for forgetting/revision
  results. They are **not** Aleph's Two Rules R1/R2 (remove
  obstruction / otherwise build structure), and no claim in this
  consolidation identifies them.
- Information retention is not orientation: retaining enough
  distinctions to answer future comparisons (future faithfulness)
  does not by itself produce a direction, an orientation, or a
  privileged comparison order. No such emergence is claimed.
