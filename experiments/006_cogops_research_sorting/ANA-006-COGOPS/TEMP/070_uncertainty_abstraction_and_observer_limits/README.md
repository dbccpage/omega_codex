# Uncertainty to whom? Abstraction, shortcuts and the limits of observers

**Research note — draft, 2026-11-06.** Jeremy H. Carroll.

Paper 006 in the [papers index](../../README.md). Dated note of 2026-11-06, moved
unchanged in substance from the retired `research/` directory; the census script
[`coarse_grain_check.py`](coarse_grain_check.py) lives beside it.

**Status:** discussion synthesis with elementary conditional deductions and one
small exhaustive computation. No claim is made that AGI or ASI is impossible,
and no novelty is claimed for the standard results reused here.

**Source:** a public discussion thread on 2026-11-05 about whether uncertainty is
a design ingredient of general intelligence. The other participant is not named
or quoted; their positions are paraphrased and credited as "the interlocutor".
This is an analytical extraction, not a transcript.

## Summary

The interlocutor proposed that the inability to specify intelligence in advance
may be what produces it, so precisely engineered AGI may be impossible. The
discussion separated that proposal into four questions, each of which the
repository can already sharpen:

1. **What kind of uncertainty?** Several unrelated things share the word. A
   claim about "uncertainty" is not yet testable until it names the presentation
   to which the outcome is undetermined and the operation that would reduce it.
2. **No shortcut, or no shortcut found?** "Outcomes must be played out" is
   computational irreducibility. Israeli and Goldenfeld (2004) showed that some
   irreducible systems still admit predictive coarse-grained rules.
3. **When does an abstraction fail?** Exactly when two fine states with the same
   coarse presentation have different coarse futures. That collision is a
   finite certificate, and it is the repository's fiber condition
   ([ACT-03](../../../../documentation/programme/claims.md)) applied to dynamics.
4. **Can machines tell genuine recovery from its appearance?** Often, by
   probing distinctions the headline metric merges. Never beyond the
   distinctions any admitted probe can make ([LIM-01](../../../../documentation/programme/claims.md)).

The working position: **intelligence is finding shortcuts that survive
verification**, and every observer, or family of observers, finds them only
within what its presentations can distinguish. That is a reason for scepticism
about AGI/ASI evangelism, not a proof against capable machines.

## 1. Disambiguate the uncertainty first

"Tomorrow is not presented today" does not make uncertainty a substance. Each
row below names a different relation between an observer and an answer.

| Kind | Undetermined to whom, and why | What can reduce it |
|---|---|---|
| Felt doubt | A subject's attitude; may be miscalibrated either way | Calibration against outcomes |
| Epistemic (missing information) | An observer lacking an observation that exists | Acquire, retain or correspond records |
| Stochastic | A model whose admitted dynamics are probabilistic | Nothing per trial; distributions remain predictable |
| Open outcome space (Knightian) | A model that has not admitted the possibility | Revising the model class, not more sampling |
| Computational irreducibility | An observer with all the information but no known cheaper route | A verified coarse-graining for the target query, if one exists |
| Undecidability | Every procedure, for a stated class of questions (Rice 1953) | Restricting the question class or accepting partial answers |
| Quantum contextuality | Any assignment of predetermined, context-free values (Kochen–Specker 1967) | Nothing within the theory; see [paper 003](../../003_bell_positive_extensions_and_projection_residuals/README.md) |
| Presentational | One observer whose view does not identify another's ([ACT-01](../../../../documentation/programme/claims.md); [ORPNI](../../012_witnessed_constraint_guided_repair/sources/observer_relative_presentation_nonidentifiability_2026-10-30.md)) | Another channel, an intervention, or a defensible model restriction |

The interlocutor's refined claim was that the uncertainty is the gap between the
conditions a designer sets and what emerges, and that it holds for everyone,
the designer included. That is the irreducibility row. It is a strong
universal negative: it asserts that *no* presentation of the system admits a
cheaper predictive route for the queries we care about. Failing to find a
shortcut does not certify that claim. Section 3 shows what a certificate of a
*particular* failure looks like, and why it stays particular.

## 2. Irreducible does not mean unpredictable

Israeli and Goldenfeld coarse-grained elementary cellular automata (CA). Group
the lattice into supercells of N cells, map each supercell to a coarse value
with a projection P, rescale time, and ask for a coarse rule g with

```
P ∘ f^T  =  g ∘ P            (coarse rule commutes with projection)
```

They found such rules for many CA, including some regarded as computationally
irreducible, while others resisted within the block sizes searched. The lesson
is the one stated in the discussion: some questions about an irreducible system
can be answered without simulating it, because the question does not depend on
everything the simulation computes. Predictability is a property of a *query
under a presentation*, not of a system as a whole.

This is also the same structure as lumpability of Markov chains (Kemeny and
Snell 1960): an aggregated chain is Markov exactly when every state in a block
has the same transition mass into each other block.

## 3. When the omitted details matter: a collision certificate

The interlocutor's follow-up identified the crux: the method works only when
the coarse rule is consistent, and otherwise one coarse state leads to
different futures. The repository's factorization theorem gives the exact
condition.

**Claim (dynamical form of ACT-03).** Let x range over the fine neighbourhoods
that determine one coarse cell's next value, let `Q(x) = (P, P, P)` be its
coarse presentation, and let `q(x) = P(F(x))` be its coarse future. A coarse
rule g with `g(Q(x)) = q(x)` for all x exists exactly when q is constant on each
nonempty fiber of Q.

**Proof.** This is the exact recoverability argument of
[paper 004, §2](../../004_institutional_knowledge_and_witnessed_difference/README.md#the-exact-recoverability-question)
with `X` the fine neighbourhoods. ∎

So the answer to "when do the details an abstraction leaves out end up
mattering?" is: when there exist `x, y` with `Q(x) = Q(y)` and `q(x) ≠ q(y)`.
Such a pair is a finite, checkable certificate. It also says *which* omitted
distinction mattered, so it names the repair: refine P, enlarge N, change T,
or retain the distinguishing witness. These are the four accounts (preserved,
collapsed, introduced, repairable) of the
[compression audit](../../004_institutional_knowledge_and_witnessed_difference/README.md#a-compression-audit-should-expose-four-accounts).

### A small exhaustive check

[`coarse_grain_check.py`](coarse_grain_check.py) searches every nonconstant
Boolean projection `P: {0,1}^N -> {0,1}` with `T = N`, for N = 2 and 3, and
reports the elementary coarse rules found. Standard library only:

```powershell
python -B atlas/archive/006_uncertainty_abstraction_and_observer_limits/coarse_grain_check.py
```

Recorded output, 2026-11-06:

| Fine rule | Coarse rules found, N = 2 | N = 3 |
|---:|---|---|
| 30 | none | none |
| 45 | none | none |
| 54 | none | none |
| 90 | 90, 165 | none |
| 105 | 150 | none |
| 110 | none | none |
| 146 | none | 128, 254 |
| 150 | 150 | none |

For the "block is occupied" projection (OR) with N = 2, the script prints
collision certificates. For rule 30, the coarse state `(0, 1, 0)` is presented
by both `00 01 00` and `00 10 00`: the first has an occupied coarse future, the
second an empty one. The abstraction forgot *where* in the block the live cell
was, and rule 30 cares. Rule 110 fails the same projection with
`00 01 01` against `00 10 10`.

Scope of this result: Boolean projections, single-cell coarse rules, `T = N`,
and tiny N. An empty row is absence in this search, not a proof that rule 30 or
rule 110 has no coarse-graining. That gap is itself the point of section 1: a
collision certifies the failure of *one* abstraction; it certifies nothing
about the next one.

## 4. Intelligence as verified shortcut-finding

The discussion's position on the author's own work: a reasoning machine should
discover useful abstractions, verify what survives compression, price the
search, repair failures, and transfer those methods across domains. In the
repository's terms:

| Operation | Repository counterpart |
|---|---|
| Discover an abstraction | Propose a compression Q, possibly by a learned ranker ([INT-01](../../../../documentation/programme/claims.md); [ranking study](../../../../documentation/experiments/ranking.md)) |
| Verify what survives | Check that each target query factors through Q ([ACT-02, ACT-03](../../../../documentation/programme/claims.md)) |
| Price the search | Separate observation, repair and checking costs ([ACT-05](../../../../documentation/programme/claims.md); [economics](../../../../documentation/experiments/economics.md)) |
| Repair failures | Use the collision certificate to select the next observation ([ACT-06](../../../../documentation/programme/claims.md)) |
| Transfer | Retain evidence, not only answers, so later queries remain decidable ([longitudinal results](../../../../documentation/experiments/longitudinal.md)) |

On this view the interlocutor's original intuition survives in a narrower and
testable form. A system that will meet questions its designer did not specify
must build abstractions the specification did not contain. What makes that
intelligent is not the designer's uncertainty; it is the system's ability to
check which of its own shortcuts hold and to repair the ones that do not.

## 5. Equal metrics, different organizations

The interlocutor's second question: can machine learning detect when systems
that look equally good under observable metrics differ in underlying
organization, especially when the metric has become part of the incentive
(Goodhart 1975; Campbell 1979; Manheim and Garrabrant 2018)? Can it distinguish
genuine recovery from a system that has learned to produce its appearance?

Yes, with a precise limit. A headline metric is a compression Q of system
behaviour. Two systems in the same fiber of Q are indistinguishable by it. A
probe separates them only if it is not constant on that fiber. Gaming a metric
is, in these terms, steering into a fiber whose metric value is good and whose
other answers are not.

The repository already contains a measured instance. In the
[longitudinal run](../../../../documentation/experiments/longitudinal.md), latest-answer
retention answered all 80 current questions correctly at observation cap 2,
matching evidence retention, while retaining one of seven query capabilities
and spending 104 reads against 24. Current accuracy concealed forgetting. The
separating probe was a task switch. A second instance: a trusted misreporting
source produced answers that were *checked* and wrong, so a checker alone did
not separate them either.

Practical consequences for a detector:

- **Probe off the metric.** Hold out queries, task switches, perturbations and
  costs that the optimized metric does not reward. Report the fiber, not only
  the mean.
- **Account for cost.** Equal outcomes at unequal cost (104 vs 24 reads) are
  evidence of different organization.
- **Separate checking from correspondence.** A checker verifies derivations
  from admitted inputs; it does not certify the inputs.
- **Expect adaptation.** Once a probe is known and rewarded, it becomes part of
  Q. Detection is an ongoing institutional process, not a one-time classifier.
- **Accept the floor.** If two systems agree on every admitted probe, no learner
  restricted to those probes separates them ([LIM-01](../../../../documentation/programme/claims.md)).
  More computation does not help; another channel or intervention might.

## 6. Observers as structured presentations

The discussion's closing position is that there are fundamental limits to what
any observer, or family of observers, can know, and that intelligence should be
approached through observers understood as **structured presentations**, not
necessarily conscious agents. This note proposes the following vocabulary,
aligned with the repository's [conceptual spine](../../../../documentation/programme/README.md#the-conceptual-spine):

| Component | Role | Failure it exposes |
|---|---|---|
| Carrier | What the observer can admit and distinguish at all | Distinctions absent from every presentation |
| Gauge | Relabelings that change no admitted answer | Treating a convention as a fact, or a fact as a convention |
| Records | Retained witnesses and their correspondence | Forgetting, misattribution, correspondence loss |
| Evaluators | Checkers and the queries they are run against | Checked but wrong; local success taken as global |
| Authority | Mandate to act on a determined answer ([GOV-01](../../../../documentation/programme/claims.md)) | Feasibility taken as permission |

Each component is a separate obligation. A stronger evaluator cannot supply a
missing carrier distinction; a larger record cannot confer authority. A family
of observers can determine more than any member ([INST-01](../../../../documentation/programme/claims.md)),
but only through admitted correspondence, and the family still has a joint
fiber it cannot see inside.

This is not a replacement for established physics. It is a discipline for
stating what a reasoning system is entitled to claim it knows.

## 7. Consequences for AGI and ASI claims

1. "General" must be indexed. Intelligence as a method of finding verified
   shortcuts may generalize. Competence is query-, carrier- and record-relative
   and generalizes less. One does not go to the computer science department for
   heart surgery.
2. A claim of superintelligence should state the presentation family it is
   super *relative to*, and which fibers of that family it can and cannot
   resolve. Scale does not remove LIM-01.
3. Neither "intelligence is impossible to engineer" nor "intelligence emerges
   at scale" is yet a testable claim. Both become testable once they name the
   queries, the presentations and the certificates that would count.
4. No current language model is evidence on the hardest version of these
   questions, because those questions are about what any observer can know,
   not about what a particular model has been trained to say.

## Open obligations

- Extend the census to larger N, general T, and non-Boolean projections, and
  compare with Israeli and Goldenfeld's reported coarse-grainings before citing
  specific rule pairs from their paper.
- Formalize the dynamical form of ACT-03 alongside the existing Lean statements.
- Design a metric-gaming benchmark in the longitudinal harness: optimize
  against a fixed metric, then score with held-out probes.
- Define gauge precisely in the finite setting (an equivalence on presentations
  preserving every admitted query) and test it.
- Ask the interlocutor whether they wish to be named and credited.

## References

- Campbell, D. T. (1979). Assessing the impact of planned social change.
  *Evaluation and Program Planning* 2(1), 67–90.
- Goodhart, C. A. E. (1975). Problems of monetary management: the U.K. experience.
  *Papers in Monetary Economics*, Reserve Bank of Australia.
- Israeli, N. and Goldenfeld, N. (2004). Computational irreducibility and the
  predictability of complex physical systems. *Physical Review Letters* 92,
  074105. arXiv:nlin/0309047.
- Israeli, N. and Goldenfeld, N. (2006). Coarse-graining of cellular automata,
  emergence, and the predictability of complex systems. *Physical Review E* 73,
  026203.
- Kemeny, J. G. and Snell, J. L. (1960). *Finite Markov Chains*. Van Nostrand.
- Knight, F. H. (1921). *Risk, Uncertainty and Profit*. Houghton Mifflin.
- Kochen, S. and Specker, E. P. (1967). The problem of hidden variables in
  quantum mechanics. *Journal of Mathematics and Mechanics* 17, 59–87.
- Manheim, D. and Garrabrant, S. (2018). Categorizing variants of Goodhart's
  law. arXiv:1803.04585.
- Rice, H. G. (1953). Classes of recursively enumerable sets and their decision
  problems. *Transactions of the AMS* 74, 358–366.
- Wolfram, S. (2002). *A New Kind of Science*. Wolfram Media.
