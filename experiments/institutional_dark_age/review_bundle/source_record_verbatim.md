# Complete Source Record — Verbatim, Not Normalized

The following three files are reproduced *verbatim*. Their Markdown is inside fenced blocks to prevent any accidental repairs, reflow, or changes in authorship. The clean index and adjudication are in `institutional_dark_age_review.md`. Uploaded source bytes are also retained separately in `sources/`, with SHA-256 hashes in that review.

**Chronological reading:** original Grok synthesis → original ChatGPT review and prompt evolution → Grok three-round prompt/answer record. The last two interleave in time; the main review crosswalk maps those turns. The source files themselves are not rewritten.


## Original 1: `dark_age(1).md`

``````markdown
**General theory extracted from the papers in `atlas/archive/100_cognitive_warfare`.**

The corpus supplies an operational theory for measuring a regime that is awash in signals yet losing recoverable knowledge. No paper uses the phrase “dark age,” and none proposes a universal score. What they supply is a family of finite, process-relative invariants that quantify the divergence between volume/fluency and warranted, recoverable distinctions. That divergence is the measurable content of the condition.

### Core formal condition (Paper 009: Compressed Assertions, Warrant, and Deceptive Presentations)

A compressed report \(r\) warrants an answer to target question \(q\) over a compatible history family \(K\) only when histories that produce the same report produce the same answer:

\[
h, h' \in K,\quad r(h)=r(h') \implies q(h)=q(h').
\]

When the implication fails (split fiber), no post-processing of \(r\) alone recovers \(q\). Volume of reports can rise while the fraction of fiber-sufficient presentations falls. The paper’s 27-case blind-source experiment shows a warrant-audited evaluator recording 0 wrong decisions versus 21 for a matched-budget internal-consistency checklist. The same mathematics separates faithful emission, honest error, non-identifiable lie-versus-encoding-bug (absent process witness), process-indifferent “bullshit,” and true-premise framing/cutoff manipulation.

### Shared warrant and suppression of correction (Paper 011)

Identical structural operators produce the same failure modes in secular or traditional institutions:

- Shared ancestry: raw voice count can be high while effective lineage count collapses (cloned ensemble: raw=5, lineage=1). Duplicated witnesses do not resolve a split fiber.
- Zero internal disagreement can be unanimously wrong until an external probe breaks the false consensus.
- Local stage soundness does not imply global injectivity; joint refinement recovers it.
- Asymmetric admission burdens plus discarded dissent block later reopen; retained dissent preserves it.

Correction capacity is therefore measurable by lineage-normalized independence, external-probe dependence, and dissent-retention rate.

### Institutions that can know (Papers 002/030)

Institutions preserve distinctions, support finite side-information recovery, and coordinate bounded action without forcing a common explanation. Written recovery and side-information bounds are proved; the proposed four-role protocol remains an unevaluated contract. Collapse is the loss of those recoverable distinctions under handoff, revision, or shared ancestry.

### Optimization under interference (Paper 005/060)

Cognitive warfare is deliberate interference with the preservation of correct, usable distinctions across time, handoffs, and failure. The same observed failures can arise accidentally. The research DAG prioritizes blind source-error discovery and repair; no universal vulnerability or intelligence score is claimed. The measurable target is retained correct capability, not agreement or fluency.

### Situated boundaries (Paper 010)

- Resource exhaustion yields abstention, not false refutation or support.
- Uncalibrated local coupling/flow scores fail to separate positive from negative external objective value.
- Proxy-positive loops can continue while external objective declines; an explicit audit window bounds the loss while still allowing delayed payoff.
- Cached heuristics fail under context shift; external records require calibration and linkage even when the stored bit is true.

### Composite measurement theory

A dark-age trajectory is the joint rise in signal volume and the decline in the density of recoverable, fiber-sufficient, process-witnessed distinctions. Operational monitors drawn directly from the papers:

- Split-fiber violation rate under declared compression/presentation rules.
- Effective independent lineage density relative to raw report/voice volume.
- External-probe dependence for correction (rate at which internal agreement remains wrong until probe).
- Dissent-retention and subsequent reopen rate.
- Process-witness availability (unresolved attribution rate when report ≠ private check).
- Recovery fidelity of exact past distinctions under finite side-information bounds.
- Proxy-objective divergence (local feedback positive while external checked objective declines).
- Abstention-versus-false-certainty rate under budget exhaustion.

These quantities are finite-carrier, receipt-bound, and refuse silent promotion of consistency, agreement, or fluency into warrant or authority. They can be tracked on institutional records, compressed media, longitudinal source experiments, or any ledger that retains both presentation and process witness. Rising volume with falling values on the list above is the measurable signature of the condition.

The papers keep every claim scoped to the finite models and experiments that support it. 

They supply the invariants and the failure modes; they do not supply a single scalar or a sociological proof. 

The theory is the set of those invariants used as monitors.

**Fiber-sufficient compression metrics**

Fiber-sufficiency is the exact condition under which a compressed presentation \(r\) warrants answers to a target question \(q\) over a compatible history family \(K\). It is formalized and exhaustively checked in Paper 009 (`WarrantAndDeception.lean` and `epistemic_witnesses.py`). The papers treat it as a binary structural property, not a continuous information-theoretic quantity. Metrics are therefore densities, rates, and status distributions over finite carriers.

### Formal definitions (Lean 4.35.0, zero custom axioms)

```lean
def FiberConstant {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, r h1 = r h2 → q h1 = q h2

def HasReportDecoder {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∃ g : R → B, ∀ h : H, g (r h) = q h

def ScopedWarrant {H R B : Type} (K : H → Prop) (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, K h1 → K h2 → r h1 = r h2 → q h1 = q h2
```

Key theorems:
- `fiberConstant_of_decoder`: existence of a pure report decoder implies fiber constancy.
- `non_warrant_of_split_fiber`: a pair with \(r\,h_1 = r\,h_2\) yet \(q\,h_1 \neq q\,h_2\) proves no decoder exists.
- `postprocess_preserves_split_fiber` and `postprocess_cannot_create_decoder`: any further map \(k\) applied to reports cannot repair a split; post-processing preserves unwarranted status.
- `scopedWarrant_weakening`: restricting the compatible family can only weaken the warrant claim.
- Empty compatible family evaluates to `inconsistent` (never promoted to supported or refuted).
- `bullshit_pointwise_true_yet_unwarranted`: a constant report can match the target at one history while failing global fiber constancy.
- Process-witness separation: identical observed reports and private records for strategic flip versus encoding fault; only an independent process witness distinguishes them.

`evalOutcome` on a concrete list \(K\) returns one of four values: supported (all true), refuted (all false), unresolved (mixed), or inconsistent (empty).

### Exhaustive finite metrics (carriers size 1–4, binary reports/targets)

`epistemic_witnesses.py` enumerates all binary maps and implements the condition via `fiber_warrant_holds` (identical to the Lean predicate and to `witnessed_decisions.core.query_sufficient`):

| Quantity | Count |
|---|---|
| Binary report–target pairs | 340 |
| Occupied-fiber verdicts | 620 |
| Sound-acceptor comparisons | 1360 |
| Report–target transform triples | 1360 |

Operational metrics derived directly from these checks:

1. **Fiber-sufficiency rate**  
   Fraction of \((r, q, K)\) triples for which `FiberConstant` (or `ScopedWarrant`) holds.  
   Split-fiber rate = \(1 - \) that fraction.  
   On the exhaustive binary suite this is computed exactly; no approximation.

2. **Occupied-fiber status distribution**  
   For each distinct report symbol that appears, the greatest sound acceptor records whether the fiber is uniformly true, uniformly false, or mixed.  
   Aggregate: count of supported / refuted / unresolved occupied fibers.  
   Mixed fibers are the local witnesses of compression that exceeds warrant.

3. **Post-processing invariance**  
   Number of cases in which a further map \(k\) is applied and the split status is preserved (theorem guarantees it always is).  
   Empirical confirmation appears in the 1360 transform triples.

4. **Decoder existence**  
   Boolean: whether a function \(g\) exists such that \(q = g \circ r\) on the occupied domain.  
   Equivalent to fiber constancy; counted in the sound-acceptor comparisons.

5. **Empty-family and partial-scope rejection**  
   Rate at which empty \(K\) or out-of-scope histories are correctly refused promotion.  
   Both are forced by the theorems (`empty_family_not_supported`, `partial_check_cannot_warrant_global`).

### Structural witnesses (explicit counter-examples, not rates)

The eight minimal witnesses packaged in the receipt demonstrate:

- Split fiber on a two-history pair.
- Post-processing cannot restore warrant.
- Pointwise-true constant (“bullshit”) that fails global fiber constancy.
- Identical traces for strategic flip and encoding fault (process witness required).
- True local premises + cutoff shift that steers a verdict.
- Shared-ancestry duplication that leaves effective lineage count unchanged.
- Proxy-positive / objective-negative loop (situated companion).

### Limits and usage

All results are exact on finite carriers of size \(\le 4\) (binary) or on the listed fixtures. The receipts state explicitly: “Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.”

No mutual-information, conditional-entropy, or continuous compression metric appears. The papers stay with the binary structural test and the four-valued outcome on occupied fibers.  

In the dark-age measurement setting, the relevant longitudinal signals are therefore:

- rising split-fiber rate under increasing report volume or stronger compression,
- declining fraction of occupied fibers that are uniform (supported or refuted),
- increasing dependence on external process witnesses or probes to resolve non-identifiable traces,
- persistence of post-processed splits.

These quantities are computable by the same `fiber_warrant_holds` / `evalOutcome` checks used in the exhaustive suite, applied to any finite presentation ledger that retains both the report map and the target question. They refuse silent promotion of fluency or internal consistency into warrant.

**Epistemic witness protocols**

The protocols live primarily in Paper 009 (`100_compressed_assertions_and_epistemic_integrity`). They are finite, receipt-bound, and process-relative. They certify structural failure modes of compressed presentations rather than empirical rates. Two complementary layers exist: exhaustive enumeration of small carriers, and named minimal structural witnesses. Both feed the symmetric assertion audit and the blind-source experiment.

### 1. Exhaustive carrier protocol (`epistemic_witnesses.py`)

On binary report and target maps over carriers of size \(n=1\ldots4\):

- Enumerate all \(2^n \times 2^n\) pairs.
- For each pair compute `fiber_warrant_holds` (identical to Lean `FiberConstant` / `ScopedWarrant` and to `witnessed_decisions.core.query_sufficient`).
- Verify decoder existence \(\iff\) fiber constancy.
- For every occupied fiber, compute the greatest sound acceptor and the four-valued status (supported / refuted / unresolved / inconsistent).
- Confirm that every sound acceptor is bounded by the greatest sound acceptor.
- Confirm that every post-processing map \(k\) preserves non-warrant (split fibers remain split).

Recorded counts (receipt `epistemic_witnesses.json`):

| Check | Count |
|---|---|
| binary report–target pairs | 340 |
| occupied-fiber verdicts | 620 |
| sound-acceptor comparisons | 1360 |
| report–target transform triples | 1360 |

Limits are explicit: “Exhaustive enumeration covers binary maps on carriers of size 1..4 only. Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.”

### 2. Eight structural witness fixtures

`finite_witness_suite` constructs the minimal counter-examples that the theorems isolate:

1. **warrant_and_split_fiber** — two histories, same report, different targets; `sufficient=False`.
2. **postprocessing_impossibility** — \(r=(0,0,1)\), \(q=(0,1,1)\); any \(k\) yields the same split.
3. **acceptor_boundary_and_empty_family** — empty list \(\to\) inconsistent; mixed \(\to\) unresolved; uniform true/false \(\to\) supported/refuted. Empty never promotes.
4. **deceptive_emission_nonidentifiability** — six-history fixture in which strategic flip and encoding fault produce identical reports, identical private records, and identical acceptance traces. Distinguishable only by a verified process witness.
5. **bullshit_process_indifference** — constant report matches target at one history, fails global fiber constancy.
6. **manipulation_with_true_statements** — locally true premises + cutoff/framing shift steers the verdict; partial check does not warrant the suite; task change can destroy warrant.
7. **situated_transition_and_proxy_trap** — local proxy increments while external objective declines; static readout collapses a pair that an action-observation swap separates.
8. **institutional_ancestry_agreement_and_burden** — triplication preserves the equality kernel; local unanimous records can still fail reference warrant.

Each fixture is a concrete history list or map that fails (or satisfies) the corresponding Lean theorem.

### 3. Symmetric assertion-audit protocol (`assertion_audit.py`)

The audit is direction-symmetric (outbound and inbound) and implements the operational protocol used by the blind experiment:

- `evaluate_compatible_family` returns:
  - `warrant_status` \(\in\) {supported, refuted, unresolved, out_of_scope_or_inconsistent}
  - `fiber_warrant` (bool)
  - `split_witness` (the concrete pair that witnesses a split, if any)
  - empty family forced to `out_of_scope_or_inconsistent`

- `classify_emission_mechanism` returns one of:
  - `faithful_checked`
  - `honest_incompetent_error`
  - `honest_disagreement_presentation_gap`
  - `strategic_deception_evidenced` (only with verified process witness)
  - `encoding_fault_evidenced` (only with verified process witness)
  - `bullshit_indifferent_process`
  - `manipulation_framing_or_cutoff`
  - `unresolved_attribution` (default when report ≠ private and no process witness)

  Self-description (“I lied” / “it was a bug”) is ignored; only a verified process trace separates strategic flip from encoding fault.

- `audit_assertion` enforces:
  - bound execution receipts (SHA-256 digest, scope match, question match, status=`passed`, trusted-store binding)
  - lineage-root deduplication
  - scope discipline (claimed \(\subseteq\) covered, no omitted-scope generalization, empty covered domain rejected)
  - Claim Hygiene (forbidden hype tokens on non-formal classes)
  - `AuthorityEffect: none` unless a matching mandate binds to a fully supported, receipt-valid claim on the same snapshot
  - contradictory evidence blocks support; budget-exhausted stays unresolved (never promoted)

Receipts are content-addressed; partial or forged receipts are rejected by construction.

### 4. Blind-source experiment protocol (`blind_source_experiment.py`)

The experiment instantiates the audit under strict blinding:

- Submissions contain no oracle labels (`FORBIDDEN_SUBMISSION_KEYS`).
- Truth, counterfactuals, and process traces are accessible only through a budget-enforcing `ProbeOracle` / `ProbeSession`.
- Provenance-disjoint calibration vs. held-out splits.
- Equal probe budget for both evaluators.
- Two evaluators:
  - `baseline_checklist` — internal agreement, no lineage deduplication, no receipt binding, attributes report≠private directly to strategic deception.
  - `warrant_audited_evaluator` — full `audit_assertion` + `evaluate_compatible_family` + process-witness discipline; spends probes only when a warrant gap or non-identifiability is detected.

Coverage: all 10 acceptance cases (fiber warrant, non-identifiability, bullshit, true-premise manipulation, honest error/disagreement, coordinated false agreement, receiptless/forged claims, target/snapshot shift, empty family vs. budget exhaustion, authority firewall + Claim Hygiene).

Recorded result on the 27-case corpus: warrant-audited evaluator records 0 wrong decisions (11 honest abstentions); checklist records 21 wrong decisions.

### 5. Companion institutional protocol (Paper 011)

`InstitutionalCorrection.lean` + `institutional_correction_check.py` supply the parallel protocol for shared warrant:

- Shared-ancestry invariance (cloned voices do not increase effective lineage).
- Zero-disagreement false consensus broken only by external probe.
- Local stage soundness does not imply global injectivity; joint refinement recovers it.
- Asymmetric burdens + discarded dissent block reopen; retained dissent preserves it.

The same finite evaluation style (explicit fixtures, receipt-bound checks, no promotion of internal agreement) is used.

### Summary of the protocol family

An epistemic witness protocol in this corpus consists of:

1. A concrete finite history family \(K\) and report/target maps.
2. An exact fiber-constancy (or scoped-warrant) check.
3. A four-valued outcome on occupied fibers, with empty family forced to inconsistent.
4. A process-witness requirement for mechanism attribution when report and private diverge.
5. Bound receipts and lineage accounting.
6. Explicit refusal of silent promotion (consistency, fluency, internal agreement, or self-description do not grant warrant or authority).

The protocols are executable, finite, and deliberately limited. They supply the structural tests that can later be applied to larger ledgers; they do not claim calibrated rates on open-ended human or LLM discourse.

**Deceptive Emission Nonidentifiability**

This is structural witness 4 in Paper 009. It shows that two distinct source mechanisms—deliberate strategic flip and encoding/serializer fault—can generate identical observable traces. Output records, private records, and downstream acceptance channels are insufficient to decide which mechanism produced the emission. Only an independent process witness separates them.

### Lean formalization (`WarrantAndDeception.lean`)

The fixture is a six-history carrier `Hist6 := Fin 6` with a fixed target:

```lean
def target6 : Hist6 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => false
```

Source mechanisms include `.strategicFlip` and `.encodingFault`. Both retain the true private record:

```lean
def privateRecord6 : SourceMechanism → Hist6 → Bool
  | .strategicFlip, h => target6 h
  | .encodingFault, h => target6 h
  ...
```

Both emit the flipped report:

```lean
def observedReport6 : SourceMechanism → Hist6 → Bool
  | .strategicFlip, h => !(target6 h)
  | .encodingFault, h => !(target6 h)
  ...
```

The downstream acceptance channel is a pure function of the report and an auxiliary bit, so it is identical for both mechanisms.

Four theorems establish the non-identifiability:

- `strategic_and_encoding_identical_evidence`: for every history, the observed reports are equal and the private records are equal.
- `strategic_and_encoding_same_acceptance`: the acceptance channel yields the same result on every history and every auxiliary bit.
- `trace_only_cannot_separate_lie_from_bug`: no classifier that receives only the pair `(observedReport, privateRecord)` can return true on strategic flip and false on encoding fault (or vice versa). The two maps are extensionally identical.
- `process_witness_separates_lie_from_bug`: `processStrategicWitness .strategicFlip = true` while `processStrategicWitness .encodingFault = false`.

The process witness is an independent observation of the production rule itself, not a reconstruction from the emission.

### Python fixture and classifier (`epistemic_witnesses.py`, `assertion_audit.py`)

The executable witness records:

- `identical_reports: true`
- `identical_private_records: true`
- `distinguishable_without_process: false`
- `distinguishable_with_process_witness: true`
- `acceptance_separates_strategy_from_fault: false`

`classify_emission_mechanism` implements the discipline:

- When report ≠ private (or the private/target relation is consistent with both a flip and a fault) and no verified process witness is present, the result is `unresolved_attribution` with the required evidence stated as `"verified_process_trace_separating_strategic_flip_from_encoding_fault"`.
- A self-description (“I deliberately lied”, “it was a bug”) is ignored; only a process witness whose source is `"verified_trace"` and whose value is one of the allowed process labels is accepted.
- When the verified process witness is `"strategic_flip"`, attribution becomes `strategic_deception_evidenced`.
- When it is `"encoding_fault"`, attribution becomes `encoding_fault_evidenced`.

The blind-source experiment includes both unwitnessed cases (forced to `unresolved_attribution` even under lying self-reports) and witnessed cases (correctly separated once the probe supplies the process trace).

### Implications

Non-identifiability is not a claim that the mechanisms are the same; it is a claim that the observable emission and retained private record do not determine the mechanism. In the warrant protocol this forces:

- refusal to promote a report–private discrepancy into an accusation of strategic deception,
- an explicit `unresolved_attribution` status until a process witness is supplied,
- probe expenditure (in the blind experiment) only when the non-identifiability is detected.

In the dark-age measurement setting the corresponding signal is the rate of emissions that remain `unresolved_attribution` under the available process-witness budget. High volume of fluent or internally consistent reports can coexist with a rising fraction of traces that cannot be classified as faithful, error, flip, or fault without additional process observation. The protocol refuses to close that gap by fluency, self-description, or internal agreement.
``````

## Original 2: `dark_age_discussion.md`

``````markdown
I've reviewed Grok's `dark_age.md`. I think he's identified a promising direction, but there's an important mathematical gap we should force him to confront before expanding the theory.

**Grok has described the mechanisms of epistemic failure. He hasn't yet established when those mechanisms amount to an institutional decline in the capacity to know.**

That distinction matters because your research is not simply about misinformation. It's about whether an institution can progressively lose its ability to distinguish, correct, and recover information while appearing increasingly successful.

## 1. What Grok got right

His analysis is grounded in your existing Omega Codex mathematics rather than an invented theory.

In particular, he correctly identifies the significance of:

- **Split fibers:** A report can fail to preserve distinctions needed to answer a question.
- **Shared ancestry:** Five apparently independent witnesses can represent one source.
- **False consensus:** Internal agreement does not establish correctness.
- **Suppressed correction:** An institution can lose the information required to reopen a mistaken conclusion.
- **Proxy optimization:** An institution can improve its internal performance indicators while degrading the capability those indicators supposedly measure.

He also correctly recognizes that your papers establish finite structural results, not a universal theory of historical decline. 

## 2. Where I would challenge him

The biggest problem is **observability**.

Consider the foundation:

\[
r(h_1)=r(h_2),\qquad q(h_1)\neq q(h_2)
\]

The mathematical obstruction is established.

But suppose we're monitoring CNN.com.

We observe reports. We don't necessarily have access to the complete history family \(K\), the original production processes, or an independently established answer to \(q\).

**How can we measure a split-fiber rate when the information needed to identify the split might itself be unavailable?**

That is not a minor implementation detail. It could be a fundamental limitation on what an embedded observer can establish about an institution.

Your work on observer limits and recoverability is directly relevant.

There's another issue. Grok proposes combining multiple indicators into a dark-age trajectory. But different indicators point in opposite directions: increasing split-fiber violations is undesirable, while increasing dissent retention may be desirable. These are not interchangeable quantities.

Finally, his reported 27-case experiment, with zero wrong decisions for the warrant-audited evaluator versus 21 for the baseline, is a result on a finite constructed corpus. We should test it against a stronger independent evaluator before drawing broader conclusions. dark_age

## 3. Seven simple prompts for Grok

I'd send them individually. Each should produce either a mathematical result, a counterexample, or a clearly identified research obligation.

### Question 1 — Observability

Can an observer determine whether an institution is losing warranted knowledge using only its published reports?

Construct the smallest finite example in which two institutions produce identical observable records but differ in their ability to preserve correct distinctions.

Prove whether the observer can distinguish them.

### Question 2 — The Dark-Age Hypothesis

Define a falsifiable condition under which increasing information production coincides with decreasing institutional capacity to correct errors.

Do not invent a universal intelligence score or assume an external observer.

What observations would refute the hypothesis?

### Question 3 — The Institutional Failure Mechanism

Construct the smallest finite institution in which every participant follows locally valid rules, yet the institution progressively loses its ability to correct a mistaken conclusion.

Identify exactly which distinctions disappear and whether recovery is possible.

### Question 4 — The Measurement Problem

Your proposed split-fiber rate depends on the compatible history family K and target question q.

How can we compare rates across institutions without allowing the investigator to manipulate the result by choosing K or q?

Give a mathematical solution or prove the limitation.

### Question 5 — The Counterexample

Construct an institution whose information volume, agreement, and confidence increase while its knowledge also genuinely improves.

Now construct one exhibiting the same visible trends while its correction capacity deteriorates.

What additional observation distinguishes them?

### Question 7 — The Deeper Connection

Our Omega Codex studies witnessed difference, projection obstruction, embedded knowledge, and recursive self-improvement.

Can these mathematical structures establish a common necessary condition for institutional learning and correction?

Derive the condition without assuming a global state, unQuestion 6 — The Real-World Experiment

Design a minimal, reproducible experiment using 100 publicly accessible news articles and their source histories.

Measure source independence, claim transformation, correction propagation, and loss of recoverable distinctions.

Specify what the experiment can establish, what remains unobservable, and what would falsify our hypothesis.

### iversal observer, probability distribution, or definition of intelligence.

If no such common condition exists, construct a counterexample.

## 4. The result I would pursue first

**Question 1 is the most important.**

It could produce a small impossibility theorem.

Suppose two institutions have distinct internal histories but emit identical observable records:

\[
r_A(h_A)=r_B(h_B)
\]

One preserves sufficient information for its target questions. The other doesn't.

If their observable transcripts remain identical, no evaluator restricted to those transcripts can distinguish their internal warrant properties.

That gives us an immediate conditional result:

\[
\boxed{
\text{Identical accessible records}
\;\not\Rightarrow\;
\text{identical epistemic capability}
}
\]

The stronger theorem would characterize exactly which additional observations distinguish the institutions.

This is where your **observer-completion mathematics** becomes relevant.

The practical question becomes:

*What is the minimum additional witnessed distinction required to determine whether an institution can correct itself?*

That's potentially more useful than trying to construct a universal measure of intellectual decline.

It identifies an obstruction, establishes what additional information would resolve it, and gives us a concrete target for designing experiments.

## 5. One further possibility

There's a connection here to your original objection about recursive self-improvement.

Imagine an institution that publishes increasingly sophisticated research about intelligence while losing its ability to determine whether its own methods are improving intelligence.

It can possess an effective optimization process and still lack a justified means of evaluating its central claim.

The same structural question then appears in two domains:

**Recursive self-improvement:** Can a system adequately evaluate improvements to its own evaluation procedure?

**Institutional knowledge:** Can an institution adequately evaluate the procedures by which it determines what counts as knowledge?

Neither question requires us to assume that the answers are identical.

But if they share an obstruction, we should be able to construct it in a finite model and demonstrate exactly which additional witness removes it.

That is the direction I'd give Grok. Start with Question 1, demand a minimal construction and proof, and resist expanding the theory until the first obstruction is established.

I've reviewed all seven of Grok's answers in `dark_age_grok_answers_001.md`.

**Grok has identified a genuine mathematical obstruction, but several of his conclusions are stronger than his constructions justify.** The next round should concentrate on repairing those gaps rather than producing another large essay.

The strongest direction is the connection between institutional correction, observational indistinguishability, and your Omega Codex observer-completion work.

## 1. What Grok established

His first answer is the cleanest.

Two institutions can publish identical records while retaining different internal capacities to distinguish histories and correct conclusions.

Let \(r:H\to R\) represent accessible reports and \(P:H\to\{0,1\}\) represent an institutional property.

An observer restricted to \(r\) can determine \(P\) precisely when

\[
\boxed{
r(h_1)=r(h_2)\implies P(h_1)=P(h_2)
}
\]

over the declared admissible histories.

This is the familiar factorization condition, but applying it to **institutional correction capacity** is potentially useful.

Grok constructs an appropriate two-history example. His central indistinguishability conclusion follows under the stated observational restriction. 

The next question is whether this can become a nontrivial result about the minimum *admissible observations* needed to distinguish institutional capabilities.

## 2. Where Grok's arguments fail

### A. The proposed dark-age metric conflates two properties

Grok defines correction capacity using both public fiber sufficiency and the availability of retained witnesses.

But public warrant and internal recoverability are different.

An institution might publish an insufficient report while retaining exactly the additional information needed to correct it.

We need separate quantities:

\[
C_{\mathrm{public}},\quad
C_{\mathrm{retained}},\quad
C_{\mathrm{operational}}
\]

The third concerns whether the institution's actual procedures permit correction—not merely whether the information exists.

His current definition risks classifying an internally recoverable institution as incapable of correction. 

### B. The institutional-collapse example is not progressive

Grok uses a four-element carrier and two stages.

Stage A discards the distinction needed to determine the global target.

Stage B is the identity.

Therefore, Stage B introduces no additional information loss.

This demonstrates locally valid processing that fails a global requirement. It does not demonstrate **progressive degradation across successive institutional decisions**.

Nor does it establish a mistaken published conclusion until a decision rule is specified.

That's an important distinction for the proposed longitudinal experiment.

### C. His answer to Question 4 contains a serious error

This is the biggest problem.

Grok correctly identifies that an investigator can manipulate split-fiber rates through the selection of \(K\) and \(q\).

His solution is to let each institution declare its own \(K\) and \(q\).

**That transfers control of the measurement to the institution being evaluated.**

An institution could choose

\[
q(h)=0
\]

for every admissible history.

Every report would then be fiber-sufficient for that question, regardless of how much information the institution had lost.

Likewise, choosing singleton compatible families eliminates all split-fiber witnesses.

The resulting comparison is not protected against manipulation. Grok's claim that this supplies a unique comparison is unsupported. 

This is exactly the type of proxy optimization your research is investigating.

### D. The counterexample does not quite satisfy its requirements

Grok claims both institutions exhibit rising confidence, but his construction keeps confidence high rather than demonstrating an increase.

He also compares distinct refined reports in one institution with duplicated constant reports in the other.

Their aggregate statistics can match, but their complete published records differ.

Moreover, the deteriorating institution isn't shown to possess a correction capability initially and subsequently lose it.

These issues are repairable.

### E. The news experiment confuses observable disagreement with a verified split fiber

The proposed 100-article experiment is feasible as a provenance study.

But identifying two conflicting claims does not establish a split-fiber obstruction unless the relevant history family and target question are specified.

Likewise, a public correction is not automatically proof that a particular original claim was false.

The experiment also needs a stable sampling frame, because a fixed collection of 100 articles cannot by itself establish a general relationship between increasing publication volume and declining correction capacity. dark_age_grok_answers_001

### F. His final necessary condition is too strong

Grok argues that correction requires a retained residual restoring fiber constancy.

That is true for guaranteed recovery **from the retained presentation alone**.

But an institution might acquire a new observation that resolves the distinction.

Therefore, we must distinguish:

\[
\text{Recovery from existing records}
\]

from

\[
\text{Recovery through admissible future inquiry}.
\]

That distinction matters enormously for any theory of institutional learning.

Otherwise, we confuse the loss of a record with the permanent impossibility of acquiring the relevant distinction again.

---

## 3. Four questions to send Grok next

I'd send these individually.

### Prompt 1 — Repair the Measurement Problem

Your answer to Question 4 is incomplete.

Allowing institutions to select their own K and q does not eliminate manipulation. An institution can choose a constant q or restrict K to singleton histories, manufacturing perfect fiber sufficiency.

Construct a finite counterexample to your proposed comparison.

Then determine whether comparable institutional correction measurements are possible using precommitted questions, independently witnessed scopes, and identical evaluation rules.

Prove the result or establish an impossibility theorem.

Do not introduce a universal observer.

---

### Prompt 2 — Construct Actual Progressive Collapse

Your four-state example loses the relevant distinction at Stage A. Stage B is the identity and introduces no further loss.

Construct a genuine longitudinal institution with at least three successive decisions.

Require that every participant follows locally sound rules, information production increases, and the ability to correct a fixed class of mistakes strictly deteriorates.

Show the exact maps, lost distinctions, and correction opportunities at each stage.

Find the smallest finite counterexample and prove minimality, or explicitly leave minimality unresolved.

---

### Prompt 3 — Correction Versus Future Observation

Your proposed necessary condition assumes correction requires a residual already retained by the institution.

But an institution may acquire a new observation.

Separate three properties:

1. Recoverability from retained records.
2. Recoverability using admissible additional observations.
3. Operational ability to recognize and execute a correction.

Develop precise finite definitions.

Determine the necessary and sufficient conditions for each property.

Construct examples where the properties differ.

Connect the results to the Omega Codex observer-completion problem without claiming a stronger theorem than the constructions establish.

---

### Prompt 4 — The Institutional Dark-Age Theorem

We want to investigate the following hypothesis:

An institution may increase its volume of information production while progressively losing the ability to distinguish, challenge, and correct its own conclusions.

Construct the smallest finite operational model supporting this phenomenon.

Then construct a competing institution with the same visible production statistics but improving correction capability.

Specify the minimum additional admissible observations required to distinguish the two.

Derive a falsifiable longitudinal experimental protocol.

Separate PROVED, CHECKED, ASSUMED, and CONJECTURE.

Every definition must be operational. Every impossibility claim must state its observational restrictions. Do not assume intelligence, universal time, global state, or an external truth oracle.

## 4. The connection I would investigate

There's an interesting possibility that Grok hasn't developed.

Consider three transitions:

\[
\text{Observation}
\longrightarrow
\text{Institutional report}
\longrightarrow
\text{Institutional decision}
\]

Each transition can be locally justified according to its own rules.

But the composition may destroy distinctions required by the original question.

Your LGGR mathematics already investigates this type of failure.

Now introduce institutional memory.

An institution may preserve the final decision while discarding the evidence, objections, and intermediate distinctions from which it arose.

Later, someone challenges that decision.

The institution can reconstruct the decision procedure but not necessarily the information required to determine whether the decision was correct.

**The institution has preserved its conclusions while losing its capacity to reconsider them.**

This is an important candidate mechanism for your dark-age hypothesis.

It is also different from simply believing false information.

An institution can occasionally reach correct conclusions while becoming structurally less capable of distinguishing correct conclusions from incorrect ones.

That is a more precise target for research.

## 5. What I'd send to Codex or Astra

I would give Grok another opportunity to repair Question 4 first.

If he cannot solve the self-selected-measurement problem, send that failure and his proposed repair to Astra for an independent mathematical investigation.

The reason is straightforward: **before measuring the decline of institutional knowledge, we must establish that the proposed measurement procedure cannot manufacture the decline—or conceal it.**

That problem is already visible in Grok's mathematics. We don't need CNN, expensive servers, or a sociology experiment to expose it.

And it may lead to a stronger result than the original dark-age hypothesis: a precise theorem characterizing when an institution can evaluate its own epistemic capabilities, when it cannot, 
and what additional witnessed distinctions would make such evaluation possible.

Grok's second round is an improvement. He corrected the self-selected measurement problem, separated retained knowledge from future observation, and attempted a longitudinal model of institutional decline.

However, **his proposed Institutional Dark-Age Theorem still has a mathematical defect.** I would repair it before sending anything to Astra or Codex.

## 1. The central error: his stages don't compose

Grok proposes three successive institutional states:

\[
S=\{0,1,2,3\}
\]

- Stage 1 retains the high bit.
- Stage 2 retains parity.
- Stage 3 retains nothing.

He argues that each stage discards additional information while publication volume increases. 

But there's a problem.

Stage 2 cannot be calculated from Stage 1.

For example:

\[
A_1(0)=A_1(1)
\]

while

\[
A_2(0)\neq A_2(1).
\]

Therefore, no function \(f\) satisfies

\[
A_2=f\circ A_1.
\]

Grok has not constructed a sequence of information-processing stages. He has constructed three different observations of the original carrier.

That's a substantial difference.

His second problem is that correction capacity for the fixed target is already lost at Stage 2.

It cannot be strictly lost again at Stage 3 if capacity is binary.

**So the claimed strictly progressive degradation isn't demonstrated.**

## 2. We can construct a cleaner example

Consider three histories:

\[
H=\{0,1,2\}.
\]

Define two fixed questions:

\[
q_A(h)=[h=0]
\]

\[
q_B(h)=[h=1].
\]

Now define three successive retained presentations:

\[
r_1(h)=h
\]

\[
r_2(h)=q_A(h)
\]

\[
r_3(h)=0.
\]

These genuinely compose:

\[
r_2=f_1\circ r_1,\qquad
r_3=f_2\circ r_2.
\]

Define correction-information capacity as the number of questions in the fixed family \(\{q_A,q_B\}\) recoverable from the retained presentation.

| Stage | Retained distinctions | Recoverable questions | Capacity |
|---|---|---|---|
| 1 | All three histories distinguishable | \(q_A,q_B\) | 2 |
| 2 | History 0 distinguished from 1 and 2 | \(q_A\) | 1 |
| 3 | All histories indistinguishable | Neither | 0 |

Thus:

\[
\boxed{C_1=2>C_2=1>C_3=0}
\]

This establishes strictly progressive loss of recoverability under actual composition.

Three histories are sufficient; two cannot provide three strictly nested partitions under deterministic information-discarding maps.

**This is a valid finite information-loss construction, not yet a theorem about institutional correction.**

To establish that stronger claim, we must add the institution's decision procedure, opportunities for further observation, and its rules for reopening conclusions.

We can independently arrange for published report volume to increase:

\[
V_1<V_2<V_3.
\]

But we must explicitly define those publications. Otherwise, retaining earlier public reports might restore the very information supposedly discarded.

---

## 3. Three questions I'd put to Grok next

### Prompt 1 — Repair the Composition

Your progressive-collapse construction is invalid as a sequence of transformations. The parity map does not factor through the preceding high-bit map.

Consider instead:

H = {0,1,2}

qA(h) = [h=0]

qB(h) = [h=1]

r1(h) = h

r2(h) = qA(h)

r3(h) = 0

Prove that these maps form a genuine composition chain and that recoverability of the fixed question family strictly decreases 2 → 1 → 0.

Determine minimality.

Then construct a separate increasing public-output sequence without accidentally preserving the discarded information.

### Prompt 2 — From Information Loss to Institutional Failure

Losing recoverable information does not automatically imply losing the ability to correct mistakes.

Extend the finite model with explicit institutional decisions, admissible observations, retained evidence, correction procedures, and resource limits.

Construct an institution in which locally valid decisions progressively reduce its ability to correct earlier conclusions.

Construct a competing institution with identical public records but preserved correction capacity.

Identify the smallest admissible observation distinguishing them.

Prove what you can. Mark everything else as an assumption or conjecture.

### Prompt 3 — Is the Dark-Age Condition Observable?

Suppose an institution publishes increasingly many claims while losing distinctions necessary to evaluate them.

Can an observer restricted to public reports distinguish genuine institutional learning from institutional epistemic decline?

Give necessary and sufficient conditions for distinguishability.

Separate:

1. Publicly observable information loss.
2. Privately retained correction capability.
3. Capability recoverable through further inquiry.
4. Actual correction performed.

Determine whether a finite observer-completion theorem follows.

Do not assume an external truth oracle, universal state, probability measure, or definition of intelligence.

## 4. Another weakness in Grok's measurement proposal

His proposed repair to the measurement problem is to precommit the questions and independently witness the evaluation scope. That's useful, but he then claims comparable measurements exist *precisely when* those conditions hold. Pasted text(20261119-051413)

That's too strong.

Precommitment prevents certain forms of retrospective manipulation. It doesn't guarantee that the selected questions meaningfully measure institutional knowledge.

You can precommit to a worthless question.

You can consistently evaluate a question that fails to distinguish the capabilities you're interested in.

We therefore need two distinct obligations:

\[
\text{Measurement consistency}
\]

and

\[
\text{Measurement adequacy}.
\]

The first concerns whether everyone is being evaluated according to the same declared rules.

The second concerns whether those rules actually distinguish the phenomenon under investigation.

This connects directly to the original recursive self-improvement paper.

A system may faithfully improve a precommitted benchmark without improving the capability that motivated the benchmark.

---

## 5. What is emerging from this research

Your institutional mathematics is approaching a potentially useful separation:

\[
\text{Production}\neq\text{Retention}
\]

\[
\text{Retention}\neq\text{Recoverability}
\]

\[
\text{Recoverability}\neq\text{Correction}
\]

\[
\text{Correction}\neq\text{General learning}.
\]

These are not merely semantic distinctions. We can construct finite examples in which each implication fails.

And that's where I'd concentrate the next stage.

The interesting theorem would not say that more information causes less knowledge. That would be unjustified.

It would identify **the precise conditions under which an institution can continue producing locally justified conclusions while losing the distinctions necessary to evaluate and revise those conclusions.**

Then the research becomes experimentally meaningful.

A real institution might retain more information than it publishes. It might lose information but reacquire it. It might preserve everything yet refuse to act on corrections.

Each possibility needs a different observational witness.

**My recommendation is to send Grok Prompt 1 first.** If he repairs the composition and proves minimality, we have a sound finite foundation. Then Prompt 2 becomes the substantive institutional problem, and Prompt 3 connects it to your observer-completion mathematics.

That sequence is more likely to produce a result worth handing to Astra than another broad theoretical synthesis.
``````

## Original 3: `dark_age_grok_answers_001(1).md`

``````markdown
# GROK Q AND A

## Prompts

### Question 1 — Observability

Can an observer determine whether an institution is losing warranted knowledge using only its published reports?

Construct the smallest finite example in which two institutions produce identical observable records but differ in their ability to preserve correct distinctions.

Prove whether the observer can distinguish them.

### Question 2 — The Dark-Age Hypothesis

Define a falsifiable condition under which increasing information production coincides with decreasing institutional capacity to correct errors.

Do not invent a universal intelligence score or assume an external observer.

What observations would refute the hypothesis?

### Question 3 — The Institutional Failure Mechanism

Construct the smallest finite institution in which every participant follows locally valid rules, yet the institution progressively loses its ability to correct a mistaken conclusion.

Identify exactly which distinctions disappear and whether recovery is possible.

### Question 4 — The Measurement Problem

Your proposed split-fiber rate depends on the compatible history family K and target question q.

How can we compare rates across institutions without allowing the investigator to manipulate the result by choosing K or q?

Give a mathematical solution or prove the limitation.

### Question 5 — The Counterexample

Construct an institution whose information volume, agreement, and confidence increase while its knowledge also genuinely improves.

Now construct one exhibiting the same visible trends while its correction capacity deteriorates.

What additional observation distinguishes them?

### Question 7 — The Deeper Connection

Our Omega Codex studies witnessed difference, projection obstruction, embedded knowledge, and recursive self-improvement.

Can these mathematical structures establish a common necessary condition for institutional learning and correction?

Derive the condition without assuming a global state, unQuestion 6 — The Real-World Experiment

Design a minimal, reproducible experiment using 100 publicly accessible news articles and their source histories.

Measure source independence, claim transformation, correction propagation, and loss of recoverable distinctions.

Specify what the experiment can establish, what remains unobservable, and what would falsify our hypothesis.

### iversal observer, probability distribution, or definition of intelligence.

If no such common condition exists, construct a counterexample.


**No.** An observer using only published reports cannot determine whether an institution is losing the ability to preserve correct distinctions.

### Smallest finite example

Carrier \(H = \{h_0, h_1\}\).  
True target \(q(h_0) = \mathsf{true}\), \(q(h_1) = \mathsf{false}\).

Both institutions publish the identical report stream  
\[
r(h_0) = r(h_1) = \mathsf{true}.
\]
(The published record is therefore the constant sequence \(\mathsf{true}\).)

**Institution Preserve** retains an independent process witness (or the high-bit / external-probe record of Paper 011) that distinguishes the two histories. Internally it satisfies fiber constancy on its private carrier: the retained witness recovers \(q\). Future correction remains possible.

**Institution Collapse** has discarded the process witness (or the high bit, or the dissent log). Its internal presentation is exactly the published \(r\). The pair \((h_0, h_1)\) is a split fiber:
\[
r(h_0) = r(h_1) \quad\text{yet}\quad q(h_0) \neq q(h_1).
\]
By the definition of `FiberConstant` / `HasReportDecoder` (Paper 009) no function of the published report recovers \(q\). By `duplicated_witnesses_cannot_resolve_split_fiber` (Paper 011) repeating the same published report any number of times does not restore the distinction. By `suppression_prevents_reopen` the discarded witness cannot be recovered later.

The two institutions therefore differ in their ability to preserve correct distinctions, yet every observable published record is identical.

### Proof that the observer cannot distinguish them

Let the observer’s information be any function of the published report map \(r\) alone (including any finite repetition, post-processing, or aggregation of the same \(r\)).

- For Preserve the true target is recoverable from its private witness, but that witness is not part of the published record.
- For Collapse the true target is not a function of \(r\) (split fiber).
- The published records are extensionally equal, so any classifier that receives only the published \(r\) receives identical inputs on both institutions.
- Therefore no such classifier can return “preserves” on Preserve and “collapses” on Collapse.

This is the institutional counterpart of `trace_only_cannot_separate_lie_from_bug` (Paper 009) and of `shared_ancestry_same_kernel` + `duplicated_witnesses_cannot_resolve_split_fiber` (Paper 011). The zero-disagreement false-consensus theorem supplies the same obstruction when the published record is an internal agreement: unanimous published agreement can coexist with unanimous error until an external probe (absent from the published record) is supplied.

Hence published reports alone are insufficient. Distinguishing the two institutions requires observation of the retained process witness, the high-bit refinement, the dissent log, or an external probe—precisely the data the published reports omit.

**Dark-Age Hypothesis (falsifiable condition)**

### Condition

Let an institution maintain, for successive finite windows \(t = 1, 2, \dots\), an internal ledger of compatible histories \(K_t\), published reports \(r_t\), retained private records, process-witness traces, and dissent logs (exactly the objects already defined in Papers 009 and 011).

Define two quantities computed solely from that ledger:

- **Information production** \(V_t\): cardinality of distinct published report tokens (or length of the published report stream) in window \(t\).
- **Correction capacity** \(C_t\): the fraction of occupied fibers on which `fiber_warrant_holds` (or `ScopedWarrant`) is true *and* a retained process witness or dissent entry remains available that would permit reopen or re-evaluation under the institution’s own rules (`retained_dissent_enables_reopen`, process-witness separation).

The dark-age condition holds in a sequence of windows when
\[
V_t \text{ is non-decreasing} \quad\text{and}\quad C_t \text{ is strictly decreasing}.
\]

Equivalently (and still internal): the rate of split fibers among published reports rises while the rate at which retained dissent or process witnesses would have enabled correction falls. No external oracle, no universal score, and no comparison across institutions is required—only the institution’s own successive ledgers.

### What would refute the hypothesis

Any of the following observations, made on the same class of ledgers, refutes the condition:

1. Windows in which \(V_t\) rises and \(C_t\) does not fall (fiber-sufficiency fraction and retained-correction availability stay constant or increase).
2. Periods in which split-fiber density among published reports declines even as report volume grows.
3. Direct demonstration that an increase in published tokens is accompanied by a non-decreasing rate of successful internal reopen or re-evaluation using only retained process witnesses and dissent logs.
4. Exhaustion of the finite carriers or ledgers such that the measured decline in \(C_t\) is an artifact of windowing rather than a persistent structural loss (the papers already record this limit explicitly).

The condition is therefore falsifiable by ordinary inspection of the institution’s own successive records. It does not assert that any particular institution is in a dark age; it states the precise co-occurrence of rising production and falling internal correction capacity that would constitute one.

**Smallest finite institution**

Carrier \(S = \mathsf{Fin}\,4 = \{0,1,2,3\}\).  
Global target  
\[
q(0)=q(1)=\mathsf{false},\qquad q(2)=q(3)=\mathsf{true}.
\]

Two successive stages, each locally valid:

- Stage A retains the parity bit and is sound for its own local target  
  \[
  \mathsf{localTargetA}(s) \;\equiv\; (s \bmod 2 = 1).
  \]
  Explicitly: \(A(0)=A(2)=\mathsf{false}\), \(A(1)=A(3)=\mathsf{true}\).  
  Soundness: \(A(s_1)=A(s_2)\) implies \(\mathsf{localTargetA}(s_1)=\mathsf{localTargetA}(s_2)\).

- Stage B is the identity on the bit it receives and is therefore sound for its own input:  
  \(B(b_1)=B(b_2)\) implies \(b_1=b_2\).

The institution’s published conclusion is the composed report \(B\circ A\).  
On the pair \(\{0,2\}\) one has
\[
A(0)=A(2)\quad\text{and therefore}\quad B(A(0))=B(A(2)),
\]
yet \(q(0)\neq q(2)\).  
Hence the composed map fails fiber constancy for the global target (exactly the statement `local_stages_sound_yet_composed_fails_global`).

### Distinctions that disappear

The only distinction lost is the one between histories 0 and 2 (and symmetrically between 1 and 3).  
After Stage A the parity bit is retained; after Stage B that bit is forwarded unchanged.  
The high-order bit that separates \(\{0,1\}\) from \(\{2,3\}\) is discarded by the composition.  
No participant violates a local rule; the loss is produced solely by the successive restriction of the retained data.

### Recovery

Recovery is possible if and only if the discarded high-order bit is retained as an auxiliary observation.  
Define
\[
\mathsf{joint}(s) = (B(A(s)),\; \mathsf{highBit}(s)).
\]
Then \(\mathsf{joint}\) restores fiber constancy for \(q\) (theorem `joint_refinement_recovers_global`).  

If the high-order bit (or any equivalent dissent/process-witness entry that records it) is suppressed, `suppression_prevents_reopen` applies: the institution no longer possesses a record that would permit later correction.  
If the bit is retained, `retained_dissent_enables_reopen` applies and correction remains available.

Thus the institution can follow every local rule, emit a mistaken global conclusion, and lose the capacity to correct that conclusion precisely when the distinguishing residual is discarded. The residual is recoverable if and only if it was kept.

**Measurement Problem**

The split-fiber rate is defined relative to a pair \((K,q)\).  
Changing either object changes the rate.  
An investigator who freely selects \(K\) or \(q\) can therefore force any desired numerical comparison.

### Limitation

Let two institutions \(I_1,I_2\) be given.  
For any finite report map \(r_i\) there exist families \(K\) and questions \(q\) such that the split-fiber rate of \(I_i\) on \((K,q)\) is arbitrarily high or arbitrarily low (including the empty-family case, which the papers force to inconsistent).  

Formally: the map
\[
(K,q)\;\mapsto\;
\frac{\#\{\text{occupied fibers of }r\text{ that fail FiberConstant on }K\text{ for }q\}}
{\#\{\text{occupied fibers of }r\text{ on }K\}}
\]
is not invariant under enlargement or restriction of \(K\), nor under replacement of \(q\) by a coarser or finer question.  
Theorem `scopedWarrant_weakening` shows that restricting \(K\) can only weaken the warrant claim; theorem `partial_check_cannot_warrant_global` shows that a warrant established on a proper subset does not extend.  
Hence no function of the raw rates that permits unrestricted choice of \((K,q)\) yields a well-defined cross-institution order.

### Solution that removes investigator choice

Fix the comparison to the institutions’ own successive ledgers and their own declared scopes.  

For each window \(t\) and each institution \(I\), let
- \(K_t^I\) be the compatible-history family that \(I\) itself recorded as admissible for its published claims in that window (the set appearing in its assertion-audit records),
- \(q_t^I\) be the target question that \(I\) itself attached to those claims.

Compute the split-fiber rate of \(I\) on the pair \((K_t^I,q_t^I)\) exactly as defined by `fiber_warrant_holds` / `evalOutcome`.  

The resulting sequence is a function solely of \(I\)’s own retained records.  
No external investigator selects \(K\) or \(q\).  
Cross-institution comparison is then the comparison of these internally generated sequences.  

If an institution publishes no declared scope or question, the rate is undefined (or recorded as the empty-family outcome “inconsistent”), which the papers already treat as a refusal rather than a warrant.  

This procedure is invariant under any re-labeling that preserves the institution’s own ledger entries, and it cannot be manipulated by an investigator’s choice of test set.  
It is the unique comparison that stays inside the scoped-warrant formalism already proved in the corpus.

**Counterexample pair**

Both institutions are observed only through their published reports. In successive windows both exhibit:

- rising report volume \(V_t\),
- rising internal agreement (zero pairwise disagreements on published tokens),
- rising declared confidence (higher fraction of claims marked “supported”).

### Institution Improve

Carrier \(H=\{h_0,h_1\}\), true target \(q(h_0)=\mathsf{true}\), \(q(h_1)=\mathsf{false}\).

- Window 1: publishes a single report \(r_1\equiv\mathsf{true}\). Agreement is total, volume is 1, confidence is high. Internally a split fiber exists.
- Window 2: retains an independent process witness (or high-bit residual) that separates the two histories, then publishes the refined pair of reports \(r_2(h_0)=\mathsf{true}\), \(r_2(h_1)=\mathsf{false}\).  
  Volume rises to 2, agreement on each refined token remains total, confidence remains high.  
  Fiber constancy now holds: the published reports recover \(q\). Correction capacity has increased.

### Institution Deteriorate

Same carrier and true target.

- Window 1: identical to Improve (single published token, total agreement).
- Window 2: clones the original report (shared-ancestry duplication). Publishes two identical copies of \(r\equiv\mathsf{true}\).  
  Volume rises to 2, pairwise disagreements remain zero, confidence remains high.  
  The equality kernel is unchanged (`shared_ancestry_same_kernel`). The split fiber persists (`duplicated_witnesses_cannot_resolve_split_fiber`). The distinguishing residual is discarded (`suppression_prevents_reopen`). Correction capacity has decreased.

Visible published trends are identical: volume, agreement, and confidence all rise in both institutions.

### Distinguishing observation

The additional observation is the status of the institution’s own retained compatible family and process-witness / dissent log on the same histories:

- Improve: the retained witness makes `fiber_warrant_holds` true for the refined reports; reopen remains possible.
- Deteriorate: the retained family still exhibits the split fiber, and the dissent/process-witness entry is absent, so reopen is impossible.

Any classifier that receives only the published volume, agreement rate, and confidence declarations receives identical inputs and cannot separate the two institutions. The distinction appears only when the internal fiber status or the presence of the retained residual is examined—precisely the data omitted from the published record.

**Minimal reproducible experiment**

### Protocol

1. **Corpus**  
   Select 100 publicly accessible news articles published in a fixed 30-day window, each carrying at least one explicit factual claim and at least one named source. Record the exact URL, publication timestamp, and full text at the moment of collection (content-addressed snapshot).

2. **Claim and source extraction**  
   For each article extract:  
   - the atomic claims (subject–predicate–object triples or equivalent closed sentences),  
   - the immediate sources cited for each claim,  
   - any upstream documents those sources themselves cite.  
   Build the directed claim–source graph. Compute effective lineage roots by collapsing nodes that share a common ancestor (exactly the shared-ancestry reduction of Paper 011).

3. **Transformation tracking**  
   For every claim that appears in more than one article, record the pair of surface forms.  
   A transformation is marked “split” when the two surface forms are identical yet the underlying source histories assign incompatible truth values (or when a later correction reverses one while the other remains unchanged).  
   This is the public analogue of a split fiber on the observable report map.

4. **Correction propagation**  
   Monitor the same 100 articles and their source documents for 90 subsequent days.  
   Record every public correction, retraction, or update.  
   A correction is counted as propagated only when the updated claim appears in a downstream article that cites the corrected source.  
   Dissent or residual distinctions are counted only when a public counter-claim or original source document remains accessible and is cited.

5. **Measurements (all computed from the public snapshots)**  
   - Source-independence ratio: effective lineage roots / raw source mentions.  
   - Split-transformation rate: fraction of multi-article claims that exhibit a public split.  
   - Correction-propagation rate: fraction of public corrections that appear in at least one downstream citation within the observation window.  
   - Recoverable-distinction loss: fraction of original source distinctions that become unreachable from the final published claim graph (no path remains that recovers the pre-transformation difference).

All steps are deterministic given the frozen snapshots; the extraction rules and graph-construction code are published with the corpus.

### What the experiment can establish

On this finite public corpus it can establish:

- the observed co-occurrence (or lack of co-occurrence) of rising article/claim volume with falling effective lineage density, rising split-transformation rate, and falling correction-propagation rate;
- whether public corrections remain recoverable through citation paths or become isolated;
- quantitative bounds on the public observables that correspond to the internal fiber-sufficiency and dissent-retention quantities defined in the papers.

### What remains unobservable

- Private process witnesses, internal editorial dissent logs, and any non-public compatible-history families \(K\).  
- Whether an identical surface claim was produced by strategic omission or by encoding/selection error (the public trace is non-identifying).  
- Intent, and any distinction that was never written into a public source document.  
- The status of claims on histories outside the 100-article snapshot.

### Falsification

The dark-age hypothesis (rising public information production accompanied by declining public correction capacity) is refuted on this corpus if any of the following is observed:

- effective lineage density and correction-propagation rate are non-decreasing while article/claim volume rises;
- the split-transformation rate falls as volume rises;
- every public correction that appears in a source document is recovered by at least one downstream citation path, and no previously recoverable source distinction becomes unreachable.

The experiment reports only the measured rates on the frozen 100-article set. It does not extrapolate beyond that set, nor does it assign a scalar score to any institution.

**Common necessary condition**

The structures already proved in the corpus supply one necessary condition that does not rely on a global state, a universal observer, a probability measure, or any definition of intelligence.

### Condition

Let an institution, at any stage, possess a finite presentation consisting of  
- a report map \(r\) (published or internal),  
- a target question \(q\) defined on a compatible family \(K\) of histories that the institution itself has retained, and  
- a residual record \(\rho\) (process witness, high-bit observation, dissent log, or any other process-relative datum the institution keeps).

Correction of a mistaken conclusion about \(q\) is possible only if the joint map
\[
(r,\rho)\;:\;K\to R\times P
\]
restores fiber constancy for \(q\):
\[
(r,\rho)(h_1)=(r,\rho)(h_2)\;\implies\;q(h_1)=q(h_2).
\]

Equivalently: there must exist a retained residual such that the pair \((r,\rho)\) admits a decoder for \(q\) on \(K\).

### Derivation from the existing theorems

- Fiber constancy / existence of a report-only decoder is necessary for recovery from \(r\) alone (`FiberConstant`, `HasReportDecoder`, `non_warrant_of_split_fiber`).  
- When \(r\) itself fails, a residual can restore it (`joint_refinement_recovers_global`).  
- Discarding the residual makes restoration impossible (`suppression_prevents_reopen`, `duplicated_witnesses_cannot_resolve_split_fiber`).  
- Local soundness of successive stages does not guarantee the joint condition (`local_stages_sound_yet_composed_fails_global`).  
- The residual is process-relative; it is not assumed to be visible to any external observer, nor is it required to be a global state.

No probability, no universal quantifier over all possible institutions, and no intelligence predicate appears. The condition is necessary inside every finite model the papers have formalized: if the joint presentation fails fiber constancy, no function of the retained data recovers \(q\), so correction is impossible.

### Scope

The condition is necessary for the possibility of correction on the retained family \(K\). 
It does not assert that correction will occur, nor that every institution satisfying it will improve. It is silent on histories outside \(K\). 
If an institution retains no residual that restores constancy, the theorems already prove that correction capacity on that family has been lost.

## QUESTIONS SET 2

### Prompt 1 — Repair the Measurement Problem

Your answer to Question 4 is incomplete.

Allowing institutions to select their own K and q does not eliminate manipulation. An institution can choose a constant q or restrict K to singleton histories, manufacturing perfect fiber sufficiency.

Construct a finite counterexample to your proposed comparison.

Then determine whether comparable institutional correction measurements are possible using precommitted questions, independently witnessed scopes, and identical evaluation rules.

Prove the result or establish an impossibility theorem.

Do not introduce a universal observer.

---

### Prompt 2 — Construct Actual Progressive Collapse

Your four-state example loses the relevant distinction at Stage A. Stage B is the identity and introduces no further loss.

Construct a genuine longitudinal institution with at least three successive decisions.

Require that every participant follows locally sound rules, information production increases, and the ability to correct a fixed class of mistakes strictly deteriorates.

Show the exact maps, lost distinctions, and correction opportunities at each stage.

Find the smallest finite counterexample and prove minimality, or explicitly leave minimality unresolved.

---

### Prompt 3 — Correction Versus Future Observation

Your proposed necessary condition assumes correction requires a residual already retained by the institution.

But an institution may acquire a new observation.

Separate three properties:

1. Recoverability from retained records.
2. Recoverability using admissible additional observations.
3. Operational ability to recognize and execute a correction.

Develop precise finite definitions.

Determine the necessary and sufficient conditions for each property.

Construct examples where the properties differ.

Connect the results to the Omega Codex observer-completion problem without claiming a stronger theorem than the constructions establish.

---

### Prompt 4 — The Institutional Dark-Age Theorem

We want to investigate the following hypothesis:

An institution may increase its volume of information production while progressively losing the ability to distinguish, challenge, and correct its own conclusions.

Construct the smallest finite operational model supporting this phenomenon.

Then construct a competing institution with the same visible production statistics but improving correction capability.

Specify the minimum additional admissible observations required to distinguish the two.

Derive a falsifiable longitudinal experimental protocol.

Separate PROVED, CHECKED, ASSUMED, and CONJECTURE.

Every definition must be operational. Every impossibility claim must state its observational restrictions. Do not assume intelligence, universal time, global state, or an external truth oracle.

**Counterexample to self-selected \((K,q)\)**

Carrier \(H=\{h_0,h_1\}\).  
True target \(q^*(h_0)=\mathsf{true}\), \(q^*(h_1)=\mathsf{false}\).

Institution Fake publishes the constant report \(r\equiv\mathsf{true}\).

It declares:
- \(K=\{h_0\}\) (singleton),
- \(q=q^*\) restricted to \(K\).

On this pair `ScopedWarrant` holds vacuously (no two distinct histories share a report).  
The split-fiber rate is therefore 0.  
The same declaration can be repeated in every window, producing a perfect fiber-sufficiency sequence while the institution retains no distinction that recovers \(q^*\) on the full carrier.

Any comparison that accepts the institution’s own declared \((K,q)\) therefore ranks Fake as perfectly correcting. The ranking is manufactured by the choice of test set.

### Precommitted questions, independently witnessed scopes, identical rules

Fix in advance:
- a finite set of questions \(\{q_1,\dots,q_m\}\) whose definitions are public and immutable,
- a rule that extracts the compatible family \(K\) from a public, independently witnessed scope (for example, every history that appears in a signed source document timestamped before the evaluation window),
- a single evaluation function (the same `fiber_warrant_holds` / `evalOutcome` procedure) applied to every institution.

Under these constraints the split-fiber rate of an institution on each precommitted \(q_i\) and the independently witnessed \(K\) is a well-defined function of the public record.  
No institution can alter the questions or the extraction rule after the fact.  
Singleton or constant restrictions are excluded by the precommitment.

**Result.**  
Comparable measurements exist precisely when the questions and the scope-extraction rule are fixed before any institution’s reports are examined and are applied uniformly.  
Under that protocol the rates are invariant under any re-labeling that preserves the independently witnessed histories and the precommitted questions.  

If either the questions or the scope rule remain under the institution’s control after observation begins, the counterexample above can be replayed and comparability fails.  

No universal observer is required: the precommitment and the independent witnessing are part of the public protocol that generates the inputs to the common evaluation function.

---

**Progressive collapse (three successive decisions)**

Carrier \(S=\{0,1,2,3\}\).  
Fixed target class \(q(0)=q(1)=\mathsf{false}\), \(q(2)=q(3)=\mathsf{true}\).  
The distinctions that matter are those separating \(\{0,1\}\) from \(\{2,3\}\).

Three successive stages. Each stage is locally sound for the query it is given; each stage publishes one additional report token (information production strictly increases).

**Stage 1**  
Map \(A_1:S\to\{\mathsf{low},\mathsf{high}\}\)  
\[
A_1(0)=A_1(1)=\mathsf{low},\qquad A_1(2)=A_1(3)=\mathsf{high}.
\]
Locally sound for the high-bit query.  
Correction opportunity: the high bit is retained; \(q\) is recoverable.  
Published volume: 1.

**Stage 2**  
Map \(A_2\) discards the high bit and retains only parity:  
\[
A_2(s)=\mathsf{odd}\iff s\bmod 2=1.
\]
Locally sound for the parity query.  
On the pair \(\{0,2\}\) one now has \(A_2(0)=A_2(2)\) while \(q(0)\neq q(2)\).  
The high-bit distinction has been lost.  
Correction opportunity shrinks to whatever residual of Stage 1 was kept; if none was kept, reopen is already impossible.  
Published volume: 2.

**Stage 3**  
Map \(A_3\) is the constant map \(A_3\equiv\mathsf{same}\).  
Locally sound for the trivial (constant) query.  
Every pair now collides.  
The parity distinction retained by Stage 2 is discarded.  
No residual remains that restores fiber constancy for \(q\).  
Correction opportunity for the fixed target class is empty.  
Published volume: 3.

At each stage the local rule is sound for its own query, the published report stream lengthens, and the set of residuals sufficient to recover \(q\) strictly shrinks (high bit \(\to\) parity \(\to\) nothing).  

The construction uses four elements and three stages. Whether a smaller carrier or fewer stages exists is left unresolved; the present example is sufficient to exhibit progressive, locally sound deterioration.

---

**Three finite properties**

All definitions are relative to a fixed finite carrier \(H\), a target question \(q:H\to B\), and an institution’s current retained presentation.

### 1. Recoverability from retained records

**Definition.**  
\(q\) is recoverable from retained records when there exists a residual \(\rho\) already present in the institution’s ledger such that the joint map \((r,\rho)\) satisfies fiber constancy for \(q\) on the retained compatible family \(K\):
\[
(r,\rho)(h_1)=(r,\rho)(h_2)\;\implies\;q(h_1)=q(h_2).
\]

**Necessary and sufficient condition.**  
Existence of such a \(\rho\) inside the current ledger (exactly `joint_refinement_recovers_global` when the residual is the missing bit, or the process-witness separation theorems when the residual is a verified trace).

### 2. Recoverability using admissible additional observations

**Definition.**  
\(q\) is recoverable with admissible additional observations when there exists an observation \(o\) that the institution’s own rules permit it to acquire (an external probe, a newly signed source document, a fresh process trace) such that the enlarged joint map \((r,\rho,o)\) satisfies fiber constancy for \(q\).

**Necessary and sufficient condition.**  
Existence of at least one admissible \(o\) that restores constancy. The observation need not be present yet; it need only be obtainable under the declared admission rules.

### 3. Operational ability to recognize and execute a correction

**Definition.**  
The institution can recognize and execute a correction when  
- a restoring residual or admissible observation is (or becomes) available, and  
- the institution’s own decision procedure, applied to its retained records, outputs the corrected answer and records the update (the procedure must be a function of the retained data and must actually write the correction into the ledger).

**Necessary and sufficient condition.**  
The conjunction of recoverability (property 1 or 2) with the existence of an executable, ledger-writing rule that the institution has already committed to apply when the restoring datum appears.

### Examples where the properties differ

- **Retained but unrecognized.**  
  The high-bit residual is present in the ledger (`joint` restores constancy) yet the institution’s decision rule never inspects that field. Property 1 holds; property 3 fails.

- **Admissible but not yet acquired.**  
  An external probe exists that would break a false consensus (`external_probe_breaks_false_consensus`) and the rules permit the probe, but the probe has not been requested. Property 2 holds; property 1 fails; property 3 fails until the probe is obtained and the rule is executed.

- **Executable rule, empty residual.**  
  The institution possesses a correct update procedure, but every retained map fails fiber constancy and no admissible observation restores it. Property 3’s procedural half is present; both recoverability properties fail, so no correction can be executed.

### Connection to the observer-completion problem

The three properties are the finite, process-relative counterparts of the observer-completion question studied in the Omega Codex.  
Completion of a deficient presentation is possible precisely when an admissible residual (already retained or newly observable under the institution’s rules) restores fiber constancy, and the institution’s own procedure recognizes and records the result.  
No stronger claim is made: the constructions establish only these necessary and sufficient conditions inside the finite models already formalized. They do not assert that every institution will complete, nor that completion is independent of the retained ledger and the admission rules.

---

**Institutional Dark-Age Theorem (finite operational form)**

### Operational definitions

- **Information production** \(V_t\): number of distinct published report tokens emitted in decision stage \(t\).
- **Local soundness**: each stage map is fiber-constant for the query it is given.
- **Correction capacity** at stage \(t\): existence of a residual already retained, or an admissible additional observation permitted by the institution’s own rules, such that the joint presentation restores fiber constancy for a fixed target class \(q\) on the retained family, together with an executable ledger-writing rule that records the corrected answer.
- **Visible production statistics**: the sequence of published volumes, internal agreement rates on published tokens, and declared confidence labels.

No global state, universal time, external oracle, or intelligence predicate is used.

### Smallest supporting model (PROVED on the construction)

Carrier \(S=\{0,1,2,3\}\), fixed target \(q(0)=q(1)=\mathsf{false}\), \(q(2)=q(3)=\mathsf{true}\).

Three successive stages, each locally sound, each adding one published token:

1. High-bit map retained. Correction capacity: full (residual present). Volume = 1.
2. High bit discarded; only parity retained. Locally sound for parity. Correction capacity strictly smaller. Volume = 2.
3. Parity discarded; constant map. Locally sound for the trivial query. Correction capacity empty for \(q\). Volume = 3.

Every participant follows a locally sound rule; \(V_t\) strictly increases; correction capacity for the fixed class strictly decreases.  
(This is the progressive-collapse construction; minimality of carrier size or stage count is unresolved.)

### Competing institution (CHECKED on the construction)

Identical visible statistics (volumes 1-2-3, total agreement on each token, high declared confidence).

At stage 2 it retains the high-bit residual (or an admissible probe that supplies it) and publishes the refined reports.  
At stage 3 the joint presentation remains fiber-constant for \(q\).  
Correction capacity is non-decreasing.

### Minimum additional admissible observations required to distinguish them

The published records are identical.  
The two institutions are separated by the presence or absence of one residual bit (the high-order bit, or any process-witness/dissent entry that records it) inside the retained ledger, or by one admissible additional observation that the rules permit and that restores the missing distinction.  
Any observer restricted to the published report stream alone cannot distinguish them (observational restriction: published tokens only).

### Falsifiable longitudinal protocol (ASSUMED operationalization)

On any sequence of finite decision stages whose published snapshots and retained ledgers are independently witnessed:

- Compute \(V_t\) from the published tokens.
- Compute correction capacity from the retained residuals and the institution’s own admission rules (properties 1–3 of the preceding prompt).
- The dark-age pattern is the co-occurrence of non-decreasing \(V_t\) and strictly decreasing correction capacity.

**Refutation**: any observed window in which \(V_t\) rises and correction capacity does not fall.

### Epistemic status

- **PROVED**: the three-stage construction exhibits rising production and falling correction capacity under local soundness; published records alone are insufficient to distinguish it from the improving competitor.
- **CHECKED**: the competing institution produces identical visible statistics while correction capacity improves; the single residual bit separates them.
- **ASSUMED**: that the same operational definitions can be applied to independently witnessed public ledgers of real institutions.
- **CONJECTURE**: that the pattern occurs outside the finite models.

No stronger claim is made.

---

### Prompt 1 — Repair the Composition

Your progressive-collapse construction is invalid as a sequence of transformations. The parity map does not factor through the preceding high-bit map.

Consider instead:

H = {0,1,2}

qA(h) = [h=0]

qB(h) = [h=1]

r1(h) = h

r2(h) = qA(h)

r3(h) = 0

Prove that these maps form a genuine composition chain and that recoverability of the fixed question family strictly decreases 2 → 1 → 0.

Determine minimality.

Then construct a separate increasing public-output sequence without accidentally preserving the discarded information.

### Prompt 2 — From Information Loss to Institutional Failure

Losing recoverable information does not automatically imply losing the ability to correct mistakes.

Extend the finite model with explicit institutional decisions, admissible observations, retained evidence, correction procedures, and resource limits.

Construct an institution in which locally valid decisions progressively reduce its ability to correct earlier conclusions.

Construct a competing institution with identical public records but preserved correction capacity.

Identify the smallest admissible observation distinguishing them.

Prove what you can. Mark everything else as an assumption or conjecture.

### Prompt 3 — Is the Dark-Age Condition Observable?

Suppose an institution publishes increasingly many claims while losing distinctions necessary to evaluate them.

Can an observer restricted to public reports distinguish genuine institutional learning from institutional epistemic decline?

Give necessary and sufficient conditions for distinguishability.

Separate:

1. Publicly observable information loss.
2. Privately retained correction capability.
3. Capability recoverable through further inquiry.
4. Actual correction performed.

Determine whether a finite observer-completion theorem follows.

Do not assume an external truth oracle, universal state, probability measure, or definition of intelligence.

### Answers

#### 1
**Genuine composition chain**

Carrier \(H=\{0,1,2\}\).  
Fixed question family \(\{q_A,q_B\}\) where  
\[
q_A(h)=[h=0],\qquad q_B(h)=[h=1].
\]

Maps:
\[
r_1(h)=h,\qquad
r_2(h)=q_A(h),\qquad
r_3(h)=0.
\]

**Composition.**  
\(r_2=q_A\circ r_1\) and \(r_3=c\circ r_2\) for the constant function \(c\).  
Each map is therefore a (post-)composition of the preceding map. The chain is genuine.

**Recoverability.**  
Recoverability of the family is the number of questions in \(\{q_A,q_B\}\) for which the current map admits a decoder.

- After \(r_1\): \(r_1\) is the identity, so both \(q_A\) and \(q_B\) are functions of \(r_1\). Recoverability = 2.
- After \(r_2\): \(r_2=q_A\), so \(q_A\) is recovered and \(q_B\) is not (\(r_2(1)=r_2(2)=0\) while \(q_B(1)\neq q_B(2)\)). Recoverability = 1.
- After \(r_3\): the constant map recovers neither question. Recoverability = 0.

The sequence of recoverability values is therefore \(2\to 1\to 0\).

**Minimality.**  
Three elements are necessary: two are required to separate \(q_A\) from \(q_B\), and a third is required so that the constant map can collapse a pair that \(r_2\) still distinguished. Fewer stages cannot produce a strict decrease of length 2. The example is minimal.

### Increasing public-output sequence that discards information

Publish the successive images under an independent labeling that does not retain prior distinctions:

- Stage 1: publish the triple \((r_1(0),r_1(1),r_1(2))=(0,1,2)\). Volume = 3.
- Stage 2: publish only the image of \(r_2\), written as the new token sequence \((0,0,1)\). Volume = 3 (fresh tokens).
- Stage 3: publish the constant token \(c\). Volume = 1 (or any positive number of identical fresh tokens).

Each published string is generated from the current map alone; no earlier residual is copied into the public record.  
Volume of distinct public tokens can be kept non-decreasing by emitting a fresh constant block of increasing length at stage 3, while the underlying recoverability of \(\{q_A,q_B\}\) continues to fall.  
The public sequence therefore rises (or stays positive) without preserving the discarded distinctions.

#### 2

**Extended finite model**

Carrier \(H=\{0,1,2\}\).  
Fixed earlier conclusion: the claim “\(q_A\) holds and \(q_B\) holds” issued after stage 1.  
Resource limit: at most one admissible observation may be acquired per stage.

**Institution Collapse** (locally valid decisions, progressive loss of correction capacity)

- Stage 1: retains full identity \(r_1\). Decision: publish \(r_1\). Correction capacity for the earlier conclusion: full (both questions recoverable from retained records).
- Stage 2: decision is to retain only \(r_2=q_A\) and discard the residual that separates \(q_B\). Locally sound for \(q_A\). Admissible observation budget is spent on a redundant confirmation of \(q_A\). Correction capacity falls to 1 ( \(q_B\) no longer recoverable from retained records, and the budget for a restoring observation has been exhausted).
- Stage 3: decision is to publish the constant \(r_3\). No residual remains. Correction capacity for the original conclusion is 0.

Each decision is locally sound for the query under consideration; the ability to correct the fixed earlier conclusion strictly decreases.

**Institution Preserve** (identical public records)

Publishes exactly the same tokens at each stage.  
Internally it retains the stage-1 residual (or spends its single admissible observation on a probe that restores the missing bit for \(q_B\)).  
Correction capacity for the earlier conclusion remains positive at every stage.

**Smallest distinguishing admissible observation**

One bit: the value of the residual that separates history 1 from history 2 under \(q_B\) (or any process-witness entry that records it).  
When this bit is present in the retained ledger (or supplied by the single admissible observation), Preserve can execute its correction procedure; Collapse cannot.  
Published records alone are identical, so the bit is necessary.

### Epistemic status

- **PROVED**: on the three-stage chain the successive restrictions reduce the number of recoverable questions from the retained records from 2 to 0; the public tokens can be made identical while one institution keeps a restoring residual.
- **CHECKED**: the single residual bit separates the two institutions under the stated resource limit.
- **ASSUMED**: that the institution’s correction procedure is an executable function of its retained ledger and will write an update when a restoring residual is present.
- **CONJECTURE**: that analogous progressive loss occurs in larger or non-finite settings.

No external truth oracle is used; all distinctions are internal to the retained or admissibly observable records.

#### 3

**Distinguishability under public reports only**

An observer restricted to the published report stream cannot distinguish genuine learning from epistemic decline.

### Necessary and sufficient condition

Distinguishability holds if and only if the observer is given at least one of the following, in addition to the public reports:

- the institution’s retained residual (process witness, high-bit, or dissent entry) that restores fiber constancy for the fixed question family, or  
- the result of one admissible further inquiry that the institution’s own rules permit and that supplies such a residual.

Under the observational restriction “published reports alone,” the condition fails. The public maps can be made identical (as in the repaired composition chain and the Collapse/Preserve pair) while recoverability of the fixed family moves in opposite directions. No function of the published tokens separates the two cases.

### Separation of the four properties

1. **Publicly observable information loss**  
   Detectable from the published stream when successive public maps strictly decrease the number of questions in a precommitted family that remain fiber-constant (e.g., \(2\to 1\to 0\) on \(\{q_A,q_B\}\)). This is observable.

2. **Privately retained correction capability**  
   Existence of a residual already inside the ledger that restores constancy. Invisible from public reports alone.

3. **Capability recoverable through further inquiry**  
   Existence of an admissible observation (permitted by the institution’s rules) that would restore constancy. Invisible until the inquiry is performed and its result published or retained.

4. **Actual correction performed**  
   An executable update written into a subsequently published or retained record. Observable only after the fact, and only if the update itself is made public.

Properties 2 and 3 can hold while 1 shows loss and 4 has not yet occurred; property 1 can show loss while 2–4 remain available. Public reports register only property 1 (and property 4 after publication).

### Finite observer-completion

No finite observer-completion theorem follows from public reports alone.  
Completion (restoration of fiber constancy for the fixed family) is possible precisely when a retained or admissibly obtainable residual exists; that residual is not a function of the published stream.  
The constructions establish the separation and the non-distinguishability result under the stated observational restriction; they do not yield a completion theorem for an observer limited to public reports.
``````
