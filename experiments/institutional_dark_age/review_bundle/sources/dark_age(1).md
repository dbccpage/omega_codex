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