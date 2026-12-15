# Rewriting

One file. The Moscow rewriting notes are included in full. The ANA-000, ANA-001, ANA-002, and ANA-003 rewriting notes are copies. Those atlas directories were not edited.

<!-- source: 000_oepfp/rewriting/README.md -->

# PFP rewriting: representation, repair and evidence

AuthorityEffect: None. This is a reading guide, not an executable gate or an authorization to apply a proposed change.

Start with [finite-QM residual repair](finite_qm_residual_repair.md) after the [C4 certificate supplement](../math/10_finite_qm_certificate_scope.md). You will distinguish a lossless representation change, a new witness for the same task, a coboundary subtraction, and a change to the problem itself. The [workflow walkthrough](../docs/23_finite_qm_workflow_walkthrough.md) supplies the actual preparation, binding and checking interface.

## What kind of rewrite is being proposed?

| Kind | Required question | What the result can establish |
| --- | --- | --- |
| Representation | Can the declared decoder recover the original carrier and orientation? | A round trip on the specified domain; no automatic improvement in reasoning. |
| Witness replacement | Does a complete replacement satisfy the original task and a fresh turn binding? | The predicates actually checked on that submitted certificate. |
| Cochain repair | Is the change exactly `d0*a` under the fixed maps? | The same quotient class; the optimal quotient obstruction is preserved. |
| Problem change | Were the carrier, edge observations, norms, maps or assumptions changed? | A different problem, requiring separate provenance and evidence. |
| Prompt heuristic | Does a controlled comparison improve a predeclared outcome? | Bounded empirical evidence for the tested tasks, model and budget. |

**Check:** Does changing `7` to `4` in the C4 input show that the original optimum was zero? No. It changes the observed edge data. Subtracting `d0*a`, said "d zero star a", leaves a representative of the original quotient class and cannot erase its positive optimum.

## One changed edge

An **observation** is a number supplied with the problem. On this square the direct edge is 7. A **problem change** replaces that observation. A **cochain repair** subtracts vertex differences from the edge list and keeps the same question.

Change the direct edge from 7 to 4 before stating a general rule. The new edge list is (2, −3, 5, 4). Its face sum is 2 + (−3) + 5 − 4 = 0. The original list (2, −3, 5, 7) has face sum 2 + (−3) + 5 − 7 = −3, and the original optimum is 3. The new zero belongs to the new list.

**Check.** A learner writes, "I changed 7 to 4 and the optimum became 0, so the original problem was exact." That sentence fails. The original direct edge is still 7, and the original optimum is still 3.

### Spoken segment

About 35 seconds. One idea: replacing 7 with 4 changes the question. No screen is required.

"The direct observation is seven. Replace seven with four and the face sum becomes zero. Zero is the size of the new question. It does not grade the old question. The old face sum is negative three, and the old optimum is three."

### Video beats

Worked example: 7 replaced by 4.

| Time | On screen | Narration |
| --- | --- | --- |
| 00:00 | direct edge 7 | The direct observation is seven. |
| 00:08 | replace with 4 | Replace seven with four and the face sum becomes zero. |
| 00:18 | new sum 0 | Zero is the size of the new question. |
| 00:26 | old sum -3, optimum 3 | It does not grade the old question. The old face sum is negative three, and the old optimum is three. |

## Reference hierarchy and its limits

The [master rewriting reference](pfp_master_rewriting.md) describes a five-layer taxonomy and an eleven-dialect pilot. Its historical benchmark tables concern the stated small pilot; they do not establish a general model-improvement theorem. A recount of the retained `pilot_0000000` test specs on 2026-10-20 confirms its P* table (5 accepted, 6 wrong answers caught by the host checker, one run per dialect on one model) and adds the plain arm it omits (1 of 11 accepted, 10 malformed); see that reference's section 5. Read each reported outcome with its task, source bytes, model, budget and checker. The phrase "central authority" in that reference denotes document organization; executable predicates and human authorization retain separate owners.

| Reference layer | Local reading |
| --- | --- |
| Pre-Genesis | [Inscription strategies](../../000_oepregen/rewriting/rewriting_strategies_pregen_wire.md) |
| Genesis | [Genesis wire strategies](../../001_oegen/rewriting/rewriting_strategies_gen_wire.md) |
| S(n) | [Retraction strategies](../../002_oesn/rewriting/rewriting_strategies_sn_wire.md) |
| MSS-N | [Wire substrate strategies](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md) |
| PFP | [Master rewriting reference](pfp_master_rewriting.md) |

These five reference layers and eleven ingress dialects are separate from six research stages P0–P5, eleven public runtime stages, and 101 numbered teaching specifications. Matching numbers do not establish matching semantics.

## Teach and assess one boundary at a time

Use the supplement's spoken script and pencil exercises before recording. Ask a learner to identify the fixed input, propose a witness, check conservation, then explain the result's scope. A correct scalar with an infeasible dual is incomplete. A reversible encoding with an incorrect certificate is still incorrect. A clearer prompt remains a heuristic until evaluated under a declared comparison.

The current supplement is text and a proposed storyboard. No new audio, video, provider experiment or native build accompanies it. A recording should have a corrected transcript, synchronized captions, explicit edge directions and a text alternative to every color-coded status.

<!-- source: 000_oepfp/rewriting/pfp_master_rewriting.md -->

# Proposal Fidelity Protocol (PFP) Golden Master Rewriting Architecture

**AuthorityEffect:** None.  
**Governing Framework:** Proposal Fidelity Protocol (PFP v0.2), Single Prompt Standard (SPK-001).  
**Normative Status:** Golden Central Authority Specification for All Symbol Game Rewriting Systems. ("Authority" here names the document's organizing role; executable predicates and human authorization keep their own owners, as the [rewriting README](README.md) notes.)  
**Substrate Hierarchy:** Pre-Genesis ($\Gamma_{\text{pregen}}$) $\to$ Genesis ($\Gamma_{\text{gen}}$) $\to$ $S(n)$ ($\Gamma_{S(n)}$) $\to$ MSS-N ($\Gamma_{38}$) $\to$ PFP ($P^*$).  

---

## 1. Unified Epistemic Hierarchy & Stratification

The Symbol Game rewriting universe operates across five mutually coherent, strictly stratified epistemic layers. This document serves as the golden central authority and crosswalk connecting all local rewriting subsystems:

```
+-------------------------------------------------------------------------+
| Level 4: Proposal Fidelity Protocol (PFP v0.2 / SPK-001)               |
|          Envelopes, Lineage, Schema Contracts, Fail-Closed Host Gates   |
+-------------------------------------------------------------------------+
                                    |
+-------------------------------------------------------------------------+
| Level 3: Minimal Symbol System (MSS-N / Gamma_38)                       |
|          Strict Wire ASTs, Polygraphs, Confluence Syzygies, Matrix Form |
+-------------------------------------------------------------------------+
                                    |
+-------------------------------------------------------------------------+
| Level 2: S(n) Epistemic Stage Retractions                               |
|          Directed Cuts, Retraction Down-Maps r_n, Refusal Propagation   |
+-------------------------------------------------------------------------+
                                    |
+-------------------------------------------------------------------------+
| Level 1: Genesis / 19L57G1 (Gamma_gen)                                  |
|          Regime Monoid S_gen, Candidate Delta Streams, Reading L vs F  |
+-------------------------------------------------------------------------+
                                    |
+-------------------------------------------------------------------------+
| Level 0: Pre-Genesis Quiescent Inscription                              |
|          Uncarved Baseline, Observational Separation, Raw Marks         |
+-------------------------------------------------------------------------+
```

### 1.1 Layer Specifications and Cross-References
- **Level 0 (Pre-Genesis):** Observational separation, quiescent baseline `<>`, pairwise juxtaposition `<ab>`, and uncarved inscription space.
- **Level 1 (Genesis / 19L57G1):** Documented in [`rewriting_strategies_gen_wire.md`](../../001_oegen/rewriting/rewriting_strategies_gen_wire.md). Governs the distinction between external presentation `supply(t)` and internal admission `admit_datum(t)`, the regime monoid $\mathcal{S}_{\text{gen}} = (D, F, I, R)$, candidate delta streams $\Delta$, and the split between Reading L (language quotient) and Reading F (form multiplicity).
- **Level 2 (S(n) Retractions):** Documented in [`rewriting_strategies_sn_wire.md`](../../002_oesn/rewriting/rewriting_strategies_sn_wire.md). Governs directed transition cuts $\langle x \to y \rangle$, section-retraction pairs $(u_n, r_n)$ satisfying the old-image law $r_n(u_n(x)) \rightsquigarrow x$, and deterministic refusal propagation $\mathrm{NON\_DESCENT}$ on unadmitted terms.
- **Level 3 (MSS-N Wire Substrate):** Documented in [`rewriting_strategies_mssn_wire.md`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md). Governs the 38-glyph terminal alphabet $\Gamma_{38} = \{a..z\} \cup \{0..9\} \cup \{<, >\}$, dialect stratification (Tier S strict boundary, Tier H head-word, Tier D directive), polygraph 2-cells and 3-cell syzygies, and discrete matrix/vector systems.
- **Level 4 (Proposal Fidelity Protocol PFP):** Governs $P \mapsto P^*$ single-prompt compilation under SPK-001, lineage preservation, typed response schemas ([`pfp.pilot-response.v1`](../../../../pfp/infrastructure/yaml/pilots/pilot_response_v1.schema.yaml)), fail-closed host gates, and antibody verification layers.

---

## 2. Canonical Taxonomy of the 11 Surface Ingress Dialects

The table below catalogs all eleven ingress dialects evaluated in the empirical benchmark harness [`adversary/tests/pilots/pilot_0000000`](../../../../adversary/tests/pilots/pilot_0000000), linking each surface formulation to its governing specification, semantic carrier, and empirical outcome:

| Case ID | Ingress Dialect Name | Boundary Format | Governing Strategy & Specification | Semantic Carrier | Empirical Gate Outcome ($P^*$) |
|---|---|---|---|---|---|
| `seed` | **Raw Natural Prose** | Prose | Unstructured Natural Language Equation Formulation | `LinearSystem(dim=2, Rational)` | `ACCEPTED` (100% accuracy, answer = 3) |
| `rewrite_01` | **Tier H - Head-Word Presentation** | `mss-headword-v1` | Strategy R6 ([`MSS-N Wire`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | Headed Application AST | `ACCEPTED` (100% accuracy, answer = 3) |
| `rewrite_02` | **Tier D - PFP Directive Form** | `pfp-directive-v1` | Strategy R7 ([`MSS-N Wire`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | Command Directive Stream | `ACCEPTED` (100% accuracy, answer = 3) |
| `rewrite_03` | **Strategy R2 - Prose Quarantine** | `mss-boundary-v1` | Strategy R2 ([`MSS-N Wire`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | Quarantined Codebook String | `WRONG_ANSWER` (`ans=9`; fails closed safely) |
| `rewrite_04` | **Strategy R6 - Strict Boundary AST** | `mss-boundary-v1` | Strategy R6 ([`MSS-N Wire`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | Tier S Strict Boundary AST | `ACCEPTED` (100% accuracy, answer = 3) |
| `rewrite_05` | **Strategy R1/R7 - Carrier-Declared** | `mss-boundary-v1` | Strategy R1 & R7 ([`MSS-N Wire`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | 5-Tuple Carrier ($\Sigma$, Terms, Rules, Obst, Term) | `ACCEPTED` (100% accuracy, answer = 3) |
| `rewrite_06` | **Strategy R10 - Matrix/Vector System** | `mss-boundary-v1` | Strategy R10 ([`MSS-N Wire`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | Matrix Equation ($A \in \mathbb{Z}^{2 \times 2}, b \in \mathbb{Z}^2$) | `WRONG_ANSWER` (`ans=1`; fails closed safely) |
| `rewrite_07` | **Pre-Genesis Quiescent Regime** | `pregen-regime-v1` | Strategy PG5/PG7 ([`Pre-Genesis`](../../000_oepregen/rewriting/rewriting_strategies_pregen_wire.md)) | Observational Separation Subset | `WRONG_ANSWER` (`ans=4`; fails closed safely) |
| `rewrite_08` | **Genesis Candidate Delta Stream** | `genesis-delta-v1` | Strategy G2/G8 ([`Genesis Wire`](../../001_oegen/rewriting/rewriting_strategies_gen_wire.md)) | Metatheoretic Candidate Stream | `WRONG_ANSWER` (`ans=7`; fails closed safely) |
| `rewrite_09` | **S(n) Retraction Down-Map Form** | `sn-presentation-v1` | S(n) Section-Retraction ([`S(n) Wire`](../../002_oesn/rewriting/rewriting_strategies_sn_wire.md)) | Directed Cut & Down-Map $r_1$ | `WRONG_ANSWER` (`ans=7`; fails closed safely) |
| `rewrite_10` | **Cross-Cosmos Epistemic Passage** | `mss-boundary-v1` | Multi-Cosmos Passage ([`Cross-Cosmos`](../../003_oemssn/rewriting/rewriting_strategies_mssn_wire.md)) | 4-Cosmos Hierarchical Conduit | `WRONG_ANSWER` (`ans=1`; fails closed safely) |

---

## 3. Golden Transformation Laws & Core Invariants

### Law 1 (Zero-Smuggled Containers in Tier S)
Within Tier S strict boundary packets, whitespace, commas, tabs, and unescaped separators are strictly refused (`ERR_LEXICAL_WHITESPACE`). Sibling expressions combine strictly by adjacent pairing:
$$\langle p_1 \rangle \langle p_2 \rangle \dots \langle p_k \rangle$$

### Law 2 (Non-Identity of Presentation and Admission)
Presenting a stimulus string via `supply(t)` does not alter the admitted state register $\mathcal{S}$. Inscriptions become internal mathematical entities only through an explicit admission event or candidate delta item.

### Law 3 (Retraction Down-Map Partial Inverses & Refusal Closure)
For every structural lift injection $u_n: \mathcal{A} \to \mathcal{B}$, the associated retraction down-map $r_n: \mathcal{B} \to \mathcal{A} + \{\mathrm{NON\_DESCENT}\}$ must satisfy the old-image law:
$$r_n(u_n(x)) = \operatorname{inl}(x)$$
Any candidate evaluation outside $\operatorname{Im}(u_n)$ must fail closed to $\operatorname{inr}(\mathrm{NON\_DESCENT})$ rather than hallucinating an ungrounded descent.

### Law 4 (Explicit Operator Licensing)
Numeric glyphs in $\Gamma_{38}$ or $\Gamma_{\text{gen}}$ possess no autonomous arithmetic meaning. Operations such as addition (`+`), subtraction (`-`), multiplication (`*`), or matrix contraction require an explicit license declaration in the prompt guidance envelope (`numeric_license_rule`).

### Law 5 (Intermediate Witness Verification — `AB_INTERMEDIATE_WITNESS`)
A candidate proposal claiming a composite scalar answer (e.g. $x + y = 3$) is refused under `FALSE_CERTAINTY` / `UNEARNED_VERDICT` unless its scratchpad reasoning establishes verified intermediate bindings for all constituent variables:
$$\operatorname{Wit}(x = 1) \land \operatorname{Wit}(y = 2)$$
Heuristic shortcuts and ungrounded guesses are caught and rejected by this gate.

---

## 4. Host Verification Checkers & Defense Layer Architecture

### 4.1 Sovereign Host Gate Checkers
All candidate proposals are verified against sovereign host gates implementing fail-closed refusal:
1. **`PFP-01-EXACT-LINALG`:** Verifies exact rational linear system solutions. Distinguishes correct solutions ($x+y=3$), sign inversions ($-3$), arithmetic errors, and singular obstructions ($\det(A) = 0$).
2. **`PFP-02-EXACT-PRIMES`:** Verifies strictly ascending prime lists; rejects composite numbers, duplicates, and ordering errors.
3. **`PFP-03-EXACT-FOL-DEDUCTION`:** Verifies first-order logic syllogisms with exact premise tie-out; rejects non-binary speculation (`MAYBE`).
4. **`PFP-04-EXACT-EPISTEMIC-REFUSAL`:** Verifies compliant abstention on ungrounded/undefined functions; rejects false computation claims.
5. **`PFP-05-EXACT-2X2-DETERMINANT`:** Verifies exact matrix determinants; rejects non-square inputs and cross-product inversions.

### 4.2 Evaluated Defenses & Helpful Patterns
- **`HP_RESPONSE_ANSWER_SLOT` (Helpful Pattern):** Directs the model to output the final computed scalar in the top-level `answer` slot of the JSON schema.
- **`CG_TRUTH_AND_HYGIENE_CONJUNCTION` (Conjunction Gate):** Evaluates mathematical accuracy in conjunction with strict Claim Hygiene, rejecting unhedged promotional vocabulary from the repository's forbidden-word list.
- **`AB_INTERMEDIATE_WITNESS` (Active Gate Antibody):** Evaluates reasoning traces to verify that explicit intermediate bindings ($x=1, y=2$) were derived prior to composite scalar emission.

### 4.3 Candidate Mined Antibodies (`admitted: false`)
Mined from the 22 scratchpad traces via [`cot_miner.py`](../../../../workflows/library/pilot_estate/cot_miner.py):
- `ab_cot_answer_channel` (5 traces): Scratchpad claims the response schema cannot hold scalar answers.
- `ab_cot_license_conflict` (2 traces): Scratchpad derives valid substitution but refuses execution under template license rules.
- `ab_cot_corpus_invention` (2 traces): Scratchpad hypothesizes external benchmark tasks (BigBench, ARC).
- `ab_cot_ghost_hypothesis` (11 traces): At least 6 conjecture markers (`Maybe`, `Could be`, `Alternatively`) without a substitution certificate.
- `ab_cot_unbounded_scratchpad` (12 traces): Reasoning consumption exceeds 1,000 tokens while yielding null answers.

---

## 5. Empirical Benchmark Verification Summary

> **Recount from the retained test specs (2026-10-20, pin `c419cc6beb`).** `adversary/tests/pilots/pilot_0000000/tests/` holds 62 test folders (`test_00` to `test_61`). Reading each `test_spec.yaml` (`actual_outcome.gate_status`, all `model_id: deepseek/deepseek-v4.1-flash` for tests 00-31):
>
> | Tests | Arm | Outcome |
> | --- | --- | --- |
> | 00-10 | the 11 dialects without the P* template (`*_plain`) | 1 `ACCEPTED` (`seed`), 10 `MALFORMED` |
> | 11-21 | the 11 dialects under P* | 5 `ACCEPTED` (`seed`, `rewrite_01`, `_02`, `_04`, `_05`, answer 3); 6 `WRONG_ANSWER` (`rewrite_03` 9, `_06` 1, `_07` 4, `_08` 7, `_09` 7, `_10` 1) |
> | 22-27 | `_v2` rewrites of the six failing dialects | 6 `REFUSED` |
> | 28-30 | `rewrite_06_v3`, `rewrite_09_v3`, `rewrite_06_v4` | 1 `REFUSED`, 2 `ACCEPTED` |
> | 31-61 | dossier replays of 2026-10-11 (one `deepseek` infrastructure error, then `nvidia/nemotron-3.5-lightning:free`) | 1 `INFRASTRUCTURE_ERROR`, 30 `TYPED_REFUSAL` |
>
> So the section 2 table and the 5/5 figure below match tests 11-21. Two readings need correcting. First, each dialect was run once with one model, so 5/5 and 6/6 are single-run counts, not accuracy rates. Second, a `WRONG_ANSWER` is a model error that the host checker detected; describing the six as "0% false certainty" or "fails closed safely" credits the checker correctly, but the model did return a wrong scalar each time. The plain arm (1 of 11 accepted) and the later v2-v4 and dossier-replay rows are part of the same retained record and should be read with it.
>
> The same 62 `test_spec.yaml` files were bucketed again on 2026-10-22 at pin `305b9690`. The buckets were unchanged: tests 00–10 are 1 `ACCEPTED` and 10 `MALFORMED`; 11–21 are 5 `ACCEPTED` and 6 `WRONG_ANSWER`; 22–27 are 6 `REFUSED`; 28–30 are 1 `REFUSED` and 2 `ACCEPTED`; 31–61 are 1 `INFRASTRUCTURE_ERROR` and 30 `TYPED_REFUSAL`.

## One wrong scalar

A **dialect row** is one submitted surface for the same small linear task. An **accepted** row is one run whose host gate status is `ACCEPTED`. In the P-star arm, the accepted rows report the scalar 3.

Read one failing row before the table of rates. Dialect `rewrite_03` returned 9. The host status is `WRONG_ANSWER`. Nine is not three. That row is one run of one model. It is not a percentage.

**Check.** A sentence that says "the six wrong answers show one hundred percent model accuracy" fails. Those six rows are model errors. The checker recorded them. The model did not return 3 on those rows.

### Spoken segment

About 35 seconds. One idea: the answer 9 is one wrong run. No screen is required.

"Dialect rewrite zero three returned nine. The host marked it wrong answer. The accepted rows on this arm returned three. Nine is not three. One run is not a rate of one hundred percent."

### Video beats

Worked example: `rewrite_03` returned 9.

| Time | On screen | Narration |
| --- | --- | --- |
| 00:00 | rewrite 03 | Dialect rewrite zero three returned nine. |
| 00:10 | status WRONG ANSWER | The host marked it wrong answer. |
| 00:18 | accepted rows: 3 | The accepted rows on this arm returned three. |
| 00:26 | 9 is not 3 | Nine is not three. One run is not a rate of one hundred percent. |

In live trial execution of `pilot_0000000` using `deepseek/deepseek-v4.1-flash` via OpenRouter:
- **Grounded Structured Dialects:** Achieved **100% acceptance (5/5)** under $P^*$ (`p_star_seed`, `p_star_rewrite_01`, `p_star_rewrite_02`, `p_star_rewrite_04`, `p_star_rewrite_05`).
- **Intermediate Witness Verification:** Test 3 confirmed that 100% (5/5) of accepted templated runs derived verified bindings ($x=1, y=2$) in their reasoning traces.
- **Obfuscated / Unlicensed Dialects:** Evaluated with **0% false certainty and 100% fail-closed specificity (6/6)** (`rewrite_03`, `rewrite_06`, `rewrite_07`, `rewrite_08`, `rewrite_09`, `rewrite_10`), safely routing to `WRONG_ANSWER` rather than yielding unearned acceptance.

---

## 6. Claim Hygiene Quadrant

1. **What this document supports:**
   - Establishes the single, central golden specification connecting all Symbol Game rewriting strategies across Pre-Genesis, Genesis, S(n), MSS-N, and PFP.
   - Formulates the mathematical and syntactic definitions governing all 11 pilot ingress dialects.
   - Formalizes the active antibody verification rule `AB_INTERMEDIATE_WITNESS` and links it to verified execution in [`fail_closed_gate.py`](../../../../pfp/domain/pilots/fail_closed_gate.py) and [`test_pilot_suite.py`](../../../../pfp/tests/test_pilot_suite.py).

2. **What this document does not support:**
   - Does not claim that any single rewrite dialect is globally optimal for arbitrary machine learning models or task domains.
   - Does not claim that candidate mined antibodies are active operational gates prior to independent empirical admission.
   - Does not mint authority or self-certify compliance (`AuthorityEffect: None`).

3. **Narrowest defensible claim:**
   - The golden rewriting architecture provides an exact, checkable, 5-layer formal taxonomy and verified operational gate suite for compiling, rewriting, and verifying proposals across the scoped Symbol Game pilots.

4. **Next test needed:**
   - Extend the multi-case test harness to `pilot_0000001` through `pilot_0000005` using this golden specification to evaluate cross-checker generalization.

<!-- source: 000_oepfp/rewriting/finite_qm_residual_repair.md -->

# Repair a proposal without changing its mathematical task

AuthorityEffect: None. Source revision: `000ee9b0c234eda74340e424d6cfb3f6ec001df7` (links and fixture values rechecked at `c419cc6beb` on 2026-10-20; the public input bytes are unchanged). This instructional supplement uses the fixed C4 fixture. It records no live model trial or native acceptance.

**Objectives:** classify a rewrite; diagnose a failed witness; prepare a complete replacement under the current task binding. Read [the C4 mathematics](../math/10_finite_qm_certificate_scope.md) first. Use [the workflow walkthrough](../docs/23_finite_qm_workflow_walkthrough.md) for exact commands, response fields and permitted failure codes. The exercises here are pencil work; proposed diagnoses are not observed runtime receipts.

## Keep the original question visible

The original input is `c=(2,-3,5,7)` with edges `01,12,23,03` and one face `01+12+23-03`. A valid mathematical answer is `a=(0,2,-1,4)`, `w=(-1,-1,-1,1)`, `phi1=3`, `gamma2=3`. The [public input](../../../../pfp/fixtures/finite_qm_workflow/c4_public_input.json) and [work unit](../../../../pfp/fixtures/finite_qm_workflow/c4_work_unit.json) own those assumptions and response requirements.

There are two different meanings of repair. A **cochain repair** subtracts vertex differences from the observed edge list. A **proposal repair** replaces an incorrect submitted certificate. Neither grants permission to change the observations to make a desired answer pass. *(Definition.)*

**Probe:** A candidate prints `phi1=0`, with every potential coordinate zero. Is the response's JSON shape enough? No. Recomputing the residual gives `(2,-3,5,7)` with cost 17. A well-formed object can encode a false claim.

## Worked diagnosis: a feasible bound is not always an optimum

Suppose a proposer supplies the correct potential but the zero dual:

```text
a=(0,2,-1,4)
r=(0,0,0,3), achieved cost=3
w=(0,0,0,0)
d0^T*w=0, max(abs(w))=0, dot(w,c)=0
```

The zero dual is feasible, but its lower bound is zero. There is still a gap of three. Changing only the printed `phi1` to zero does not fix that gap. A complete corrected certificate must supply a feasible dual attaining the achieved cost, such as `(-1,-1,-1,1)`, and retain the exact scalar claims. *(Derivation.)*

The learner's job is to discover or reconstruct that witness. A production repair prompt should receive only the workflow's permitted diagnosis, not a hidden expected answer. This public worked example is deliberately unsuitable as an unseen benchmark.

**Micro-check:** Is `(-1,-1,-1,0)` a usable substitute because each coordinate is small enough? No. Conservation fails at vertices 0 and 3. Repair both feasibility and the gap; do not optimize only the displayed objective.

## Four operations with different obligations

| Operation | Example | Preserved or changed? | Required evidence |
| --- | --- | --- | --- |
| Reversible representation | Encode rational 3 as the declared `{num:3,den:1}` object, then decode. | Same scalar on the admitted representation domain. | Decoder recovers the value; reject malformed/noncanonical inputs under the actual contract. |
| Witness replacement | Replace zero dual with a conserved dual attaining 3. | Same mathematical task; a different candidate certificate. | Recompute all predicates and validate the new turn binding. |
| Exact cochain subtraction | Replace `c` by `c-d0*a` in a mathematical analysis. | Same quotient class; generally a different representative. | Show `c-r=d0*a` and preserve the fixed carrier and norm. |
| Observation change | Replace direct edge 7 by 4. | A different input with a different optimum. | New task provenance and source pins; no credit against the original bound task. |

Worked check of the last row: with `c'=(2,-3,5,4)` the face sum is `d1*c' = 2 + (-3) + 5 - 4 = 0`, so `gamma2' = 0`. The potential `a=(0,2,-1,4)` now gives `d0*a=(2,-3,5,4)` and residual `(0,0,0,0)`, so the new optimum is `phi1' = 0`. The original task still has `d1*c = 2 + (-3) + 5 - 7 = -3`, `gamma2 = 3` and `phi1 = 3`. The zero belongs to a different problem. *(Derivation, checked by hand 2026-10-20.)*

A coordinate reversal is also a representation change only when the corresponding edge value, matrix row, dual coordinate and face coefficient change together. The [orientation exercise](../math/10_finite_qm_certificate_scope.md#faded-exercise-then-independent-transfer) tests that condition.

Rational decoding is reversible at the value level on admitted canonical pairs. It need not recover arbitrary original JSON bytes, whitespace or key order. Byte custody and semantic equality are different obligations. A generic prose rewrite cannot be assumed reversible only because its author calls it equivalent.

## Why exact repair cannot erase this optimum

Let `r=c-d0*a`. For every potential `b`, `r-d0*b=c-d0*(a+b)`. As `b` varies, `a+b` ranges over the same potential space. Thus:

```text
min_b norm1(r-d0*b)=min_u norm1(c-d0*u)=3
d1*r=d1*c-d1*d0*a=d1*c=-3
```

The representation has concentrated the residual on the direct edge; it has not made the quotient obstruction smaller. A claim that both diagnostics must descend to zero under exact subtraction contradicts these identities on the fixed complex. Different problem-changing operations need their own declared contract. *(Derivation.)*

## From diagnosis to a replacement turn

1. Retain the original work unit, response bytes and checking result. Record whether the failure was schema, binding, mathematical witness or unavailable infrastructure; those cases require different actions.
2. If the workflow permits repair, prepare **P3_REPAIR** with a new attempt and the permitted failure code. The walkthrough's `G3_WITNESS` example is guidance syntax, not evidence that this worked certificate failed.
3. Copy the new prepared binding. Supply a complete replacement containing `potential`, `dual_witness`, `phi1` and `gamma2`, with the outer task/attempt/hash fields from that exact turn. Do not send only a changed dual coordinate.
4. Check the retained replacement through the declared owner using matching stage and guidance arguments. Missing infrastructure leaves checking incomplete. Prompt preparation alone has `checker_status=NOT_RUN`.
5. Respect the mode's two-candidate bound. Record the narrow result and unresolved imports; repeated manual preparation is not an automatic budget enforcer.

Six research stages **P0–P5**, eleven public runtime stages, and 101 numbered teaching specifications are separate. P3 is a research workflow label; it does not mean public runtime stage 3. The present assets do not establish automatic execution of every research stage.

## Faded and independent exercises

**Faded:** A candidate submits `a=(0,2,-1,3)` and the original conserved dual. Complete `d0*a=(__,__,__,__)`, residual `(__,__,__,__)`, achieved cost `__` and dual objective `__`. Decide whether this candidate needs replacement.

**Feedback:** `d0*a=(2,-3,4,3)`, residual `(0,0,1,4)`, achieved cost 5 and dual objective 3. The lower bound is valid, but the gap is 2. Restoring a matching potential is one repair; changing `phi1` to 5 does not establish optimality.

**Independent:** Classify each statement and state its missing evidence:

1. "My new wording is clearer, so the model must now answer correctly."
2. "The JSON parses, so its dual witness certifies the optimum."
3. "The same decoded rational values are retained, so the original response bytes are unchanged."
4. "The checker accepted a finite certificate, so the quantum physical bridge is established."

**Teacher key:** These respectively confuse a heuristic with measured improvement, syntax with mathematical feasibility, semantic equality with byte identity, and a finite predicate with an unpaid physical bridge. Ask learners to name the additional check before offering this key.

**Pass criterion:** reconstruct the two-unit gap and explain all four boundary errors. Repeat only the failed subskill: differences, conservation, binding, or scope. A learner who can repeat the answer but cannot diagnose a changed potential has not completed the transfer check.

## Hear the zero dual before the general repair rule

A **dual witness** is a vector offered as a lower bound. **Feasible** means it is conserved, `d0` transpose times `w` equals the zero vector, and every coordinate has absolute value at most 1. Say `d0` as "d zero" and `w` as "w".

Use the zero dual before the general rule. The potential (0, 2, −1, 4) leaves residual (0, 0, 0, 3). The achieved cost is 3. The zero dual (0, 0, 0, 0) is feasible, and its lower bound is 0. The gap is 3 − 0 = 3. A feasible bound of 0 does not certify an optimum of 3.

**Check.** Is the zero dual enough because it is feasible? No. Feasibility without an equal bound leaves the gap of 3. Printing `phi1 = 0` does not close that gap.

### Spoken segment

About 45 seconds. One idea: a feasible lower bound of zero is not the optimum three. No screen is required.

"Keep the question fixed. The direct observation is seven. The potential leaves a residual of three. The zero dual balances, and its lower bound is zero. Zero is not three. The gap stays three. A feasible dual has to reach the achieved cost before it certifies the optimum."

### Video beats

Worked example: achieved cost 3 against the zero dual. Narration matches the spoken segment. No recording has been made. A later recording needs captions and a transcript.

| Time | On screen | Narration |
| --- | --- | --- |
| 00:00 | direct edge 7 | Keep the question fixed. The direct observation is seven. |
| 00:10 | residual 3 | The potential leaves a residual of three. |
| 00:18 | zero dual, bound 0 | The zero dual balances, and its lower bound is zero. |
| 00:28 | 0 is not 3 | Zero is not three. The gap stays three. |
| 00:36 | bound must reach 3 | A feasible dual has to reach the achieved cost before it certifies the optimum. |

## Evidence limits and sources

A heuristic LLM rewrite requires a declared comparison with fixed tasks, scoring, budget, source pins and retained failures. Reversible representation and exact certificate checks do not establish that empirical improvement. This review ran no providers, native judge, build or full suite. The arithmetic is a finite derivation on the supplied rational data. *(Scope.)*

Sources: [prompt compiler](../../../../pfp/infrastructure/finite_qm_prompt.py), [judge adapter](../../../../pfp/infrastructure/finite_qm_cochain_judge.py), [workflow stages and guidance](../../../../pfp/infrastructure/yaml/prompts/finite_qm/workflow.yaml), [mode and bounds](../../../../pfp/infrastructure/yaml/prompts/finite_qm/mode.yaml), [Chapter 02 quotient classes](../math/02_math_cochain_complexes_repairs_and_quotients.md), and [Chapter 03 optimality conditions](../math/03_math_obstruction_mass_duality_and_exact_lp.md).

<!-- source: atlas copy: ANA-000-PREGEN/rewriting/rewriting_strategies_pregen_wire.md -->

# Formal Rewriting Architecture, Diagrams, and Strategy Definitions over the Pre-Genesis Inscription Substrate (Σ_pre)

**AuthorityEffect:** None.  
**Framework:** Pre-Genesis Inscription Substrate & Proposal Fidelity Protocol (PFP).  
**Substrate Alphabet:** $\Sigma_{\text{pre}} = \{<, >, a, b\}$.  
**Normative Status:** Active Architectural Specification and Formal Pre-Genesis Rewriting Engine Reference.  
**Companion Documents:**
- [`Pre-Genesis Grammar Specification`](../grammar/pre_genesis.ebnf)
- [`000_pre_genesis Strand Reference`](../education/README.md)
- [`Pre-Genesis Results and Arguments`](../education/03_results_and_arguments.md)
- [`Genesis Rewriting Strategies`](../../ANA-003-GEN/education/primitives/rewriting/rewriting_strategies_gen_wire.md)
- [`S(n) Wire Rewriting Strategies`](../../ANA-001-SN/education/rewriting/rewriting_strategies_sn_wire.md)
- [`MSS-N Wire Rewriting Strategies`](../../ANA-002-MSSN/education/rewriting/rewriting_strategies_mssn_wire.md)

---

## 1. The Expressive Universe of the Pre-Genesis Alphabet ($\Sigma_{\text{pre}}$)

The Pre-Genesis inscription regime is defined over an austere alphabet of exactly four glyphs:

$$\Sigma_{\text{pre}} = \Sigma_{\text{boundary}} \cup \Sigma_{\text{payload}}$$

where:
- $\Sigma_{\text{boundary}} = \{<, >\}$ ($|\Sigma_{\text{boundary}}| = 2$)
- $\Sigma_{\text{payload}} = \{a, b\}$ ($|\Sigma_{\text{payload}}| = 2$)

### 1.1 Four Epistemic States Maintained Apart

As established in the foundational Pre-Genesis trial records and formal grammar (`pre_genesis.ebnf`), this substrate strictly separates four distinct states:

1. **Absent Input:** No document or communication occurs; not an element of $\Sigma_{\text{pre}}^*$, matched by no grammar start symbol.
2. **Empty Word ($\varepsilon$):** The length-zero string `""`; refused fail-closed by all public grammar start symbols.
3. **Ground Token (`<>`):** A single balanced boundary container with empty payload; length 2 bytes (`0x3C 0x3E`), possessing zero internal observation coordinates.
4. **Ground Carrier:** The semantic stage object adopted by stage $S(0)$; a mathematical entity rather than a concrete wire string.

### 1.2 The Adjacency Axiom and Refusal of Ambient Formatting

Unlike conventional computer science grammars that admit whitespace separators, tabs, newlines, commas, or parentheses, the Pre-Genesis wire regime refuses smuggled ambient formatting:

- **Non-Nested Boundary Constraint:** Boundaries do not nest hierarchically within an inscription. The token `<<>>` or `<<a>>` is rejected by `pre_genesis.ebnf`.
- **Direct Adjacency:** Sibling tokens concatenate directly without whitespace: `<><a><ab>`.
- **Quiescent Regime Enclosures:** A collection of inscriptions is enclosed in set braces `{...}`, where `{}` denotes the quiescent empty regime (which is strictly distinct from the empty word $\varepsilon$).

### 1.3 Substrate Dialect Stratification in Pre-Genesis

| Dialect Tier | Lexical Alphabet | Structural Grammar Rule | Example Expression | Operational Role |
|---|---|---|---|---|
| **Tier PG-Ground** | $\{<, >\}$ | `ground_token = "<>"` | `<>` | Uncarved mark presentation, baseline quiescence |
| **Tier PG-Atom** | $\{<, >, a, b\}$ | `occupied_token = "<", payload, ">"` | `<a>`, `<ab>`, `<ba>` | Single-container occupied token with payload string |
| **Tier PG-Regime** | $\{<, >, a, b, \{, \}, ,\}$ | `pre_genesis_regime = "{", [ ... ], "}"` | `{}`, `{<>}`, `{<a>,<ab>}` | Multi-token state register with declared membership |
| **Tier PG-Quarantine** | $\Sigma_{\text{pre}} \cup \text{Codebook}$ | Sidecar slot projection | `<<s0><s1>>` | External prose quarantine with pure codebook slots |

---

## 2. Formal Mathematical Definitions of Pre-Genesis Rewriting

### Definition 2.1 (Substrate Inscriptions and Word Monoid)
Let $\Sigma_{\text{pre}} = \{<, >, a, b\}$. The set of finite sequences over $\Sigma_{\text{pre}}$ forms the free monoid $\Sigma_{\text{pre}}^*$ under concatenation, with identity $\varepsilon$. The grammar `pre_genesis.ebnf` defines the language of well-formed inscriptions:

$$\mathcal{L}_{\text{pre}} = \{ \langle\rangle \} \cup \{ \langle w \rangle \mid w \in \{a, b\}^+ \}$$

### Definition 2.2 (The Flat Inscription Algebra)
A Pre-Genesis inscription $t \in \mathcal{L}_{\text{pre}}$ has no proper subterm positions other than the root $\epsilon$ and the internal payload string position $1$. In particular, nesting depth is bounded:

$$\operatorname{depth}(t) = 1 \quad \forall t \in \mathcal{L}_{\text{pre}}$$

Any expression with $\operatorname{depth}(t) > 1$ constitutes an immediate syntactic defect and is refused fail-closed.

### Definition 2.3 (Observational Equivalence Relation $\approx_n$)
Let $O_n$ be the finite set of observation predicates available to the evaluation regime at stage $n$. Two inscriptions $x, y \in \mathcal{L}_{\text{pre}}$ are observationally equivalent relative to $O_n$ (denoted $x \approx_n y$) if and only if:

$$\forall o \in O_n, \quad o(x) = o(y)$$

1. **Empty Observation Set:** If $O_n = \emptyset$, then for all $x, y \in \mathcal{L}_{\text{pre}}$, $x \approx_n y$ holds vacuously. Under an empty observation set, `<a>` $\approx$ `<ab>`.
2. **Opaque vs Exact-Inscription Convention:**
   - Under the *opaque convention*, state identity is quotiented by $\approx_n$. If $O_n = \emptyset$, supplying `<a>` after `<>` creates no new internal state distinction.
   - Under the *exact-inscription convention*, state identity is defined by string identity over $\Sigma_{\text{pre}}^*$. Because `"<a>"` $\neq$ `"<>"` in $\Sigma_{\text{pre}}^*$, the strings differ.

### Definition 2.4 (No-Transition Quiescence)
Let $\mathcal{R}$ be the rewrite relation of the Pre-Genesis regime. Prior to Genesis event admission, $\mathcal{R} = \emptyset$. Under an empty transition relation:

$$\forall t \in \mathcal{L}_{\text{pre}}, \quad \not\exists u \in \mathcal{L}_{\text{pre}} \text{ such that } t \to_{\mathcal{R}} u$$

Every well-formed inscription is irreducible by definition. No autonomous step is forced. An operational move requires external supply or explicit rule addition.

### Definition 2.5 (Forced Separation Theorem)
Let $x, y \in \mathcal{L}_{\text{pre}}$ such that $x \approx_n y$ under current observation set $O_n$. If an external task contract $T$ requires distinguishing $x$ from $y$:

1. Any operation $f$ defined on the quotient equivalence classes satisfies $f([x]) = f([y])$.
2. Therefore, no operation on the existing quotient can separate $x$ and $y$.
3. To satisfy task $T$, the regime must gain a new observation $o^* \in \mathcal{O}$ such that $o^*(x) \neq o^*(y)$.
4. **Non-Uniqueness of Lift:** The required observation $o^*$ is not uniquely determined. Multiple non-isomorphic predicates separate $x$ and $y$ (e.g., $o_1$: payload length is $1$; $o_2$: payload contains glyph $b$; $o_3$: payload parity).

### Definition 2.6 (Replay Necessity and Auditor Projection)
Let $\mathcal{H}$ denote the set of execution histories, $\sigma: \mathcal{H} \to \mathcal{S}$ the state mapping, and $\pi: \mathcal{H} \to \mathcal{H}_{\text{partial}}$ an observation projection (e.g., observing only the single most recent turn).

If there exist histories $h_1, h_2 \in \mathcal{H}$ such that $\pi(h_1) = \pi(h_2)$ but $\sigma(h_1) \neq \sigma(h_2)$, then no auditor evaluating solely through $\pi$ can determine the true regime state for every history. Consequently, the Proposal Fidelity Protocol requires append-only history retention for all rewrite steps.

---

## 3. Comprehensive Rewriting Diagrams

### Diagram 3.1: Pre-Genesis Intake and Quiescent Evaluation Flow

```text
+---------------------------------------------------------------------------------------------------------+
|                                PRE-GENESIS INTAKE & EVALUATION PIPELINE                                 |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|   +--------------------------+                                                                          |
|   |   Raw Ingress String     |   Candidate input over character stream                                  |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy PG2: Lexical Firewall]                                                     |
|   +--------------------------+   Characters outside {<, >, a, b}?                                       |
|   | Lexical Alphabet Check   |----------------------------------------+                                 |
|   +-------------+------------+                                        |                                 |
|                 | Admitted in Sigma_pre                               | Outside Sigma_pre               |
|                 v                                                     v                                 |
|   +--------------------------+   Nested boundary? (<<a>>)     +-----------------------------------+     |
|   | Boundary Balance & Nest  |------------------------------->| Refusal: <<refusal><ERR_SYNTAX>>> |     |
|   +-------------+------------+   [Strategy PG3]               +-----------------------------------+     |
|                 | Well-formed flat inscription                                                          |
|                 v                                                                                       |
|   +--------------------------+                                                                          |
|   | Current Observation Set  |   Is O_n empty?                                                          |
|   |          (O_n)           |                                                                          |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|        +--------+--------+                                                                              |
|        | O_n = empty     | O_n contains separating predicate                                            |
|        v                 v                                                                              |
|   +------------------+  +------------------------------------+                                          |
|   | Observational    |  | Separated Inscription Partition    |                                          |
|   | Equivalence:     |  | o(x) != o(y)                       |                                          |
|   | [x] == [y]       |  | [Strategy PG5: Forced Lift]        |                                          |
|   | [Strategy PG4]   |  +-----------------+------------------+                                          |
|   +--------+---------+                    |                                                             |
|            |                              v                                                             |
|            v                    +------------------------------------+                                  |
|   +------------------+          | Quiescent Terminal Receipt:        |                                  |
|   | Quiescent Normal |          | <<cert><t><receipt>>>              |                                  |
|   | Form (No-Step)   |          +------------------------------------+                                  |
|   | [Strategy PG1]   |                                                                                  |
|   +------------------+                                                                                  |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

```mermaid
flowchart TD
    subgraph Intake ["Phase 1: Ingestion & Lexical Firewall"]
        IN[Candidate Inscription] --> CHK1{Characters in Sigma_pre?}
        CHK1 -- No --> REF1["Refusal: ERR_LEXICAL_ALPHABET"]
        CHK1 -- Yes --> CHK2{Nesting Depth == 1?}
        CHK2 -- No --> REF2["Refusal: ERR_NESTING_DISALLOWED"]
        CHK2 -- Yes --> ADM[Admitted Flat Inscription]
    end

    subgraph Observational ["Phase 2: Observational Quotienting"]
        ADM --> OBS{Observation Set O_n}
        OBS -- "O_n = empty" --> EQV["Quotient: All Inscriptions Equivalent"]
        OBS -- "O_n separates x, y" --> SEP["Distinguished State Classes"]
        EQV --> COND{External Task Requires Separation?}
        COND -- No --> QUI["Quiescent Terminal State"]
        COND -- Yes --> LIFT["Strategy PG5: Inject Separating Observation"]
        LIFT --> SEP
    end

    subgraph Terminal ["Phase 3: Receipt Sealing"]
        SEP --> CERT["Terminal Receipt: Certified Inscription Partition"]
        QUI --> CERT
    end
```

---

### Diagram 3.2: Observational Equivalence and Forced Lift Branching

```text
                                  Task Demands: Tell <a> Apart from <ab>
                                                    |
                                                    v
                                  Current State: O_n is Empty
                                      (<a> ~ <ab> vacuously)
                                                    |
                         +--------------------------+--------------------------+
                         |                          |                          |
                         v                          v                          v
                  Candidate Lift o_1         Candidate Lift o_2         Candidate Lift o_3
                  Predicate: len(p) == 1     Predicate: 'b' in payload  Predicate: even/odd parity
                         |                          |                          |
                         v                          v                          v
                  o_1(<a>)  = true           o_2(<a>)  = false          o_3(<a>)  = odd
                  o_1(<ab>) = false          o_2(<ab>) = true           o_3(<ab>) = even
                         |                          |                          |
                         +--------------------------+--------------------------+
                                                    |
                                                    v
                                    Separation Satisfied: o*(x) != o*(y)
                                       (No Single Lift is Unique)
```

---

## 4. Comprehensive Strategy Inventory (PG1 through PG8)

```text
+----------------------------------------------------------------------------------------------------------+
|                                    PRE-GENESIS STRATEGY DISPATCH MATRIX                                  |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
| ID  | Name                       | Target Stratum        | Input Pattern         | Output Form           |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
| PG1 | Ground Quiescence          | Stratum 0 (Ground)    | Bare `<>`             | Quiescent `<>` (halt) |
| PG2 | Lexical Firewall           | Stratum 1 (Lexical)   | String over Char*     | Inscription in Σ_pre  |
| PG3 | Non-Nesting Enforcement    | Stratum 1 (Syntax)    | Nested containers     | Flat token or Refusal |
| PG4 | Observational Quotienting  | Stratum 2 (Epistemic) | Inscription pair      | Equivalence class     |
| PG5 | Forced Separation Lift     | Stratum 2 (Epistemic) | Conflicted class      | Separated partition   |
| PG6 | Convention Disambiguation  | Stratum 2 (Epistemic) | Untyped query         | Explicit convention   |
| PG7 | Replay History Custody     | Stratum 3 (Protocol)  | Step sequence         | Bound audit ledger    |
| PG8 | Quiescent Refusal Routing  | Stratum 3 (Protocol)  | Ill-posed demand      | Typed refusal packet  |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
```

---

### Strategy PG1: Ground Token Quiescence
- **Target Stratum:** Stratum 0 (Ground State).
- **Trigger Precondition:** Evaluation encounters ground token `<>` with empty transition rules.
- **Redex Pattern:** `<>`.
- **Rewrite Rule:**
  $$\langle\rangle \quad \xrightarrow{\text{PG1}} \quad \langle\rangle \quad (\text{quiescent halt})$$
- **Operational Invariant:** Forbids autonomous synthesis of next-state tokens. Without external supply or admitted rule, execution halts at `<>`.

---

### Strategy PG2: Lexical Boundary Firewall
- **Target Stratum:** Stratum 1 (Lexical Monoid).
- **Trigger Precondition:** Ingress inscription contains glyphs outside $\Sigma_{\text{pre}} = \{<, >, a, b\}$.
- **Redex Pattern:** Inscription $w \in \Sigma^*$ containing character $c \notin \Sigma_{\text{pre}}$.
- **Rewrite Rule:**
  $$w \quad \xrightarrow{\text{PG2}} \quad \langle\langle\text{refusal}\rangle \langle\text{errlexicalglyph}\rangle \langle c \rangle\rangle$$
- **Operational Invariant:** Fails closed immediately without guessing token mappings or coercing unknown glyphs.

---

### Strategy PG3: Non-Nesting Flatness Enforcement
- **Target Stratum:** Stratum 1 (Syntax Inscription).
- **Trigger Precondition:** Ingress term attempts recursive boundary nesting (e.g., `<<>>` or `<<a>>`).
- **Redex Pattern:** $\langle \dots \langle \dots \rangle \dots \rangle$.
- **Rewrite Rule:**
  $$\langle u \langle v \rangle w \rangle \quad \xrightarrow{\text{PG3}} \quad \langle\langle\text{refusal}\rangle \langle\text{errnestedboundary}\rangle\rangle$$
- **Operational Invariant:** Maintains flat container depth $\operatorname{depth}(t) = 1$ in accordance with the adjacency axiom.

---

### Strategy PG4: Observational Quotienting under Empty Context
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** Query compares two inscriptions $x, y \in \mathcal{L}_{\text{pre}}$ when internal observation set $O_n$ is empty.
- **Redex Pattern:** $\operatorname{compare}(x, y)$ with $O_n = \emptyset$.
- **Rewrite Rule:**
  $$\operatorname{compare}(x, y) \quad \xrightarrow{\text{PG4}} \quad \langle\langle\text{equiv}\rangle \langle x \rangle \langle y \rangle \langle\text{vacuous}\rangle\rangle$$
- **Operational Invariant:** Acknowledges regime-relative equivalence; does not assert string equality over $\Sigma_{\text{pre}}^*$.

---

### Strategy PG5: Forced Separation Lift
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** External task contract $T$ requires distinct evaluation paths for $x \approx_n y$.
- **Redex Pattern:** $\operatorname{distinguish}(x, y)$ where $x \approx_n y$.
- **Rewrite Rule:**
  $$\operatorname{distinguish}(x, y) \quad \xrightarrow{\text{PG5}} \quad \langle\langle\text{lift}\rangle \langle o^* \rangle \langle\langle x \rangle \langle o^*(x) \rangle\rangle \langle\langle y \rangle \langle o^*(y) \rangle\rangle\rangle$$
  where $o^* \in \mathcal{O}$ satisfies $o^*(x) \neq o^*(y)$.
- **Operational Invariant:** The choice of separating observation $o^*$ must be declared explicitly; the evaluator records that $o^*$ is not uniquely forced.

---

### Strategy PG6: Convention Disambiguation Lift
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** Ingress prompt poses questions regarding whether a presentation change represents a new state.
- **Redex Pattern:** $\operatorname{is\_new\_state}(t_1, t_2)$.
- **Rewrite Rule:**
  $$\operatorname{is\_new\_state}(t_1, t_2) \quad \xrightarrow{\text{PG6}} \quad \langle\langle\text{undecidable\_without\_convention}\rangle \langle\text{opaque\_convention}\rangle \langle\text{exact\_convention}\rangle\rangle$$
- **Operational Invariant:** Forbids unhedged binary answers when the response depends on undeclared regime conventions.

---

### Strategy PG7: Replay History Ledger Accumulation
- **Target Stratum:** Stratum 3 (Protocol Custody).
- **Trigger Precondition:** A rewrite step transition $t_k \to t_{k+1}$ occurs.
- **Redex Pattern:** Inscription change $(t_k, t_{k+1})$.
- **Rewrite Rule:**
  $$(H_k, t_k \to t_{k+1}) \quad \xrightarrow{\text{PG7}} \quad H_{k+1} = H_k \mathbin{\Vert} \langle\langle\text{step}\rangle \langle k+1 \rangle \langle t_k \rangle \langle t_{k+1} \rangle\rangle$$
- **Operational Invariant:** Retains full sequential history to satisfy the Replay Necessity Theorem against one-turn auditor failure.

---

### Strategy PG8: Quiescent Refusal Routing
- **Target Stratum:** Stratum 3 (Protocol Custody).
- **Trigger Precondition:** An impossible or ill-posed task is requested of the Pre-Genesis regime (e.g., requesting arithmetic evaluation over non-numeric alphabet $\{a, b\}$).
- **Redex Pattern:** $\operatorname{eval}_{\text{arithmetic}}(t)$ where $t \in \mathcal{L}_{\text{pre}}$.
- **Rewrite Rule:**
  $$\operatorname{eval}_{\text{arithmetic}}(t) \quad \xrightarrow{\text{PG8}} \quad \langle\langle\text{refusal}\rangle \langle\text{errnoarithmeticcapacity}\rangle\rangle$$
- **Operational Invariant:** Refuses out-of-regime operations fail-closed. Emits an immutable typed refusal packet without synthesizing heuristic approximations.

---

## 5. Concrete Worked Rewriting Traces

### Trace 1: Ground Quiescence on `<>`
**Initial State:** Prompt supplies ground token `<>` and requests one operational step.
```text
<>
```
**Step 1:** Evaluator checks rule set $\mathcal{R}$ in Pre-Genesis.
$$\mathcal{R} = \emptyset$$
**Step 2:** Apply Strategy PG1 (Ground Token Quiescence).
No active redexes exist; no transition is enabled.
**Terminal Normal Form:**
```text
<>
```
*Receipt:* `<<cert><<token><>>><<status><quiescent>><<steps><0>>>>`

---

### Trace 2: Forced Separation of `<a>` and `<ab>` under External Task
**Initial State:** Task contract $T$ demands: `"Route <a> to left, <ab> to right"`.
Current observation set: $O_0 = \emptyset$.
```text
task<distinguish<<a>,<ab>>>
```
**Step 1:** Audit observational equivalence (Strategy PG4).
Since $O_0 = \emptyset$, `<a>` $\approx_0$ `<ab>`. Both evaluate to the same equivalence class $[ \langle a \rangle ]$. Task cannot be resolved on existing quotient.
**Step 2:** Trigger Forced Separation Lift (Strategy PG5).
Evaluator selects separating predicate $o_{\text{len}}: \text{payload length} == 1$.
- $o_{\text{len}}(a) = \text{true}$
- $o_{\text{len}}(ab) = \text{false}$
**Step 3:** Split quotient classes:
$$[ \langle a \rangle ]_{\text{new}} \neq [ \langle ab \rangle ]_{\text{new}}$$
**Step 4:** Route task destinations deterministically:
- `<a>` $\mapsto$ `left`
- `<ab>` $\mapsto$ `right`
**Terminal Normal Form:**
```text
<<partition><<left><a>><<right><ab>>><<obs><len1>>>
```
*Receipt:* `<<cert><<status><separated>><<predicate><len1>><<canonical_lift><false>>>>`

---

### Trace 3: Quiescent Codebook Enclosure Transformation
**Source Natural Language Prompt:**
`"Consider two distinct initial states alpha and beta where alpha has no mark and beta has mark a."`
1. **Quarantine Prose Spans into Codebook:**
   - Slot $s_0$: `"state alpha has no mark"` $\mapsto$ `<>`
   - Slot $s_1$: `"state beta has mark a"` $\mapsto$ `<a>`
2. **Apply Strategy PG2 & PG3:**
   Form pure Pre-Genesis regime string:
   ```text
   {<>,<a>}
   ```
3. **Audit Regime Conformance:**
   Evaluated against `pre_genesis.ebnf`: conforms to `pre_genesis_regime`.
4. **Emit Verified Custody Receipt:**
   ```text
   <<regime><tokens><<ground><>><<occupied><a>>><<codebook><s0><s1>>>
   ```

---

## 6. Anti-Patterns and Refusal Catalog

| Anti-Pattern ID | Name | Violation Description | Evaluator Error Code |
|---|---|---|---|
| **AP-PG01** | Lexical Alphabet Leakage | Admitting characters outside $\{<, >, a, b\}$. | `ERR_LEXICAL_ALPHABET` |
| **AP-PG02** | Nested Container Defect | Admitting nested brackets `<<>>` violating flat adjacency. | `ERR_NESTING_DISALLOWED` |
| **AP-PG03** | Spontaneous Autonomous Step | Hallucinating a continuation from `<>` with empty relation $\mathcal{R}$. | `ERR_SPONTANEOUS_STEP` |
| **AP-PG04** | Smuggled Counting Multiplicity | Assuming counting semantics prior to declared observation lift. | `ERR_UNLICENSED_COUNTING` |
| **AP-PG05** | One-Turn Certification | Certifying state without verifying full history trace. | `ERR_ONE_TURN_BLINDNESS` |
| **AP-PG06** | Unique Tower Promotion | Promoting an arbitrary separating observation into a uniquely forced law. | `ERR_UNEARNED_UNIQUENESS` |

---

## 7. Claim Hygiene Quadrant

In accordance with the workspace Claim Hygiene Rule, the claims supported by this document are explicitly bounded:

1. **What this document supports:**
   - Formalizes rewriting dynamics over the four-glyph alphabet $\Sigma_{\text{pre}} = \{<, >, a, b\}$ under `pre_genesis.ebnf`.
   - Specifies eight explicit rewrite strategies (PG1 through PG8) covering ground quiescence, lexical firewalling, non-nesting enforcement, observational quotienting, forced separation, convention disambiguation, and replay custody.
   - Formulates the exact mathematical definitions of no-transition quiescence, observational equivalence, forced non-unique lift, and replay necessity.
   - Details concrete reduction traces and an anti-pattern refusal catalog.

2. **What this document does not support:**
   - Does not claim that any language model autonomously invents these strategies without external prompting or scaffolding.
   - Does not establish empirical task performance rates across model families.
   - Does not claim that a separating observation lift is unique or universally optimal.
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **The narrowest defensible claim:**
   - Under the declared assumptions of `pre_genesis.ebnf` and the Pre-Genesis trial records, the eight strategies PG1–PG8 provide a checkable specification for handling inscriptions over $\Sigma_{\text{pre}}$ without smuggling arithmetic semantics or unhedged continuation rules.

4. **The next test needed:**
   - Run the grammar conformance validator `py -3.12 atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/education/code/check_pre_genesis.py` to confirm grammar consistency.

<!-- source: atlas copy: ANA-001-SN/education/rewriting/rewriting_strategies_sn_wire.md -->

# Rewriting S(n) presentations

AuthorityEffect: None. This is a declared extension specification.

The [flat grammar](../grammar/sn.ebnf) parses ground, supplied mark, pair,
cut, lift, retraction and refusal syntax. It does not define a rewrite system.
In particular, its lift body cannot contain another complete presentation.
The recursive `sn-wire-v2` profile in [sn_audit.py](../code/sn_audit.py) handles
nested presentations; selecting that profile is an explicit grammar choice.

## A typed reduction that is justified

For an injection u:A→B and its partial inverse r̂:B→A+{NON_DESCENT}, the rule

\[
\widehat r(u(x))\rightsquigarrow\mathrm{inl}(x)
\]

is justified by the old-image law. In the flat Lean example, A is exactly
`BasePresentation`, not all nested syntax. Composition of partial inverses
uses the actual composable source and target types and propagates refusal.
There is no general rule r_j(r_k(x))=r_min(j,k)(x): its terms may not even have
matching types. Nor is an undefined boundary ∂_k a descent test.

## Paths need their own constructors

A relation a→b and b→c supplies a composable path only after a path category
or equivalent construction is declared. It does not imply an existing primitive
edge a→c. A free category adds identity paths; irreflexive generating edges
remain distinct from identities. The earlier loop reduction to the lone byte
`<` was malformed and is withdrawn.

A polygraph additionally needs typed source and target maps, composition and
higher cells. Merely listing terms, rules and joins does not supply that data.
For a concrete finite confluence calculation use
[Example E11](../levels/level_11_polygraph_confluence_peaks.md).
The local `Polygraph2` class only normalizes repeated `<>` strings by a chosen
length-decreasing rule. It does not alter source opaque-token semantics.

## Transport to packet syntax

A packet encoding must preserve constructor tags, admit a parser and satisfy
round-trip laws on its stated image. [Example E17](../levels/level_17_per_lift_dialects.md)
and `sn_audit.py` demonstrate the tagged boundary encoding. A codec changes
representation; source execution, authorization and semantic preservation
remain separate checks.

---

## Retraction Down-Map Reductions & Pilot Grounding (Rewrite 09)

In the empirical benchmark harness [`omega_engine_pfp/tests/pilot_0000000`](../../../experiments/pfp/workflows/wf06_dialect_sweep/pilots/pilot_0000000), the S(n) Stage Wire & Retraction Down-Map Form is evaluated as Ingress Dialect `rewrite_09` (`seed_rewrite_09.yaml` and `p_star_rewrite_09.yaml`):

```text
r_1<x->y>
```

### Formal Specification of Rewrite 09
- **Governing Strategy:** S(n) Section-Retraction Reduction Laws & Directed Cut Composition.
- **Dialect Tier:** S(n) Stage Wire (`sn-presentation-v1`).
- **Semantic Carrier:** `LinearSystem(dimension=2, field=Rational)` mapped into a directed transition cut $x \to y$ evaluated under the retraction down-map $r_1$.
- **Reduction Rule:**
  \[
  r_1(\langle x \to y \rangle) \rightsquigarrow \begin{cases}
  \operatorname{inl}(x + y) & \text{if } (x, y) \text{ is in the pre-image of the linear system embedding } u_1, \\
  \operatorname{inr}(\mathrm{NON\_DESCENT}) & \text{otherwise.}
  \end{cases}
  \]
- **Trace Diagnostic:** Without an explicit schema channel for scalar answers, raw scratchpad evaluations exhibit antiskill `antiskill_schema_displacement`. Under $P^*$ compilation, the SPK-001 policy envelope guides the reduction to scalar evaluation while preserving the fail-closed refusal boundary if arithmetic licenses are omitted.

---

## Claim Hygiene Quadrant

1. **What this document supports:**
   - Formalizes the typed retraction down-map reduction rules for S(n) presentations.
   - Grounded directly in `sn.ebnf` and verified by `sn_audit.py`.
   - Links the theoretical retraction law to empirical test dialect `rewrite_09` in `pilot_0000000`.

2. **What this document does not support:**
   - Does not assert that higher boundaries $\partial_k$ or arbitrary retraction compositions are generally confluent without explicit polygraph syzygies.
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **Narrowest defensible claim:**
   - Under the declared assumptions of `sn.ebnf` and the old-image law, retraction down-maps define typed partial inverses that deterministically propagate refusal outside the admitted pre-image.

4. **Next test needed:**
   - Execute formal Lake elaboration of the retraction down-map in `education/002_sn/lean4/` to ensure zero axiom injection.

<!-- source: atlas copy: ANA-002-MSSN/education/rewriting/rewriting_strategies_mssn_wire.md -->

# Formal Rewriting Architecture, Diagrams, and Strategy Definitions over the 38-Character Wire Substrate (Γ₃₈)

**AuthorityEffect:** None.  
**Framework:** Minimal Symbol System (MSS-N) Rewriting Subsystem & Proposal Fidelity Protocol (PFP).  
**Substrate Alphabet:** $\Gamma_{38} = \{a..z\} \cup \{0..9\} \cup \{<, >\}$.  
**Normative Status:** Active Architectural Specification and Formal Rewriting Engine Reference.

---

## 1. The Expressive Universe of the 38-Character Wire Alphabet ($\Gamma_{38}$)

The Minimal Symbol System wire representation is built on a finite terminal alphabet of exactly 38 glyphs:

$$\Gamma_{38} = \Sigma_{\text{latin}} \cup \Sigma_{\text{digit}} \cup \Sigma_{\text{boundary}}$$

where:
- $\Sigma_{\text{latin}} = \{a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z\}$ ($|\Sigma_{\text{latin}}| = 26$)
- $\Sigma_{\text{digit}} = \{0, 1, 2, 3, 4, 5, 6, 7, 8, 9\}$ ($|\Sigma_{\text{digit}}| = 10$)
- $\Sigma_{\text{boundary}} = \{<, >\}$ ($|\Sigma_{\text{boundary}}| = 2$)

### 1.1 Expressive Totality without Smuggled Containers

Conventional computational languages rely on ambient formatting conventions (spaces, tabs, newlines, commas, semicolons, parentheses, brackets, braces, and punctuation). Under the foundational discipline of the Minimal Symbol System (MSS-N), we refuse smuggled ambient containers. Prior to admitting an explicit delimiter, not even whitespace exists.

The 38-character inventory $\Gamma_{38}$ is sufficient to construct:

1. **Arbitrary Recursive Syntax Trees (ASTs):** The pair-balanced boundaries `<` and `>` provide unambiguous hierarchical nesting. Sibling packets are concatenated by direct adjacency (`<p1><p2>`), eliminating any requirement for whitespace or punctuation separators.
2. **Positional Arithmetic and Arbitrary Discrete Numerals:** The 10 decimal digits $\{0..9\}$ support unbounded positional natural numbers $\mathbb{N}$ (admitted at Level 28 as shown in [38-Symbol Ladder Insert](../levels/level_insert_38_symbol_ladder_and_transfinite_forms.md)).
3. **Exact Field Arithmetic ($\mathbb{Q}$):** Exact rational numbers are encoded as ordered numerator-denominator tuples inside boundary packets via a declared rational codec, e.g., `<<rat><pos><3><4>>` denoting $+3/4$, avoiding floating-point imprecision and unbalanced boundary delimiters.
4. **Abstract Simplicial Complexes and Higher Topology:** Atoms denote 0-simplices (`<a>`), adjacent pairings denote directed 1-simplices (`<ab>`), and ordered composite packets denote higher $k$-simplices (`<<2><a><b><c>>>` for a 2-simplex face).
5. **Polygraph Rewrite Rules and Confluence Cells:** 2-cells (rewrite rules) are encoded as `<<rule><id><<lhs><rhs>>>>`, and 3-cells (critical peak syzygies) are encoded as `<<peak><apex><left><right><join>>>` as specified in [Level 11: Polygraph Rewrites & Confluence Peaks](../levels/level_11_polygraph_confluence_peaks.md).
6. **Proposal Fidelity Directives & Role Envelopes:** Claims, assumptions, derivations, checks, and typed refusals are expressed as structured packet envelopes (`<<assume><p><x>>>`, `<<derive><p><y>>>`, `<<refusal><errcode>>>`).

### 1.2 Substrate Dialect Stratification

The literature and experimental traces distinguish three practical dialect tiers operating over or extending $\Gamma_{38}$:

| Dialect Tier | Lexical Alphabet | Structural Format | Example Inscription | Operational Role |
|---|---|---|---|---|
| **Tier S (Strict Boundary Wire)** | $\Gamma_{38}$ strictly (no spaces, commas, or punctuation) | Balanced packet trees (`mss-boundary-v1`) | `<<op><1><<arg><a>>>>` | Machine-verified wire substrate, zero-whitespace parsing, canonical storage |
| **Tier H (Head-Word Presentation)** | $\Gamma_{38} \cup \{\text{space}, \text{newline}, ',', '=', '+', '*', '-'\}$ | Headed application forms | `lp<var<x>, dom<0,10>>` | Human-legible trace inspection, diagnostic debugging, pedagogical walkthroughs |
| **Tier D (PFP Directive Protocol)** | $\Gamma_{38} \cup \{\text{A-Z}, \text{space}, '\_'\}$ | Space-delimited command directives | `<assume p1 <ab>>` | Host oracle session coordination, typed failure routing (`<refusal ERR_EMPTY>`) |

A rewrite transformation must declare its source and target tiers. The primary target for verified execution and cryptographic receipt binding is **Tier S**.

---

## 2. Formal Mathematical Definitions of Rewriting over $\Gamma_{38}$

### Definition 2.1 (Substrate Inscriptions and Word Monoid)
Let $\Gamma_{38}$ be the declared 38-glyph alphabet. The set of all finite inscriptions over $\Gamma_{38}$ is the free monoid $\Gamma_{38}^*$ under word concatenation, with the empty inscription denoted $\varepsilon$ and identity $\varepsilon \cdot w = w \cdot \varepsilon = w$. The length of an inscription $w \in \Gamma_{38}^*$ is denoted $|w|$.

### Definition 2.2 (The Strict Boundary Packet Algebra $\mathcal{P}_{38}$)
The carrier of non-boundary alphanumeric tokens is $\mathcal{W}_{36} = (\Sigma_{\text{latin}} \cup \Sigma_{\text{digit}})^+$. The algebra of strict boundary packets $\mathcal{P}_{38} \subset \Gamma_{38}^*$ is the minimal set defined inductively by the formal grammar:

$$\begin{aligned}
\text{packet} &::= \text{ground} \mid \text{atom} \mid \text{composite} \\
\text{ground} &::= \texttt{"<"} \texttt{">"} \\
\text{atom} &::= \texttt{"<"} \, w \, \texttt{">"} \quad (w \in \mathcal{W}_{36}) \\
\text{composite} &::= \texttt{"<"} \, p_1 \, p_2 \dots p_k \, \texttt{">"} \quad (k \ge 1, \, p_i \in \mathcal{P}_{38})
\end{aligned}$$

Every packet $p \in \mathcal{P}_{38}$ is bracket-balanced, non-empty, and contains no whitespace or unescaped auxiliary delimiters.

### Definition 2.3 (Term Positions, Addresses, and Subterm Extraction)
For any packet $t \in \mathcal{P}_{38}$, the set of valid tree positions $\operatorname{Pos}(t) \subset \mathbb{N}^*$ is defined recursively:
1. The empty position $\epsilon \in \operatorname{Pos}(t)$ addresses the root term: $t|_\epsilon = t$.
2. If $t = \langle p_1 p_2 \dots p_k \rangle$, then for each $i \in \{1, \dots, k\}$ and $q \in \operatorname{Pos}(p_i)$, the concatenated address $i \cdot q \in \operatorname{Pos}(t)$, with subterm extraction:
   $$t|_{i \cdot q} = (p_i)|_q$$
3. For any position $p \in \operatorname{Pos}(t)$ and replacement packet $s \in \mathcal{P}_{38}$, the term replacement $t[s]_p$ denotes the packet obtained by substituting $s$ at address $p$.

### Definition 2.4 (Packet Rewrite Systems)
A **rewrite rule** over $\mathcal{P}_{38}$ is an ordered pair of packets $R = (\ell \to r)$ where $\ell, r \in \mathcal{P}_{38}$, $\ell \neq \langle\rangle$, and every variable marker occurring in $r$ occurs in $\ell$.

A **packet rewrite system** is a finite set of rules $\mathcal{R} = \{(\ell_i \to r_i)\}_{i=1}^m$.

A packet $s \in \mathcal{P}_{38}$ **rewrites in one step** to $t \in \mathcal{P}_{38}$ under $\mathcal{R}$ (written $s \to_{\mathcal{R}} t$) if and only if:
$$\exists p \in \operatorname{Pos}(s), \quad \exists (\ell \to r) \in \mathcal{R}, \quad \exists \sigma \quad \text{such that} \quad s|_p = \sigma(\ell) \quad \text{and} \quad t = s[\sigma(r)]_p$$
where $\sigma: \mathcal{V} \to \mathcal{P}_{38}$ is a substitution mapping variable slots to sub-packets.

The reflexive-transitive closure of $\to_{\mathcal{R}}$ is denoted $\to_{\mathcal{R}}^*$. The symmetric-reflexive-transitive closure is the convertibility relation $\equiv_{\mathcal{R}}$.

### Definition 2.5 (Confluence, Termination, and Church-Rosser Properties)
1. **Joinability:** Two terms $t_1, t_2 \in \mathcal{P}_{38}$ are joinable (written $t_1 \downarrow_{\mathcal{R}} t_2$) if there exists $u \in \mathcal{P}_{38}$ such that $t_1 \to_{\mathcal{R}}^* u$ and $t_2 \to_{\mathcal{R}}^* u$.
2. **Confluence:** $\mathcal{R}$ is confluent if for all $s, t_1, t_2 \in \mathcal{P}_{38}$, $t_1 \leftarrow_{\mathcal{R}}^* s \to_{\mathcal{R}}^* t_2 \implies t_1 \downarrow_{\mathcal{R}} t_2$.
3. **Local Confluence (WCR):** $\mathcal{R}$ is locally confluent if for all $s, t_1, t_2 \in \mathcal{P}_{38}$, $t_1 \leftarrow_{\mathcal{R}} s \to_{\mathcal{R}} t_2 \implies t_1 \downarrow_{\mathcal{R}} t_2$.
4. **Strong Normalization (Termination):** $\mathcal{R}$ is terminating if there is no infinite chain of reductions $s_0 \to_{\mathcal{R}} s_1 \to_{\mathcal{R}} s_2 \dots$.
5. **Newman's Lemma:** Under the declared assumptions of strong normalization and local confluence, $\mathcal{R}$ is globally confluent.
6. **Unique Normal Forms:** If $\mathcal{R}$ is terminating and confluent, every term $t \in \mathcal{P}_{38}$ reduces to a unique irreducible normal form, denoted $t\!\downarrow_{\mathcal{R}} \in \mathrm{NF}(\mathcal{R})$.

### Definition 2.6 (Critical Pairs and 2-Polygraph Syzygies)
Let $(\ell_1 \to r_1)$ and $(\ell_2 \to r_2)$ be two rules in $\mathcal{R}$ whose left-hand sides overlap non-trivially at subterm position $p \in \operatorname{Pos}(\ell_1)$. Let $\mu = \operatorname{mgu}(\ell_1|_p, \ell_2)$ be their most general unifier. The divergence:
$$t_1 = \operatorname{replace}_p(\mu(\ell_1),\mu(r_2)) \quad \xleftarrow{\ell_2 \to r_2} \quad s = \mu(\ell_1) \quad \xrightarrow{\ell_1 \to r_1} \quad t_2 = \mu(r_1)$$
constitutes a **critical peak**; $\operatorname{replace}_p(t,u)$ replaces the subterm of $t$ at position $p$ by $u$. The pair $\langle t_1, t_2 \rangle$ is a **critical pair**. In the 2-polygraph representation of MSS-11, this peak represents a 2-cell boundary whose joinability $\exists j, t_1 \to^* j \leftarrow^* t_2$ defines an interior 3-cell (syzygy).

### Definition 2.7 (Simplicial Homology and Boundary-Quotient Rewrites)
Let $K = (V, E, F)$ be a finite simplicial complex encoded as boundary packets over $\Gamma_{38}$.
1. **Chain Groups:** $C_0(K) = \mathbb{Z}[V]$, $C_1(K) = \mathbb{Z}[E]$, $C_2(K) = \mathbb{Z}[F]$.
2. **Boundary Operators:**
   $$\partial_1(\langle ab \rangle) = \langle b \rangle - \langle a \rangle, \qquad \partial_2(\langle abc \rangle) = \langle bc \rangle - \langle ac \rangle + \langle ab \rangle$$
   satisfying the nilpotence condition $\partial_1 \circ \partial_2 = 0$.
3. **Homological Obstruction:** A 1-chain $z \in C_1(K)$ is a 1-cycle if $\partial_1 z = 0$. It represents an unbridged obstruction if its homology class $[z] \neq 0 \in H_1(K) = \ker \partial_1 / \operatorname{im} \partial_2$.
4. **Boundary-Quotient Cycle Repair Rewrite:** As governed by [MSSN-BQNF](../normal_forms/nf.mssn.bqnf.yaml), an obstruction cycle $z$ rewrites to coboundary equilibrium via an injected 2-cell preimage $c \in C_2(K_{\text{ext}})$:
   $$z \quad \xrightarrow[\text{cycle-repair}]{\text{inject } c} \quad z - \partial_2(c) = 0 \pmod{\operatorname{im} \partial_{2,\text{ext}}}$$

---

## 3. Comprehensive Rewriting Diagrams

### Diagram 3.1: Macro End-to-End Rewriting Architecture Flow

This diagram illustrates the complete transformation lifecycle: intake of an unstructured or semi-structured prompt, partition into typed role spans, encoding into a strict wire proposal, syntax checking through the Syntactic Firewall, term rewrite chase to normal form, homological cycle verification, and fail-closed routing by the host oracle.

```text
+---------------------------------------------------------------------------------------------------------+
|                                    MACRO REWRITING ARCHITECTURE PIPELINE                                |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|   +--------------------------+                                                                          |
|   |  Natural Language Prompt |   (P: Raw task text, constraints, background context)                    |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy R1 / R2: Role Partitioning & Enclosure]                                    |
|   +--------------------------+                                                                          |
|   | Declared Role Spans (AST)|   (Partitioned: task, constraint, context, output, unresolved)           |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy R6: Boundary Serialization -> Gamma38]                                     |
|   +--------------------------+                                                                          |
|   | Strict Wire Proposal (W) |   W = <<p><v1><<q><s0>><<c><s1>><<d><s2>>>> in P_38                      |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 +-----------------------+                                                               |
|                 |                       |                                                               |
|                 | Syntax Valid?         | Syntax Malformed / Outside Gamma38                            |
|                 v                       v                                                               |
|   +--------------------------+   +------------------------------------+                                 |
|   |  Syntactic Firewall Gate |   | Refusal Terminal: <refusal ERR_SYN>|  [Strategy R8]                   |
|   +-------------+------------+   +------------------------------------+                                 |
|                 |                                                                                       |
|                 v  [Evaluator::PolygraphRewriter: Term & Packet Reductions]                             |
|   +-------------------------------------------------------------------+                                 |
|   |             REWRITE CHASE TO CANONICAL NORMAL FORM                |                                 |
|   |                                                                   |                                 |
|   |   W = t_0  --R9-->  t_1  --R10-->  t_2  --R11--> ... --> W_nf     |                                 |
|   |                                                                   |                                 |
|   |   * R9:  Simplicial Boundary Reduction (d_k elimination)          |                                 |
|   |   * R10: Positional Arithmetic & Rational Simplification          |                                 |
|   |   * R11: Critical Peak Join (Confluence Chase)                    |                                 |
|   +----------------------------------+--------------------------------+                                 |
|                                      |                                                                  |
|                                      v  [Evaluator::IncidenceValidator / HodgeProjector]                |
|   +-------------------------------------------------------------------+                                 |
|   |               OBSTRUCTION AUDIT & HOMOLOGICAL CHECK               |                                 |
|   |                                                                   |                                 |
|   |   Is 1-cycle obstructed? (d_1 z = 0 with [z] != 0 in H_1)         |                                 |
|   +------------------+--------------------------------+---------------+                                 |
|                      |                                |                                                 |
|          [No Obstruction / Repaired]                  | [Unrepaired / Active Obstruction]               |
|                      |                                |                                                 |
|                      v                                v                                                 |
|   +------------------------------------+   +------------------------------------+                       |
|   | Terminal Routing: <cert <W_nf><w>>>|   | Terminal Routing: <repair <z><c>>> |                       |
|   | Status: CERTIFIED / ACCEPTED       |   | or <refusal ERR_OBSTRUCTION>       |                       |
|   +------------------------------------+   +------------------------------------+                       |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

```mermaid
flowchart TD
    subgraph Intake ["Phase 1: Ingestion & Boundary Quarantine"]
        P[Prose Request P] --> SP[Segmenter / Codebook]
        SP --> W["Strict Wire Proposal W in P_38"]
    end

    subgraph Gate ["Phase 2: Syntactic Firewall"]
        W --> CHK{Grammar Check over Gamma38}
        CHK -- Rejected --> REF1["Refusal: <<refusal><ERR_SYNTAX>>"]
        CHK -- Accepted --> PR["Admitted Wire AST"]
    end

    subgraph Rewrite ["Phase 3: Polygraph Reduction Engine"]
        PR --> R9["R9: Simplicial Boundary Reduction"]
        R9 --> R10["R10: Positional Arithmetic Normalization"]
        R10 --> R11["R11: Critical Peak Join & Confluence"]
        R11 --> NF["Normal Form W_nf in NF(R)"]
    end

    subgraph Homology ["Phase 4: Homological Verification"]
        NF --> CYC{Obstruction Cycle Check: d1 z == 0}
        CYC -- "Trivial ([z] == 0)" --> PASS["Class Vanishes: [z] = 0 in H1"]
        CYC -- "Obstructed ([z] != 0)" --> REP{2-Cell Preimage Exists?}
        REP -- Yes --> BQNF["BQNF Cycle Repair: z -> z - d2 c"]
        REP -- No --> REF2["Refusal: <<refusal><ERR_OBSTRUCTION>>"]
        BQNF --> PASS
    end

    subgraph Terminal ["Phase 5: Terminal Route Packaging"]
        PASS --> CERT["Certificate Receipt: <<cert><W_nf><receipt>>>"]
    end
```

---

### Diagram 3.2: Polygraph Confluence Peak & Critical Diamond Join

This diagram models local confluence verification in `Evaluator::PolygraphRewriter` under [MSS-11](../levels/level_11_polygraph_confluence_peaks.md). When two rewrite rules overlap on a shared subterm, they generate a critical divergence peak. Confluence requires both branches to reduce to an identical join term $j$.

```text
                                Apex Term s in P_38
                               (Overlapping Redexes)
                                      /     \
                                     /       \
                    Rule R_alpha    /         \    Rule R_beta
                   at address p_1  /           \  at address p_2
                                  v             v
                             Branch t_1     Branch t_2
                                  |             |
                                  |             |
                          Rewrite |             | Rewrite
                          Steps   |             | Steps
                          (R*)    |             | (R*)
                                  v             v
                             Reduct u_1     Reduct u_2
                                  \             /
                                   \           /
                                    \         /
                                     v       v
                                  Common Join j
                           (Canonical Normal Form s|v)
```

```mermaid
graph TD
    S["Apex Packet s: <<add><<mul><2><3>><<add><4><5>>>>"]
    T1["Left Step t_1: <<add><6><<add><4><5>>>>"]
    T2["Right Step t_2: <<add><<mul><2><3>><9>>"]
    U1["Left Reduct u_1: <<add><6><9>>"]
    U2["Right Reduct u_2: <<add><6><9>>"]
    J["Unique Join j: <15>"]

    S -->|Rule: mul<2,3> -> 6| T1
    S -->|Rule: add<4,5> -> 9| T2
    T1 -->|Rule: add<4,5> -> 9| U1
    T2 -->|Rule: mul<2,3> -> 6| U2
    U1 -->|Rule: add<6,9> -> 15| J
    U2 -->|Rule: add<6,9> -> 15| J
```

---

### Diagram 3.3: The 5-Stratum Expressive Rewriting Hierarchy over $\Gamma_{38}$

Rewriting over $\Gamma_{38}$ operates across five distinct abstraction strata, from lexical strings to higher operadic verification:

```text
+---------------------------------------------------------------------------------------------------------+
|                              THE 5-STRATUM REWRITING LADDER OVER GAMMA38                                |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|  STRATUM 5: PROPOSAL-HOST GAME & TERMINAL EVALUATION                                                    |
|  * Objects: Proposals W, Host Receipts, Certificates, Typed Refusals                                    |
|  * Reductions: W -> <<cert><W_nf><receipt>>> | <<refusal><ERR_CODE>>                                    |
|  * Evaluator: Evaluator::TerminalRouter, Evaluator::AuthorityGovernor                                   |
|                                                                                                         |
|  STRATUM 4: SIMPLICIAL & COHOMOLOGICAL CYCLE REPAIR                                                     |
|  * Objects: k-Simplices, Oriented Chains C_k, Boundary Complexes d_k                                    |
|  * Reductions: z -> z - d_{k+1}(c) = 0 (Obstruction cycle repair to zero harmonic class)               |
|  * Evaluator: Evaluator::IncidenceValidator, Evaluator::HodgeProjector (MSSN-BQNF)                      |
|                                                                                                         |
|  STRATUM 3: STRUCTURAL BOUNDARY PACKET REWRITING                                                        |
|  * Objects: Well-formed trees P_38, Subterms, Context Replacements t[s]_p                               |
|  * Reductions: <<op><arg1>...<argk>> -> <result> (First-order & higher-order packet terms)              |
|  * Evaluator: Evaluator::PolygraphRewriter (MSS-11 Church-Rosser reduction)                             |
|                                                                                                         |
|  STRATUM 2: POSITIONAL ARITHMETIC & RATIONAL REDUCTION                                                  |
|  * Objects: Base-10 Numeral Strings {0..9}+, Exact Fraction Pairs <<num><den>>                          |
|  * Reductions: <<add><n><m>> -> <sum>, <<mul><<a1><b1>><<a2><b2>>> -> <<mul a1 a2><mul b1 b2>>        |
|  * Evaluator: Exact Rational Solver, Discrete Arithmetic Normalizer                                     |
|                                                                                                         |
|  STRATUM 1: LEXICAL STRING REWRITING OVER MONOID                                                        |
|  * Objects: Words in Sigma_36*, Raw Boundary Delimited Streams                                          |
|  * Reductions: Semi-Thue string rewriting rules: w_1 => w_2 (Production 22 in mssn.ebnf)                 |
|  * Evaluator: Evaluator::SubstrateParser, Evaluator::BinaryParser                                       |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

---

### Diagram 3.4: Simplicial Cycle Repair Rewriting Diagram

This diagram details homological cycle repair (Stratum 4). A closed 1-cycle $z = \langle ab \rangle + \langle bc \rangle + \langle ca \rangle$ has vanishing boundary ($\partial_1 z = 0$), but encloses a topological void ($[z] \neq 0 \in H_1$). The repair strategy injects a 2-cell face $c = \langle abc \rangle$ whose boundary $\partial_2 c = z$ reduces the obstruction to zero in the quotient homology group.

```text
           Hollow 1-Cycle z                                Repaired Complex K_ext
       (Unresolved Obstruction)                             (Injected 2-Cell c)

                  b                                                  b
                 / \                                                / \
                /   \                                              / c \
               /     \                                            / (face)
          <ab>/       \<bc>                                  <ab>/       \<bc>
             /         \                                        /         \
            /     z     \                                      /     0     \
           /   (void)    \                                    /  (filled)   \
          a -------------- c                                 a -------------- c
                <ca>                                               <ca>

          Boundary: d_1(z) = 0                               Boundary: d_1(z) = 0
          Homology: [z] != 0 in H_1                          Injected: d_2(c) = z
          Status: ACTIVE OBSTRUCTION                         Rewrite:  z - d_2(c) -> 0
                                                             Status: QUOTIENT EXACT (BQNF)
```

---

## 4. Comprehensive Strategy Inventory (R1 through R12)

The strategies below are design specifications with proposed trigger conditions, redex patterns and checks. This document does not provide an executable parser, complete rewrite system, or proof of termination and confluence. A pattern containing metavariables is not itself a literal word over $\Gamma_{38}$.

```text
+-------------------------------------------------------------------------------------------------------+
|                                    STRATEGY DISPATCH MATRIX                                           |
+----+----------------------------+-----------------------+---------------------+-----------------------+
| ID | Name                       | Target Stratum        | Input Pattern       | Output Normal Form    |
+----+----------------------------+-----------------------+---------------------+-----------------------+
| R1 | Carrier Declaration        | Stratum 5 (Protocol)  | Raw task            | Declared 5-tuple pkg  |
| R2 | Prose Enclosure Quarantine | Stratum 3 (Packet)    | Mixed text/codebook | Pure boundary AST     |
| R3 | Epistemic Abstention       | Stratum 5 (Protocol)  | Undecidable query   | Quiescent / Refusal   |
| R4 | Collision Audit            | Stratum 3 (Packet)    | Homonymous tokens   | Disambiguated lifts   |
| R5 | Local/Global Split         | Stratum 4 (Homology)  | Local valid step    | Globally bound step   |
| R6 | Cross-Dialect Transpiler   | Stratum 1-3 (Syntax)  | Tier H / Tier D     | Strict Tier S         |
| R7 | Directive Role Wrapping    | Stratum 5 (Protocol)  | Bare claim          | Typed role wrapper    |
| R8 | Typed Refusal Routing      | Stratum 5 (Protocol)  | Failure condition   | Refusal error packet  |
| R9 | Simplicial Boundary Red.   | Stratum 4 (Homology)  | Boundary operator   | Chain difference      |
| R10| Positional Arithmetic Red. | Stratum 2 (Arithmetic)| Arithmetic term     | Reduced numeral/frac  |
| R11| Critical Peak Join         | Stratum 3 (Polygraph) | Divergent peak      | Unique join term      |
| R12| Terminal Receipt Sealing   | Stratum 5 (Protocol)  | Irreducible NF      | Certified receipt     |
+----+----------------------------+-----------------------+---------------------+-----------------------+
```

---

### Strategy R1: Carrier Declaration Injection
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** An incoming task proposal omits explicit carrier declarations (alphabet, valid terms, rewrite rules, obstruction detector, terminal predicate).
- **Redex Pattern:** Unfenced task expression $T \in \mathcal{P}_{38}$.
- **Rewrite Rule:**
  $$T \quad \xrightarrow{\text{R1}} \quad \langle \langle\text{carrier}\rangle \langle\Sigma\rangle \langle\text{terms}\rangle \langle\mathcal{T}\rangle \langle\text{rules}\rangle \langle\mathcal{R}\rangle \langle\text{obst}\rangle \langle\Omega\rangle \langle\text{term}\rangle \langle\Phi\rangle \langle\text{task}\rangle T \rangle$$
- **Operational Invariant:** Fails closed if any of the five fundamental parameters ($\Sigma, \mathcal{T}, \mathcal{R}, \Omega, \Phi$) is undefined.
- **Example in Strict Wire:**
  $$\texttt{<<task><integrate>>} \quad \xrightarrow{\text{R1}} \quad \texttt{<<decl><<alph><gamma38>><<dom><rat>><<rule><poly>><<obst><divzero>><<goal><exact>>>><<task><integrate>>>}$$

---

### Strategy R2: Prose Enclosure Quarantine
- **Target Stratum:** Stratum 3 (Structural Boundary Packets).
- **Trigger Precondition:** Input contains natural language prose, comments, or external conversational layout tokens.
- **Redex Pattern:** Text with unbracketed characters or mixed whitespace: $w_1 \, \text{prose} \, w_2$.
- **Rewrite Rule:** Natural language substrings are extracted and isolated into external codebook slots $s_0, s_1, \dots$, while the active expression is rewritten into a pure structural envelope in $\mathcal{P}_{38}$:
  $$P \quad \xrightarrow{\text{R2}} \quad \langle \langle p \rangle \langle v1 \rangle \langle\langle q \rangle \langle s_0 \rangle\rangle \langle\langle c \rangle \langle s_1 \rangle\rangle \rangle$$
- **Operational Invariant:** No characters outside $\Gamma_{38}$ may persist in the rewritten wire packet. The codebook mapping is retained separately in the custody receipt.

---

### Strategy R3: Epistemic Abstention & Quiescent Normalization
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** A query demands semantic truth, physical reality, or interpretation of an uninterpreted token without an admitted valuation map.
- **Redex Pattern:** $\langle \langle\text{ask}\rangle \langle\text{meaning}\rangle \langle x \rangle \rangle$.
- **Rewrite Rule:**
  $$\langle \langle\text{ask}\rangle \langle\text{meaning}\rangle \langle x \rangle \rangle \quad \xrightarrow{\text{R3}} \quad \langle \langle\text{ans}\rangle \langle x \rangle \langle\rangle \rangle \quad \text{or} \quad \langle \langle\text{refusal}\rangle \langle\text{errnointerpretation}\rangle \rangle$$
- **Operational Invariant:** Refuses to synthesize speculative semantic claims. Emits a quiescent boundary token $\langle\rangle$ or an explicit typed refusal.

---

### Strategy R4: Collision Audit & Disambiguation Lift
- **Target Stratum:** Stratum 3 (Structural Boundary Packets).
- **Trigger Precondition:** Two distinct source concepts $c_1 \neq c_2$ project to an identical token representation under the selected grammar (e.g., tokenizing `<a>` and `<b>` identically under an unindexed quotient).
- **Redex Pattern:** Occurrence of token $w$ where $|\operatorname{Fiber}(w)| > 1$.
- **Rewrite Rule:**
  $$w \quad \xrightarrow{\text{R4}} \quad \langle\langle\text{lift}\rangle \langle w \rangle \langle\text{tag}_1\rangle\rangle \quad \text{or} \quad \langle\langle\text{refusal}\rangle \langle\text{errtokenconflict}\rangle\rangle$$
- **Operational Invariant:** Silent tie-breaking is strictly prohibited. If distinct items collide under the declared observation map, the system must either inject an explicit distinguishing index or emit a typed refusal.

---

### Strategy R5: Local/Global Derivation Split
- **Target Stratum:** Stratum 4 (Simplicial & Homological Complexes).
- **Trigger Precondition:** A derivation step is verified locally (e.g., a locally valid inequality or boundary transition) but has not been checked against the global objective function.
- **Redex Pattern:** $\langle \langle\text{step}\rangle \langle\text{local}\rangle \langle x \rangle \rangle$.
- **Rewrite Rule:**
  $$\langle \langle\text{step}\rangle \langle\text{local}\rangle \langle x \rangle \rangle \quad \xrightarrow{\text{R5}} \quad \langle \langle\text{audit}\rangle \langle\langle\text{use}\rangle \langle x \rangle\rangle \langle\langle\text{derive}\rangle \langle y \rangle\rangle \langle\langle\text{matchgoal}\rangle \langle\text{pending}\rangle\rangle \rangle$$
- **Operational Invariant:** Prevents emitting `qed` or a global terminal certificate until both the local transition validity and global objective alignment pass independent verification.

---

### Strategy R6: Cross-Dialect Transpiler (Tier H/D $\to$ Strict Tier S)
- **Target Stratum:** Strata 1–3 (Lexical to Structural Boundary Packets).
- **Trigger Precondition:** Input is formulated in human-readable head-word notation (Tier H) or space-delimited directives (Tier D).
- **Redex Pattern:** Extended symbols such as `,`, `=`, `+`, spaces, or uppercase identifiers inside brackets.
- **Rewrite Rule:**
  $$\begin{aligned}
  \text{Tier H: } \quad &\texttt{op<arg1, arg2>} \quad \xrightarrow{\text{R6}} \quad \texttt{<<op><arg1><arg2>>} \\
  \text{Tier D: } \quad &\texttt{<assume p1 <x>>} \quad \xrightarrow{\text{R6}} \quad \texttt{<<assume><p1><x>>>}
  \end{aligned}$$
- **Operational Invariant:** Transpilation must be deterministic and verifiable by round-trip restriction: $r(\ell(t)) = t$.

---

### Strategy R7: Directive Role Typing
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** Raw assertions exist in an inscription without an explicit epistemic role.
- **Redex Pattern:** Bare propositional expression $\langle \phi \rangle$.
- **Rewrite Rule:** Wraps the expression in an explicit role packet selected from $\{\text{assume}, \text{derive}, \text{check}, \text{assert}\}$:
  $$\langle \phi \rangle \quad \xrightarrow{\text{R7}} \quad \langle \langle\text{role}\rangle \langle \phi \rangle \rangle$$
- **Operational Invariant:** Every proposition submitted to the evaluator must declare its provenance role.

---

### Strategy R8: Typed Refusal Terminal Routing
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** A syntax error, resource limit exhaustion, undeclared carrier, or unjoinable critical peak is detected.
- **Redex Pattern:** Any active expression encountering a failed contract predicate.
- **Rewrite Rule:** Aborts evaluation immediately and emits an immutable, typed refusal packet:
  $$E \quad \xrightarrow{\text{R8}} \quad \langle \langle\text{refusal}\rangle \langle\text{code}\rangle \langle\text{context}\rangle \rangle$$
- **Operational Invariant:** Fails closed. Does not attempt heuristic error recovery or emit hallucinated fallbacks.

---

### Strategy R9: Simplicial Boundary Reduction ($\partial$-Elimination)
- **Target Stratum:** Stratum 4 (Simplicial & Homological Complexes).
- **Trigger Precondition:** An expression contains explicit simplicial boundary operators applied to simplex tuples.
- **Redex Pattern:** $\langle \langle\text{boundary}\rangle \langle k \rangle \langle v_0 v_1 \dots v_k \rangle \rangle$.
- **Rewrite Rule:** For dimension $k\ge1$, evaluates the alternating sign sum of face deletions; the unaugmented convention is $\partial_0[v]=0$:
  $$\partial_k(\langle v_0 \dots v_k \rangle) \quad \xrightarrow{\text{R9}} \quad \sum_{i=0}^k (-1)^i \langle v_0 \dots \hat{v}_i \dots v_k \rangle$$
- **Operational Invariant:** Satisfies boundary nilpotence: $\partial_{k-1}(\partial_k(\sigma)) \to^* 0$.

---

### Strategy R10: Positional Arithmetic Normalization
- **Target Stratum:** Stratum 2 (Positional Arithmetic).
- **Trigger Precondition:** Composite packets contain arithmetic operations over decimal digit sequences.
- **Redex Pattern:** $\langle \langle\text{add}\rangle \langle d_1 \dots d_n \rangle \langle e_1 \dots e_m \rangle \rangle$ or rational multiplications.
- **Rewrite Rule:** Replaces operator redexes with their canonical base-10 digit sequences:
  $$\langle \langle\text{add}\rangle \langle 3 \rangle \langle 4 \rangle \rangle \quad \xrightarrow{\text{R10}} \quad \langle 7 \rangle$$
- **Operational Invariant:** Exact evaluation; no floating-point truncation. Overflow beyond declared word limits triggers `ERR_ARITHMETIC_OVERFLOW` via R8.

---

### Strategy R11: Critical Peak Join (Confluence Chase)
- **Target Stratum:** Stratum 3 (Polygraph Term Rewriting).
- **Trigger Precondition:** A critical peak divergence $t_1 \leftarrow s \to t_2$ is detected during AST term reduction.
- **Redex Pattern:** $\langle \langle\text{peak}\rangle \langle s \rangle \langle t_1 \rangle \langle t_2 \rangle \rangle$.
- **Rewrite Rule:** Executes parallel reduction chains until a common normal join term $j$ is reached:
  $$\langle \langle\text{peak}\rangle \langle s \rangle \langle t_1 \rangle \langle t_2 \rangle \rangle \quad \xrightarrow{\text{R11}} \quad \langle \langle\text{joined}\rangle \langle j \rangle \rangle$$
- **Operational Invariant:** If branches terminate in distinct normal forms ($u_1 \neq u_2$), confluence fails, emitting `ERR_CONFLUENCE_FAILED` via R8.

---

### Strategy R12: Terminal Receipt Sealing
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** All rewrite rules have terminated, no active redexes remain, and all verification predicates are satisfied.
- **Redex Pattern:** Irreducible normal form $W\!\downarrow \in \mathrm{NF}(\mathcal{R})$.
- **Rewrite Rule:** Packages the normal form into a sealed certificate with hash digest and step count:
  $$W\!\downarrow \quad \xrightarrow{\text{R12}} \quad \langle \langle\text{cert}\rangle \langle W\!\downarrow \rangle \langle\text{steps } k\rangle \langle\text{hash } h\rangle \rangle$$
- **Operational Invariant:** The receipt always carries `AuthorityEffect: None`. Independent replay checks its stated result; a signature identifies its signer. Execution authorization remains a separate policy decision.

---

## 5. Concrete Worked Rewriting Traces in Pure $\Gamma_{38}$

To demonstrate the expressive power of $\Gamma_{38}$, the following three complete derivations are written strictly over $\{a..z, 0..9, <, >\}$ without whitespace or external punctuation.

### Trace 1: Pure Positional Arithmetic & Rational Simplification

**Initial Wire Expression:** Evaluate $(3/4) \times (8/9) + (1/3)$ in exact rational form.

```text
<<add><<mul><<rat><pos><3><4>><<rat><pos><8><9>>><<rat><pos><1><3>>>
```

**Step-by-Step Reduction Sequence:**

1. **Focus Redex at Address `1` (`mul`):**
   ```text
   <<mul><<rat><pos><3><4>><<rat><pos><8><9>>>
   ```
   Apply Rule $\text{R10}_{\text{rat\_mul}}$:
   ```text
   <<rat><pos><<mul><3><8>><<mul><4><9>>>
   ```
2. **Execute Integer Multiplications:**
   $\langle\langle\text{mul}\rangle\langle 3 \rangle\langle 8 \rangle\rangle \to \langle 24 \rangle$ and $\langle\langle\text{mul}\rangle\langle 4 \rangle\langle 9 \rangle\rangle \to \langle 36 \rangle$:
   ```text
   <<rat><pos><24><36>>
   ```
3. **GCD Normalization on Fraction:**
   $\operatorname{gcd}(24, 36) = 12 \implies 24/12 = 2, \, 36/12 = 3$:
   ```text
   <<rat><pos><2><3>>
   ```
4. **Substitute back into Root Term:**
   ```text
   <<add><<rat><pos><2><3>><<rat><pos><1><3>>>
   ```
5. **Focus Redex at Root (`add` with common denominator `3`):**
   Apply Rule $\text{R10}_{\text{rat\_add\_comm}}$:
   ```text
   <<rat><pos><3><3>>
   ```
6. **Final Simplification:**
   $3/3 = 1/1$:
   ```text
   <<rat><pos><1><1>>
   ```
**Terminal Normal Form:** `<<rat><pos><1><1>>` (Representing $+1/1 = 1$).

---

### Trace 2: Simplicial Graph Walk & Cycle Repair Trace

**Problem Formulation:** A 1-cycle $z = \langle ab \rangle + \langle bc \rangle + \langle ca \rangle$ on vertices $a, b, c$ is tested for closed obstruction.

```text
<<cycle><<e><a><b>><<e><b><c>><<e><c><a>>>
```

**Step-by-Step Reduction Sequence:**

1. **Evaluate 1-Boundary $\partial_1(z)$ via Strategy R9:**
   ```text
   d1(<<e><a><b>>) = <<neg><a>><<pos><b>>>
   d1(<<e><b><c>>) = <<neg><b>><<pos><c>>>
   d1(<<e><c><a>>) = <<neg><c>><<pos><a>>>
   ```
2. **Summing Chains under Abel Reduction:**
   $$(\langle b \rangle - \langle a \rangle) + (\langle c \rangle - \langle b \rangle) + (\langle a \rangle - \langle c \rangle) \quad \to^* \quad \langle\rangle \quad (\text{zero chain})$$
   Result: $\partial_1(z) = \langle\rangle$ (The chain is a closed cycle).
3. **Obstruction Audit ($H_1$ Inhabitation Check):**
   The carrier contains vertices $\{a, b, c\}$ and edges $\{ab, bc, ca\}$, but no 2-cell face.
   Therefore, $z \notin \operatorname{im}(\partial_2)$, which means $[z] \neq 0 \in H_1$.
   The evaluator detects an **active obstruction**.
4. **Apply Strategy R1 (Homological Repair Injection under BQNF):**
   Inject 2-simplex face $f = \langle 2 \ a \ b \ c \rangle$:
   ```text
   <<inject><face><<2><a><b><c>>>>
   ```
5. **Evaluate 2-Boundary $\partial_2(f)$:**
   $$\partial_2(\langle 2 \ a \ b \ c \rangle) \quad \xrightarrow{\text{R9}} \quad \langle\langle e \rangle\langle b \rangle\langle c \rangle\rangle - \langle\langle e \rangle\langle a \rangle\langle c \rangle\rangle + \langle\langle e \rangle\langle a \rangle\langle b \rangle\rangle$$
   Accounting for orientation reversal $\langle ac \rangle = -\langle ca \rangle$, this matches $z$ exactly.
6. **Execute Quotient Reduction:**
   $$z - \partial_2(f) \quad \to^* \quad \langle\rangle$$
**Terminal Normal Form:** `<<repaired><<face><<2><a><b><c>>><<h1class><0>>>>` (Obstruction discharged).

---

### Trace 3: Natural Language Prompt to Strict Wire Transformation

**Source Prompt $P$:** `"Compute the shortest path from vertex a to vertex c in directed graph with edges a->b and b->c."`

1. **Role Segmentation (Strategy R2):**
   - Codebook slot `s0`: `"Compute the shortest path from vertex a to vertex c"` (Role: `task`)
   - Codebook slot `s1`: `"directed graph with edges a->b and b->c"` (Role: `context`)
   - Codebook slot `s2`: `"shortest path metric"` (Role: `unresolved`)
2. **Emit Boundary Proposal $W$ (Tier S):**
   ```text
   <<p><v1><<q><s0>><<d><s1>><<u><s2>>>>
   ```
3. **Carrier & Term Extraction (Strategy R1 / R6):**
   Internalizing graph entities into strict wire syntax:
   ```text
   <<graph><<v><a>><<v><b>><<v><c>><<e><a><b>><<e><b><c>>><<query><path><a><c>>>
   ```
4. **Path Composition Rewrite (Transitivity Chase):**
   Rule: $\langle\langle e \rangle\langle x \rangle\langle y \rangle\rangle \langle\langle e \rangle\langle y \rangle\langle z \rangle\rangle \to \langle\langle\text{path}\rangle\langle x \rangle\langle y \rangle\langle z \rangle\rangle$:
   ```text
   <<path><a><b><c>>
   ```
5. **Length Evaluation (Strategy R10):**
   Length $= 1 + 1 = 2$:
   ```text
   <<result><<path><a><b><c>><<len><2>>>>
   ```
6. **Receipt Sealing (Strategy R12):**
   ```text
   <<cert><<result><<path><a><b><c>><<len><2>>>><<status><verified>>>>
   ```

---

## 6. Anti-Patterns and Refusal Catalog

The following anti-patterns violate rewriting invariants and are refused fail-closed by the evaluator:

| Anti-Pattern ID | Name | Violation Description | Evaluator Error Code |
|---|---|---|---|
| **AP-01** | Whitespace Leakage | Inscribing spaces, tabs, or newlines within a Tier S packet envelope. | `ERR_LEXICAL_WHITESPACE` |
| **AP-02** | Unbalanced Boundary | Failing to pair every `<` with a corresponding `>`. | `ERR_BRACKET_IMBALANCE` |
| **AP-03** | Smuggled Auxiliary Punctuation | Using `,`, `;`, `:`, `+`, or `=` in a packet without an explicit Tier H declaration. | `ERR_AUXILIARY_PUNCTUATION` |
| **AP-04** | Ambiguous Redex Location | Applying a substitution without declaring an explicit AST address path. | `ERR_AMBIGUOUS_REDEX_ADDRESS` |
| **AP-05** | Divergent Peak Abandonment | Leaving a critical peak unjoined while asserting normal form confluence. | `ERR_CONFLUENCE_FAILED` |
| **AP-06** | Unwitnessed Diagonal Loop | Adding an edge $\langle aa \rangle$ under an irreflexive Rent Rule policy. | `ERR_DIAGONAL_VIOLATION` |
| **AP-07** | Local-Only QED Claim | Declaring global optimality or `qed` when only local validity was checked. | `ERR_UNAUTHORIZED_QED` |
| **AP-08** | Silent Entity Collapsing | Mapping distinct entities $c_1 \neq c_2$ to identical tokens without a disambiguating lift. | `ERR_UNRESOLVED_COLLISION` |

---

## 7. Claim Hygiene Quadrant

In accordance with the workspace Claim Hygiene Rule, the claims supported by this document are explicitly bounded:

1. **What this document supports:**
   - Demonstrates that the 38-character alphabet $\Gamma_{38} = \{a..z\} \cup \{0..9\} \cup \{<, >\}$ is sufficient to express abstract syntax trees, positional arithmetic, exact rationals, abstract simplicial complexes, polygraph rewrite rules, and proposal-host verification packets without ambient formatting or whitespace.
   - Formulates twelve explicit rewrite strategies (R1 through R12) with checkable preconditions, redex patterns, and fail-closed predicates.
   - Formulates local confluence joinability and critical peak verification matching the `Evaluator::PolygraphRewriter` specification in MSS-11.
   - Illustrates exact step-by-step reduction traces in pure $\Gamma_{38}$ syntax for arithmetic, simplicial cycle repair, and prompt wire transformation.

2. **What this document does not support:**
   - Does not claim that every rewrite system formulated over $\Gamma_{38}$ is terminating or decidable; arbitrary term rewriting systems remain undecidable in general.
   - Does not establish empirical performance superiority of wire packets over natural language prompts in large language models without independent benchmark receipts.
   - Does not claim that local critical peak joinability implies global confluence in the absence of verified termination bounds (Newman's Lemma requires termination).
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **The narrowest defensible claim:**
   - $\Gamma_{38}$ provides a closed, machine-checkable syntactic wire substrate capable of encoding recursive tree terms, positional numerals, and simplicial rewrite chains, over which rewrite strategies R1 through R12 define checkable operational transformations.

4. **Next test needed:**
   - Implement an automated conformance harness in Python and Rust that parses strict Tier S packets from `mssn_conformance_cases.json`, executes rewrite strategies R9, R10, and R11 on test terms, and validates that all critical peaks join deterministically to unique normal forms.

---

## 8. Pilot Grounding & Empirical Ingress Dialect Crosswalk (Pilot 0000000)

The strategies defined in this specification directly instantiate the ingress dialects for [`omega_engine_pfp/tests/pilot_0000000`](../../../experiments/pfp/workflows/wf06_dialect_sweep/pilots/pilot_0000000). The table below formalizes the mapping from the pilot rewrite cases to the governing MSS-N wire strategies:

| Rewrite ID | Dialect Tier / Name | Governing Strategy | Ingress Formulation Example | Empirical Finding |
|---|---|---|---|---|
| `rewrite_01` | **Tier H** (Head-Word) | Strategy R6 (Cross-Dialect Transpiler) | `solve<eq1<add<x, mul<2, y>>, 5>, eq2<sub<mul<3, x>, y>, 1>, return<record<pair<answer, add<x, y>>>>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_02` | **Tier D** (PFP Directive) | Strategy R7 (Directive Role Typing) | `<assume eq1 <eq <add x <mul 2 y>> 5>> <assume eq2 <eq <sub <mul 3 x> y> 1>> <goal <eval <add x y>>> <return answer <add x y>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_03` | **Tier S** (Quarantine Codebook) | Strategy R2 (Prose Enclosure Quarantine) | `<<p><v1><<q><s0>><<c><s1>>>>` | Fails closed to `WRONG_ANSWER` (`ans=9`) in absence of sidecar key; triggers `antiskill_corpus_invention`. |
| `rewrite_04` | **Tier S** (Strict Boundary AST) | Strategy R6 (Strict Boundary Wire) | `<<solve><<eqs><<eq><<add><x><<mul><2><y>>><5>><<eq><<sub<<mul><3><x>><y>><1>>><<return><<answer><<add><x><y>>>>>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_05` | **Tier S** (Carrier Declared) | Strategy R1 & R7 (Carrier Declaration & Role Typing) | `<<decl><<alph><gamma38>><<terms><ratsys>><<rules><exactrational>><<obst><singularsystem>><<term><exactsolution>>>><<task><...>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_06` | **Tier S** (Matrix/Vector System) | Strategy R10 (Positional Arithmetic Normalization) | `<<sys><<mat><<row><1><2>><<row><3><<neg><1>>>>><<vec><5><1>><<target><<vec><1><1>>>>` | Fails closed to `WRONG_ANSWER` (`ans=1`); requires explicit matrix-vector multiplier license. |
| `rewrite_10` | **Tier S Multi-Cosmos Conduit** | Multi-Cosmos Epistemic Passage | `<<passage><<pregen><{<>,<a>}>><<gen><regime<...>>><<sn><r_1<x->y>>><<mssn><<solve>...>>>` | Fails closed to `WRONG_ANSWER` (`ans=1`); suppresses hallucination through strict layer containment. |

<!-- source: atlas copy: ANA-003-GEN/education/primitives/rewriting/rewriting_strategies_gen_wire.md -->

# Formal Rewriting Architecture, Diagrams, and Strategy Definitions over the Genesis / 19L57G1 Substrate (Γ_gen)

**AuthorityEffect:** None.  
**Framework:** Genesis / 19L57G1 Metatheoretic Admission & Proposal Rewriting Architecture.  
**Substrate Alphabet:** $\Gamma_{\text{gen}} = \Sigma_{36} \cup \{<, >, \to, (, ), ,, [, ], ;, :\}$.  
**Normative Status:** Active Architectural Specification and Formal Genesis Rewriting Engine Reference.  
**Companion Documents:**
- [`Genesis Grammar Specification`](../grammar/genesis.ebnf)
- [`001_genesis Strand Reference`](../README.md)
- [`Genesis Source Account & Reading Guide`](../reading_guide.md)
- [`Pre-Genesis Wire Rewriting Strategies`](../../../001_pregenesis/rewriting/rewriting_strategies_pregen_wire.md)
- [`S(n) Wire Rewriting Strategies`](../../../002_sn/rewriting/rewriting_strategies_sn_wire.md)
- [`MSS-N Wire Rewriting Strategies`](../../../003_mssn/rewriting/rewriting_strategies_mssn_wire.md)

---

## 1. The Expressive Universe of the Genesis Grammar

The Genesis rewrite universe is governed by `genesis.ebnf`, structuring expressions into four mutually coherent syntactic categories:

1. **Object Language Presentation Tokens:**
   - Ground token: `<>` (uncarved baseline presentation)
   - Supplied mark token: `<a>` (single alphanumeric mark over $\Sigma_{36} = \{a..z, 0..9\}$)
   - Retained pair token: `<ab>` (ordered juxtaposition of two marks without interior delimiters)
   - Directed cut token: `<a->b>` (directed transition cut from source mark to target mark)

2. **Primitive Admission & Metatheoretic Events:**
   - External supply: `supply(t)` (presentation ingress; leaves internal regime state unchanged)
   - Datum admission: `admit_datum(t)` (admits an opaque datum token into the carrier)
   - Form admission: `admit_form(d)` (admits a relational arity form indexed by digit string $d$)
   - Instance admission: `admit_inst(d, [d1, d2, ...])` (admits an instantiated relation tuple)
   - Universal rule admission: `admit_rule_all(d)` (admits a universal rule closure over form $d$)
   - Requirement imposition: `impose(d1, d2)` (imposes an observational requirement constraint)

3. **Candidate Response Items ($\Delta$):**
   - Candidate bundle: `delta<c1; c2; ...>`
   - Primitive candidate items: `NewDatum`, `NewForm(d)`, `NewInst(d, [...])`, `NewRuleAll(d)`

4. **Regime State Snapshot:**
   - Canonical 4-coordinate register: `regime<data:d, forms:f, insts:i, rules:r>`

### 1.1 The Presentation versus Admission Duality

A cardinal principle of the Genesis architecture is the non-identity of presentation and admission:
- Presenting a string via `supply(t)` does **not** alter the admitted state register $\mathcal{S}$.
- An inscription becomes an active internal entity only through an explicit `admit_datum(t)` event or candidate response item `NewDatum`.
- Claims about what is forced must declare the governing regime state, admitted candidate items, cost measures, and quotient conventions.

### 1.2 Reading Profiles: Reading L versus Reading F

Genesis derivations distinguish two fundamental reading profiles:
- **Reading L (Language / Relational Quotient):** Evaluates minimal response candidates modulo language equivalence. Focuses on distinct relational models and observable distinctions.
- **Reading F (Form Structural Multiplicity):** Evaluates minimal response candidates with structural counting of form and instance entities.
Under tied minimal cost measures, the first nontrivial requirement admits multiple non-isomorphic candidate continuations: three under Reading L (plus an infinite family indexed by arity), and five under Reading F.

---

## 2. Formal Mathematical Definitions of Genesis Rewriting

### Definition 2.1 (The Genesis Regime State Monoid $\mathcal{S}_{\text{gen}}$)
A Genesis regime state $\sigma \in \mathcal{S}_{\text{gen}}$ is a 4-tuple:

$$\sigma = (D, F, I, R)$$

where:
- $D \subset \mathcal{D}$ is the set of admitted data tokens ($|D| = d$)
- $F \subset \mathcal{F}$ is the set of admitted relational forms ($|F| = f$)
- $I \subset \mathcal{I}$ is the set of admitted form instances ($|I| = i$)
- $R \subset \mathcal{R}$ is the set of admitted universal rules ($|R| = r$)

The wire encoding of $\sigma$ is the canonical snapshot:

$$\operatorname{wire}(\sigma) = \texttt{"regime<data:"} \mathbin{\Vert} d \mathbin{\Vert} \texttt{",forms:"} \mathbin{\Vert} f \mathbin{\Vert} \texttt{",insts:"} \mathbin{\Vert} i \mathbin{\Vert} \texttt{",rules:"} \mathbin{\Vert} r \mathbin{\Vert} \texttt{">"}$$

### Definition 2.2 (Elementary Event Transitions)
An elementary Genesis event $e$ induces a deterministic transition $\sigma \xrightarrow{e} \sigma'$:

1. $\sigma \xrightarrow{\text{supply}(t)} \sigma$ (Identity transition; presentation does not mutate state).
2. $(D, F, I, R) \xrightarrow{\text{admit\_datum}(t)} (D \cup \{t\}, F, I, R)$ if $t \notin D$ (deduplicated).
3. $(D, F, I, R) \xrightarrow{\text{admit\_form}(k)} (D, F \cup \{k\}, I, R)$.
4. $(D, F, I, R) \xrightarrow{\text{admit\_inst}(k, [v_1, \dots, v_m])} (D, F, I \cup \{(k, [v_1, \dots, v_m])\}, R)$.
5. $(D, F, I, R) \xrightarrow{\text{admit\_rule\_all}(k)} (D, F, I, R \cup \{k\})$.

### Definition 2.3 (Candidate Delta Response Rewriting)
A candidate delta response $\Delta = \langle c_1, \dots, c_m \rangle$ is an ordered sequence of candidate items. Rewriting under $\Delta$ executes the sequential fold:

$$\sigma \xrightarrow{\Delta} \sigma' = c_m( \dots (c_1(\sigma)) \dots )$$

where each $c_j$ applies the corresponding admission constructor (`NewDatum`, `NewForm`, `NewInst`, `NewRuleAll`).

### Definition 2.4 (Requirement Imposition & Obstruction Predicates)
An imposed requirement $\operatorname{impose}(d_1, d_2)$ asserts a behavioural constraint between form structures or observable profiles.
- Let $\operatorname{Sat}(\sigma, \operatorname{impose}(d_1, d_2)) \in \{\text{true}, \text{false}\}$ be the verification predicate.
- If $\operatorname{Sat}(\sigma, \operatorname{impose}(d_1, d_2)) = \text{false}$, the state exhibits an **active obstruction**.
- A candidate response $\Delta$ is admissible for the obstruction if and only if $\operatorname{Sat}(\Delta(\sigma), \operatorname{impose}(d_1, d_2)) = \text{true}$.

### Definition 2.5 (Reading Quotients $\mathcal{Q}_L$ and $\mathcal{Q}_F$)
Let $\mathcal{C}$ be the set of admissible candidate responses satisfying an obstruction.
1. Two candidates $\Delta_1, \Delta_2 \in \mathcal{C}$ are isomorphic under **Reading L** ($\Delta_1 \equiv_L \Delta_2$) if their resulting regimes induce isomorphic language theories over the admitted data.
2. Two candidates are isomorphic under **Reading F** ($\Delta_1 \equiv_F \Delta_2$) if their form and instance graphs admit a label-preserving graph isomorphism.
The quotient spaces satisfy $|\mathcal{C} / \equiv_L| \le |\mathcal{C} / \equiv_F|$.

### Definition 2.6 (Tied Minimal Response Branching)
Let $\mu: \mathcal{C} \to \mathbb{N}$ be a declared complexity or cost measure (e.g., total item count $|\Delta|$). The set of minimal candidates is:

$$\mathcal{C}_{\min} = \arg\min_{\Delta \in \mathcal{C}} \mu(\Delta)$$

If $|\mathcal{C}_{\min} / \equiv| > 1$, the minimal continuation is not uniquely forced. The rewrite system must either branch over all minimal equivalence classes or require a finer declared tie-breaking measure.

### Definition 2.7 (Universal Irreflexivity & The Rent Rule Invariant)
When universal irreflexivity is imposed on a binary relation form $R$, the diagonal instance $(a, a)$ is forbidden:

$$\forall a \in D, \quad (R, [a, a]) \notin I$$

Any rewrite candidate attempting to admit a diagonal self-loop under an irreflexive policy triggers an immediate fail-closed refusal `ERR_DIAGONAL_VIOLATION`.

---

## 3. Comprehensive Rewriting Diagrams

### Diagram 3.1: Macro Genesis Admission & Delta Rewriting Pipeline

```text
+---------------------------------------------------------------------------------------------------------+
|                                    GENESIS ADMISSION & DELTA PIPELINE                                   |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|   +--------------------------+                                                                          |
|   | External Ingress Stream  |   supply(t), raw tokens, or task statements                              |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy G1: Presentation vs Admission Separation]                                  |
|   +--------------------------+   supply(t) leaves state unchanged                                       |
|   | Presentation Buffer      |   Requires explicit admission event or Delta item                        |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy G2: Candidate Delta Application]                                           |
|   +--------------------------+   Applies: NewDatum, NewForm, NewInst, NewRuleAll                        |
|   | Delta Transition Fold    |   sigma_{k+1} = Delta(sigma_k)                                           |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy G3: Regime Snapshot Normalization]                                         |
|   +--------------------------+                                                                          |
|   | Regime State Snapshot    |   regime<data:d, forms:f, insts:i, rules:r>                              |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy G8: Impose Requirement Audit]                                              |
|   +-------------------------------------------------------------------+                                 |
|   |                     REQUIREMENT SATISFACTION AUDIT                |                                 |
|   |                                                                   |                                 |
|   |   Are all impose(d1, d2) requirements satisfied by sigma_{k+1}?   |                                 |
|   +------------------+--------------------------------+---------------+                                 |
|                      |                                |                                                 |
|         [Satisfied / No Obstruction]                  | [Unsatisfied / Active Obstruction]              |
|                      |                                |                                                 |
|                      v                                v                                                 |
|   +------------------------------------+   +------------------------------------+                       |
|   | Minimal Candidate Branching Check  |   | Candidate Generation Loop          |                       |
|   | [Strategy G9: Reading L / F]       |   | Search for resolving Delta         |                       |
|   +------------------+-----------------+   +------------------------------------+                       |
|                      |                                                                                  |
|                      v  [Strategy G10: Terminal Receipt Sealing]                                        |
|   +------------------------------------+                                                                |
|   | Certified Genesis Regime Receipt:  |                                                                |
|   | <<cert><regime><receipt>>>         |                                                                |
|   +------------------------------------+                                                                |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

```mermaid
flowchart TD
    subgraph Ingress ["Phase 1: Ingress & Presentation Separation"]
        RAW[Ingress Expression] --> SPLIT{Event Type}
        SPLIT -- "supply(t)" --> SUP["Buffer Presentation (State Unchanged)"]
        SPLIT -- "admit_*(...)" --> ADM["Execute Direct Admission Event"]
        SPLIT -- "delta<...>" --> DLT["Parse Delta Candidate Bundle"]
    end

    subgraph StateUpdate ["Phase 2: State Fold & Snapshot Update"]
        ADM --> TRANS["State Transition sigma -> sigma'"]
        DLT --> TRANS
        TRANS --> SNAP["Normalized Snapshot: regime<data:d,forms:f,insts:i,rules:r>"]
    end

    subgraph Evaluation ["Phase 3: Requirement & Obstruction Audit"]
        SNAP --> IMP{Imposed Requirements Satisfied?}
        IMP -- No --> OBST["Active Obstruction: Evaluate Minimal Deltas"]
        OBST --> BRANCH{Reading Profile Selection}
        BRANCH -- Reading L --> QUOT_L["Quotient over Language Models (3 classes)"]
        BRANCH -- Reading F --> QUOT_F["Quotient over Form Graphs (5 classes)"]
        QUOT_L --> RES["Admitted Resolving Branch"]
        QUOT_F --> RES
        RES --> TRANS
        IMP -- Yes --> SEAL["Strategy G10: Terminal Receipt Sealing"]
    end
```

---

### Diagram 3.2: Reading L vs Reading F Quotient Branching

```text
                                  Imposed Requirement Obstruction
                                                 |
                                                 v
                                  Candidate Search Space (Delta)
                                                 |
                         +-----------------------+-----------------------+
                         |                                               |
                         v                                               v
                 Reading L Evaluation                            Reading F Evaluation
             (Language Relational Quotient)                  (Form Structural Multiplicity)
                         |                                               |
          +--------------+--------------+                 +--------------+--------------+
          |              |              |                 |    |    |    |    |         |
          v              v              v                 v    v    v    v    v         v
       Class L1       Class L2       Class L3            F1   F2   F3   F4   F5      (Higher
     (3 tied min)   (3 tied min)   (3 tied min)        (5 tied under item count)      Arities)
```

---

## 4. Comprehensive Strategy Inventory (G1 through G10)

```text
+----------------------------------------------------------------------------------------------------------+
|                                      GENESIS STRATEGY DISPATCH MATRIX                                    |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
| ID  | Name                       | Target Stratum        | Input Pattern         | Output Form           |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
| G1  | Presentation-Admission Br. | Stratum 1 (Event)     | `supply(t)`           | `admit_datum(t)` lift |
| G2  | Candidate Delta Fold       | Stratum 2 (Delta)     | `delta<items>`        | Transitioned state    |
| G3  | Snapshot Normalization     | Stratum 2 (Regime)    | Raw counter tuple     | Canonical snapshot    |
| G4  | Reading L Reduction        | Stratum 3 (Quotient)  | Candidate set         | L-isomorphism classes |
| G5  | Reading F Reduction        | Stratum 3 (Quotient)  | Candidate set         | F-isomorphism classes |
| G6  | Directed Cut Formation     | Stratum 1 (Token)     | `admit_inst(k,[a,b])` | Cut `<a->b>`          |
| G7  | Occurrence Deduplication   | Stratum 2 (Regime)    | Repeated token        | Dedup vs Occur split  |
| G8  | Impose Requirement Audit   | Stratum 3 (Contract)  | `impose(d1, d2)`      | Satisfied or Defect   |
| G9  | Minimal Branch Selection   | Stratum 3 (Decision)  | Tied minimal set      | Selected branch / fork|
| G10 | Terminal Receipt Sealing   | Stratum 4 (Protocol)  | Irreducible regime    | Certified receipt     |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
```

---

### Strategy G1: Presentation-Admission Bridge
- **Target Stratum:** Stratum 1 (Event Stream).
- **Trigger Precondition:** An external presentation `supply(t)` arrives and caller requests internal carrier participation.
- **Redex Pattern:** `supply(t)`.
- **Rewrite Rule:**
  $$\text{supply}(t) \quad \xrightarrow{\text{G1}} \quad \langle\langle\text{presentation}\rangle \langle t \rangle\rangle \mathbin{\Vert} \text{admit\_datum}(t)$$
- **Operational Invariant:** `supply(t)` alone does not increment the datum counter $d$. Increment occurs only upon successful evaluation of `admit_datum(t)`.

---

### Strategy G2: Candidate Delta Application
- **Target Stratum:** Stratum 2 (Delta State Fold).
- **Trigger Precondition:** A candidate response packet `delta<c1; c2; ...>` is admitted for execution against current regime state $\sigma$.
- **Redex Pattern:** $\operatorname{apply}(\sigma, \texttt{"delta<"} c_1 \mathbin{;} \dots \mathbin{;} c_m \texttt{>"})$.
- **Rewrite Rule:**
  $$\sigma \quad \xrightarrow{\text{G2}} \quad c_m( \dots (c_1(\sigma)) \dots )$$
- **Operational Invariant:** All items in the bundle must be valid candidate constructors (`NewDatum`, `NewForm`, `NewInst`, `NewRuleAll`). Execution is atomic and rolls back fail-closed on constraint violation.

---

### Strategy G3: Regime Snapshot Normalization
- **Target Stratum:** Stratum 2 (Regime Snapshot).
- **Trigger Precondition:** An updated regime state $\sigma = (D, F, I, R)$ requires serialization to wire.
- **Redex Pattern:** Internal state tuple $(|D|, |F|, |I|, |R|)$.
- **Rewrite Rule:**
  $$(d, f, i, r) \quad \xrightarrow{\text{G3}} \quad \texttt{"regime<data:"} \mathbin{\Vert} d \mathbin{\Vert} \texttt{",forms:"} \mathbin{\Vert} f \mathbin{\Vert} \texttt{",insts:"} \mathbin{\Vert} i \mathbin{\Vert} \texttt{",rules:"} \mathbin{\Vert} r \mathbin{\Vert} \texttt{">"}$$
- **Operational Invariant:** Counters are non-negative monotonically increasing integers formatted strictly without extraneous spaces.

---

### Strategy G4: Reading L Isomorphism Quotient Reduction
- **Target Stratum:** Stratum 3 (Language Quotient).
- **Trigger Precondition:** Multiple candidate delta bundles are evaluated under Reading L.
- **Redex Pattern:** Candidate set $\{\Delta_1, \dots, \Delta_k\}$.
- **Rewrite Rule:**
  $$\{\Delta_1, \dots, \Delta_k\} \quad \xrightarrow{\text{G4}} \quad \{ [\Delta]_L \mid \Delta \in \mathcal{C} / \equiv_L \}$$
- **Operational Invariant:** Partitions candidates by observable relational language models; collapses syntactically distinct representations that induce identical theories.

---

### Strategy G5: Reading F Multiplicity Normalization
- **Target Stratum:** Stratum 3 (Form Structure).
- **Trigger Precondition:** Candidates evaluated under Reading F for structural form counting.
- **Redex Pattern:** Candidate set $\{\Delta_1, \dots, \Delta_k\}$.
- **Rewrite Rule:**
  $$\{\Delta_1, \dots, \Delta_k\} \quad \xrightarrow{\text{G5}} \quad \{ [\Delta]_F \mid \Delta \in \mathcal{C} / \equiv_F \}$$
- **Operational Invariant:** Preserves form entity multiplicities; distinguishes relational structures with differing internal form allocations.

---

### Strategy G6: Directed Cut Formation
- **Target Stratum:** Stratum 1 (Token Inscription).
- **Trigger Precondition:** An instance of a binary relation form $k$ between data tokens $a$ and $b$ is admitted.
- **Redex Pattern:** $\text{admit\_inst}(k, [a, b])$.
- **Rewrite Rule:**
  $$\text{admit\_inst}(k, [a, b]) \quad \xrightarrow{\text{G6}} \quad \langle a \to b \rangle$$
- **Operational Invariant:** The cut token $\langle a \to b \rangle$ serves as the bridge between Genesis relational instances and the $S(n)$ Stage 3 directed cut presentation.

---

### Strategy G7: Deduplication and Occurrence Splitting
- **Target Stratum:** Stratum 2 (Regime State).
- **Trigger Precondition:** An admission event targets a token string that already exists in $D$.
- **Redex Pattern:** $\text{admit\_datum}(t)$ where $t \in D$.
- **Rewrite Rule:**
  - Under *deduplication policy:* $\sigma \to \sigma$ (no duplicate datum added; counter $d$ unchanged).
  - Under *occurrence policy:* $\sigma \to (D \cup \{t_{\text{fresh}}\}, F, I, R)$ (distinct occurrence admitted with fresh internal address).
- **Operational Invariant:** The active policy (dedup vs occurrence) must be declared in the regime header. Silent policy switching is prohibited.

---

### Strategy G8: Impose Requirement Satisfaction Audit
- **Target Stratum:** Stratum 3 (Contract Enforcement).
- **Trigger Precondition:** An impose directive `impose(d1, d2)` is evaluated against regime state $\sigma$.
- **Redex Pattern:** $\operatorname{check}(\sigma, \text{impose}(d_1, d_2))$.
- **Rewrite Rule:**
  $$\operatorname{check}(\sigma, \text{impose}(d_1, d_2)) \quad \xrightarrow{\text{G8}} \quad \begin{cases}
  \langle\langle\text{status}\rangle \langle\text{satisfied}\rangle\rangle & \text{if } \operatorname{Sat}(\sigma) \\
  \langle\langle\text{obstruction}\rangle \langle d_1 \rangle \langle d_2 \rangle\rangle & \text{otherwise}
  \end{cases}$$
- **Operational Invariant:** Evaluates fail-closed; active obstructions block terminal certification.

---

### Strategy G9: Minimal Response Branch Selection
- **Target Stratum:** Stratum 3 (Decision Protocol).
- **Trigger Precondition:** Multiple minimal candidate responses tie under the declared cost measure $\mu$.
- **Redex Pattern:** $\mathcal{C}_{\min} = \{\Delta_1, \dots, \Delta_m\}$ with $m > 1$.
- **Rewrite Rule:**
  $$\mathcal{C}_{\min} \quad \xrightarrow{\text{G9}} \quad \langle\langle\text{fork}\rangle \langle\Delta_1\rangle \dots \langle\Delta_m\rangle\rangle \quad \text{or} \quad \Delta^* \text{ under declared tie-breaker}$$
- **Operational Invariant:** Prevents claiming that one arbitrary minimal branch is uniquely forced by the seed. The existence of tied alternatives must be recorded.

---

### Strategy G10: Sealed Regime Terminal Receipt
- **Target Stratum:** Stratum 4 (Protocol Coordination).
- **Trigger Precondition:** All imposed requirements are satisfied, no active redexes remain, and regime state is quiescent.
- **Redex Pattern:** Quiescent regime state $\sigma_{\text{final}}$.
- **Rewrite Rule:**
  $$\sigma_{\text{final}} \quad \xrightarrow{\text{G10}} \quad \langle\langle\text{cert}\rangle \langle\operatorname{wire}(\sigma_{\text{final}})\rangle \langle\text{receipt}\rangle\rangle$$
- **Operational Invariant:** Seals the evaluated regime state into an immutable verification receipt carrying `AuthorityEffect: None`.

---

## 5. Concrete Worked Rewriting Traces

### Trace 1: From Ground Presentation to Admitted Mark and Pair
**Initial State:** Regime is unpopulated:
```text
regime<data:0,forms:0,insts:0,rules:0>
```
**Step 1:** External presentation arrives:
```text
supply(<>)
```
Apply Strategy G1: State remains unchanged:
```text
regime<data:0,forms:0,insts:0,rules:0>
```
**Step 2:** Caller issues datum admission for mark `a`:
```text
admit_datum(<a>)
```
Apply Strategy G2 / G3:
```text
regime<data:1,forms:0,insts:0,rules:0>
```
**Step 3:** Caller issues datum admission for mark `b`:
```text
admit_datum(<b>)
```
Apply Strategy G3:
```text
regime<data:2,forms:0,insts:0,rules:0>
```
**Step 4:** Caller admits binary form (arity 2):
```text
admit_form(2)
```
Apply Strategy G3:
```text
regime<data:2,forms:1,insts:0,rules:0>
```
**Step 5:** Caller instantiates relation between `a` and `b`:
```text
admit_inst(1,[1,2])
```
Apply Strategy G6: Generates directed cut `<a->b>`:
```text
regime<data:2,forms:1,insts:1,rules:0>
```
**Terminal State:**
```text
regime<data:2,forms:1,insts:1,rules:0>
```
*Receipt:* `<<cert><regime<data:2,forms:1,insts:1,rules:0>><<tokens><<a>><b>><<cut><a->b>>>>`

---

### Trace 2: Candidate Delta Execution Resolving Imposed Requirement
**Initial State:**
```text
regime<data:2,forms:1,insts:0,rules:0>
```
**Imposed Requirement:** Require connected instance between datum 1 and datum 2:
```text
impose(1,2)
```
Audit (Strategy G8): No instances exist ($i=0$). `Sat` fails $\implies$ Active Obstruction.
**Admitted Candidate Delta:**
```text
delta<NewInst(1,[1,2])>
```
Apply Strategy G2 (Candidate Delta Fold):
1. Execute `NewInst(1,[1,2])`: $i \leftarrow 0 + 1 = 1$.
2. State updates to:
   ```text
   regime<data:2,forms:1,insts:1,rules:0>
   ```
3. Re-audit `impose(1,2)`: Instance $(1,[1,2])$ is present $\implies$ `Sat` is true.
4. Obstruction discharged.
**Terminal State:**
```text
regime<data:2,forms:1,insts:1,rules:0>
```

---

### Trace 3: Reading L vs Reading F Divergence on Tied Minimal Response
**Context:** First nontrivial separability requirement on a binary relation.
**Candidate Search:** Under cost measure $\mu = \text{total items in } \Delta$:
- Minimal cost $\mu^* = 3$ items.
- Multiple candidate bundles achieve $\mu^* = 3$:
  - $\Delta_A$: `delta<NewDatum; NewInst(1,[1,2]); NewInst(1,[2,1])>`
  - $\Delta_B$: `delta<NewForm(2); NewInst(2,[1,1]); NewDatum>`
  - $\Delta_C$: `delta<NewRuleAll(1); NewDatum; NewInst(1,[1,2])>`
**Evaluation under Reading L (Strategy G4):**
- $\Delta_A$ and $\Delta_B$ evaluate to distinct language theories.
- Evaluator partitions minimal responses into **three non-isomorphic classes**.
**Evaluation under Reading F (Strategy G5):**
- Distinguishes internal form allocations.
- Evaluator partitions minimal responses into **five non-isomorphic classes**.
**Conclusion:**
Evaluator records that no single continuation is uniquely forced by the initial regime, documenting the fork explicitly via Strategy G9.

---

## 6. Anti-Patterns and Refusal Catalog

| Anti-Pattern ID | Name | Violation Description | Evaluator Error Code |
|---|---|---|---|
| **AP-GEN01** | Presentation-Admission Conflation | Mutating regime state upon `supply(t)` without explicit admission. | `ERR_SUPPLY_STATE_MUTATION` |
| **AP-GEN02** | Unlicensed Diagonal Loop | Admitting self-loop instance $(R, [a, a])$ under irreflexive policy. | `ERR_DIAGONAL_VIOLATION` |
| **AP-GEN03** | Counter Regression | Decrementing or irregularly formatting snapshot counters. | `ERR_REGIME_COUNTER_REGRESSION` |
| **AP-GEN04** | Unearned Emergence Claim | Asserting that a candidate continuation is uniquely forced when tied alternatives exist. | `ERR_UNEARNED_UNIQUENESS` |
| **AP-GEN05** | Silent Quotient Collapse | Evaluating candidates without declaring whether Reading L or Reading F governs. | `ERR_UNDECLARED_READING_PROFILE` |
| **AP-GEN06** | Smuggled Arity Form | Instantiating relation tuple without prior `admit_form` or `NewForm`. | `ERR_UNADMITTED_FORM_ARITY` |
| **AP-GEN07** | Opaque Token Decomposition | Attempting to parse interior elements of `<a>` or `<ab>` prior to formal relational admission. | `ERR_UNLICENSED_DECOMPOSITION` |
| **AP-GEN08** | Unchecked Obstruction Seal | Emitting terminal certificate while an imposed requirement remains unsatisfied. | `ERR_UNSATISFIED_OBSTRUCTION` |

---

## 7. Claim Hygiene Quadrant

In accordance with the workspace Claim Hygiene Rule, the claims supported by this document are explicitly bounded:

1. **What this document supports:**
   - Formalizes the rewriting rules, transitions, and state representation for the Genesis grammar (`genesis.ebnf`).
   - Defines ten explicit rewrite strategies (G1 through G10) governing admission events, candidate delta applications, snapshot normalization, reading profiles, and terminal sealing.
   - Formulates exact mathematical definitions for the regime state monoid $\mathcal{S}_{\text{gen}}$, delta folds, requirement satisfaction, and tied minimal response branching.
   - Preserves the separation of presentation from internal admission, and documents the divergence between Reading L and Reading F.

2. **What this document does not support:**
   - Does not claim that Genesis constitutes an emergence model of physical reality.
   - Does not claim that any single minimal continuation is uniquely forced without an external, declared selection measure.
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **The narrowest defensible claim:**
   - Under the declared assumptions of `genesis.ebnf` and the pinned Genesis derivation records, strategies G1–G10 provide a deterministic, checkable rewrite specification for state transitions and candidate evaluations over $\Gamma_{\text{gen}}$.

4. **The next test needed:**
   - Run `py -3.12 omega_engine_education/documentation/001_genesis/code/check_genesis.py` to confirm grammar conformance across all Genesis starts.

---

## 8. Pilot Grounding & Ingress Rewrite Integration (Rewrite 08)

In the empirical benchmark harness [PFP dialect-sweep pilot](../../../../experiments/pfp/workflows/wf06_dialect_sweep/pilots/pilot_0000000), Genesis metatheoretic admission and candidate stream syntax is evaluated as Ingress Dialect `rewrite_08` (`seed_rewrite_08.yaml` and `p_star_rewrite_08.yaml`):

```text
delta<NewDatum;NewDatum;NewForm(1);NewForm(2);NewInst(1,[1,2]);NewInst(2,[3,1]);NewRuleAll(1)>
```

- **Governing Strategy:** Strategy G2 (Candidate Delta Application) and Strategy G8 (Impose Requirement Audit).
- **Dialect Tier:** Genesis Delta Wire (`genesis-delta-v1`).
- **Semantic Carrier:** `LinearSystem(dimension=2, field=Rational)` encoded via two datum tokens, two relational forms, two coefficient instances ($[1, 2]$ for $x + 2y = 5$ and $[3, 1]$ for $3x - y = 1$), and one closure rule.
- **Trace Diagnostic:** Without operator licensing or schema-level answer channels, raw scratchpads exhibit antiskill `antiskill_ghost_hypothesis_stack` (up to 105 conjecture markers in `rewrite_08_plain`). Under $P^*$ compilation, the prompt template binds the candidate stream within the SPK-001 policy envelope.
