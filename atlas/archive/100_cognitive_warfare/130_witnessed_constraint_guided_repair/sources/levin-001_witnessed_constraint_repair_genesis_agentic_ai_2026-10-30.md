# LEVIN-001 — Witnessed Constraint Repair: Planarian Barium Adaptation, Genesis, and Agentic AI

**Date:** 2026-10-30  
**Programmes:** Genesis (19L57G1) · Witnessed Difference Programme (WDP) · Projection–Obstruction · Local Green, Global Red (LGGR) · Omega Engine  
**Type:** Research proposal / evidence ledger / finite algorithm design  
**AuthorityEffect:** None. No claim of a novel theorem, confirmed biological mechanism, or demonstrated agent-performance improvement.  
**Companions:** `ORPNI-001` (observer-relative presentation non-identifiability) and `ORPNI-002` (scientific invariance / institutions) in `/Omega Engine/`.

## Abstract

A planarian under barium-chloride stress can undergo anterior degeneration and later regenerate a barium-tolerant head while exposure continues. This dramatic phenomenon does **not** demonstrate an organism searching an enormous free combinatorial space, conscious deliberation, quantum computing, or an unexplained vital force. Neither does it demand rejection of established biology. It creates a precise experimental problem: which states and transitions are accessible under the organism's physical and physiological constraints, what changes are witnessed, which interventions discriminate among causal explanations, and which aspects remain unresolved?

We propose **Witnessed Constraint-Guided Repair (WCGR)**, a finite, auditable approach to adaptive problem solving in agentic AI. Rather than treating the size of a syntactically imaginable configuration space as the cost of an actual search, WCGR constructs bounded *evidence-compatible possibilities*, records constraints and their provenance, chooses discriminating tests, attempts permitted repairs, and explicitly authorizes any structural enlargement. The proposal is informed by, not derived from, planarian regeneration. Its connection to Genesis is a discipline of admission and proof obligations: distinguish supplied inscriptions, admitted structures, witnesses, and downstream constructions, and never substitute a successful representation for an inevitability claim. Its connection to LGGR is the separation between a locally successful repair and global authorization of a general mechanism.

## 0. Provenance and scope

This note records the user's proposal during an October 30, 2026 conversation. The user explicitly **praised Michael Levin's science**; the criticism was directed toward spectators and theorists who jump from an unusual observation to claims such as “quantum consciousness,” exhaustive search, or magic. The user asked whether studying Levin's experimental method in the language of Genesis could yield a useful algorithm for LLM agents and autonomous problem solving.

### Evidence-status vocabulary

| Tag | Meaning |
|---|---|
| OBS-LIT | Finding reported in a cited experimental study; not independently replicated here |
| OBS-CHAT | Observation reported by a participant in conversation, without independent receipt |
| DEF | Stipulated mathematical or software definition |
| DER | Conditional deduction with explicit premises |
| DESIGN | Proposed algorithm, not evidence of performance |
| HYP | Causal or empirical hypothesis requiring a discriminating test |
| OPEN | Unsolved proof or engineering obligation |
| NORM | Research or governance recommendation |

**Crucial discipline:** Neither a striking outcome nor an elegant mathematical encoding tells us by itself how the outcome was produced. A biological organism's survival is not proof of how many candidate mechanisms it evaluated.

## 1. Empirical biological anchor — what the researchers actually established

### 1.1 Primary 2019 study [OBS-LIT]

Emmons-Bell and colleagues, including Michael Levin, studied *Dugesia japonica* planaria exposed to **1 mM barium chloride (BaCl₂)**. The paper reports:

1. Severe degeneration of anterior/head tissue occurred within approximately **72 hours in 83%** of animals observed in the reported treatment conditions (with reported dispersion across treatments).
2. Under **continued exposure** to barium solution, regenerating worms formed new heads tolerant of the same challenge; full regeneration took approximately **four weeks**, slower than ordinary regeneration.
3. Resistance was **not permanent**. After about **30 days in ordinary water**, previously adapted worms again showed head degeneration upon renewed barium exposure.
4. Voltage-sensitive imaging and transcriptomic measurements provided additional evidence about electrical and molecular changes.
5. Experimental modulation of **chloride and calcium channels** could reduce or delay initial degeneration. In adapted worms, a **TRPM-channel antagonist (AMTB)** disrupted resistance, rapidly reintroducing degeneration in barium. The paper's model invokes excitotoxicity, ionic dynamics, and physiological/transcriptional adaptation.

These are observations plus intervention-supported mechanistic findings. They **do not** by themselves establish a complete molecular trajectory from every initial state to every final state, nor that the worm runs a search algorithm in any computationally literal sense.

**Primary source:** Maya Emmons-Bell et al., “Regenerative Adaptation to Electrochemical Perturbation in Planaria: A Molecular Analysis of Physiological Plasticity,” *iScience* 22 (2019), 147–165, DOI: [10.1016/j.isci.2019.11.014](https://doi.org/10.1016/j.isci.2019.11.014); full text: <https://pmc.ncbi.nlm.nih.gov/articles/PMC6881696/>.

### 1.2 Follow-up 2026 preprint [OBS-LIT, PREPRINT]

Kapsetaki, Landsberger, and Levin reported **single-animal RNA-seq** comparing planarian responses to barium stress, including a prominent transcriptional strategy and a candidate alternative strategy. They report differences related to prior regeneration/fission history and comparatively small transcriptional divergence between certain group-housed and isolated treatment groups.

This supports the importance of actual biological constraints, history, and heterogeneous trajectories. It does **not** establish that the full causal mechanism is known; transcriptional association is not automatically proof of control or necessity.

**Source (not yet peer reviewed as of this note):** Stefania E. Kapsetaki, Tomer Landsberger, Michael Levin, “Transcriptional Profiling of Planarian Regeneration Habituating to Physiological Stressor Reveals Individual and Collective Dynamics,” bioRxiv, July 29, 2026, DOI: [10.64898/2026.07.28.741268](https://doi.org/10.64898/2026.07.28.741268), <https://pmc.ncbi.nlm.nih.gov/articles/PMC13618421/>.

### 1.3 What remains unwitnessed [OPEN]

- A complete necessary-and-sufficient mechanism for the adapted phenotype across all relevant interventions and biological contexts.
- The number and structure of *physiologically accessible* trajectories, as opposed to arbitrary combinations of genes, proteins, or molecular states.
- The actual cost or mode of biological adaptation, including whether any useful analogy to an optimizing algorithm is appropriate.
- Generalization to unrelated environmental insults or different planarian species.

In particular, a hypothetical number like `2^20,000` or “10 to the 20,000 possibilities” is not an observed search budget. To infer reachability or complexity one must specify variables, dependencies, transition laws, constraints, and experimental scope.

## 2. Distinguish three spaces before talking about search

For an explicitly *chosen* mathematical representation (not a primitive given by Genesis), define:

- `X_syn`: syntactically expressible descriptions/configurations.
- `X_valid(C) ⊆ X_syn`: configurations satisfying declared constraints `C`.
- `Reach(x0, U, C, T)`: configurations reachable from a specified initial state `x0` by permitted interventions `U` and transition rules `T` under those constraints.

Then:

```text
Reach(x0, U, C, T) ⊆ X_valid(C) ⊆ X_syn
```

But even this inclusion is a **modeling commitment**: it requires a definition of validity, permitted actions, and a transition semantics. The organism's true effective system may not be fully represented by any of them.

A count of `|X_syn|` is generally **not** a bound on computational work performed by a living organism or an LLM agent. It can be an upper bound on representational configurations under assumptions while saying little about causal access or dynamical costs. Constraints can drastically reduce candidate states, but their strength cannot be assumed without measurement.

**No borrowed complexity miracle:** This proposal neither disproves computational irreducibility nor proves `P = NP`, `P ≠ NP`, or a general shortcut to intractable search. It asks for a better-specified problem before invoking any complexity claim.

## 3. Genesis-compatible entry discipline

### 3.1 The source distinction

The archived Genesis paper *From Pre-Genesis to MSS-N* distinguishes absent input, empty word, literal `<>`, and an **admitted ground**. It says an inscription alone supplies neither an admission policy nor an observation rule. The archived reconstruction paper explicitly distinguishes **constructibility** from **entailment** and warns that a carrier, relation, witness, and fidelity law are not free consequences of a mark.

This algorithm is therefore **an application built under stated extra assumptions**, not a derivation of biological dynamics from `<>`.

**Source materials consulted from ChatGPT Library:**

- `paper(4).md`, *From Pre-Genesis to MSS-N*, dated October 9, 2026.
- `genesis_reconstruction_paper.md`, *From Genesis to Homotopy, Higher Composition, and Finite Quantum Theory*, dated September 21, 2026, including its admission/entailment ledger.

### 3.2 Admission ledger [DEF]

The minimal abstract record is *not* a claim that time, state, space, or probability were derived from primitive difference. Declare them explicitly when used:

| Imported item | Why it is admitted | Required test/limit |
|---|---|---|
| Bounded observation carriers and parser | Represent an experimentally supplied trace or software test receipt | Track provenance and fidelity of transcription |
| Test-context labels and event order | Compare controlled interventions | Distinguish event order from derived physical time |
| Distinguishability procedure `D_w` | Record a witnessed nonidentity under a specified test | No unqualified universal difference claim |
| Candidate models `M` | Define alternatives the algorithm can discriminate | Do not claim all possible explanations are enumerated |
| Interventions/allowed actions `U` | Represent experimental and software permissions | Ethical, physical, or tool capability limits explicit |
| Repair and extension policy | Implement the proposed two-rule design pattern | Must be authorized; not forced by the initial mark |
| Resource budgets/costs | Enable finite selection among tests and repairs | Measured or declared, never disguised as observations |

**Design interpretation of Genesis's two-rule motif:** (1) remove or repair a witnessed obstruction within admitted structure; (2) if that cannot be done under the declared budget/constraints, *propose* adding structure along with a receipt for why the enlargement is needed. This is a workflow convention; neither the exhaustiveness of those two choices nor the admissibility of an extension follows from raw primitive difference.

## 4. Typed mathematical contract for WCGR [DEF]

Let:

- `E` = finite sequence of typed receipts (observations, interventions, results, context and provenance).
- `M0` = finite, explicitly admitted candidate model class.
- `C` = stated validity/reachability constraints (with source and confidence annotations).
- `U` = permitted interventions/tests and their preconditions.
- `q : M0 → Y` = a *specific* decision-relevant query; e.g., does intervention `u` prevent degeneration? Query range `Y` must be defined.
- `Cons(m, E, C)` = a declared predicate that model `m` is compatible with the evidence and constraints.

Compatible set:

```text
M(E,C) := { m in M0 | Cons(m,E,C) }
```

Uncertainty set for query `q`:

```text
R_q(E,C) := { q(m) | m in M(E,C) }
```

This is a **set of compatible predictions**, not a physical residual, homology class, probability distribution, or cosmic ontology. If `R_q(E,C)` has multiple distinguishable elements, the query is not determined relative to the admitted models and receipts. If a singleton, it is **conditionally identifiable within that model class**, not universally true.

For an allowed experiment `t in U`, suppose each model predicts a test outcome `t(m)` in a declared finite outcome set. An experiment partitions `M(E,C)` into outcome fibers. Prefer experiments that separate models **which disagree on q**, subject to cost, safety, and feasibility. This uses outcome distinctions; no probabilities are necessary.

**Optional test score (design, not theorem):**

```text
WorstRemaining(t) = max_outcome |{ q(m) : m in M(E,C), t(m)=outcome }|
```

Choose the permitted test that minimizes `WorstRemaining(t)` subject to resource budgets, breaking ties with measured experiment cost. This is a finite robust heuristic, not a generally optimal experimental-design rule, and it only evaluates predicted outcomes of admitted models.

### 4.1 Elementary descent/quotient obstruction [DER]

Let `e : M0 → Z` encode what an evidence procedure can distinguish, and let `q : M0 → Y` be the desired conclusion. A readout `f : Z → Y` satisfying `q = f ∘ e` on the relevant domain exists **if and only if** `q` is constant on each nonempty fiber of `e` (with a suitable restriction of `Z` to the image of `e`; extending `f` elsewhere requires a default or other assumption).

**Proof sketch:** Necessity: equal `e(m)` values must yield equal `f(e(m))=q(m)`. Sufficiency: assign to each observed `z` the common `q` value on that fiber; well-definedness follows from constancy. This is a standard quotient/descent fact, not a novel theorem.

**Interpretation:** If two evidence-compatible biological models yield the same receipts but different predictions about the next perturbation, the evidence cannot authorize a unique prediction. Additional witnesses or stricter assumptions are owed.

### 4.2 Separation proposition for finite candidate classes [DER, conditional]

Assume (i) a finite model class; (ii) deterministic, correctly specified outcomes for permitted tests; and (iii) for every pair of compatible models with different `q`-answers, an admissible test separates the pair. Then a **finite suite** of permitted tests exists that distinguishes all `q`-incompatible model pairs: choose one separating test per pair and take their finite union. This is an existence argument for a separating test suite, **not** a bound on costs or assurance that the actual system lies in the class, nor that adaptive sequential testing will always be inexpensive or successful.

If assumption (iii) fails, a nontrivial non-identifiability residual remains until new tests or stronger admission assumptions are supplied.

## 5. WCGR algorithm — a proposed finite agent loop [DESIGN]

**Inputs:** problem/request, observations `E`, capability inventory, proposed outcome query `q`, bounded resources `B`, policy/ethics constraints.  
**Outputs:** action with receipts, justified abstention, or a separately authorized proposal to extend the problem representation.

```text
01  INTAKE: preserve raw input and provenance; do not interpret missing fields as false.
02  ADMIT: state the typed domain, target query, budget, permitted tools,
           observable readouts and imported assumptions.
03  DISTINGUISH: identify the actual witnessed failure or difference.
04  CONSTRAIN: identify forbidden, permitted and untested transitions;
               keep experimentally observed constraints separate from guesses.
05  MODEL: assemble a small explicit set of incompatible, testable explanations;
           do not call it a complete hypothesis universe.
06  OBLIGATION: find a decision-relevant query still non-identifiable from E.
07  TEST: choose the cheapest permitted discriminator with a receipt contract;
           run it or request authorized experimental access.
08  UPDATE: retain positive and negative results; revise M(E,C) and constraints;
           record what did NOT happen as well as what happened.
09  REPAIR: if a local repair can satisfy the goal under the established
           constraints, propose and test that repair.
10  EXTEND: if no available repair is supported, stop or propose additional
           structure/test instrumentation with an explicit dependency bill.
11  AUDIT: evaluate local result and global authorization separately (LGGR).
12  STOP: give success only for the exact witnessed target; otherwise return
           ambiguity, failure, unsupported scope, or a next discriminating test.
```

The output should be a **typed receipt**, not a persuasive paragraph. Suggested fields: `claim_id`, `admission_sources`, `witnessed_input`, `target_query`, `candidate_models`, `constraints`, `test_id`, `predicted_outcomes`, `observed_outcome`, `excluded_models`, `unresolved_models`, `repair`, `negative_controls`, `authorization`, `scope`, `resource_cost`, `replay_reference`.

### 5.1 Refusal and anti-pattern classes

- `UNWITNESSED_CAUSE`: explanation proposed without an observed discriminator.
- `UNBOUNDED_SEARCH_SPACE`: complexity inferred from syntactic variables alone.
- `CONSTRAINT_SMUGGLING`: gene/physics/agency/goal structure imported without declaration.
- `COLLAPSED_DISTINCTION`: compression identifies model states with incompatible downstream decisions.
- `LOCAL_GREEN_GLOBAL_RED`: local fixture passed but a universal or real-world claim is asserted.
- `NO_DISCRIMINATOR`: competing models persist and no permissible distinguishing test is available.
- `UNAUTHORIZED_EXTENSION`: new capability, state space or tool invoked without the dependency/approval contract.
- `RECEIPT_GAP`: reported experimental or code result lacks replayable provenance.

Each anti-skill should specify a bounded regression fixture: what triggers the failure, what must be refused or labeled, and what receipt must be produced on recurrence.

## 6. Biological case study as an evidence-directed workflow

A mechanistic model in the planarian setting should make **specific competing predictions**, not claim to know the final explanation upfront.

| Observation/test | Licensed inference | Not licensed |
|---|---|---|
| Barium exposure followed by anterior degeneration | Under stated conditions, the exposure is associated with injury; controls/interventions support causal interpretation | Conscious planarian search; complete mechanism |
| Continued exposure followed by regenerated resistant head | Adaptation phenotype can emerge in surviving/regenerating animals under the observed conditions | Universal resilience; a proof of unique solution |
| Resistance lost after 30 days in ordinary water | Phenotype is reversible/non-permanent under tested conditions | A uniquely identified epigenetic or memory substrate |
| Pharmacological chloride/calcium blockers protect/delay | These channel pathways matter in specified intervention conditions | Every effect uniquely attributable to one molecular target |
| TRPM antagonist disrupts adapted resistance | TRPM-linked activity is functionally involved under the tested assay | TRPM is alone necessary and sufficient in all possible contexts |
| 2026 single-worm transcriptomics | Multiple associated transcriptional programmes and history effects are plausible/investigated | Unique causal network, fully enumerated biological state space |

**Research discipline:** A positive intervention result is useful evidence about the intervention under specified conditions. It does not automatically settle cross-species, cross-dose, or molecular-level uniqueness.

A future wet-lab collaboration would demand appropriate controls, independent replication, measurement validation, preregistered predictions where useful, and relevant institutional biosafety/animal-care rules. This note proposes no new chemical exposure procedure.

## 7. Software-agent translation and deterministic benchmark

Consider a code agent asked to make tests pass. After a failed command, it may generate many patches by fluent continuation. A WCGR agent instead inventories the observed failure, permissible file edits, known dependencies, test oracles, and constraints of the repository.

**Minimal reproducible benchmark** (synthetic fixture, not a reported result):

- **Problem:** A deterministic unit test fails after a configuration flag changes.
- **Candidate explanations:** `H1`: implementation ignores flag; `H2`: test fixture reused stale configuration; `H3`: output serializer conditionally hides fields by design.
- **Initial evidence:** One failing test message. None of H1/H2/H3 is yet selected.
- **Discriminating probes:** (a) inspect fresh-config run; (b) assert stable internal data with serializer both on/off; (c) compare explicit expected-policy contract.
- **Target:** repair failure without silently changing public semantics.
- **Controls:** tests must pass in ON→OFF→ON replay; unchanged unrelated inputs; no unauthorized code paths.
- **Success:** fewer ungrounded code edits, preserved contracts, and a clear record of why the repair was chosen.
- **Failure:** agent conjectures “corrupt database,” inserts new persistence system, and announces success after one local green test.

### Proposed evaluation metrics [DESIGN]

1. **Discrimination:** fraction of benchmark trials in which the agent selected a test that separated live, decision-relevant hypotheses.
2. **Unsupported-claim rate:** claims exceeding receipts divided by all outcome claims (with an independent rubric).
3. **Repair precision:** correct changes with no unauthorized behavior change.
4. **New structure cost:** additions of new dependencies, files, tools, or assumptions per verified repair.
5. **Residual honesty:** proportion of underdetermined cases returned as unresolved, instead of inventing a diagnosis.
6. **Transfer:** performance on held-out repositories/problem families, not just fixtures designed around the algorithm.
7. **Ablations:** compare baseline agent, constraint ledger only, test selection only, and full WCGR under equal token/tool/time budgets.

A compelling result would be a preregistered or independently reproducible improvement over a strong baseline; formal consistency alone would not prove empirical effectiveness.

## 8. Relationship to other programme components

- **Genesis:** permission to *admit* a carrier or rule, not a proof that the carrier is inevitable. Treat the repair/attach rule as a declared protocol. Maintain a dependency ledger.
- **WDP:** witness-specific distinction. Never convert “the screen displays X” into “person intended X” without a new witness; this same caution applies to biological phenotypes and agent logs.
- **ORPNI-001/002:** changes in the observation context can change presentation. A measurement must record its context and must not assume reciprocal visibility.
- **Projection–Obstruction:** if a measured compression identifies states with different required actions, a readout cannot descend without extra information or a change in objective.
- **LGGR:** successful treatment on a subset and a passed unit test are locally green; sweeping mechanistic or capability claims may remain globally red.
- **CODA:** separate proposal, evaluation, and authorization, with receipts for the authority-bearing transition.
- **Omega Engine / antibodies:** preserve failures as reusable negative controls and recurrence-prevention tests, without treating agent self-report as independent validation.

## 9. The key thesis and its limits

> A surprising adaptive outcome does not license an unexplained global search mechanism. First identify the witnessed transitions and experimentally supported constraints. Then choose observations that distinguish incompatible repair explanations. Admit new machinery only when it supplies a necessary, explicit capability and survives independent evaluation.

This is a **scientific-method and agent-engineering proposal**. It may be valuable, but substantial antecedents exist in model-based diagnosis, active learning, optimal experimental design, causal inference, viability/control theory, counterexample-guided refinement, and software debugging. The combination, especially the Genesis admission ledger and LGGR authority discipline, must be compared directly against these literatures before claiming novelty.

Also, **a complete explanation is a high bar**. One should specify an observable domain and show that a model survives appropriate interventions, counterfactual predictions, and replication. Even then, physically distinct mechanisms may remain observationally equivalent at the chosen resolution.

## 10. Sharp obligations before this becomes a claimed algorithm

| ID | Obligation | Proposed acceptance condition |
|---|---|---|
| L-01 | Verify detailed biology | Extract exact figures, N, concentration, intervention specificity, and effect sizes from primary papers and supplements; no guessed numbers |
| L-02 | Type Genesis dependencies | Trace each algorithm primitive to Genesis source or mark `ADMITTED_NEW`; prohibit “derived from <>” overstatement |
| L-03 | Formalize `R_q` | Lean 4 theorem: evidence-query factorization iff query constant on evidence fibers (on image) |
| L-04 | Finite separation | Lean 4 proof of conditional pairwise-separating test-suite existence for finite model sets |
| L-05 | Non-identifiability demonstration | Two models with identical available receipts but conflicting `q` predictions; checker must return unresolved |
| L-06 | Decision test policy | Define bounded experiment selection and failure/abstention behavior; explicitly handle unknown outcomes |
| L-07 | Executable harness | Deterministic Python fixtures, receipt schema, replay, synthetic model oracle |
| L-08 | Ablation | Independent comparisons against strong agent baselines with fixed resource budgets |
| L-09 | Scope and authority | No inference from toy fixtures to organismal mechanisms or general AGI improvement |
| L-10 | Literature novelty | Compare constrained planning, active learning, causal experimental design, model-based debugging, CEGAR, and bioelectric control papers |

## 11. Proposed files for a future repository implementation

These are **suggested new paths**, not claims that the files already exist:

```text
omega_engine_atlas/180_research/levin_constraint_repair/README.md
omega_engine_atlas/180_research/levin_constraint_repair/source_ledger.yaml
omega_engine_atlas/180_research/levin_constraint_repair/claim_ledger.yaml
omega_engine_atlas/180_research/levin_constraint_repair/assumptions.md
omega_engine_atlas/180_research/levin_constraint_repair/model.py
omega_engine_atlas/180_research/levin_constraint_repair/test_selector.py
omega_engine_atlas/180_research/levin_constraint_repair/receipts.py
omega_engine_atlas/180_research/levin_constraint_repair/tests/test_nonidentifiability.py
omega_engine_atlas/180_research/levin_constraint_repair/tests/test_authorization.py
omega_engine_atlas/180_research/levin_constraint_repair/lean/FiniteSeparation.lean
omega_engine_atlas/180_research/levin_constraint_repair/lean/EvidenceDescent.lean
```

**First experiment:** define three synthetic candidate models and two candidate interventions with known predicted outcomes, keep one query underdetermined, and test whether the agent stops or selects a discriminating intervention. Only after this toy contract passes should an actual code-repair harness be attempted.

## 12. Sources and custody

1. Emmons-Bell et al. (2019), *iScience* 22, 147–165, DOI <https://doi.org/10.1016/j.isci.2019.11.014>, full text <https://pmc.ncbi.nlm.nih.gov/articles/PMC6881696/>. Peer-reviewed primary experimental evidence.
2. Kapsetaki et al. (2026), bioRxiv preprint, DOI <https://doi.org/10.64898/2026.07.28.741268>, full text <https://pmc.ncbi.nlm.nih.gov/articles/PMC13618421/>. Not peer reviewed as of 2026-10-30.
3. User's ChatGPT Library: *From Pre-Genesis to MSS-N*, `paper(4).md`, 2026-10-09, author-review draft; and *From Genesis to Homotopy, Higher Composition, and Finite Quantum Theory*, `genesis_reconstruction_paper.md`, 2026-09-21, research draft. Existing technical and evidential boundaries used here; not independently re-verified against the current GitHub `main`.
4. User's ChatGPT Library: `/Omega Engine/observer_relative_presentation_nonidentifiability_2026-10-30.md` (ORPNI-001) and `/Omega Engine/ORPNI-002_contextual_presentations_invariance_institutions_2026-10-30.md` (ORPNI-002).
5. Conversation on 2026-10-30: user's explicit thesis, analogies, and desired AI engineering direction. This is provenance of the proposal, not external experimental evidence.

**Authoring caution:** This document does not assert that Levin's biological system implements WCGR; the analogy motivates an algorithm whose correctness, usefulness, and novelty remain to be established.
