# Codex task: Actors, intuition, institutions, and the economics of witnessed decisions

Prepared for Jeremy H. Carroll on 2026-10-31.

## Mission

Work in:
https://github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence

Develop the repository's research documentation and any existing documentation site/wiki to incorporate the ideas below. Produce a coherent research entry point, a precise finite mathematical core, a small executable demonstration, and an evidence-backed implementation report. Preserve the existing cognitive warfare, 4E cognition, actor, institutional, and superintelligence scope.

This is an implementation task, not a request for a proposal alone. Inspect the current checkout, applicable AGENTS.md files, README, papers, code, build configuration, wiki, and any site configuration before choosing file paths. Respect existing conventions and uncommitted work. Use a branch and a reviewable commit or draft PR. Do not change repository visibility or deploy a new public site as part of this task.

On 2026-10-31 the default-branch root contained only an initial README, a license, and ignore rules. The repository was private, had a wiki enabled, had no GitHub Pages deployment reported, and listed www.anomalon.com as its homepage. Refresh these facts: the wiki or other branches may contain substantial work. Do not infer that a title-only README means the whole project is empty. Do not modify anomalon.com merely because it is the homepage.

If no site implementation exists, build a useful Markdown research landing page and navigable research documents. Do not introduce a JavaScript web framework solely to display Markdown. If the wiki has an existing editorial structure, integrate into it and explain which files remain canonical. Avoid maintaining divergent copies of the same manuscript.

## Programme ownership: preserve this exactly

- Project Anomalon, codename Bolin, IS the Omega Engine: the integrated executable reasoning system, intended to incorporate the operational capabilities of all these programmes, including physics, economics, biology, and adaptive reasoning. It is not merely orchestration around independent products.
- This cognitive warfare repository owns actor/institution research, intuition models, institutional information economics, relevant proofs, experiments, and reference implementations.
- https://github.com/dbccpage/theory_of_adaptive_reasoning owns adaptive reasoning and Witnessed Constraint-Guided Repair (WCGR), including constraint-aware search, observation selection, reachability, and control research.
- https://github.com/dbccpage/omega_codex is the systematic foundational exposition, “The Omega Codex: Difference, Structure, and the World.” It connects Pre-Genesis, Genesis, S(n), MSS-N, Genesis Ongoing, WDP, mathematical structures, and physical models with explicit dependency and assumption ledgers.
- Existing Genesis, LGGR, PFP, and finite quantum research keep their own authoritative source locations. Cross-reference and reuse appropriate results.
- Research reference code can live in a specialist repository; its production capability is integrated into Anomalon. Assign one authoritative owner for any shared implementation and a versioned integration contract. Do not copy private engine code into a public repository or claim integration without an actual callable path and verification.

## Sources and custody

The discussion's source notes are:
1. ORPNI-002_contextual_presentations_invariance_institutions_2026-10-30.md
2. observer_relative_presentation_nonidentifiability_2026-10-30.md
3. LEVIN-001_witnessed_constraint_repair_genesis_agentic_ai_2026-10-30.md
4. LEVIN-002_wcgr_constraint_aware_tree_search_control_2026-10-30.md

Read them if supplied or available through authorized sources. They are working research notes, not established novelty or empirical-validation certificates. The specification below is sufficient to start if attachments are unavailable. Record missing source access explicitly.

Relevant source repositories verified against the authenticated GitHub repository API on November 15, 2026:
- https://github.com/dbccpage/19L57G1 — Genesis; especially research/actor_institution if still present.
- https://github.com/dbccpage/local_green_global_red_lggr — especially papers/012_rsi/030_institutions_that_can_know if still present.
- https://github.com/dbccpage/proposal_fidelity_protocol_pfp — public research and observation-cost contracts where present.
- https://github.com/dbccpage/theory_of_finite_quantum_mechanics — WDP and projection-related sources where present.
- https://github.com/dbccpage/anomalon — Project Anomalon and the integrated Omega Engine.

Re-resolve paths and pin commits. Earlier inspection located fixed and adaptive observation-cost code in PFP and Anomalon; this is a lead, not proof of the current tree or current callable functionality. Report inaccessible private sources rather than inventing their contents. Preserve attribution and license obligations.

Use synthetic institutional examples in outward-facing documentation. Personal dating-app observations in ORPNI motivated the formal construction but do not establish a platform mechanism or another person's intentions; they are unnecessary for the main research exposition.

## Research content to integrate

### 1. Actor-relative presentations and non-reciprocity

Define a presentation of actor B received by actor A under context c. Keep the A-observes-B and B-observes-A directions separately typed. Context may include policy, access, task, instrumentation, and history. A latent state is an admitted modeling object, not something witnessed merely by writing a symbol.

Implement two finite models with the same forward transcript and different reverse outputs. Demonstrate that the forward transcript cannot identify the reverse view unless a coupling assumption or independent receipt is added.

Distinguish:
- sampled presentations from an exhaustively enumerated family;
- a displayed claim from evidence for its content;
- observational equivalence from identity;
- a change of presentation from a demonstrated change in the subject;
- evidence compatibility within a model class from completeness of that class.

State the result as elementary model-relative non-identifiability. It does not establish universal unknowability, a metaphysical thesis, or a novel theorem by itself.

### 2. Task-relative sufficient evidence

Introduce three different targets:
- identifying an entire model/state;
- identifying the answer to a specified query;
- selecting an action valid across all remaining compatible models.

A task may be solvable while model identity remains unresolved.

For a finite presentation set P, a compression Q:P→D, and permitted-action sets A(p), prove:

A deterministic policy a:D→Actions satisfying a(Q(p))∈A(p) for every p exists
if and only if every nonempty fiber Q⁻¹(d) has a nonempty intersection of its permitted-action sets.

State all assumptions, including finiteness and how permitted-action sets were obtained. This elementary criterion is the mathematical starting point, not a novelty claim. For query identification, separately show the standard factorization condition: the query must be constant on each relevant fiber.

Keep policy validity separate from institutional authority to act. “A common permitted action exists under the model” does not establish that the executing actor has a mandate or that the empirical premises are true.

### 3. Why pairwise compatibility is insufficient

Use this exact fixture:

- A(m1) = {a,b}
- A(m2) = {b,c}
- A(m3) = {a,c}

Every pair intersects; the triple intersection is empty. A method checking only pairwise incompatibility misses the failure.

Represent minimal subsets with empty action intersection as conflict hyperedges, or use an equivalent exact checker. Explain that pairwise methods become sufficient only with additional assumptions that must be proved.

Do not claim to have invented the hyperedge/decision-region formulation. The contribution sought is the specific institutional, provenance, cost, and authorization model, subject to prior-art comparison.

### 4. Minimal witness acquisition and an executable cost example

Start with a deterministic, finite, explicit model family and positive-cost tests. Separate fixed test sets from adaptive policies. State worst-case minimax cost, expected cost, and regret as different objectives; implement one clearly before extending.

Use the action sets above and these tests:

- t1 costs 1 and returns (0,1,1) on (m1,m2,m3).
- t2 costs 10 and returns (0,0,1) on (m1,m2,m3).

After t1, the possible sets are {m1} or {m2,m3}. The first permits a or b; the second has common action c. Thus safe action selection has worst-case observation cost 1. Full state identification requires worst-case cost 11 with these available tests. Zero tests cannot select a common valid action.

For the bounded adaptive oracle, define V(K)=0 when K has a common permitted action. Otherwise consider only informative tests and minimize test cost plus the maximum child cost over nonempty outcomes. Return an explicit no-solution result when no available test can resolve a conflicting family. Define test reuse and path-budget rules.

Distinguish three outcomes:
1. certified actionable under stated assumptions;
2. unresolved within the resource budget;
3. impossible relative to the declared witness family, supported by a separate certificate.

Use an independent receipt checker; do not call a solver's self-reported success a verification.

### 5. The emerging economics programme

Develop a clearly labeled candidate economics of acquiring, preserving, transmitting, and evaluating decision-relevant distinctions.

Separate:
- who pays for witness acquisition and verification;
- who pays delay, error, and appeal costs;
- who controls the presentation/compression;
- who benefits from a decision;
- who has authority to authorize it;
- whether evidence is retained for future tasks.

A candidate objective can include acquisition, verification, retention, delay, decision loss, and appeal cost. Define units, constraints, and any probabilities used. No expected-loss calculation without an explicit distribution or stated uncertainty model.

Distinguish a planner's objective from individual actors' incentives. Study how private cost savings can shift verification or error costs to others. To claim an equilibrium result, specify players, actions, information, utilities, and equilibrium concept. A cost accounting example alone is not an equilibrium theorem.

Develop provenance retention as a possible option value for future queries. Provide a finite task-switch example where two compressed records are sufficient for today's action but insufficient for tomorrow's action; retained receipts can repair the loss. Do not claim retention is always optimal—its costs may exceed its benefit.

Candidate measurable predictions:
- more aggressive compression can lower current handling costs and increase later correction costs in specified environments;
- shifting error costs away from a decision maker may weaken incentives to acquire evidence;
- task-relative acquisition can outperform full identification when several compatible models permit a shared action;
- changing the task can invalidate a previously adequate compression.

Test each against counterexamples and boundary cases. Keep mathematical results, simulation results, and claims about actual institutions separate.

### 6. Intuition as a researchable actor mechanism

Introduce an explicit WORKING HYPOTHESIS: intuition can be modeled as a learned, compressed proposal mechanism that ranks hypotheses, candidate actions, or useful tests from incomplete context.

It need not expose every intermediate step to be useful. It also does not discharge the evidence and authority obligations of acting on a proposal.

Separate proposal quality, calibration, acquisition cost, decision quality, explanation quality, and authorization. An intuitive proposal can be correct without a sufficient explanation; a persuasive explanation can accompany an incorrect proposal.

Design a small comparison among:
- uniform proposal order;
- an intuition-like learned or cached ranking;
- evidence-directed test selection;
- intuition plus independent witness checking.

Use equal information and total resource budgets, including training/precomputation where relevant. Test distribution shift and an intentionally misleading ranking. Preserve unresolved branches; do not treat a heuristic's low score as an impossibility certificate.

Do not relabel intuition as proven optimization, quantum computation, or an established biological mechanism. If the current actor theory offers a different definition, reconcile it explicitly instead of silently replacing it.

### 7. Institutional knowledge and limits of superintelligence

Explain how retained presentations, receipts, and correspondence rules can allow a collective institution to answer queries that no individual actor can answer from its own evidence.

Also show when aggregation destroys a needed distinction. Keep acquisition, retention, correspondence, evaluation, and authorization distinct.

A formal proof can certify a conditional theorem; it cannot supply a missing external observation merely by being a proof. State limits relative to a specified evidence channel, admissible interventions, and model class. Do not inflate a finite underdetermination example into a universal theorem that superintelligence is impossible.

Connect this to cognitive warfare through presentation control, provenance loss, disputed evidence, and institutional resilience. Use synthetic cases and analytic models. The central deliverable is a defensible theory of information and action.

### 8. Bridge to adaptive reasoning and Omega

Cross-reference WCGR as Witnessed Constraint-Guided Repair. It combines evidence-compatible models, active tests, witnessed constraints, permitted repairs, and proposals for structural enlargement.

Preserve the distinction among syntactically imaginable configurations, constraint-satisfying states, reachable trajectories, and epistemically compatible models. Unknown feasibility is not witnessed impossibility.

Levin's work is biological motivation. It does not establish that planarians execute this software algorithm or that their adaptation solves an unconstrained combinatorial search.

Specify the future engine interface using typed request/receipt contracts: task query, presentation context, model assumptions, witness catalog and costs, constraint provenance, admissible actions, authority policy, budget, chosen test/action, rejected alternatives, residual uncertainty, and replay reference.

Use an integration-status table: specified, implemented, independently checked, integrated, callable, validated. Advance each cell only with evidence. A research demo is not proof of Anomalon integration.

## Deliverables

Choose paths to match the existing repository. At minimum deliver:

1. A substantive README and “start here” route explaining the project and its relationship to Omega Codex, Theory of Adaptive Reasoning, and Anomalon.
2. A research document developing the actor/presentation/institution/economics model with the finite statements above.
3. A claim ledger: stable ID, statement, status, assumptions, source, proof or executable evidence, empirical obligations, and novelty status.
4. A small runnable finite Python demonstration, machine-readable fixtures, and meaningful tests. Reuse existing language/tooling where appropriate; prefer Windows-compatible commands.
5. Formal Lean statements/proofs if a Lean project already exists or a minimal coherent setup is justified. No sorry, admit, or unreported extra axioms. If formalization cannot be checked, label it unverified and retain a complete prose proof.
6. A source map and prior-art comparison.
7. A research-to-Anomalon integration contract, without pretending engine work was completed.
8. Updated navigation in an existing site/wiki if accessible and within scope; otherwise provide the exact missing access and a reviewable patch or content file.
9. A final change report with commands actually run, results, unresolved obligations, branch/commit, and PR if created.

Do not turn the project into an encyclopedia in one change. Deliver the coherent finite core and mark later economics and empirical extensions as an explicit research agenda.

## Prior art and originality

Consult primary sources and give precise bibliographic links. At minimum compare with:
- Blackwell's comparison of experiments and statistical decision theory;
- costly state verification, including Townsend;
- rational inattention, including Sims;
- information design/mechanism design and bounded rationality;
- decision-region determination and hyperedge cutting, especially Javdani et al., “Near Optimal Bayesian Active Learning for Decision Making,” AISTATS 2014:
  https://proceedings.mlr.press/v33/javdani14.html
- constrained planning, active learning, reachability, and counterexample-guided refinement for the WCGR interface.

Identify what is established background, what is an application or reformulation, and what remains a candidate contribution. Reuse appropriate results. New terminology or formalization is not by itself proof of mathematical novelty.

## Acceptance checks

- The two reverse-view countermodels have identical forward evidence and disagree on the chosen reverse query.
- A valid independent receipt separates them; an irrelevant receipt does not.
- The fiber criterion passes exhaustive small cases checked against enumeration of deterministic policies.
- The three-way conflict is detected even though every pair overlaps.
- The exact two-test fixture yields action-selection cost 1 and full-identification worst-case cost 11.
- An unsplittable conflicting family produces no-solution relative to the available tests; budget exhaustion remains distinct.
- A feasible common action does not bypass an absent authority mandate.
- Misleading intuition cannot silently prune a still-compatible model.
- A constant presentation/extraction map does not earn an informative-knowledge claim merely by being invariant.
- Task changes trigger rechecking of compression sufficiency.
- Receipts retain assumptions and residuals; independent replay detects tampering or an unjustified model exclusion.
- README, site/wiki, mathematical statements, executable behavior, and claim ledger agree.
- All “proved,” “tested,” “integrated,” and “validated” labels have the corresponding evidence.

## Repository metadata

The following is a prepared metadata change set, not evidence that it has already been applied. If these fields are already present, verify them without unnecessary writes. The owner has requested these description/topic updates for all three repositories. Change only description and topics; preserve visibility, homepage, permissions, and other settings. Check current metadata first and use a supported authenticated GitHub API or CLI. If your connection lacks repository-administration capability, report the blocked fields instead of substituting README text for an About update.


```json
[
  {
    "repo": "dbccpage/omega_codex",
    "description": "The Omega Codex: Difference, Structure, and the World. A systematic research exposition from Pre-Genesis and Genesis through S(n), MSS-N, WDP, mathematical structures, and physical models, with explicit assumptions, proofs, witnesses, and open obligations.",
    "topics": [
      "omega-codex",
      "omega-engine",
      "mathematical-foundations",
      "primitive-difference",
      "genesis",
      "witnessed-difference",
      "formal-epistemology",
      "formal-methods",
      "lean4",
      "type-theory",
      "category-theory",
      "homotopy-type-theory",
      "mathematical-physics",
      "finite-mathematics",
      "knowledge-representation",
      "philosophy-of-science"
    ]
  },
  {
    "repo": "dbccpage/theory_of_adaptive_reasoning",
    "description": "Research on adaptive reasoning and Witnessed Constraint-Guided Repair (WCGR): evidence-guided search, active observation, reachability, control, and explicit repair obligations. Connects Genesis and WDP to algorithms intended for integration into Anomalon's Omega Engine.",
    "topics": [
      "adaptive-reasoning",
      "constraint-solving",
      "constraint-guided-repair",
      "active-learning",
      "automated-reasoning",
      "decision-theory",
      "tree-search",
      "reachability-analysis",
      "control-theory",
      "explainable-ai",
      "agentic-ai",
      "formal-methods",
      "witnessed-difference",
      "omega-engine",
      "model-based-reasoning",
      "counterexample-guided-refinement"
    ]
  },
  {
    "repo": "dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence",
    "description": "Research on actors, intuition, institutions, cognitive warfare, and limits of superintelligence: observer-relative presentations, information loss, witness costs, incentives, and defensible decisions. Developing an economics of knowledge, evidence, and institutional action.",
    "topics": [
      "cognitive-warfare",
      "cognitive-science",
      "embodied-artificial-intelligence",
      "cognitive-modeling",
      "cognitive-systems",
      "artificial-super-intelligence",
      "limits-of-intelligence",
      "information-economics",
      "institutional-economics",
      "decision-theory",
      "bounded-rationality",
      "theory-of-actors",
      "nash-equilibrium",
      "presentation-families",
      "relational-models",
      "compression",
      "epistemology",
      "intuition",
      "knowledge",
      "omega-engine"
    ]
  }
]
```

