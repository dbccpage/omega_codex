---
id: LEVIN-002
title: "Witnessed Constraint-Guided Repair: From Tree Search to Reachability and Control"
date: 2026-10-30
status: research-draft
programme: [Omega Engine, Genesis, WDP, Projection-Obstruction, LGGR]
authority_effect: None
companion: LEVIN-001_witnessed_constraint_repair_genesis_agentic_ai_2026-10-30.md
---

# LEVIN-002 — Witnessed Constraint-Guided Repair: Tree Search, Reachability, and Control

**Research discussion and first engineering specification — 30 October 2026**  
**Status:** Preliminary mathematical design; no working implementation, biological explanation, universal performance claim, formal verification receipt, or novelty certification.  
**Working abbreviation:** **WCGR** (Witnessed Constraint-Guided Repair). The spoken shorthand “WGR” refers here to the same emerging proposal, not a separate algorithm.  
**Dependencies:** LEVIN-001 (biological analogy and general repair methodology); ORPNI-001/002 (observer-relative evidence); Genesis/Pre-Genesis and WDP; LGGR claim authorization.

## Executive claim

An agent solving a repair problem should not automatically search the Cartesian product of all imaginable parameters. It should determine which **transitions are admitted**, which are **excluded by witnessed constraints**, which are **unresolved**, and what further experiment would discriminate the remaining models. It can then search an explicitly scoped feasible subproblem, preserving the distinction between **candidate-state pruning**, **model uncertainty reduction**, and **actual physical dynamics**.

This could reduce search work, but a smaller tree alone proves nothing about solution quality. A successful algorithm must (a) produce usable repairs, (b) avoid discarding genuine solutions on weak evidence, (c) account for costs of intervention, observation, and authorization, and (d) beat specified baselines in reproducible tasks.

The guiding sentence is:

> Do not mistake the size of the representational possibility space for the size of the dynamically accessible repair space; do not mistake an unobserved branch for a forbidden one.

## 1. Origin and precise analogy

The user observed that WCGR has the *shape* of Monte Carlo Tree Search (MCTS), but its distinctive step is to learn or witness constraints **before and during** tree expansion. There is an intuitive “quantum-like collapse” metaphor: a high-dimensional possibility space seems to shrink rapidly after informative observations. Another proposed modeling direction is Hamiltonian dynamics or optimal control.

None of these analogies establishes that a worm, an LLM, or an institution performs a literal tree search, wavefunction collapse, or Hamiltonian computation. The biological system may be a physically coupled dynamical system in which an efficient outcome emerges without explicit symbolic enumeration. The algorithm is a **researcher-designed functional analogue**, not an inferred implementation inside nature.

The relevant empirical stimulus is the 2019 barium-chloride adaptation study in *Dugesia japonica*. Barium exposure caused anterior degeneration in many animals; continued exposure could yield regenerated heads resistant to that perturbation. RNA-seq suggested mechanisms; channel interventions discriminated hypotheses about resistance. The authors report calcium/chloride-channel blockage could protect against initial degeneration and TRPM blockade reversed adaptation. These observations motivate intervention-constrained learning, not claims that the animals searched all gene combinations or that regeneration requires quantum computing.

**Primary biological source:** Emmons-Bell et al., “Regenerative Adaptation to Electrochemical Perturbation in Planaria: A Molecular Analysis of Physiological Plasticity,” *iScience* 22 (2019), 147–165, DOI [10.1016/j.isci.2019.11.014](https://doi.org/10.1016/j.isci.2019.11.014); [full text at PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC6881696/). Mechanistic coverage remains incomplete; observed channel interventions do not uniquely identify the full regulatory network.

## 2. Four spaces that must not be conflated

Define separately:

1. **Representation space** `X`: the finite or continuous states that a model *can describe*. `|X|` is a representational capacity claim, not a count of feasible outcomes.
2. **Reachability space** `Reach_M(x0,T)`: states reachable from an initial condition through admissible transitions in a *particular* dynamical model `M` over horizon `T`.
3. **Evidence-compatible model family** `Models(E)`: hypotheses not yet excluded by collected evidence `E`. This is an epistemic set, not a distribution unless probabilities are explicitly introduced.
4. **Task-relevant presentation quotient** `Q:X -> Y`: a chosen representation that identifies some underlying states as indistinguishable for a specified measurement or decision. Reduction through `Q` may lose differences that matter for other tasks.

A reduction of `Models(E)` is not the same operation as the restriction of `Reach_M`, and neither implies physical collapse of the underlying system. Conversely, small observed variation does not prove the true state space is small.

For a continuous toy model, write

\[
\dot x = f_M(x,u,c),\quad u(t)\in U_M(x,c),\quad x(0)=x_0.
\]

Then the reachable set is

\[
\operatorname{Reach}_M(x_0,T)=\{x(T):x\text{ solves the declared dynamics under admissible controls}\}.
\]

This formula is a *model definition*, not an experimentally recovered physical law for planaria. It assumes a state vector, continuous time, differential dynamics, admissible controls, and an initial state; Genesis does not grant these without an explicit construction.

## 3. Finite algorithmic core: typed objects

Begin with a finite task; introduce only structures for which there is an explicit dependency.

- `X`: a finite set of **admitted task states**.
- `U(x)`: a finite set of proposed **actions/interventions** from `x`.
- `O`: a finite set of observable receipts.
- `M`: a declared finite class of candidate transition/observation models.
- `T_m(x,u) subset X`: model `m`'s possible successors, not presumed deterministic.
- `Obs_m(x,u,x') subset O`: allowable measurement/readout results.
- `E`: a transcript of typed, timestamped intervention/observation receipts.
- `M_E = {m in M : m is compatible with E}`: models that have not been excluded under the stated compatibility law.
- `G subset X`: task's declared acceptable/goal states.
- `C_E(x,u)`: the classification of a proposed action under current evidence.

Admissible action classes must remain distinct:

- `Excluded`: ruled out by an authenticated constraint **relative to M_E and the specified task**.
- `Established`: admissible in all compatible models under the declared semantics (this does *not* imply it succeeds).
- `Unresolved`: compatible models disagree about availability, outcomes, or suitability.

In practice, `Established` may be very rare. Do not collapse `Unresolved` into `Excluded` just to reduce the branching factor. An additional `unsafe` category may be a normative constraint imposed by operator policy; record it separately from empirical impossibility.

**Authorization discipline:** `compatible with E` is defined by a verifier, not merely by free-form LLM judgment. If the candidate model class omits the real mechanism, apparently rigorous pruning can still be wrong. The completeness premise must appear in every guarantee.

## 4. A sound-pruning proposition and its exact limitation

For a fixed finite horizon `h`, call an action `u` at state `x` *goal-infeasible in model m* when **no** admissible length-`<=h` continuation beginning with `u` reaches `G` in `m`.

Define the model-relative sound-pruning rule:

\[
\operatorname{Prune}_E(x,u,h)\iff
\forall m\in M_E,\ \text{there is no admissible goal-reaching continuation beginning with }u.
\]

**Elementary conditional proposition.** If (i) the true environment is represented by some `m* in M_E`, (ii) the model and action semantics used in the proof match the environment, and (iii) the planning horizon and goal are fixed as stated, then pruning only by `Prune_E` cannot eliminate the first action of a genuinely successful goal-reaching plan of horizon `<=h`.

*Proof sketch:* A successful plan in `m*` would contradict the universal `no continuation` predicate, since `m* in M_E`. Thus the action cannot satisfy the predicate. QED under the premises.

**Important:** This statement is close to tautological and is **not** a useful efficient algorithm by itself: deciding the universal no-path predicate may be as costly as the original search. Its role is a soundness contract for cheaper approximations. A practical WCGR implementation needs certified sufficient conditions for pruning, incremental tests, abstractions, or relaxed bounds. A probabilistic pruning heuristic does not inherit the theorem.

A simpler `all candidate models say transition impossible` predicate can soundly exclude a **single transition** but not establish that the entire action is unable to reach the goal through other outcomes. Those are different claims.

### 4.1 Quotient safety obligation

If `Q:X -> Y` compresses states, any goal-relevant function `g:X -> D` can be computed from `Q(x)` alone **if and only if** `g` is constant on every fibre of `Q`:

\[
Q(x)=Q(x')\implies g(x)=g(x').
\]

This is the standard factorization/descent condition, familiar from the Genesis–CODA comparison. It does not imply all task behavior is safely compressible; actions and transitions may require stronger congruence/bisimulation-like conditions. WCGR must either prove task-sufficient descent for a quotient or preserve the residual distinctions that it cannot yet discharge.

## 5. The experiment before the branch

A proposed experiment `e` can give several possible receipts `o`. In the nonprobabilistic version, each receipt refines the compatible family:

\[
M_{E\cup\{(e,o)\}} \subseteq M_E.
\]

A simple robust design criterion is to choose the experiment minimizing the *largest* surviving model family, taking measurement cost into account:

\[
e^*\in\arg\min_{e\in\mathcal E_{\rm allowed}}\left[
\operatorname{cost}(e)+\lambda \max_{o\in\operatorname{Possible}(e,E)} |M_{E\cup\{(e,o)\}}|
\right].
\]

This cardinality criterion is merely one finite heuristic: it can waste effort distinguishing hypotheses irrelevant to the current decision. A stronger strategy minimizes *decision ambiguity* or expected repair regret, when those quantities are defined. Probabilistic active learning and Bayesian experimental design are optional extensions requiring a disclosed prior/likelihood, not something smuggled in as 'quantum'.

**Decision-oriented version:** Prefer experiments that resolve whether currently competing models prescribe incompatible repairs. Two models can disagree about microscopic mechanisms yet agree on the correct next action; distinguishing them may be scientifically interesting but unnecessary for the immediate repair decision.

## 6. Relation to MCTS and constrained planning

Standard MCTS incrementally grows a decision tree, using simulations to balance exploration and exploitation. The UCT family builds on upper confidence bounds; none of this requires quantum mechanics. Existing constrained search and planning algorithms already restrict actions or enforce safety/cost budgets. WCGR should not claim invention of constrained tree search.

Proposed research difference:

| Dimension | Baseline MCTS | Proposed WCGR + search |
|---|---|---|
| State of mechanism | Usually planning model/generative simulator | Explicit **model family**, incomplete and revised by receipts |
| Branch suppression | Simulator rules, heuristics, cost/safety checks | Witness-grounded exclusion certificates; unresolved branches retained or tested |
| New observations | Usually rollout/value estimates | Interventions also chosen to discriminate competing models/constraints |
| Compression | Optional state abstractions | Each quotient carries task-sufficiency obligations and residuals |
| Reporting | Selected action/value | Repair, evidence, unproven premises, excluded options, and authority boundary |

A fair comparison needs an MCTS baseline with access to **the same information and model budget**. Otherwise WCGR wins by being handed extra constraints that the baseline did not have.

Background: Kocsis and Szepesvári, *Bandit Based Monte-Carlo Planning* (2006), https://aima.eecs.berkeley.edu/~russell/classes/cs294/s11/readings/Kocsis%2BSzepesvari%3A2006.pdf ; general review: https://link.springer.com/article/10.1007/s10462-022-10228-y .

## 7. Two meanings of 'Hamiltonian'

The user proposed that a high-dimensional system undergoing constrained adaptation might admit a Hamiltonian-like description. Distinguish:

**7A. Physical Hamiltonian:** For suitably idealized systems, the Hamiltonian generates mechanical dynamics. A living planarian undergoing electrochemical perturbation is open, driven, and dissipative; a simple closed, conservative Hamiltonian does not suffice to explain its physiology. No Hamiltonian governing the barium experiment is identified here.

**7B. Optimal-control Hamiltonian:** For **an explicitly assumed** controlled system `dx/dt=f(x,u)` with running cost `L(x,u)` and costate `p`, a common minimum-principle convention is

\[
H(x,p,u)=L(x,u)+p^\top f(x,u).
\]

This supports the study of repair paths minimizing intervention cost, time, risk, or residual damage. The formalism brings additional hypotheses (continuous state, differentiability/sufficient regularity, objective functional, boundary conditions, admissible controls), and the Pontryagin principle yields necessary optimality conditions under its assumptions, not an automatic globally optimal solution. It is a **possible later lift**, not required for the finite prototype.

References: MIT Underactuated Robotics trajectory optimization, https://underactuated.mit.edu/trajopt.html ; Harvard Optimal Control and Estimation, https://hankyang.seas.harvard.edu/OptimalControlEstimation/continuous-time-optimal-control.html .

**Quantum terminology:** Mathematical reduction of the *compatible-model family* is an epistemic update, not wavefunction collapse. Hilbert-space embeddings, quantum walks, amplitude amplification, or density matrices should be evaluated only after an explicit operational advantage is identified and tested; such embeddings may be representational rather than physical.

## 8. Genome-sized configurations vs accessible trajectories

Counting independent assignments to a hypothetical parameter vector (for example, `k` binary knobs giving `2^k` assignments) does not establish that biology can realize each assignment, sample each assignment independently, or perform an exhaustive combinatorial search. Biological degrees of freedom can be coupled by regulatory structure, developmental history, electrochemical constraints, and selection effects. The opposite claim—that accessible trajectories must be few—also requires evidence.

For WCGR, report separately:

- `N_repr`: count or dimension of states *expressible* in a model.
- `N_reach`: count of states *reachable* under stated transition assumptions and horizon.
- `N_tested`: experimental states actually sampled.
- `N_models`: number of mutually distinguishable models still compatible with evidence.
- `N_goal`: number of verified goal-reaching plans or outcomes.

These counts cannot be substituted for one another. In continuous systems, cardinality may be uninformative; use covering numbers, volume under a declared measure, effective dimension, or reachability bounds with explicit assumptions.

## 9. Minimal implementable architecture (Python-first, native Windows)

The first prototype should use **finite, deterministic fixtures** with an optional nondeterministic extension. No biology simulator, LLM orchestration, Lean runtime, quantum formalism, or continuous physics is required for the P1 slice.

### 9.1 Typed contracts

```text
Fixture:
  states, start, actions, hidden_model, candidate_models, goal, horizon
  experiment_costs, repair_costs, oracle, seed

WitnessReceipt:
  experiment_id, context, observed_outcome, source, timestamp_or_step
  verifier_version, previous_receipt_hash, validation_status

EvidenceState:
  observed_receipts, compatible_model_ids, unresolved_queries

ConstraintJudgment:
  state, action, horizon, verdict: EXCLUDED | ESTABLISHED | UNRESOLVED
  basis: receipt_refs | verified_model_rule | declared_operator_policy
  proof_or_replay_token, scope

RepairResult:
  plan_or_abstain, reached_goal, total_cost, samples, experiment_calls
  excluded_branches, false_exclusions, unresolved_residual, evidence_receipts
```

The *hidden model* is used exclusively by the benchmark oracle and adjudicator; the agent may access only its legal interventions and returned receipts. Never give the agent direct access to the hidden answer.

### 9.2 Controller sketch

```python
models = admit_candidate_models(task_spec)  # explicit model-class admission
E = []
while budget_remaining():
    viable = verify_compatibility(models, E)
    if not viable:
        return ABSTAIN("model-class inconsistency", receipts=E)

    judgments = certify_prunable_actions(viable, task_spec)
    candidate = plan_with_search(viable, judgments, task_spec)

    if candidate.is_verified_under_required_scope:
        return authorize(candidate, E, judgments)

    test = select_discriminating_experiment(
        viable, task_spec, candidate, experiment_budget
    )
    if test is None:
        return ABSTAIN("unresolved: no permissible informative test", receipts=E)

    observation = oracle.perform(test)
    E.append(verify_and_record(test, observation))

return ABSTAIN("budget exhausted", receipts=E)
```

`authorize` is external to the proposal generator and must not treat a merely predicted successful plan as a verified repair. A checker must replay evidence and validate declared claims. A failure to find a repair is not proof that no repair exists unless the search/completeness contract supports it.

## 10. Concrete P1 benchmark and ablations

Build a family of random but **fully enumerated hidden finite transition systems**, with controllable dependency strength, branching factor, observation noise (initially zero), and number of competing models. To prevent accidental advantage, disclose each solver's identical experiment budget and visible information.

**Baselines:** (B0) uniform action sampling, (B1) ordinary MCTS/UCT with identical accessible model family, (B2) MCTS with a supplied perfect constraint oracle (upper benchmark, *not* an admissible fair competitor), (B3) active experiment selection without planning, (B4) WCGR with no witness-certified pruning, (B5) WCGR complete.

**Primary outcome metrics:** verified goal success per total oracle/intervention cost, false-exclusion count, uncertainty left at termination, number of model-distinguishing experiments, search nodes expanded, wall time and tokens (if LLMs used), and coverage of each claim by replayable receipt.

**Pre-register hypotheses:**

- H1: WCGR reduces *total* cost at matched success rate on fixtures with hidden restrictive structure.
- H2: With a complete candidate-model class and sound exclusion checker, WCGR has zero false exclusions of feasible horizon-limited solutions.
- H3: WCGR's advantage shrinks or reverses when constraints are weak, experiments costly, or candidate models are misspecified.
- H4: Witness/receipt discipline reduces unsupported solver success claims, independently of search efficiency.

**Failure/negative controls:** fully unconstrained systems; constraints that do not affect the goal; deceptive observations; missing true model; misleading but plausible heuristic; dynamically changing rules; observation compression that merges states with different optimal actions; zero useful experiment budget.

Ablate witness-checking and authorization separately from constraint-guided planning. Otherwise an apparent advantage could be a bookkeeping improvement, not a search improvement.

## 11. Relation to Genesis and WDP: explicit dependency ledger

The Genesis/pre-Genesis source corpus warns that an opaque inscription supplies neither an automatic admitted carrier nor observation/transition rules. LEVIN-002 therefore *does not* assert that its state set, time step, goal, utility, control policy, costs, or probability are derivable from bare primitive difference.

| Construct | Status in this note | Owed assumption or witness |
|---|---|---|
| Distinguishable presentations | Chosen finite interface | Declared comparison witness and irreflexivity/fidelity as applicable |
| State/action/transition carrier | Imported engineering scaffold | Explicit `X`, `U`, `T_m` declarations and provenance |
| Experimental model update | Defined compatibility filter | Observation semantics and checker |
| Safe quotient | Conditional descent | Fibre-constancy for readout; stronger transition congruence for planning |
| Candidate-model completeness | Optional strong premise | Must be audited or marked unverified; otherwise no universal pruning guarantee |
| Search cost or objective | Imported task specification | Normative decision criterion, not ontology |
| Hamiltonian control lift | Future optional extension | Continuous dynamics and control assumptions |
| “Nature computes WCGR” | **Not claimed** | Would require mechanistic biological evidence not present here |
| Cross-observer validation | Future | Independent receipts analogous to ORPNI observer completion |

Source context examined: *From Pre-Genesis to MSS-N* (9 Oct 2026 research draft); *From Genesis to Homotopy, Higher Composition, and Finite Quantum Theory* (21 Sep 2026 research draft, version 1.0). Both distinguish explicit constructions from entailment from the bare primitive, and preserve admission/observability limits.

## 12. Claim ledger (LGGR/CODA)

| ID | Proposed claim | Status | Evidence/required test |
|---|---|---|---|
| WCGR-OBS-01 | Barium-exposed planarians can regenerate heads resistant to the exposure under specified laboratory conditions | **Published experimental evidence** | Emmons-Bell et al. 2019; verify methods, controls, counts, scope |
| WCGR-OBS-02 | Targeted channel interventions affect susceptibility/adaptation | **Published experimental evidence** | Same study; no full mechanistic identification claimed |
| WCGR-MAT-01 | Universal model-relative no-path pruning preserves successful plans if true model remains in compatible class | **Elementary conditional mathematical proposition** | Proof in §4; implement independent exhaustive oracle checker |
| WCGR-MAT-02 | Task readout descends to quotient iff constant on quotient fibres | **Standard conditional mathematical lemma** | Proof/check under typed assumptions; not novel |
| WCGR-ALG-01 | WCGR beats controlled baselines in total repair efficiency | **Unproved empirical hypothesis** | P1 benchmark, equal budgets, preregistered outcomes |
| WCGR-ALG-02 | WCGR robustly prevents model-misspecification errors | **Not established; likely requires abstention/failure policy** | Adversarial missing-model fixtures |
| WCGR-BIO-01 | Planarians explicitly run a WCGR algorithm | **Unsupported metaphor** | No mechanism identified; must not report as fact |
| WCGR-QM-01 | Quantum computation is needed for observed regeneration or WCGR | **Unsupported** | Separate quantum operational advantage and mechanism required |
| WCGR-CTRL-01 | Control Hamiltonian is a useful optimization lift | **Plausible, untested engineering extension** | Continuous benchmark with measured incremental advantage |
| WCGR-NOV-01 | WCGR is a novel algorithm family | **Open novelty question** | Compare constrained MCTS, dual control, active learning, model-based RL, safe exploration, reachability analysis, counterexample-guided refinement |

## 13. Research tasks / stopping conditions

**P1 — finite verified kernel:** implement typed fixtures, receipts, model filtering, conservative pruning certificate, and oracle exhaustiveness checker. Require 100% replay of accepted certificates and record explicit abstentions.

**P2 — search integration:** add MCTS/UCT and independent ablations. Do not expand to biology until the benchmark distinguishes planning improvement from accounting discipline.

**P3 — countermodel and sensitivity tests:** missing true model, contextual observer outputs, non-stationarity, wrong quotient, misleading constraints. Determine how the system detects and communicates that assumptions are failing.

**P4 — optional dynamical lift:** introduce a continuous controlled system and compare standard optimal control to a witness-guided intervention policy. Check what makes Hamiltonian machinery worthwhile.

**P5 — biological interpretation:** construct a minimal mechanistic toy model of barium response using only experimental variables from an explicit paper protocol; treat gene expression and ion-channel interventions as measured variables, not as proof of the entire internal biology. Any wet-lab claims require actual independent experiments.

**Formalization targets:** Lean 4 statement for model-relative prune soundness; fibre-constant quotient factorization; preservation of uncertainty labels; receipt replay soundness relative to checker assumptions. Do not label proof success as evidence of a biological mechanism.

**Falsification criterion:** If WCGR does not improve a preregistered performance measure at equal cost and matched information, or if it gains speed by incorrectly eliminating valid repairs, the design has not earned its asserted advantage. A useful failure report is a valid outcome.

## 14. Bottom line

The worm's response to barium is an example of adaptive physiological organization under perturbation. The scientific task is to discover which experimentally supported constraints and transitions explain it, not to declare a giant unconstrained search or a quantum algorithm. For Omega Engine, the transferable candidate is **evidence-bounded state/model reduction followed by certificate-aware repair and active testing**. It combines established mathematical ideas but adds an explicit witness/authority discipline to be implemented and benchmarked. No novelty, universality, or biological identity claim is authorized by this research note.

---

### Sources and provenance

1. Emmons-Bell et al. (2019), planarian barium response: https://pmc.ncbi.nlm.nih.gov/articles/PMC6881696/ ; DOI: https://doi.org/10.1016/j.isci.2019.11.014.
2. Kocsis & Szepesvári (2006), *Bandit Based Monte-Carlo Planning*: https://aima.eecs.berkeley.edu/~russell/classes/cs294/s11/readings/Kocsis%2BSzepesvari%3A2006.pdf.
3. Swiechowski et al., review of MCTS modifications: https://link.springer.com/article/10.1007/s10462-022-10228-y.
4. MIT Underactuated Robotics, trajectory optimization and optimal-control Hamiltonian: https://underactuated.mit.edu/trajopt.html.
5. Harvard Optimal Control and Estimation, continuous-time optimal control: https://hankyang.seas.harvard.edu/OptimalControlEstimation/continuous-time-optimal-control.html.
6. User's Genesis papers from ChatGPT Library, inspected during drafting: *From Pre-Genesis to MSS-N* (`paper(4).md`) and *From Genesis to Homotopy, Higher Composition, and Finite Quantum Theory* (`genesis_reconstruction_paper.md`). These are research sources with their own admission and version constraints, not verified current repository state.
7. Conversation-based research companion files in `/Omega Engine/`: LEVIN-001, ORPNI-001 and ORPNI-002. Conversation hypotheses are hypotheses until independently tested.
