# Anomalon Encyclopedia

Single entry point for all documentation. Three tiers, honest status markers.

**Status legend:**
`proven` -- formally verified or numerically confirmed |
`empirical` -- tested against data, not yet proven |
`conjectural` -- plausible but unverified |
`aspirational` -- design target, not yet built |
`archived` -- historical, superseded, or one-time

---

## reference/ -- Working, verified content

### Architecture

| Document | Status | Description |
|----------|--------|-------------|
| [rewrite_system.md](reference/architecture/rewrite_system.md) | empirical | Master architecture (85KB living doc) |
| [forge_system.md](reference/architecture/forge_system.md) | empirical | Monkey/Jester/Master pipeline |
| [rust_refactor_plan.md](reference/architecture/rust_refactor_plan.md) | aspirational | 7-phase Rust type system design |
| [agent_orchestration.md](reference/architecture/agent_orchestration.md) | empirical | Agent hierarchy and orchestration |

### FSP (Fermion Sign Problem)

**Papers** -- the crown jewels:

| Paper | Status | Description |
|-------|--------|-------------|
| [paper1_classification.md](reference/fsp/papers/paper1_classification.md) | empirical | Z2 classification of sign-problem-free Hamiltonians |
| [paper2_bridge.md](reference/fsp/papers/paper2_bridge.md) | empirical | Bridge theorem: classification meets computation |
| [paper3_adaptive.md](reference/fsp/papers/paper3_adaptive.md) | empirical | Adaptive basis rotation via Thompson sampling |
| [paper4_resource_theory.md](reference/fsp/papers/paper4_resource_theory.md) | conjectural | Resource-theoretic formulation of sign complexity |

**Phase logs** (sprint records with real data):

| Phase | Status | Description |
|-------|--------|-------------|
| [phase_004.md](reference/fsp/phases/phase_004.md) | empirical | Attack plan and status inventory |
| [phase_005.md](reference/fsp/phases/phase_005.md) | empirical | 9-dot pivot |
| [phase_006.md](reference/fsp/phases/phase_006.md) | empirical | Adaptive arm |
| [phase_007.md](reference/fsp/phases/phase_007.md) | empirical | Retrospective with sweep results |
| [phase_008.md](reference/fsp/phases/phase_008.md) | empirical | Attack 1 numerical verdict |

**Supporting:**

| Document | Status | Description |
|----------|--------|-------------|
| [attack_001_thimble_multiplicity.md](reference/fsp/attack_001_thimble_multiplicity.md) | empirical | Thimble multiplicity mathematical derivation |
| [fsp_architecture_status.md](reference/fsp/fsp_architecture_status.md) | empirical | Woland's honest assessment |
| [fsp_grokking.md](reference/fsp/fsp_grokking.md) | empirical | Blog post (3x red-teamed) |
| [trial_run_000.md](reference/fsp/trial_run_000.md) | proven | 132/132 verification run |

### Category Theory

| Document | Status | Description |
|----------|--------|-------------|
| [ends_and_coends_guide.md](reference/category_theory/ends_and_coends_guide.md) | proven | Ends and coends tutorial |

### CRGR (Category Representation Graph)

Self-contained module: [README](reference/crgr/README.md) | [THEORY](reference/crgr/THEORY.md) | [LIMITATIONS](reference/crgr/LIMITATIONS.md) -- `empirical`

---

## research/ -- Open problems, aspirational

| Document | Status | Description |
|----------|--------|-------------|
| [theoretical_targets.md](research/theoretical_targets.md) | aspirational | Research directions and open questions |
| [uros_affine_logic.md](research/uros_affine_logic.md) | conjectural | Affine logic theory manifesto |
| [quantum_collapse_report.md](research/quantum_collapse_report.md) | empirical | Honest gap analysis |
| [formal_verification_plan.md](research/formal_verification_plan.md) | aspirational | Formal verification roadmap |
| [commutator_rank_diagnostic.md](research/commutator_rank_diagnostic.md) | empirical | Small-system diagnostic |

### Bounties

| Bounty | Status | Description |
|--------|--------|-------------|
| [BOUNTY_001](research/bounties/solved_bounties/BOUNTY_001_thermodynamic_sign_problem.md) | **SOLVED** | Thermodynamic sign problem (Constructor Theory) |
| [BOUNTY_002](research/bounties/solved_bounties/BOUNTY_002_fermionic_zx_calculus.md) | **SOLVED** | Fermionic ZX calculus (Graph rewrite FSP solution) |
| [BOUNTY_003](research/bounties/solved_bounties/BOUNTY_003_topos_quantum_theory_and_intuitionistic_logic.md) | **SOLVED** | Topos Quantum Theory (Intuitionistic logic for Ω) |
| [BOUNTY_004](research/bounties/solved_bounties/BOUNTY_004_bayesian_mechanics_and_comonadic_markov_blankets.md) | **SOLVED** | Bayesian Mechanics (Comonadic Markov Blankets) |
| [BOUNTY_005](research/bounties/solved_bounties/BOUNTY_005_fukaya_categories_and_lagrangian_floer_homology.md) | **SOLVED** | Fukaya Categories (Lagrangian Floer Homology) |
| [BOUNTY_006](research/bounties/solved_bounties/BOUNTY_006_product_state_escape_rate.md) | **SOLVED** | Product State Escape Rate (DSA dynamics) |
| [BOUNTY_007](research/bounties/solved_bounties/BOUNTY_007_density_bound_counterexample.md) | **SOLVED** | Density Bound Counterexample (Adversarial) |
| [BOUNTY_008](research/bounties/solved_bounties/BOUNTY_008_sign_problem_decision_boundary.md) | **SOLVED** | Sign Problem Decision Boundary (Impossibility proven) |
| [BOUNTY_014](research/bounties/BOUNTY_014_fermionic_phenomenology.md) | **OPEN** | Fermionic Phenomenology (FSP-Consciousness Bridge) |

**Results:** See [bounties/results/](research/bounties/results/) for completed bounty solutions.

### Problem Sets

Research problem-solution pairs (ANA-numbered). See [problem_sets/INDEX.md](research/problem_sets/INDEX.md) for the full catalogue.

| ID | Topic | Files |
|----|-------|-------|
| ANA000000001 | Causal Set Theory as Sheaf Extension | problem, solution, Rust port |
| ANA000000002 | Measure Problem in Quantum Gravity | problem, solution |
| ANA000000003 | Sign Problem / Topological QFT | problem, solution, 2 papers |
| ANA000000004 | Hard Problem of Consciousness | problem, solution, code, arxiv draft |
| ANA000000005 | Snake Lemma & Exact Sequences | problem, solution |
| ANA000000006 | Spectral Sequence of 4E Cognition | problem, solution |
| ANA000000007 | FTL as Causal Category Obstruction | problem, solution, notes |
| ANA000000008 | Black Hole Information Paradox | problem, solution |
| ANA000000009 | Lawvere Fixed Point Theorem | problem, solution |
| ANA000000014 | Unreasonable Effectiveness of Category Theory | problem, solution |

---

## archive/ -- Historical, superseded

### Merged Plans (content folded into living docs)

- [EPISTEMIC_TRACE_PLAN.md](archive/merged_plans/EPISTEMIC_TRACE_PLAN.md) -- `archived`
- [CODE_PLAN_PROMPT_UPDATES.md](archive/merged_plans/CODE_PLAN_PROMPT_UPDATES.md) -- `archived`
- [PYTHON_INTEGRATION_PLAN.md](archive/merged_plans/PYTHON_INTEGRATION_PLAN.md) -- `archived`

### Sessions (one-time session logs)

- [fsp_master_challenge.md](archive/sessions/fsp_master_challenge.md) -- `archived`
- [fsp_red_team_session.md](archive/sessions/fsp_red_team_session.md) -- `archived`
- [oracle_report_0000.md](archive/sessions/oracle_report_0000.md) -- `archived`
- [wolands_recovered_manuscript.md](archive/sessions/wolands_recovered_manuscript.md) -- `archived`

### Superseded (replaced by 4-paper split)

- [fsp_system_paper.md](archive/superseded/fsp_system_paper.md) -- `archived`
- [fsp_unified_paper.md](archive/superseded/fsp_unified_paper.md) -- `archived`

### Notebooks

- [fsp_plotting.py](archive/notebooks/fsp/fsp_plotting.py) -- matplotlib visualization
- [sign_problem_explorer.ipynb](archive/notebooks/fsp/sign_problem_explorer.ipynb) -- Jupyter notebook

---

## Deleted

- `reports/categorical_refactor_20260216/` -- 10MB audit JSON (one-time omega verdict)
- `reports/sheaf_audit_20260216.md` -- one-time sheaf audit
- `trial_000_stark_effect.py` -- test script (doesn't belong in docs/)
