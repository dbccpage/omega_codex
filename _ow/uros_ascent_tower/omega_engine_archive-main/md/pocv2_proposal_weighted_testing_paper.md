# POCv2 Testing Paper: Proposal-Weighted Evaluated Path Kernels
*Finite implementation and test contract for extending EPK POC0 to proposal-weighted LLM trajectories*

**Status:** Draft implementation spec  
**Date:** May 20, 2026  
**Evidence class:** ProofFixture + SyntheticSimulation (no empirical benchmark claim)

---

## 1. Objective

Extend EPK from finite evaluated paths (POC0) to finite proposal-weighted evaluated paths (POCv2):
\[
Z_\theta(y\mid x)=\sum_{\gamma:x\to y}E(\gamma)P_\theta(\gamma)e^{-\lambda C[\gamma]-\mu R[\gamma]}.
\]

POCv2 hard claim:
1. A finite LLM rollout can be represented as an evaluated path integral over proposal-weighted trajectories.
2. Reliability failures arise when evaluator projection does not compose and/or boundary state is proposal-insufficient.

---

## 2. Non-Goals

1. No live model API calls required.
2. No training, fine-tuning, or benchmark-validation claim.
3. No amplitude/quantum formalism.
4. No replacement of existing POC0 modules.

---

## 3. New Files and Contracts

## `llm_paths.py`

Required dataclasses:
1. `ProposalStep`
2. `LLMPath`

Required validations:
1. `state_id`: non-empty `str`.
2. `action`: non-empty `str`.
3. `logprob`: finite `float`, reject bool.
4. `cost`: finite nonnegative `float`, reject bool.
5. `steps`: non-empty tuple.
6. `first_local_pass`: bool only.
7. `second_local_pass`: bool only.
8. `global_eval_pass`: bool only.
9. metadata: mapping; freeze recursively.

Suggested shapes:
```python
@dataclass(frozen=True, slots=True)
class ProposalStep:
    state_id: str
    action: str
    logprob: float
    cost: float
    metadata: Mapping[str, Any] = field(default_factory=dict)

@dataclass(frozen=True, slots=True)
class LLMPath:
    id: str
    source: State
    target: State
    steps: tuple[ProposalStep, ...]
    first_local_pass: bool
    second_local_pass: bool
    global_eval_pass: bool
    metadata: Mapping[str, Any] = field(default_factory=dict)
```

## `proposal.py` and `weighted_kernels.py`

Required functions:
1. `path_logprob(path: LLMPath) -> float`
2. `path_probability(path: LLMPath) -> float` where `exp(sum logprob)`
3. `shaped_path_weight(path: LLMPath, *, lambda_cost: float = 1.0, mu_risk: float = 0.0) -> float`
4. `evaluated_shaped_path_weight(path: LLMPath, *, lambda_cost: float = 1.0, mu_risk: float = 0.0) -> float`
5. `proposal_gluing_defect(path: ComposedPath) -> float | None`
6. `evaluated_proposal_kernel(paths: Sequence[LLMPath], *, lambda_cost: float = 1.0, mu_risk: float = 0.0) -> dict[tuple[str, str], float]`

Required validations:
1. reject empty paths.
2. reject `lambda_cost < 0`, `mu_risk < 0`, nonfinite, bool-as-number.
3. reject nonfinite accumulated values.
4. `evaluated_shaped_path_weight` must return `0.0` when `global_eval_pass=False`.
5. proposal logprobs must be `<= 0` when provided.

## `weighted_metrics.py`

Required functions:
1. `weighted_lpr(paths)`
2. `weighted_gpr(paths)`
3. `weighted_ngd(paths)`
4. `weighted_pgd(paths)`
5. `weighted_egd(paths)`
6. `proposal_mass(paths)`
7. `evaluated_proposal_mass(paths)`
8. `projection_loss(paths, epsilon=1e-12)`
9. `shaped_weighted_ngd(paths, lambda_cost=1.0, mu_risk=0.0)` (optional in first implementation)

## 3.1 Weight Convention

POCv2 distinguishes raw proposal diagnostics from shaped kernel diagnostics.

Raw proposal weight:
\[
w_\theta(\gamma)=P_\theta(\gamma).
\]

Shaped kernel weight:
\[
\tilde w_\theta(\gamma)=P_\theta(\gamma)e^{-\lambda C[\gamma]-\mu R[\gamma]}.
\]

Rules:
1. Weighted defect metrics (`weighted_ngd`, `weighted_pgd`, `weighted_egd`, `weighted_lpr`, `weighted_gpr`) use raw proposal weights by default.
2. Shaped variants must be named explicitly (for example, `shaped_weighted_ngd`).
3. Kernel quantities (`Z_\theta`) use shaped weights.
4. Do not silently mix raw and shaped weight conventions in one metric.
5. Default POCv2 defect diagnostics use raw proposal weights.

Definitions:
\[
\mathrm{wLPR}=\frac{\sum_\gamma \mathbf 1[E_1E_2=1]P_\theta(\gamma)}{\sum_\gamma P_\theta(\gamma)},
\quad
\mathrm{wGPR}=\frac{\sum_\gamma \mathbf 1[E_g=1]P_\theta(\gamma)}{\sum_\gamma P_\theta(\gamma)},
\]
\[
\mathrm{wNGD}=\frac{\sum_\gamma \mathbf 1[\Delta_E=-1]P_\theta(\gamma)}{\sum_\gamma P_\theta(\gamma)},
\quad
\mathrm{wEGD}=\mathrm{wNGD}+\mathrm{wPGD}.
\]

Required identity:
\[
\mathrm{wGPR}-\mathrm{wLPR}=\mathbb E_{P_\theta}[\Delta_E].
\]
where \(\Delta_E=E_g-E_1E_2\), \(E_1=\mathbf 1[\texttt{first\_local\_pass}]\), \(E_2=\mathbf 1[\texttt{second\_local\_pass}]\), and \(E_g=\mathbf 1[\texttt{global\_eval\_pass}]\).

## `fixtures_llm.py`

Required fixtures:
1. `fluent_wrong_vs_correct_fixture()`
2. `local_green_global_red_weighted_fixture()`
3. `proposal_boundary_sufficiency_fixture()` (for G4 checks)

Evidence labels:
1. `evidence_class="ProofFixture"` for deterministic theorem fixtures.
2. `evidence_class="SyntheticSimulation"` for sampled diagnostics.

## `tests/test_llm_path_integral.py`

Core tests:
1. path probability equals `exp(sum logprobs)`.
2. failing global evaluator path contributes zero evaluated shaped mass.
3. proposal mass and evaluated proposal mass are finite nonnegative.
4. projection loss in `[0,1]` for valid finite inputs.
5. weighted NGD detects high-mass hidden failure.
6. weighted identity: `wGPR - wLPR == weighted_avg_delta`.
7. bool-as-number rejected for `lambda_cost`, `mu_risk`, `epsilon`.
8. empty path list rejected.
9. metadata frozen (top-level at minimum).

Additional composition tests:
1. POC0 composition still works on exact fixture.
2. proposal composition holds when boundary sufficiency fixture satisfies G4.
3. proposal composition fails (nonzero proposal residual) when G4 is violated.
4. proposal defect sign checks: zero, positive, negative.

---

## 4. New POCv2 Defect Outputs

Return/report fields:
1. `proposal_mass`
2. `evaluated_proposal_mass`
3. `projection_loss`
4. `weighted_ngd`
5. `weighted_pgd`
6. `weighted_egd`
7. `weighted_avg_delta`
8. `proposal_residual` (if G4 test is run)
9. `proposal_residual_status` (`computed` or `not_computed`)
10. `avg_proposal_defect` (`None` when missing proposal fields)
11. `avg_total_defect` (`None` when cost/risk/proposal fields incomplete)

Rules:
1. never infer proposal residual from unrelated metrics.
2. mark as `not_computed` if fixture does not support exact composition check.

---

## 5. POCv2 Demo Fixture (Required)

Use deterministic fixture with three paths:

| Path | E1 | E2 | Eg | logprob |
| :--- | :-: | :-: | :-: | ------: |
| A | 1 | 1 | 0 | -0.1 |
| B | 1 | 1 | 1 | -2.0 |
| C | 0 | 1 | 0 | -1.0 |

Expected:
1. Unweighted NGD = `1/3`.
2. Weighted NGD:
\[
\frac{e^{-0.1}}{e^{-0.1}+e^{-2.0}+e^{-1.0}}\approx 0.641.
\]
3. Demonstrates proposal mass concentration in local-green/global-red mode.

Additional required proposal-defect fixtures:
1. `P_g = P_1 P_2` gives `Delta_P = 0`.
2. `P_g < P_1 P_2` gives `Delta_P > 0`.
3. `P_g > P_1 P_2` gives `Delta_P < 0`.

---

## 6. POCv2 Fixture Schema Additions

Example row:
```json
{
  "first_local_pass": true,
  "second_local_pass": true,
  "global_pass": false,
  "first_cost": 0.5,
  "second_cost": 1.0,
  "composed_cost": 1.5,
  "first_risk": 0.1,
  "second_risk": 0.2,
  "composed_risk": 0.3,
  "first_proposal_logprob": -0.69314718056,
  "second_proposal_logprob": -1.38629436112,
  "composed_proposal_logprob": -2.07944154168
}
```

---

## 7. Invariants and Validation Gates

Strict rejection:
1. NaN/Inf numeric values.
2. negative costs.
3. negative `lambda_cost`, `mu_risk`.
4. bool-as-number.
5. non-bool evaluator fields.
6. empty IDs and empty action/state labels.
7. empty trajectory collections.

Must-check identities:
1. `wGPR - wLPR = weighted_avg_delta`
2. `wNGD + wPGD + wZDR = 1` (if `wZDR` tracked)
3. `wEGD = wNGD + wPGD`

---

## 8. Implementation Sequence

1. Add `llm_paths.py` + validation tests.
2. Add `proposal.py` + numerical tests.
3. Add `weighted_metrics.py` + identity tests.
4. Add `weighted_kernels.py` + composition tests.
5. Add `fixtures_llm.py` + deterministic fixtures.
6. Add tests:
   - `test_proposal_defect.py`
   - `test_weighted_metrics_identity.py`
   - `test_weighted_kernel_composition.py`
   - `test_boundary_proposal_sufficiency.py`
7. Integrate minimal CLI/demo entry only after tests pass.

---

## 9. Exit Criteria (POCv2 Ready)

POCv2 is ready when:
1. all new tests pass.
2. POC0 tests remain green.
3. proposal logprob fields are supported and validated.
4. \(\Delta_P\) is implemented and tested (zero/positive/negative cases).
5. weighted identity holds: `wGPR - wLPR = weighted_avg_delta`.
6. G4-satisfied fixture composes.
7. G4-violating fixture yields nonzero proposal residual.
8. high-proposal-mass hidden failure yields high `weighted_ngd`.
9. no fabricated residual metrics.
10. evidence labels are explicit and correct.
11. documentation states no empirical benchmark claim.

Final release claim boundary:
1. finite proposal-weighted evaluated path calculus implemented.
2. weighted non-compositional defect metrics computed.
3. benchmark validation remains future empirical work.
