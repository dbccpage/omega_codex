# Evaluated Path Kernels Python Implementation — Consolidated Design Spec

**Package:** `epk`  
**POC:** POC 0 — tests-first synthetic reliability harness  
**Status:** Design-before-code specification  

## 0. Purpose

This document specifies a Python implementation of the Evaluated Path Kernels framework. The purpose of POC 0 is to build a small, deterministic, correctness-tested research harness for finite agent trajectory reliability.

The implementation must keep the core kernel equation explicit:

\[
Z_\theta(S_b\mid S_a)=
\sum_{\gamma\in\Omega(S_a,S_b)}
\mathbf 1_{\mathrm{EvalPass}}(\gamma)e^{-\beta\mathcal A[\gamma]}.
\]

The immediate goal is not to run full external benchmarks. The immediate goal is to implement the finite calculus, fixtures, simulations, reports, and tests so that later benchmark adapters cannot corrupt the math.

---

## 1. POC 0 Scope

POC 0 implements five synthetic or fixture-driven examples:

1. SWE-style local-vs-global software patch reliability.
2. HWE-style cross-artifact hardware repair reliability.
3. tau-style tool/policy transaction reliability.
4. Activation-density reversal for tools/experts.
5. Product-of-Experts versus Mixture-of-Experts verifier tradeoff.

POC 0 must compute:

- Joint Local Pass Rate (LPR)
- Global Pass Rate (GPR)
- Evaluator Gluing Defect
- Negative Gluing Defect Rate (NGD)
- Positive Gluing Defect Rate (PGD)
- Zero Defect Rate (ZDR)
- Evaluator Defect Mass
- Residual Kernel Error (RKE)
- normalized Residual Kernel Error (nRKE)
- action gluing defect where composed cost is supplied
- activation-density success curves
- PoE/MoE false-success and false-refusal tradeoffs

---

## 2. Non-Goals for POC 0

POC 0 will not:

- run full SWE-bench;
- run HWE-Bench hardware simulations;
- run tau-bench environments;
- call paid APIs;
- train models;
- implement a general agent framework;
- claim empirical validation from synthetic data;
- include physics, Hilbert-space, or quantum machinery;
- introduce benchmark-specific logic into the core metric engine.

POC 0 is a correctness-tested finite reliability calculus harness.

---

## 3. Guiding Rule

Do not let benchmark plumbing corrupt the calculus.

The following objects must remain small, explicit, and fully tested:

\[
Z_\theta,
\qquad
\Delta_{\mathrm{Eval}},
\qquad
\Delta_A,
\qquad
\mathrm{GPR}-\mathrm{LPR}=\mathbb E[\Delta_{\mathrm{Eval}}].
\]

---

## 4. Core Data Model

### 4.1 State

A `State` represents a finite system state in an agent trajectory.

Examples:

- repository snapshot
- HDL project snapshot
- database state
- web application state
- task environment state
- prompt/tool context snapshot

```python
@dataclass(frozen=True, slots=True)
class State:
    id: str
    metadata: Mapping[str, Any] = field(default_factory=dict)
```

Implementation note: accept `Mapping[str, Any]` in type hints but store ordinary dicts. POC 0 treats dataclass immutability as shallow immutability. Metadata is not used for hashing or equality-sensitive tests. State objects must not be used as hash keys or compared directly for equality. Use `state.id` as the lookup key everywhere.

### 4.2 PathSegment

A `PathSegment` represents a local trajectory:

\[
\gamma_1:S_a\to S_b
\]

or

\[
\gamma_2:S_b\to S_c.
\]

It carries:

- source state
- target state
- action cost
- local evaluator result
- metadata

```python
@dataclass(frozen=True, slots=True)
class PathSegment:
    id: str
    source: State
    target: State
    cost: float
    eval_pass: bool
    metadata: Mapping[str, Any] = field(default_factory=dict)
```

Validation requirements:

- `cost >= 0`
- `source.id != ""`
- `target.id != ""`
- `id != ""`

### 4.3 ComposedPath

A `ComposedPath` is a pair of path segments glued at a boundary state:

\[
\gamma=\gamma_2\star\gamma_1.
\]

It carries:

- first segment
- second segment
- global evaluator result
- optional composed cost
- metadata

```python
@dataclass(frozen=True, slots=True)
class ComposedPath:
    id: str
    first: PathSegment
    second: PathSegment
    global_eval_pass: bool
    composed_cost: float | None = None
    metadata: Mapping[str, Any] = field(default_factory=dict)
```

Validation requirements:

- `first.target.id == second.source.id`
- `composed_cost is None or composed_cost >= 0`
- `id != ""`

### 4.4 Boundary Slice

A boundary slice is a declared set of intermediate states:

\[
\mathsf B\subseteq\mathsf S.
\]

In code:

```python
Boundary = set[str]
```

POC 0 does not prove G1 automatically. It assumes a boundary slice is declared and uses tests/fixtures to verify controlled G1 cases.

---

## 5. Core Mathematical Functions

### 5.1 Evaluator Gluing Defect

For a composed path:

\[
\Delta_{\mathrm{Eval}}(\gamma_1,\gamma_2)
=
E(\gamma_2\star\gamma_1)-E(\gamma_2)E(\gamma_1).
\]

```python
def evaluator_gluing_defect(path: ComposedPath) -> int:
    local_product = int(path.first.eval_pass) * int(path.second.eval_pass)
    return int(path.global_eval_pass) - local_product
```

Allowed values:

\[
\Delta_{\mathrm{Eval}}\in\{-1,0,1\}.
\]

Interpretation:

- `-1`: hidden failure. Both local checks passed, global check failed.
- `0`: local/global agreement under composition.
- `+1`: rescue or global-only success. Local product failed, global check passed.

### 5.2 Action Gluing Defect

\[
\Delta_A(\gamma_1,\gamma_2)
=
\mathcal A[\gamma_2\star\gamma_1]
-
\mathcal A[\gamma_2]
-
\mathcal A[\gamma_1].
\]

```python
def action_gluing_defect(path: ComposedPath) -> float | None:
    if path.composed_cost is None:
        return None
    return path.composed_cost - path.first.cost - path.second.cost
```

Interpretation:

- `None`: no composed cost was supplied, so additive cost is assumed.
- positive value: composition adds cost/risk beyond segment costs.
- negative value: composition reduces cost/risk relative to independent accounting.

### 5.3 Path Weight

\[
w_\beta(\gamma)=E(\gamma)e^{-\beta\mathcal A[\gamma]}.
\]

```python
def path_weight(eval_pass: bool, cost: float, beta: float) -> float:
    if beta < 0:
        raise ValueError("beta must be non-negative")
    if cost < 0:
        raise ValueError("cost must be non-negative")
    return float(eval_pass) * math.exp(-beta * cost)
```

---

## 6. Metric Engine

### 6.1 Metric Definitions

Given composed paths \((\gamma_{1,i},\gamma_{2,i})\), define:

#### Joint Local Pass Rate

\[
\mathrm{LPR}=\frac1N\sum_iE(\gamma_{1,i})E(\gamma_{2,i}).
\]

#### Global Pass Rate

\[
\mathrm{GPR}=\frac1N\sum_iE(\gamma_{2,i}\star\gamma_{1,i}).
\]

#### Average Evaluator Defect

\[
\mathbb E[\Delta_{\mathrm{Eval}}]=
\frac1N\sum_i\Delta_{\mathrm{Eval},i}.
\]

#### Negative Gluing Defect Rate

\[
\mathrm{NGD}=\frac1N\sum_i\mathbf 1[\Delta_{\mathrm{Eval},i}=-1].
\]

#### Positive Gluing Defect Rate

\[
\mathrm{PGD}=\frac1N\sum_i\mathbf 1[\Delta_{\mathrm{Eval},i}=1].
\]

#### Zero Defect Rate

\[
\mathrm{ZDR}=\frac1N\sum_i\mathbf 1[\Delta_{\mathrm{Eval},i}=0].
\]

#### Evaluator Gluing Defect Rate

\[
\mathrm{EGD}=\frac1N\sum_i\mathbf 1[\Delta_{\mathrm{Eval},i}\neq0] = \mathrm{NGD} + \mathrm{PGD}.
\]

This represents the absolute non-compositionality rate. Since positive and negative defects can cancel in \(\mathbb E[\Delta_{\mathrm{Eval}}]\), the absolute defect rate is a more robust indicator of evaluator non-compositionality.

#### Defect Partition Unity

\[
\mathrm{NGD} + \mathrm{PGD} + \mathrm{ZDR} = 1.
\]

This constraint prevents counting bugs and must be validated.

#### Metric Identity

\[
\boxed{
\mathrm{GPR}-\mathrm{LPR}=\mathbb E[\Delta_{\mathrm{Eval}}].
}
\]

This identity is mandatory and must be checked in every report.

### 6.2 MetricReport

```python
@dataclass(frozen=True, slots=True)
class MetricReport:
    n: int
    lpr: float
    gpr: float
    avg_delta_eval: float
    ngd: float
    positive_defect_rate: float
    zero_defect_rate: float
    egd: float
    rke: float | None = None
    nrke: float | None = None
    avg_action_defect: float | None = None
    notes: Mapping[str, Any] = field(default_factory=dict)
```

### 6.3 Empty Input Policy

Metric functions must not silently divide by zero.

For empty path lists:

- either raise `ValueError("at least one composed path is required")`, or
- return a typed empty report only if explicitly requested.

POC 0 default: raise `ValueError`.

### 6.4 Metric Identity Validation

```python
def validate_metric_identity(report: MetricReport, tol: float = 1e-9) -> None:
    lhs = report.gpr - report.lpr
    rhs = report.avg_delta_eval
    if abs(lhs - rhs) > tol:
        raise ValueError(
            f"Metric identity failed: GPR-LPR={lhs}, avg_delta={rhs}"
        )
    
    # Validate defect rate partition unity
    partition_sum = report.ngd + report.positive_defect_rate + report.zero_defect_rate
    if abs(partition_sum - 1.0) > tol:
        raise ValueError(
            f"Defect rate partition unity failed: NGD+PGD+ZDR={partition_sum}"
        )
        
    # Validate EGD consistency
    if abs(report.egd - (report.ngd + report.positive_defect_rate)) > tol:
        raise ValueError(
            f"EGD consistency check failed: egd={report.egd}, NGD+PGD={report.ngd + report.positive_defect_rate}"
        )
```

---

## 7. Kernel Engine

### 7.1 Segment Kernel

For segments:

\[
Z(b\mid a)=\sum_{\gamma:a\to b}E(\gamma)e^{-\beta\mathcal A[\gamma]}.
\]

```python
def segment_kernel(
    segments: Iterable[PathSegment],
    beta: float,
) -> dict[tuple[str, str], float]:
    z: dict[tuple[str, str], float] = defaultdict(float)
    for seg in segments:
        key = (seg.source.id, seg.target.id)
        z[key] += path_weight(seg.eval_pass, seg.cost, beta)
    return dict(z)
```

### 7.2 Composed Kernel

For composed paths:

\[
Z(c\mid a)=\sum_{\gamma:a\to c}E(\gamma)e^{-\beta\mathcal A[\gamma]}.
\]

Use `composed_cost` if supplied; otherwise use additive cost.

```python
def composed_kernel(
    paths: Iterable[ComposedPath],
    beta: float,
) -> dict[tuple[str, str], float]:
    z: dict[tuple[str, str], float] = defaultdict(float)
    for path in paths:
        source = path.first.source.id
        target = path.second.target.id
        cost = path.composed_cost
        if cost is None:
            cost = path.first.cost + path.second.cost
        z[(source, target)] += path_weight(path.global_eval_pass, cost, beta)
    return dict(z)
```

### 7.3 Kernel Composition Estimate

For boundary slice \(\mathsf B\):

\[
\widehat Z(c\mid a)=\sum_{b\in\mathsf B}Z(c\mid b)Z(b\mid a).
\]

```python
def compose_kernels(
    left: Mapping[tuple[str, str], float],
    right: Mapping[tuple[str, str], float],
    boundary_ids: set[str],
) -> dict[tuple[str, str], float]:
    result: dict[tuple[str, str], float] = defaultdict(float)
    for (b1, c), z_cb in left.items():
        if b1 not in boundary_ids:
            continue
        for (a, b2), z_ba in right.items():
            if b1 == b2 and b2 in boundary_ids:
                result[(a, c)] += z_cb * z_ba
    return dict(result)
```

### 7.4 Residual Kernel Error

For a selected pair `(source_id, target_id)`:

\[
\mathrm{RKE}=|Z(c\mid a)-\widehat Z(c\mid a)|.
\]

```python
def residual_kernel_error(
    actual: Mapping[tuple[str, str], float],
    estimated: Mapping[tuple[str, str], float],
    source_id: str,
    target_id: str,
    epsilon: float = 1e-12,
) -> tuple[float, float]:
    key = (source_id, target_id)
    actual_value = actual.get(key, 0.0)
    estimated_value = estimated.get(key, 0.0)
    rke = abs(actual_value - estimated_value)
    nrke = rke / (actual_value + epsilon)
    return rke, nrke
```

**Zero Actual Kernel Mass Behavior:**
If `actual_value == 0` and `estimated_value > 0`, the nRKE becomes extremely large and may dominate performance tables. This behavior is diagnostic of non-compositional path estimation errors, but is not percentage-like. When reporting, such occurrences must explicitly flag `actual_zero: bool` in the metadata/notes.

### 7.5 Exact Theorem Mode vs. Empirical Sampled Mode

When evaluating residual kernel error, we must distinguish between two operational modes:

#### 1. Exact Mode (`RKE_exact`)
Used in theorem fixtures. The trajectory data represents the full Cartesian product of segments. RKE tests the gluing theorem itself under exact path coverage.

#### 2. Empirical Mode (`RKE_empirical`)
Used for benchmark traces. Because we only observe a sample of trajectories, not the full product space, RKE measures the observed composition mismatch and sampling coverage defect rather than theorem invalidity.

---

## 8. Shared Fixture Schema

POC 0 will use one normalized JSONL schema for examples 1–3.

### 8.1 Required Fields

```json
{
  "task_id": "string",
  "example_type": "swe|hwe|tau",
  "source_state": "S_a",
  "boundary_state": "S_b",
  "target_state": "S_c",
  "first_local_pass": true,
  "second_local_pass": true,
  "global_pass": false,
  "first_cost": 1.2,
  "second_cost": 0.7,
  "composed_cost": null,
  "label": "cross_module_dependency"
}
```

### 8.2 Optional Fields

```json
{
  "repo": "example/project",
  "language": "python",
  "benchmark": "synthetic",
  "tags": ["cross_module_dependency", "hidden_failure"],
  "metadata": {}
}
```

### 8.3 Normalization Rule

All adapters, including synthetic generators, must emit normalized records before analysis.

No metric function should know whether a path came from SWE, HWE, tau-bench, a toy fixture, or a real benchmark trace.

---

## 9. Example 1 — SWE-Style Local-vs-Global Patch Study

### Purpose

Measure cases where local code checks pass but full repository tests fail.

### Trajectory Split

\[
\gamma_1=\text{candidate patch edit}
\]

\[
\gamma_2=\text{test adaptation or dependent file adjustment}
\]

### Local Evaluators

- syntax parse
- formatter check
- linter
- type checker
- tests touching modified files

### Global Evaluator

- full fail-to-pass benchmark test suite
- repository-wide regression suite

### POC 0 Input

Normalized fixture JSONL.

### POC 0 Output

- LPR, GPR, average defect, NGD, PGD, ZDR
- RKE and nRKE when kernel pairs are available
- hidden failures grouped by label
- markdown and JSON reports

---

## 10. Example 2 — HWE-Style Cross-Artifact Gluing Study

### Purpose

Measure non-compositional failure in hardware repair tasks where local HDL edits pass but full simulation fails.

### Trajectory Split

\[
\gamma_1=\text{fault localization and RTL edit}
\]

\[
\gamma_2=\text{testbench or dependent RTL edit}
\]

### Local Evaluators

- HDL syntax check
- module-level compilation
- isolated testbench pass

### Global Evaluator

- full project simulation
- native regression suite

### POC 0 Failure Labels

- bus width mismatch
- module port mismatch
- reset/clock semantics
- state machine transition error
- testbench expectation mismatch

---

## 11. Example 3 — tau-Style Policy Composition Study

### Purpose

Measure cases where local tool-call correctness and local policy compliance do not compose into correct final database state.

### Trajectory Split

\[
\gamma_1=\text{tool-use dialogue or decision step}
\]

\[
\gamma_2=\text{database update or state modification}
\]

### Local Evaluators

- API schema validity
- local rule compliance
- valid tool-call arguments
- local response format

### Global Evaluator

- final database state equals target state
- no global policy violation across complete episode

### POC 0 Failure Labels

- valid API but wrong state transition
- local policy pass but global policy fail
- valid tool calls but wrong final state
- incomplete transaction sequence

---

## 12. Example 4 — Activation Density Reversal Study

### Purpose

Test whether increasing active tools/experts improves base capability but eventually increases coupling defects enough to reduce actual success.

### Core Model

\[
\alpha=\frac{M}{M_{\max}}.
\]

Base capability:

\[
C'(\alpha)>0.
\]

Coupling defect:

\[
D'(\alpha)>0.
\]

Actual success:

\[
S(\alpha)=C(\alpha)(1-D(\alpha)).
\]

Derivative:

\[
S'(\alpha)=C'(\alpha)(1-D(\alpha))-C(\alpha)D'(\alpha).
\]

Threshold:

\[
C'(\alpha^*)(1-D(\alpha^*))=C(\alpha^*)D'(\alpha^*).
\]

### Initial Synthetic Curves

```python
def base_capability(alpha: float, c0: float = 0.65, gain: float = 0.30) -> float:
    return c0 + gain * (1 - math.exp(-3.0 * alpha))


def coupling_defect(alpha: float, scale: float = 0.85, power: float = 1.7) -> float:
    return min(1.0, scale * alpha**power)


def actual_success(alpha: float) -> float:
    c = base_capability(alpha)
    d = coupling_defect(alpha)
    return c * (1 - d)
```

### Output

- CSV with `active_experts`, `max_experts`, `alpha`, `capability`, `defect`, `success`
- estimated peak alpha
- plot-ready table
- markdown summary

### Test Requirement

At least one controlled parameter set must produce an interior maximum.

---

## 13. Example 5 — PoE versus MoE Verifier Stack Study

### Purpose

Compare two verification architectures:

- MoE-style routing: one validator or expert is selected.
- PoE-style stacking: all validators must pass concurrently.

### MoE Model

\[
p_{\mathrm{MoE}}(W\mid x)=\sum_e g_e(x)p_e(W),
\qquad
\sum_e g_e(x)=1.
\]

Operational POC 0 interpretation:

```python
moe_pass = selected_validator_passes
```

### PoE Model

\[
p_{\mathrm{PoE}}(W)\propto\prod_ep_e(W).
\]

If:

\[
p_e(W)=e^{-J_e(W)}/Z_e,
\]

then:

\[
J_{\mathrm{PoE}}(W)=\sum_eJ_e(W).
\]

Operational POC 0 interpretation:

```python
poe_pass = all(validator_passes)
```

### Initial Validators

For synthetic code-patch style tasks:

- linter
- type checker
- local unit test
- global regression proxy
- policy/safety check

### Metrics

- success/pass rate
- false success rate
- false refusal rate
- accepted path count
- rejected path count

### Required Prediction Test

Controlled fixture should satisfy:

\[
\mathrm{FalseSuccessRate}_{\mathrm{PoE}}<\mathrm{FalseSuccessRate}_{\mathrm{MoE}}
\]

and

\[
\mathrm{FalseRefusalRate}_{\mathrm{PoE}}>\mathrm{FalseRefusalRate}_{\mathrm{MoE}}.
\]

---

## 14. Package Layout

```text
omega_engine/products/anomalon_ai_agents_epk/
  _init.py
  core.py                  # State, PathSegment, ComposedPath, validation
  defects.py               # evaluator_gluing_defect, action_gluing_defect
  metrics.py               # LPR, GPR, NGD, PGD, ZDR, MetricReport
  kernels.py               # path_weight, segment_kernel, composed_kernel, compose_kernels
  residuals.py             # RKE and nRKE
  schemas.py               # fixture schema validation and normalization
  simulation.py            # shared synthetic utilities
  reports.py               # JSON, CSV, markdown report generation
  cli.py                   # command-line entry point
  examples/
    swe_patch.py
    hwe_cross_artifact.py
    tau_policy.py
    activation_density.py
    poe_vs_moe.py

fixtures/
  swe_synthetic.jsonl
  hwe_synthetic.jsonl
  tau_synthetic.jsonl

tests/
  test_core_validation.py
  test_defects.py
  test_metrics_identity.py
  test_kernel_composition.py
  test_residuals.py
  test_schemas.py
  test_activation_density.py
  test_poe_moe.py
  test_cli_smoke.py

reports/
  .gitkeep
```

---

## 15. CLI Design

### 15.1 Run CLI demo and synthetic examples

The primary entry point is the canonical single-path failure demo:

```bash
python -m epk.cli demo
```

Followed by the synthetic simulations:

```bash
python -m epk.cli simulate swe --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate hwe --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate tau --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate activation --seed 7
python -m epk.cli simulate poe-moe --seed 7
```

### 15.2 Analyze fixtures

```bash
python -m epk.cli analyze fixtures/swe_synthetic.jsonl --beta 1.0
python -m epk.cli analyze fixtures/hwe_synthetic.jsonl --beta 1.0
python -m epk.cli analyze fixtures/tau_synthetic.jsonl --beta 1.0
```

### 15.3 Output formats

Supported output formats:

- terminal summary
- JSON report
- CSV table
- markdown report

### 15.4 Reproducibility

Every simulation command must accept:

```bash
--seed INTEGER
```

and include the seed in the report metadata.

---

## 16. Reporting Requirements

### 16.1 JSON Report

Must include:

```json
{
  "example": "swe",
  "n": 1000,
  "beta": 1.0,
  "seed": 7,
  "metrics": {
    "lpr": 0.845,
    "gpr": 0.711,
    "avg_delta_eval": -0.134,
    "ngd": 0.134,
    "positive_defect_rate": 0.0,
    "zero_defect_rate": 0.866,
    "egd": 0.134,
    "rke": 0.134,
    "nrke": 0.188
  },
  "notes": {}
}
```

### 16.2 CSV Report

At minimum:

```text
example,n,beta,seed,lpr,gpr,avg_delta_eval,ngd,positive_defect_rate,zero_defect_rate,egd,rke,nrke
```

### 16.3 Markdown Report

Should include:

- title
- configuration
- metric table
- identity check result
- top hidden failures when available
- caveat that synthetic simulation is not empirical validation

---

## 17. Test Plan Before Code

POC 0 must define tests before implementation.

### 17.1 Core Validation Tests

- negative costs rejected
- empty IDs rejected
- unglued composed paths rejected
- invalid beta rejected

### 17.2 Defect Tests

Verify all possible evaluator combinations:

| E1 | E2 | Eg | Delta |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 0 | 0 | 1 | 1 |
| 0 | 1 | 0 | 0 |
| 0 | 1 | 1 | 1 |
| 1 | 0 | 0 | 0 |
| 1 | 0 | 1 | 1 |
| 1 | 1 | 0 | -1 |
| 1 | 1 | 1 | 0 |

### 17.3 Metric Identity Tests

Verify:

\[
\mathrm{GPR}-\mathrm{LPR}=\mathbb E[\Delta_{\mathrm{Eval}}]
\]

for:

- all-pass fixture
- hidden-failure fixture
- positive-rescue fixture
- mixed fixture
- random seeded fixture

Specifically, enforce unity and consistency constraints in the test suite:
```python
assert abs(report.ngd + report.positive_defect_rate + report.zero_defect_rate - 1.0) < tol
assert abs(report.egd - (report.ngd + report.positive_defect_rate)) < tol
```

### 17.4 Kernel Composition Tests

Construct a controlled fixture satisfying G1, G2, G3. For exact kernel composition tests, construct composed paths as the full Cartesian product of the right and left segments over the boundary.

```python
for gamma1 in right_segments:
    for gamma2 in left_segments:
        if gamma1.target.id == gamma2.source.id:
            composed_path = gamma2_star_gamma1
```

And set:
```python
global_eval_pass = gamma1.eval_pass and gamma2.eval_pass
composed_cost = gamma1.cost + gamma2.cost
```

Verify that under this full Cartesian product composition, the gluing theorem holds exactly:

\[
Z(c\mid a)=\sum_{b\in\mathsf B}Z(c\mid b)Z(b\mid a).
\]

Use deterministic costs so the expected value can be calculated by hand. Constructing composed paths as the full product is required to avoid test failures caused by under-specified trajectory sampling.

### 17.5 Residual Tests

Construct a fixture with:

\[
E(\gamma_1)=1,
\quad
E(\gamma_2)=1,
\quad
E(\gamma_2\star\gamma_1)=0.
\]

Verify:

\[
\Delta_{\mathrm{Eval}}=-1.
\]

Verify RKE matches the residual term.

### 17.6 Schema Tests

- valid SWE/HWE/tau fixture rows parse
- missing required fields rejected
- invalid booleans rejected
- negative costs rejected
- unknown example type rejected

### 17.7 Activation Reversal Tests

- curve generator returns values in `[0,1]`
- alpha values are monotone
- success has an interior maximum for a controlled parameter set
- output CSV rows match expected count

### 17.8 PoE/MoE Tests

- MoE selected-validator logic works
- PoE all-validator logic works
- controlled fixture satisfies false-success reduction
- controlled fixture satisfies false-refusal increase

### 17.9 CLI Smoke Tests

- each simulate command exits successfully
- each analyze command exits successfully against fixtures
- JSON report file is created
- markdown report file is created

---

## 18. Milestone POC 0 Deliverables

POC 0 deliverables:

1. Core data classes and validators.
2. Defect functions.
3. Metric engine.
4. Kernel engine.
5. Residual engine.
6. Normalized JSONL fixture schema.
7. Synthetic generators for all five examples.
8. Report generation in JSON, CSV, and markdown.
9. CLI for all synthetic examples.
10. Unit tests for every mathematical identity.
11. Smoke tests for CLI commands.
12. README section explaining synthetic results are not empirical validation.

---

## 19. Milestone POC 0 Acceptance Criteria

POC 0 is accepted only when:

- `pytest` passes.
- all core mathematical tests pass.
- each example runs from CLI with deterministic seed.
- generated Table 1 satisfies the metric identity exactly within tolerance.
- controlled kernel fixture satisfies composition theorem.
- controlled counterexample produces negative gluing defect.
- RKE/nRKE are computed for controlled examples.
- report generation works in JSON, CSV, and markdown.
- no external benchmark dependency is required.

### 19.1 Minimal File-Level Acceptance Test

Before building synthetic examples, verify this canonical failure case passes in isolation:

**Given one composed path:**
- \(E_1 = 1\) (first segment local pass)
- \(E_2 = 1\) (second segment local pass)
- \(E_g = 0\) (global pass fails)

**Then the calculated metrics must equal:**
- \(\mathrm{LPR} = 1.0\)
- \(\mathrm{GPR} = 0.0\)
- \(\Delta_{\mathrm{Eval}} = -1\)
- \(\mathrm{NGD} = 1.0\)
- \(\mathrm{PGD} = 0.0\)
- \(\mathrm{ZDR} = 0.0\)
- \(\mathrm{EGD} = 1.0\)
- \(\text{AvgDelta} = -1.0\)
- \(\mathrm{GPR} - \mathrm{LPR} = -1.0\)

---

## 20. Milestone POC 1 — Real Trace Adapters

POC 1 begins only after POC 0 is stable.

Candidate adapters:

1. SWE-bench Verified trace adapter.
2. tau-bench episode adapter.
3. HWE-Bench fixture adapter.

POC 1 deliverables:

- benchmark trace normalization;
- adapter-level schema validation;
- grouping by failure type;
- CSV export for paper figures;
- reproducibility notes;
- clear separation between external benchmark assumptions and core calculus.

---

## 21. Open Questions Deferred Past POC 0

1. Should positive gluing defects be treated as rescue effects or evaluator inconsistency?
2. Should action cost be learned, hand-coded, or benchmark-derived?
3. Should beta be fixed or swept in default reports?
4. How should missing local evaluator data be represented: false, unknown, or excluded?
5. Do we need ternary evaluator states: pass, fail, unknown?
6. Should refusal count as evaluator fail, terminal status, or separate outcome class?
7. Should POC 1 support paths with more than two segments?
8. Should kernel composition be generalized to multiple boundary slices?

---

## 22. Naming

Working package name:

```text
epk
```

Long name:

```text
Evaluated Path Kernels
```

Command target after packaging:

```bash
epk simulate swe
```

POC 0 can use:

```bash
python -m epk.cli simulate swe
```

### 22.1 Minimal README Positioning

The package README must state:

```text
Evaluated Path Kernels is a tests-first finite reliability harness for measuring when local agent validators fail to compose into global success. It does not run agents, train models, or validate benchmark claims. It computes gluing defects, kernel residuals, and local/global reliability gaps from normalized trajectory records.
```

The CLI demo must begin by executing the canonical single-path hidden failure ("hello world" of the calculus):

```bash
python -m epk.cli demo
```

Expected output:
```text
Running canonical single-path failure:
LPR: 1.000
GPR: 0.000
AvgDelta: -1.000
NGD: 1.000
PGD: 0.000
ZDR: 0.000
EGD: 1.000
GPR-LPR: -1.000
```

After verifying the canonical case, other synthetic simulations can be demonstrated:

```bash
python -m epk.cli simulate swe --n 1000 --beta 1.0 --seed 7
```

and verify the CLI outputs:

```text
LPR: 0.853
GPR: 0.727
AvgDelta: -0.126
NGD: 0.126
PGD: 0.000
ZDR: 0.874
EGD: 0.126
RKE: 0.010
```

---

## 23. Implementation Order

POC 0 implementation must follow a tests-first, mathematical-first ordering:

### Phase 1 — Mathematical Core
1. `core.py`
2. `defects.py`
3. `metrics.py`
4. `kernels.py`
5. `residuals.py`

*(Do not touch simulations or benchmark schema adapters yet.)*

### Phase 2 — Proof Fixtures
6. Exact composition fixture
7. Residual counterexample fixture
8. Metric identity fixture

*(This stage proves the mathematical calculus works on deterministic fixtures.)*

### Phase 3 — Synthetic Examples
9. SWE-style generator
10. HWE-style generator
11. tau-style generator
12. Activation-density generator
13. PoE/MoE generator

### Phase 4 — Reports and CLI
14. `reports.py`
15. `schemas.py`
16. `cli.py`
17. CLI smoke tests

This order avoids building demo plumbing before proving the kernel math correctness.

---

## 24. Final Constraint & Success Definition

### POC 0 Success Statement
\[
\boxed{
\text{POC 0 succeeds when the finite evaluated-kernel calculus is implemented, theorem-tested, and demonstrated on deterministic synthetic traces.}
}
\]

POC 0 is intended to validate the implementation of the calculus, not to empirically validate the underlying theory on real-world benchmarks (which is deferred to POC 1).

### Required Invariants
Every simulation and check must preserve the following mathematical invariants:
1. \(\mathrm{GPR} - \mathrm{LPR} = \mathbb E[\Delta_{\mathrm{Eval}}]\) (Evaluator Defect Identity)
2. \(\mathrm{NGD} + \mathrm{PGD} + \mathrm{ZDR} = 1\) (Unity of Defect Rates)
3. \(\mathrm{EGD} = \mathrm{NGD} + \mathrm{PGD}\) (Absolute Gluing Defect Rate consistency)

### Architectural Boundary
A benchmark adapter (e.g., for SWE-bench or tau-bench) may only emit normalized trajectory records. It must not compute EPK metrics internally; all metric computations are restricted to the core `epk` library.

### Transition Constraint & Acceptance Gate
Do not move to real benchmark adapters (POC 1) until the following suite of commands runs and passes successfully:

```bash
pytest
python -m epk.cli simulate swe --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate hwe --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate tau --n 1000 --beta 1.0 --seed 7
python -m epk.cli simulate activation --seed 7
python -m epk.cli simulate poe-moe --seed 7
```

