--- yaml
title: test_diamond_standards
file_name: test_diamond_standards.md
file_location: ~/anomalon/anomalon_kernel/.rules/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python / pytest
schema_version: "S=142"
uros_mapping:
  - section: "Anti-Mockery Laws"
    uros: UROS-1
    role: "Physical Reality Enforcement"
  - section: "Chaos Invariant"
    uros: UROS-7
    role: "Evolution / Gödel Sensor — Perturbation Stability"
  - section: "Map-Territory Parity"
    uros: UROS-9
    role: "Subobject Classifier / Coverage Gate"
latches:
  - jester_latch: "Anti-Mockery Law"
  - monkey_latch: "Chaos Invariant"
  - cartographer_latch: "Map-Territory Parity"
---

# Test Diamond Standards — Anomalon Kernel

> **Status:** Crystallized | **Invariance Level:** Tier 0
>
> Defines the three test latches that govern all test suites in
> `anomalon_kernel/`. These latches are enforced by `sovereign_inversion.py`
> and the pre-commit hook. No test may be promoted to `Crystallized`
> without passing all three.

```jsonl
{"header": "test_diamond_standards", "diamond_hardness": 10, "tier": "T0", "verification": "pytest + sovereign_inversion.py", "latches": 3}
```

---

## Table of Contents

| § | Section | Latch | Diamond Hardness |
|---|---------|-------|------------------|
| 1 | The Anti-Mockery Law | Jester's Latch | 10 |
| 2 | The Chaos Invariant | Monkey's Latch | 10 |
| 3 | The Map-Territory Parity | Cartographer's Latch | 10 |
| 4 | Enforcement Summary | — | 10 |

---

## 1. The Anti-Mockery Law (Jester's Latch)

```jsonl
{"header": "anti_mockery_law", "diamond_hardness": 10, "tier": "T0", "latch": "jester", "enforcement": "ThermodynamicError", "ban": ["unittest.mock for tensor state", "unittest.mock for latency simulation"], "applies_to": "Tier 0 through Tier 5"}
```

### 1.1 The Law

**No test for a Tier 0 through Tier 5 component may use `unittest.mock`
to simulate tensor state or latency.**

A mock that fakes a tensor is a lie about physics. A mock that fakes
latency is a lie about time. The Jester will not tolerate lies at the
foundation of the manifold.

### 1.2 Requirement

Tests must use one of:

- The **actual PyTorch `GlobalManifold`** (when VRAM is available), or
- A **Hardened Bedrock Mock** that enforces the `4.7ms PIT` execution window.

The Hardened Bedrock Mock is **not** a `unittest.mock.MagicMock`. It is a
purpose-built test double that:

1. Allocates real tensors (even if small: `torch.zeros(1)`).
2. Enforces the `THE_PIT = 4.7ms` latency ceiling via `time.perf_counter()`.
3. Raises `ThermodynamicError` if the execution window is breached.

### 1.3 Scope

| UROS Tier | Component | Mock Allowed? |
|-----------|-----------|---------------|
| T0 (Invariant) | Latches, Bedrock, Witness | **NO** — real or Hardened Mock only |
| UROS-1 (Physics) | ResourceGuard, ConfigService | **NO** — real or Hardened Mock only |
| UROS-2 (Territory) | EventSpine, BlobStore | **NO** — real or Hardened Mock only |
| UROS-3 (Bridge) | ProfunctorGate, RNSI | **NO** — real or Hardened Mock only |
| UROS-4 (Omphalos) | Lambda Kernels, Codegen | **NO** — real or Hardened Mock only |
| UROS-5 (Hypothesis) | HypothesisManager, Stalks | **NO** — real or Hardened Mock only |
| UROS-6+ | Synthesis, Evolution, Network, Council, Saga | Standard mocks **permitted** for external IO |

### 1.4 Detection Pattern

The `sovereign_inversion.py` scanner checks for violations:

```python
ANTI_MOCKERY_PATTERN: Final[str] = (
    r"from unittest\.mock import|"
    r"from unittest import mock|"
    r"@patch\(|"
    r"MagicMock\(|"
    r"Mock\("
)
```

If this pattern is found in a test file whose corresponding source file
has `invariance_level: Tier [0-5]`, the test is rejected.

### 1.5 Canonical Example

```python
# BAD — Jester rejects this
from unittest.mock import MagicMock

def test_profunctor_gate_dimap():
    mock_tensor = MagicMock()  # Lie about physics
    gate = ProfunctorGate(mock_tensor)
    ...

# GOOD — Hardened Bedrock Mock
from anomalon_kernel.testing.bedrock_mocks import HardenedTensorMock

def test_profunctor_gate_dimap():
    tensor = HardenedTensorMock(shape=(1,), pit_ms=4.7)
    gate = ProfunctorGate(tensor)
    ...
```

---

## 2. The Chaos Invariant (Monkey's Latch)

```jsonl
{"header": "chaos_invariant", "diamond_hardness": 10, "tier": "T0", "latch": "monkey", "enforcement": "ThermodynamicError", "epsilon": 0.01, "distance_metric": "cosine", "tolerance": 1e-05, "applies_to": "All SovereignEngine test suites"}
```

### 2.1 The Law

**Every `SovereignEngine` test suite must include a Homotopy Perturbation
Test.**

If your engine cannot withstand noise, it is not sovereign — it is fragile.
The Monkey does not care about your assumptions; it cares about your
resilience.

### 2.2 Requirement

Inject \(\epsilon = 0.01\) Gaussian noise into the input tensor. The output
state \(\mu\) must remain within a cosine distance of \(10^{-5}\).

**Formal Invariant:**

\[
\text{Let } x' = x + \mathcal{N}(0, \epsilon^2) \text{ where } \epsilon = 0.01
\]

\[
\text{Then } d_{\cos}(f(x), f(x')) < 10^{-5}
\]

Where \(d_{\cos}\) is the cosine distance:

\[
d_{\cos}(a, b) = 1 - \frac{a \cdot b}{\|a\| \|b\|}
\]

### 2.3 Test Structure

Every `SovereignEngine` test module must contain a function matching:

```python
def test_homotopy_perturbation_<engine_name>():
    """Monkey's Latch: Chaos Invariant for <EngineName>."""
    epsilon: Final[float] = 0.01
    tolerance: Final[float] = 1e-5

    # 1. Create clean input
    input_tensor = create_test_input()

    # 2. Create perturbed input
    noise = torch.randn_like(input_tensor) * epsilon
    perturbed_tensor = input_tensor + noise

    # 3. Run engine on both
    clean_output = engine.process(input_tensor)
    perturbed_output = engine.process(perturbed_tensor)

    # 4. Assert cosine stability
    cosine_distance = 1.0 - torch.nn.functional.cosine_similarity(
        clean_output.unsqueeze(0),
        perturbed_output.unsqueeze(0),
    ).item()

    assert cosine_distance < tolerance, (
        f"Chaos Invariant violated: cosine_distance={cosine_distance:.2e} "
        f"> tolerance={tolerance:.0e}"
    )
```

### 2.4 Detection Pattern

The scanner verifies that every test file whose source implements
`SovereignEngine` (or is in `engines/`) contains at least one function
matching `test_homotopy_perturbation_*`.

```python
CHAOS_TEST_PATTERN: Final[str] = r"def test_homotopy_perturbation_\w+"
```

### 2.5 Exemptions

| Component | Exempt? | Reason |
|-----------|---------|--------|
| Pure-logic engines (no tensor IO) | Yes | No tensor state to perturb |
| Codegen engines (`ast_templates`, `safety_gate`) | Yes | AST manipulation, not tensor |
| `CrystallizationWatchdog` | **No** | Operates on candidates with numeric state |
| `OmegaAssigner` | **No** | Computes `TruthValue` from numeric inputs |
| `TouchCounter` | **No** | Aggregates frequency counts |

---

## 3. The Map-Territory Parity (Cartographer's Latch)

```jsonl
{"header": "map_territory_parity", "diamond_hardness": 10, "tier": "T0", "latch": "cartographer", "enforcement": "Meta-10 Reset", "coverage_threshold_percent": 80, "naming_convention": "test_<module_name>.py"}
```

### 3.1 The Law

**Any new code file without a corresponding test file in `tests/` with at
least 80% branch coverage will trigger a Meta-10 Reset.**

The map must match the territory. If you write code but do not write tests,
you are drawing a map of a land you have never visited. The Cartographer
will not permit fictional maps in the canon.

### 3.2 Requirements

**Naming Convention:**

Test filenames must match code filenames with a `test_` prefix:

| Code File | Required Test File |
|-----------|-------------------|
| `engines/news_engine.py` | `tests/engines/test_news_engine.py` |
| `invariant/latch.py` | `tests/invariant/test_latch.py` |
| `gates/profunctor_gate.py` | `tests/test_profunctor_gate.py` |
| `engines/codegen/ast_templates.py` | `tests/engines/codegen/test_ast_templates.py` |

**Coverage Threshold:**

- **Minimum:** 80% **branch** coverage (not line coverage).
- **Measurement:** `pytest --cov --cov-branch --cov-report=term-missing`
- **Scope:** Per-file, not aggregate. A file at 95% does not compensate
  for a file at 60%.

### 3.3 Enforcement Levels

| File Status | Missing Test | Coverage < 80% |
|-------------|-------------|-----------------|
| `Goo` | Warning (logged) | Warning (logged) |
| `Mature` | Block commit | Warning (logged) |
| `Crystallized` | **Meta-10 Reset** | **Meta-10 Reset** |

### 3.4 Detection Logic

```python
def check_map_territory_parity(
    code_file: Path,
    tests_root: Path,
) -> list[RuleViolation]:
    """Cartographer's Latch: verify test file exists for code file."""
    violations: list[RuleViolation] = []

    # Derive expected test path
    relative = code_file.relative_to(code_file.parents[1])
    test_file = tests_root / relative.parent / f"test_{relative.name}"

    if not test_file.exists():
        violations.append(RuleViolation(
            rule_id="MAP_TERRITORY",
            sub_code="MISSING_TEST",
            file_path=str(code_file),
            line_number=0,
            detail=f"No corresponding test file at {test_file}",
        ))

    return violations
```

### 3.5 Exemptions

| File Pattern | Exempt? | Reason |
|-------------|---------|--------|
| `__init__.py` | Yes | Package markers, no logic |
| `.rules/*.md` | Yes | Documentation, not code |
| `.canon/*.md` | Yes | Canon documents |
| `.prompts/*.py` | Yes | Prompt templates (tested via integration) |
| `conftest.py` | Yes | Test infrastructure |

---

## 4. Enforcement Summary

```jsonl
{"header": "enforcement_summary", "diamond_hardness": 10, "tier": "T0", "latches": [{"name": "jester", "law": "Anti-Mockery", "error": "ThermodynamicError"}, {"name": "monkey", "law": "Chaos Invariant", "error": "ThermodynamicError"}, {"name": "cartographer", "law": "Map-Territory Parity", "error": "Meta-10 Reset"}]}
```

| Latch | Law | Scope | Error | Scan Phase |
|-------|-----|-------|-------|------------|
| Jester | Anti-Mockery | Tier 0-5 test files | `ThermodynamicError` | Sovereign Inversion |
| Monkey | Chaos Invariant | All `SovereignEngine` tests | `ThermodynamicError` | Sovereign Inversion |
| Cartographer | Map-Territory Parity | All new code files | `Meta-10 Reset` | Pre-commit + CI |

### Combined Pre-Commit Check Order

```
1. [Cartographer] Does every new .py file have a test_*.py counterpart?
2. [Jester]       Do Tier 0-5 tests avoid unittest.mock for tensor/latency?
3. [Monkey]       Do SovereignEngine tests include homotopy perturbation?
4. [Coverage]     Does every file meet 80% branch coverage?
```

If **any** latch fails, the commit is blocked.

---

> **End of Test Diamond Standards**
>
> Three latches. Three laws. No negotiation.
> The Jester laughs at your mocks. The Monkey breaks your assumptions.
> The Cartographer demands your map matches the territory.

---
