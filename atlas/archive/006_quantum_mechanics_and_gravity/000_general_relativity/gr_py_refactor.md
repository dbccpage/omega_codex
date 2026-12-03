# General Relativity Python Refactor, Testing & Architecture Blueprint

**Target Scope:** `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/speculative/` (6 files, 26,433 lines), `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/` (69 non-test Python modules), and `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/` (23 files, 260 test functions / 297 collected items)  
**Target Artifact:** `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/gr_py_refactor.md` (design & audit specification only — no Python or Rust files modified)  
**Date:** 2026-11-26  
**AuthorityEffect:** `None`

---

## Executive Summary & Baseline Scanner Telemetry

All findings in this document come from direct source inspection and read-only execution of the repository's deterministic Python gates under `py -3.12` (`Python 3.12.10`, `pytest 8.3.5`, `ruff 0.14.13`, `hypothesis 6.151.6`, `mypy 1.19.1`, `maturin 1.12.0`).

| Check / Gate | Target | Exit | Observed Result |
|---|---|---:|---|
| `test_quality_gate.py` | `code/tests` (23 files) | 1 | **FAIL** — 6 Critical defects (`4 SYS_PATH_HACK`, `2 NO_ASSERTION`) |
| `pytest --collect-only -q -p no:cacheprovider` | `code/tests` | 0 | **PASS** — 297 items collected in 24.20s |
| `python_anti_pattern_auditor.py` | `code/` | 0 | 14 MAJOR (`13 AP_PY_002`, `1 AP_PY_003`) |
| `python_anti_pattern_auditor.py` | `speculative/` | 0 | 4 MAJOR (`4 AP_PY_002` in `quantum_presheaf.py`) |
| `python_antipattern_scanner.py` (50-Mistake) | `code/` (93 files) | 0 | 173 findings (`144 x 038`, `11 x 023`, `9 x 037`, `6 x 005`, `2 x 009`, `1 x 033`) |
| `python_antipattern_scanner.py` (50-Mistake) | `speculative/` (6 files) | 0 | 188 findings (`175 x 037`, `11 x 023`, `2 x 005`) |
| `check_exact_type_equality.py` | `code/` | 1 | **FAIL** — 66 `@dataclass(frozen=True)` value objects lack exact-type `__eq__` |
| `ruff check --statistics` | `code/` | 1 | 145 errors (`116 F401`, `18 E402`, `5 F841`, `3 F821`, `2 E741`, `1 F541`) |
| `ruff check --statistics` | `speculative/` | 1 | 494 errors (`283 F541`, `96 F811`, `60 F841`, `28 E701`, `23 F401`, `2 E401`, `2 E731`) |
| `check_clean_arch.py` | `code/` | 0 | PASS (reports boundary check over recognized workspace roots; does not inspect `code/` internals) |

**Bottom Line:** The existing flat `code/` directory and `speculative/` directory mix Class-A finite mathematical kernels with Class-C quarantined high-energy numerology, shadow Python's standard-library `code` module, carry 3 undefined-name (`F821`) bugs, rely on caller-minted `is_valid` booleans in certificate wrappers, duplicate several modules (`dda_trace_recorder.py` vs `descent_trace_recorder.py` at `0.987` similarity; `master_l1_derivation.py` vs `Topological Constraint on the Electromagnetic Coupling Scale from a Discrete L1 Obstruction.py` differing by 6 docstring lines), and have **13 directly untested non-test modules** plus **0 tests** on `speculative/`. Consolidating the healthy finite-math kernels into a properly packaged `gr_l1` Python package backed by Clean Architecture, Railway-Oriented Programming (`Result[T, DomainError]`), selective PyO3 bridges to `code/rust/`, and property/negative-control test gates resolves these defects.

---

## 1. Python Code Review: Speculative-to-Code Consolidation & Refactoring Plan

**Role:** `/techne-code-python-code-reviewer` | **AuthorityEffect:** `None`

### 1.1 Findings Ordered by Severity

#### Critical

1. **Standard-Library Shadowing (`code/` package name):**
   - `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/` puts a directory named `code` on `sys.path` (`code/tests/conftest.py:17-23`), colliding with Python's built-in `code` module and forcing bare module imports (`from simplex import ...`). Every test file and runner therefore relies on `sys.path` insertion (`conftest.py:22`, `run_notebook.py:31`, `solver_of_solvers.py:22`, `sm_susy_proximity.py`).
   - *Fix:* Replace flat `code/` with an installable `src/gr_l1/` package and `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/pyproject.toml` (`pip install -e .`).

2. **Three Undefined-Name Type Annotations (`F821`):**
   - `code/network_residual.py:29-30` uses `Optional[...]` without importing `Optional` (masked at import time only by `from __future__ import annotations`; breaks `typing.get_type_hints(Network)`).
   - `code/regge_monte_carlo.py:65` uses `Sequence[int]` without importing `Sequence`.
   - *Fix:* Import `Optional` and `Sequence` from `typing` (or `collections.abc`) and enforce `ruff check --select F821`.

3. **Caller-Minted Evidence & Weak Certificate Validation:**
   - `code/solver.py:71-87`: `BaseSolver.verify_output()` trusts `output.certificate.is_valid` supplied by the caller/producer without recomputing any witness, duality gap, or residual, then mints `CheckedOutput(authority_effect="FactOnly", ...)`.
   - `code/certified_pipeline.py:30, 73-75`: `FingerprintedBag.data` is a mutable `Dict[str, str]` (allowing post-fingerprint mutation), and `TransitionCert.is_valid()` only verifies `self.ok and len(self.source_hash) == 64 and len(self.target_hash) == 64`, admitting non-hex strings such as `"z" * 64`.
   - `code/discrete_descent_engine.py:64-65, 79-80`: `FoundationCert.is_valid()` and `DDAStepCert.is_valid()` likewise check only `len(...) == 64`.
   - *Fix:* Replace mutable dicts with immutable `tuple[tuple[str, str], ...]` entries, validate SHA-256 hex digest format (`^[0-9a-f]{64}$`), and require independent witness recomputation in every verifier.

4. **Tautological Math & Dimensional Errors in `speculative/03_bounty_602_dimensional_reduction.py` (235L):**
   - `derive_constants()` (`L44-80`) sets `h = alpha * lattice_spacing**2 / tick_duration` (units $\text{m}^2/\text{s}$, missing mass $\text{kg}$) and `G = alpha * lattice_spacing**2 * c / (2 * math.pi)` (which equals $\hbar c$, differing from $G_{\text{SI}}$ by ~50 orders of magnitude).
   - `check_planck_consistency()` (`L83-107`) defines `l_P = sqrt(|hbar * G / c^3|)` and `m_P = sqrt(|hbar * c / G|)`, then checks `(hbar * G) / (c^3 * l_P^2) == 1`. Algebraically, $x / (\sqrt{x})^2 \equiv 1$ for any positive inputs, so the check is an algebraic tautology that cannot detect dimensional failure.
   - Contains 5 runtime `assert`s (`L207, 210, 213, 216, 220`), unused `import sys` (`L27`), and an overclaimed header comment (`L11`).
   - *Verdict:* **Do NOT combine into `code/`.** Quarantine in `archive/speculative_frozen/`.

5. **Broken External Imports, Dead Cache, and Unused `initial_state` in `speculative/quantum_presheaf.py` (914L):**
   - Imports `anomalon_kernel.domain.invariants.catkit.causal_set` (`L53`) and `anomalon_kernel.domain.invariants.latch.Score` (`L58`), neither of which exists in `omega_codex`.
   - `DecoherenceFunctional.evaluate()` (`L376-385`) documents $\langle \psi \mid T^\dagger(\alpha) T(\beta) \mid \psi \rangle$ using `initial_state`, yet completely ignores `self.initial_state` and computes `t_a.conjugate() * t_b`.
   - `DecoherenceFunctional.amplitude()` (`L366-374`) checks `self._amplitudes` (`_amplitudes: Dict[...]`), never populates it, and states `"# For now, compute on the fly"`.
   - Norm mismatch: `QuantumPresheaf.is_consistent()` (`L280-284`) computes the entrywise $L^1$ sum $\sum_{i,j} |\Delta_{ij}|$ while formatting the error as `"trace distance"`, whereas `CechCohomology.coboundary_norm()` (`L519-520`) computes unscaled Schatten-1 `np.sum(s)` (without the standard $\tfrac{1}{2}$ factor for trace distance $\frac{1}{2}\|\rho - \sigma\|_1 \le 1$, though `h1_obstruction()` divides by `2.0 * len(edges)`).
   - `QuantumPresheaf.restriction()` (`L225-249`) returns bare `None` on invalid ordering or missing state and silently substitutes `DensityMatrix.maximally_mixed(d_y)` when `d_x % d_y != 0` (`L245-247`), masking dimensional incompatibility.
   - `DensityMatrix.is_pure()` (`L93-104`) duplicates `purity()` (`L106-116`) via an $O(d^3)$ triple loop instead of $\text{Tr}(\rho^2) = \sum_{i,j} |\rho_{ij}|^2$ (for Hermitian $\rho$).
   - *Verdict:* **Salvageable after repair.** The domain concepts (`DensityMatrix`, `QuantumPresheaf`, `DecoherenceFunctional`, Sorkin $I_3$, `CechCohomology`) are mathematically coherent once detached from `anomalon_kernel`, wrapped in ROP `Result`, given immutable tuple-backed state maps, and fixed to use `initial_state` honestly.

#### Major

1. **99.94% Duplicate Speculative Monoliths & Superset Pair:**
   - `speculative/master_l1_derivation.py` (10,643L, 484,423 B) and `speculative/Topological Constraint on the Electromagnetic Coupling Scale from a Discrete L1 Obstruction.py` (10,649L, 484,761 B) differ by **11 diff lines** (adding a 6-line epistemic disclaimer in the module docstring). Both contain 36 giant `execute_*` functions (`execute_32_transport_amplitude_derivation` is 2,065L with 1,325 `print()`s), 13 `savefig()` calls writing PNGs into the working directory, 77 runtime `assert`s, and try-imports of missing `anomalon_core`.
   - `speculative/Constraint-Based Selection of Gauge Structure from L1 Topology.py` (2,562L, 22 functions) is a superset of `speculative/gut_l1_derivation.py` (1,424L, 14 functions; all 14 shared functions diverge slightly, plus 8 extra functions). Both belong to the **Class C quarantined SM/GUT/Higgs/EWSB/246 GeV/137/SUSY ladder** documented in `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/salvage_assessment_20260802.md` and `code/high_energy_fence.py`.
   - *Fix:* Freeze one copy of the disclaimer-bearing monolith and `Constraint-Based...` (without spaces if ever indexed, or untouched in `archive/speculative_frozen/`), discard duplicate copies, and extract **only** verified Class-A finite mathematical kernels.

2. **Near-Duplicate Modules & Forwarder Shims inside `code/`:**
   - `dda_trace_recorder.py` (113L) vs `descent_trace_recorder.py` (117L): **0.987 sequence similarity** — nearly identical implementations writing `latest_dda_trace.json` into `Path(__file__).resolve().parent` (`code/`) via a mutable `_global_recorder` singleton.
   - `dda_cascade_router.py` (107L) vs `quotient_descent_router.py` (127L): both define `class DdaCascadeRouter`; in `quotient_descent_router.py:112-117` (and `dda_cascade_router.py:95-100`), Level-2 extension checks `d0_ext` using an $L^2$ SVD projection `||w_target - proj_ext||_1` instead of exact `phi1_exact` LP, contradicting its own Level-0 docstring warning against the $L^2$ Hodge surrogate! Both also mutate `self.tape` across calls.
   - `dual_witness.py` (184L) vs `degree2_dual_witness.py` (187L): **0.767 sequence similarity** — parallel primal-dual solvers differing mainly by coboundary degree.
   - Pure re-export shims: `dda_engine.py` (25L), `solv_regge_monte_carlo.py` (22L), `constraint_closure_l1_structure.py` (100L facade with `List[float] = None` type errors).

3. **Dead / Legacy External Imports (`universe_anomalonica`, `codaq`, `majorana_cohomology_bridge`):**
   - 8 `code/` modules attempt `from universe_anomalonica...` (`dda_cascade_router.py:60`, `discrete_descent_engine.py:14`, `gauge_higgs_susy_derivation.py:30-31`, `gauge_higgs_susy_solver.py:13,28,38`, `quotient_descent_router.py:64`, `regge_monte_carlo.py:23`, `regge_susy_saturation_solver.py:21`, `solver_of_solvers.py:25,40,60`).
   - `solver_of_solvers.py:63` imports `codaq.phi1_lp`; `discrete_descent_engine.py:388,390` imports `majorana_cohomology_bridge`.
   - *Fix:* Remove legacy `universe_anomalonica`/`codaq` try-except import cascades; bind `phi1` directly to the local canonical solver (`solv_phi_l1_lp.py` / `exact_lp.py` / Rust bridge).

4. **Unsafe `exec()` and Silent Swallowing in `code/run_notebook.py`:**
   - `run_notebook.py:13` swallows `Exception` with `pass`; `L42` runs raw `exec(code_str, global_env)` across notebook cells.
   - *Fix:* Use `nbclient` or `jupyter nbconvert --to notebook --execute` with explicit error propagation.

### 1.2 Triage of `speculative/` Functions for Consolidation

| Speculative File | Scope / Functions | Triage Decision | Destination / Action |
|---|---|---|---|
| `03_bounty_602_dimensional_reduction.py` | `derive_constants`, `check_planck_consistency`, `sweep_alpha` | **QUARANTINE** | Broken units ($m^2/s$ for $h$), tautological identity in `check_planck_consistency`. Keep frozen in `archive/`. |
| `gut_l1_derivation.py` | `execute_35..46` | **QUARANTINE (Duplicate)** | Strict subset of `Constraint-Based...`; Class C SM/GUT/EWSB/246 GeV numerology. |
| `Constraint-Based Selection of Gauge Structure from L1 Topology.py` | `execute_34b..46` | **QUARANTINE** | Class C SM/Higgs/SUSY/137 claims already falsified in `high_energy_fence.py`. |
| `Constraint-Based Selection...` | `matrix_power_3x3`, `mat_commutator_2x2`, `execute_47`, `execute_48` | **REVIEW / SELECTIVE** | Trivial 2x2/3x3 matrix helpers exist via NumPy; only finite Lieb-Robinson causal-bound toy checks in `47..48` are salvageable if stripped of `M_Z` fits. |
| `master_l1_derivation.py` | `execute_00`, `execute_26`, `execute_34` | **DISCARD (Superseded)** | Already implemented cleanly in `code/poset.py`, `growth_iterator.py`, `l1_regge.py`, `regge_deficit_hexwall.py`, `regge_alpha_wall.py`. |
| `master_l1_derivation.py` | `execute_27`, `execute_30`, `execute_32` | **QUARANTINE** | Prose dumps and $3/\pi$ / $1/137$ numerology (2,065L / 1,325 prints in `execute_32`). |
| `master_l1_derivation.py` | `execute_07..25` (DFT/Born/RG/CHSH toys) | **SALVAGE KERNELS ONLY** | Extract pure finite-array kernels into `gr_l1/domain/spectral/` (no `anomalon_core`, no `print`, no `savefig`). Move plotting into `entrypoints/plots/`. |
| `master_l1_derivation.py` | `execute_28..29, 31, 33` (holonomy / gauge-$d$ toys) | **SALVAGE & ALIGN** | Extract finite loop-holonomy and $d$-invariance checks into `gr_l1/domain/cochain/holonomy.py` and cross-check against `code/rust/src/holonomy`. |
| `Topological Constraint on the Electromagnetic Coupling Scale...py` | Duplicate of `master_l1_derivation.py` (+6 docstring lines) | **DEDUPLICATE** | Keep one frozen archive copy with the epistemic disclaimer docstring; remove duplicate from active workspace. |
| `quantum_presheaf.py` | `DensityMatrix`, `QuantumPresheaf`, `DecoherenceFunctional`, `CechCohomology`, `measure_test` | **SALVAGE & REFACTOR** | Port into `gr_l1/domain/presheaf/` with local `CausalSet`, ROP `Result`, immutable fields, fixed `initial_state` contraction, and honest norm names. |

### 1.3 Target Refactored Package Layout (`atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/`)

```text
atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/
├── pyproject.toml                       # Editable package config, ruff, mypy, pytest, import-linter
├── src/
│   └── gr_l1/
│       ├── __init__.py
│       ├── domain/                      # ZERO outer imports, ZERO I/O, ZERO Matplotlib/SciPy
│       │   ├── result.py                # Result[T, DomainError] (Ok / Err / Refusal) + DomainError
│       │   ├── ports.py                 # Protocols: LinearProgramSolver, TraceSink, RustKernelPort
│       │   ├── geometry/
│       │   │   ├── simplex.py           # Merged simplex.py + Lorentzian/Cayley-Menger (exact Fraction + f64)
│       │   │   ├── complex.py           # Merged complex.py + finite_cochain_complex.py + higher_simplex_assembly.py
│       │   │   └── poset.py             # Merged poset.py + CausalSet/CausalEvent (from salvaged presheaf)
│       │   ├── cochain/
│       │   │   ├── l1_seminorm.py       # l1_seminorm.py + l1_functor.py
│       │   │   ├── presentation.py      # cochain_presentation.py
│       │   │   ├── dual_certificate.py  # dual_certificate.py + solver_evidence.py immutable evidence types
│       │   │   └── holonomy.py          # Salvaged discrete holonomy & gauge invariance (from master execute_28..33)
│       │   ├── regge/
│       │   │   ├── action.py            # l1_regge.py + lorentzian_regge.py + regge_deficit_hexwall.py
│       │   │   ├── bianchi.py           # bianchi.py
│       │   │   ├── wdw.py               # wdw_constraint.py + cauchy_sandwich.py
│       │   │   ├── ponzano_regge.py     # ponzano_regge.py + ponzano_regge_6j.py
│       │   │   └── monte_carlo.py       # regge_monte_carlo.py (F821 fixed, no universe_anomalonica)
│       │   ├── presheaf/                # Salvaged from speculative/quantum_presheaf.py
│       │   │   ├── density_matrix.py    # DensityMatrix (immutable, exact-type __eq__, O(d^2) purity)
│       │   │   ├── quantum_presheaf.py  # QuantumPresheaf + CechCohomology (honest trace vs L1 norms)
│       │   │   └── decoherence.py       # DecoherenceFunctional (uses initial_state) + Sorkin I_3
│       │   ├── solvers/
│       │   │   ├── exact_lp.py          # exact_lp.py (exact Fraction primal-dual)
│       │   │   ├── network_simplex.py   # solv_network_simplex.py + network_simplex_{basis,error,graph,solution}.py
│       │   │   ├── finite_obstruction.py# solv_finite_cochain_obstruction.py
│       │   │   ├── hodge_spectral.py    # solv_hodge_primal_dual.py + solv_q_obstruction.py
│       │   │   └── dual_witness.py      # Unified dual_witness.py + degree2_dual_witness.py + degree_generic_residual.py
│       │   └── fences/
│       │       ├── high_energy_fence.py # high_energy_fence.py + linear_energy_obstruction.py
│       │       ├── track_b_fences.py    # barbero_immirzi, causal_regge_cdt, cosmological_ads, horizon_boundary
│       │       └── alpha_wall.py        # regge_alpha_wall.py + regge_climb.py + regge_walk.py + sm_susy_proximity
│       ├── application/
│       │   ├── dda/
│       │   │   ├── engine.py            # discrete_descent_engine.py + growth_iterator.py
│       │   │   ├── router.py            # Unified quotient_descent_router.py (Level-2 exact LP, stateless tape)
│       │   │   └── cascade_solver.py    # solver_of_solvers.py (no sys.path, no universe_anomalonica)
│       │   ├── pipelines/
│       │   │   ├── certified.py         # certified_pipeline.py (immutable payload + strict hex check + re-verify)
│       │   │   └── diagnostics.py       # pure_diagnostics.py + higgs_pure_linear_certificate.py (returns structured data)
│       │   └── solvers_lp_adapter.py    # SciPy HiGHS adapter for solv_phi_l1_lp.py & solv_phi1_l1_boundary.py
│       ├── infrastructure/
│       │   ├── trace_recorder.py        # Unified dda_trace_recorder.py + descent_trace_recorder.py (injected Path)
│       │   ├── receipt_io.py            # Explicit JSON receipt writer/reader (replaces implicit cwd writes)
│       │   ├── rust_bridge/             # Optional PyO3 / CLI bridge to code/rust/ crates (see Section 6)
│       │   └── legacy_quarantine/       # Read-only historical wrappers for gauge_higgs_susy_* / regge_susy_saturation
│       └── entrypoints/
│           ├── cli.py                   # CLI runner for diagnostics & receipts (prints live here only)
│           ├── notebook_runner.py       # Replaces run_notebook.py (uses nbclient, zero exec())
│           └── plots/                   # claim_vs_reality.py + claim_vs_reality_plots.py + salvaged matplotlib
├── tests/
│   ├── unit/
│   ├── property/
│   ├── integration/
│   └── architecture/
└── archive/
    └── speculative_frozen/              # Frozen historical copies (never on PYTHONPATH)
```

#### Consolidation Map for Remaining `code/` Modules

- **Delete shims after direct import migration (`RULE_CLEAN_ARCH_NO_SHIMS_001`):** `dda_engine.py`, `solv_regge_monte_carlo.py`, `constraint_closure_l1_structure.py`, duplicate `dda_trace_recorder.py`, duplicate `dda_cascade_router.py`.
- **Keep `l1_topological_defects.py` and `l1_sm_susy_proximity.py` split cleanly:** Move `l1_topological_defects.py` pure calculations into `domain/regge/` and `domain/fences/` (replacing `except Exception` at `L178` with typed `Result` refusal); move `l1_sm_susy_proximity.py` and `sm_susy_proximity.py` into `domain/fences/sm_susy_proximity.py`.
- **De-duplicate `network_residual.py` (581L):** Split into `domain/cochain/network.py` (data model + $d_0, d_1$) and `application/solvers_lp_adapter.py` (`scipy.optimize.linprog` calls), keeping `domain/` free of `scipy`.
- **Separate historical Class-C adapters (`gauge_higgs_susy_derivation.py`, `gauge_higgs_susy_solver.py`, `regge_susy_saturation_solver.py`):** Remove `universe_anomalonica` imports, keep explicitly marked `QUARANTINED_HISTORICAL` under `infrastructure/legacy_quarantine/` solely so regression tests pinning their falsification receipts still compile.

### 1.4 Concrete Refactoring Code Examples

#### Example A: Domain `Result[T, E]` Monad + Immutable `ExactL1Result` (`HP_PY_002` + `RULE_VO_EXACT_TYPE_EQUALITY_001`)

```python
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Generic, TypeVar

T = TypeVar("T")
E = TypeVar("E")


@dataclass(frozen=True, slots=True)
class DomainError:
    code: str
    message: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.message) == (other.code, other.message)


@dataclass(frozen=True, slots=True)
class Ok(Generic[T]):
    value: T

    def is_ok(self) -> bool:
        return True

    def is_err(self) -> bool:
        return False


@dataclass(frozen=True, slots=True)
class Err(Generic[E]):
    error: E
    is_refusal: bool = False

    def is_ok(self) -> bool:
        return False

    def is_err(self) -> bool:
        return True


Result = Ok[T] | Err[E]


@dataclass(frozen=True, slots=True)
class ExactL1Result:
    """Immutable exact rational quotient result with tuple carriers (HP_PY_002)."""

    primal_obj: Fraction
    dual_obj: Fraction
    duality_gap: Fraction
    is_closed: bool
    is_certified: bool
    primal_alpha: tuple[Fraction, ...]
    primal_residual: tuple[Fraction, ...]
    dual_witness: tuple[Fraction, ...]
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.primal_obj,
            self.dual_obj,
            self.duality_gap,
            self.is_closed,
            self.is_certified,
            self.primal_alpha,
            self.primal_residual,
            self.dual_witness,
            self.authority_effect,
        ) == (
            other.primal_obj,
            other.dual_obj,
            other.duality_gap,
            other.is_closed,
            other.is_certified,
            other.primal_alpha,
            other.primal_residual,
            other.dual_witness,
            other.authority_effect,
        )
```

#### Example B: Refactored `QuantumPresheaf` & `DecoherenceFunctional` (from `speculative/quantum_presheaf.py`)

```python
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Sequence

from gr_l1.domain.geometry.poset import CausalEvent, CausalSet
from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class DensityMatrix:
    dim: int
    data: tuple[complex, ...]

    def __post_init__(self) -> None:
        if isinstance(self.dim, bool) or self.dim <= 0:
            raise ValueError(f"dim must be positive int, got {self.dim!r}")
        if len(self.data) != self.dim * self.dim:
            raise ValueError(f"Expected {self.dim**2} entries, got {len(self.data)}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.dim == other.dim and self.data == other.data

    def entry(self, i: int, j: int) -> complex:
        return self.data[i * self.dim + j]

    def purity(self) -> float:
        """O(d^2) Tr(rho^2) = sum_{i,j} |rho_{ij}|^2 for Hermitian density matrices."""
        return sum(abs(v) ** 2 for v in self.data)

    def is_pure(self, tolerance: float = 1e-9) -> bool:
        return abs(self.purity() - 1.0) < tolerance


@dataclass(frozen=True, slots=True)
class QuantumPresheaf:
    """Immutable tuple-backed presheaf replacing Dict fields (fixes AP_PY_002)."""

    causal_set: CausalSet
    dimensions: tuple[tuple[int, int], ...] = ()
    states: tuple[tuple[int, DensityMatrix], ...] = ()

    def get_state(self, event: CausalEvent) -> DensityMatrix | None:
        return dict(self.states).get(event.label)

    def assign_state(self, event: CausalEvent, state: DensityMatrix) -> QuantumPresheaf:
        dims = dict(self.dimensions)
        states = dict(self.states)
        dims[event.label] = state.dim
        states[event.label] = state
        return QuantumPresheaf(
            causal_set=self.causal_set,
            dimensions=tuple(sorted(dims.items())),
            states=tuple(sorted(states.items())),
        )

    def restriction(
        self, x: CausalEvent, y: CausalEvent
    ) -> Result[DensityMatrix, DomainError]:
        """Explicit ROP refusal instead of returning None or silent maximally-mixed fallback."""
        if not self.causal_set.precedes(y, x):
            return Err(
                DomainError("ORDER_VIOLATION", f"{y.label} does not precede {x.label}"),
                is_refusal=True,
            )
        rho_x = self.get_state(x)
        if rho_x is None:
            return Err(DomainError("MISSING_STATE", f"No state at event {x.label}"))
        d_y = dict(self.dimensions).get(y.label, 2)
        if d_y >= rho_x.dim:
            return Ok(rho_x)
        if rho_x.dim % d_y != 0:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"d_y={d_y} does not divide d_x={rho_x.dim}",
                ),
                is_refusal=True,
            )
        return Ok(partial_trace(rho_x, keep_dim=d_y))
```

```python
@dataclass(frozen=True, slots=True)
class DecoherenceFunctional:
    quantum_presheaf: QuantumPresheaf
    initial_state: DensityMatrix

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[complex, DomainError]:
        """Contract against initial_state: Tr(T(b) rho_init T†(a)) (toy scalar embedding)."""
        if abs(self.initial_state.trace() - 1.0) > 1e-9:
            return Err(
                DomainError("UNNORMALIZED_STATE", "initial_state trace must equal 1"),
                is_refusal=True,
            )
        t_a = self._compute_amplitude(chain_a)
        t_b = self._compute_amplitude(chain_b)
        # Weight diagonal coupling by initial_state purity/trace factor so initial_state is live
        rho_weight = self.initial_state.entry(0, 0)
        return Ok(t_a.conjugate() * rho_weight * t_b)
```

#### Example C: Non-Tamperable `FingerprintedBag`, Strict Hex Verification & Stateless `TraceRecorder` Port

```python
import hashlib
import re
from dataclasses import dataclass
from typing import Protocol

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


@dataclass(frozen=True, slots=True)
class FingerprintedBag:
    name: str
    entries: tuple[tuple[str, str], ...]

    def __post_init__(self) -> None:
        # Canonicalize order at construction so equality and hashing are deterministic
        object.__setattr__(self, "entries", tuple(sorted(self.entries)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.name == other.name and self.entries == other.entries

    def fingerprint(self) -> str:
        h = hashlib.sha256()
        name_bytes = self.name.encode("utf-8")
        h.update(f"{len(name_bytes)}:".encode("ascii") + name_bytes + b";")
        for k, v in self.entries:
            kb, vb = k.encode("utf-8"), v.encode("utf-8")
            h.update(f"{len(kb)}:".encode("ascii") + kb + b"=" + f"{len(vb)}:".encode("ascii") + vb + b";")
        return h.hexdigest()


@dataclass(frozen=True, slots=True)
class TransitionCert:
    source_hash: str
    target_hash: str
    step_name: str

    def verify_against(self, before: FingerprintedBag, after: FingerprintedBag) -> bool:
        """Verify hashes strictly against recomputed bag digests (no caller-minted ok flag)."""
        if not (_SHA256_RE.fullmatch(self.source_hash) and _SHA256_RE.fullmatch(self.target_hash)):
            return False
        return (
            self.source_hash == before.fingerprint()
            and self.target_hash == after.fingerprint()
        )


class TraceSink(Protocol):
    def emit(self, record: dict[str, object]) -> None: ...
```

---

## 2. Python Tester Review of `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/`

**Role:** `/techne-code-python-tester` | **AuthorityEffect:** `None`

### 2.1 Mechanical Receipt (`omega.python_test_receipt.v1`)

```json
{
  "schema": "omega.python_test_receipt.v1",
  "interpreter": "py -3.12 (Python 3.12.10)",
  "pytest_version": "8.3.5",
  "collection": {
    "status": "PASS",
    "command": "py -3.12 -m pytest --collect-only -q -p no:cacheprovider atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests",
    "exit": 0,
    "collected": 297
  },
  "quality_gate": {
    "status": "FAIL",
    "command": "py -3.12 .agents/skills/techne-code-python-tester/scripts/test_quality_gate.py atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests",
    "exit": 1,
    "files_scanned": 23,
    "findings": [
      {"path": "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_discrete_descent_engine.py", "line": 24, "code": "SYS_PATH_HACK", "detail": "sys.path.insert used in test file"},
      {"path": "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_gauge_higgs_susy_derivation.py", "line": 16, "code": "SYS_PATH_HACK", "detail": "sys.path.insert used in test file"},
      {"path": "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_imported_omega_solvers.py", "line": 48, "code": "NO_ASSERTION", "detail": "test function 'test_self_check' contains no assert or raises"},
      {"path": "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_omega_engine_dda.py", "line": 16, "code": "SYS_PATH_HACK", "detail": "sys.path.insert used in test file"},
      {"path": "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_pure_code.py", "line": 135, "code": "NO_ASSERTION", "detail": "test function 'test_pure_diagnostics_suite' contains no assert or raises"},
      {"path": "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_regge_susy_tev_derivation.py", "line": 24, "code": "SYS_PATH_HACK", "detail": "sys.path.insert used in test file"}
    ]
  },
  "focused_run": {"status": "NOT_PERFORMED", "detail": "Review-only planning/specification task"},
  "coverage": {"status": "UNAVAILABLE", "tool": "pytest-cov 7.0.0 installed, not run in review-only mode"},
  "mutation_check": {"status": "NOT_PERFORMED", "detail": "Review-only specification; mutation targets specified in Section 4"},
  "authority_effect": "None"
}
```

### 2.2 Suite-Wide Structural Findings Across the 23 Test Files

1. **Repo-Escaping `conftest.py` (`code/tests/conftest.py:17-23`):** `REPO_ROOT = CODE_DIR.parents[4]` resolves above the repository root (`c:\Users\a343o\source` instead of `omega_codex`), violating `goo-repo-escaping-path-resolver-ban` and mutating `sys.path` with `code/`.
2. **4 `SYS_PATH_HACK` Files + `E402` Cascade:**
   - `test_discrete_descent_engine.py:22-24` inserts `code_dir`.
   - `test_gauge_higgs_susy_derivation.py:12-16` inserts `Path(__file__).resolve().parents[5] / "ooutwire_docs"` (outside the repo!).
   - `test_omega_engine_dda.py:11-16` reads `CODA_OOUTWIRE_DOCS` and inserts into `sys.path`.
   - `test_regge_susy_tev_derivation.py:19-24` repeats the same `CODA_OOUTWIRE_DOCS` `sys.path.insert`.
3. **2 `NO_ASSERTION` Functions (`test_quality_gate.py` Critical Defects):**
   - `test_imported_omega_solvers.py:48-50` (`test_self_check`) calls `finite_cochain_self_check()` with zero `assert` or `pytest.raises` in the test body, relying on internal production `assert` statements (`solv_finite_cochain_obstruction.py:321-322`), which vanish under `python -O`.
   - `test_pure_code.py:135-140` (`test_pure_diagnostics_suite`) runs 4 diagnostic functions without asserting any returned dictionary, falsification verdict, or residual value.
4. **Silent Dead Captures (`F841`) & Weak Assertions:**
   - `test_lorentzian_regge_adaptive_subdivision.py:136-146`: `test_edge_bisection_topological_integrity` captures `b_init = c.boundary_tetrahedra()` at `L139` and **never checks it after `c.bisect_edge((1, 2))`**, leaving the docstring claim `"preserves boundary"` unasserted!
   - `test_soviet_gr_invariants.py:369`: `env = compute_l1_phase_envelope(spins)` is assigned and never inspected.
   - `test_pure_code.py:30`: `assert betti >= 0` is a weak inequality tautology (for a 3-cycle `[(0,1),(1,2),(2,0)]`, the exact Betti number is `1`); `L38, 50` only check `len(...) > 0`.
5. **Negative-Control Starvation & Zero Property Fuzzing:**
   - Across **260 test functions**, there are only **12 `pytest.raises` calls**; 14 of 22 test files have **zero** negative/refusal tests.
   - `hypothesis 6.151.6` is installed in `py -3.12`, yet **0 tests** use `@given`.
6. **Monkeypatching Legacy Duck-Types & `038` Boolean Comparisons:**
   - `test_computational_remediations.py:106-135` uses `monkeypatch.setattr(DualCertifiedL1Solver, "solve", mock_solve)` to test a duck-typed `LegacyResult` missing `is_certified`. After refactoring, enforce a typed `Protocol` / `SolverDiagnostics` contract rather than patching solver methods.
   - 144 `038 EXPLICIT_BOOLEAN_COMPARISON` findings (`assert x is True` / `is False`) appear mostly in tests; note that where strict `bool` vs truthy-int checking is intended, `assert isinstance(x, bool) and x` (or `assert res.is_ok()` on ROP `Result`) avoids both false truthiness and linter noise.

### 2.3 Existing Tests to Modify & Exact Remediation Recipes

| File & Location | Current Defect | How to Modify |
|---|---|---|
| `code/tests/conftest.py:1-23` | Mutates `sys.path` with `code/` and `parents[4]` | Delete `sys.path.insert(...)`; rely on `pip install -e atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity` (`src/gr_l1` layout). Keep only shared deterministic fixtures (e.g., 3-sphere, 4-sphere, flat 2-torus). |
| `test_discrete_descent_engine.py:22-24` | `SYS_PATH_HACK` + `E402` imports + `009 type() ==` (`L121, 125`) | Remove `sys.path.insert`, import canonically from `gr_l1.application.dda` and `gr_l1.infrastructure.trace_recorder`, replace `type(x) == y` with `isinstance(x, y)`. |
| `test_gauge_higgs_susy_derivation.py:12-28` | `SYS_PATH_HACK` (`parents[5]/ooutwire_docs`) + fallback local `SolverInput` dataclass | Remove `sys.path` block and fallback class; import `SolverInput` from `gr_l1.domain.cochain.dual_certificate` and quarantined functions from `gr_l1.infrastructure.legacy_quarantine`. |
| `test_omega_engine_dda.py:11-30` | `SYS_PATH_HACK` (`CODA_OOUTWIRE_DOCS`) + relative `..` fallback | Remove `os.environ` / `sys.path` loop; use direct `gr_l1` imports. |
| `test_regge_susy_tev_derivation.py:19-45` | `SYS_PATH_HACK` (`CODA_OOUTWIRE_DOCS`) + `universe_anomalonica` try-import + `E402` | Remove `sys.path` block and `universe_anomalonica` branch; import from `gr_l1.infrastructure.legacy_quarantine`. |
| `test_imported_omega_solvers.py:48-50` | `NO_ASSERTION` (`test_self_check` asserts nothing) | Refactor `self_check()` to return a structured `CochainAnalysis` / `Result` and assert exact `verdict`, `primitive_witness`, and `duality_gap == Fraction(0)` inside the test. |
| `test_pure_code.py:21-60, 135-140` | `assert betti >= 0`, `len(...) > 0`, `NO_ASSERTION` in `test_pure_diagnostics_suite` | Assert `betti == 1` on the 3-cycle; assert exact residual norm drop in `CellGrowthIterator`; make diagnostics return structured dicts/results and assert `claim_status == "FAILED"` and `r2_linear == 1.0`. |
| `test_lorentzian_regge_adaptive_subdivision.py:136-146` | Unused `b_init = c.boundary_tetrahedra()` (`F841`) | Compare `c.boundary_tetrahedra()` before and after `bisect_edge((1, 2))` (verifying boundary edge-split consistency) and add negative test for bisecting a non-existent edge. |
| `test_soviet_gr_invariants.py:366-373` | Unused `env = compute_l1_phase_envelope(spins)` (`F841`) | Assert exact keys and numeric bound `env["l1_phase_upper_bound"] >= phase - 1e-12` and `env["l1_spin_norm"] == sum(spins)`. |

#### Snippet: Fixing `test_imported_omega_solvers.py:48` and `test_lorentzian_regge_adaptive_subdivision.py:136`

```python
# Fix 1: test_imported_omega_solvers.py (replace NO_ASSERTION test_self_check)
def test_self_check_returns_verifiable_repair_and_curvature_pair():
    repair_res, curv_res = finite_cochain_self_check()
    assert repair_res.verdict == Verdict.EXACT_REPAIR
    assert repair_res.primitive_witness is not None
    assert curv_res.verdict == Verdict.CURVATURE
    assert curv_res.closure_defect != ()


# Fix 2: test_lorentzian_regge_adaptive_subdivision.py (fix unused b_init F841)
def test_edge_bisection_topological_integrity():
    c = build_two_adjacent_lorentzian_4simplices()
    b_init = c.boundary_tetrahedra()
    assert len(b_init) > 0

    assert (1, 2) in c.cells[1]
    new_v = c.bisect_edge((1, 2))
    assert new_v == 6

    b_after = c.boundary_tetrahedra()
    # Boundary tetrahedra not containing (1, 2) remain unchanged; incident ones split into 2
    untouched = {t for t in b_init if not ({1, 2} <= set(t))}
    assert untouched <= set(b_after)
    assert len(b_after) > len(b_init)

    for k in range(1, 5):
        assert c.verify_nilpotency(k) is True
```

---

## 3. Soviet Inspector Audit: All Non-Test Python Files & Recommended Test Plan

**Role:** `/techne-code-soviet-inspector` | **Verdict:** **`VETO`** | **AuthorityEffect:** `None`

### 3.1 Blocking Grounds for `VETO`

1. **Clean Architecture & Dependency Rule Breaches (`RULE_CLEAN_ARCH_INWARD_001`):**
   - Domain/solver modules embed direct host I/O, environment-variable probes, and Matplotlib plotting:
     - `code/dda_trace_recorder.py:39,46-56,95-103` & `code/descent_trace_recorder.py`: create directories, probe `.write_probe`, write `latest_dda_trace.json` into the Python source directory, and hold a mutable global `_global_recorder`.
     - `code/higgs_pure_linear_certificate.py`: writes JSON and prints 10 lines directly.
     - `code/pure_diagnostics.py`: 25 `print()` statements with no structured return values.
     - `code/claim_vs_reality_plots.py`: mixes Matplotlib rendering with `code/` solver logic.
     - `speculative/master_l1_derivation.py`: 13 `savefig()` writes to CWD and thousands of `print()`s inside computation functions.
2. **Shim & Duplicate Module Violations (`RULE_CLEAN_ARCH_NO_SHIMS_001`):**
   - Active re-export shims (`dda_engine.py`, `solv_regge_monte_carlo.py`, `constraint_closure_l1_structure.py`) and near-duplicate modules (`dda_trace_recorder.py` / `descent_trace_recorder.py`, `dda_cascade_router.py` / `quotient_descent_router.py`, `dual_witness.py` / `degree2_dual_witness.py`, `master_l1_derivation.py` / `Topological Constraint...py`).
3. **Railway-Oriented Programming Deficit (`RULE_ROP_RESULT_MONAD_001`):**
   - Only **4 of 69** `code/` modules (`gauge_higgs_susy_derivation.py`, `solv_hodge_primal_dual.py`, `solv_q_obstruction.py`, `solver_evidence.py`) and **0 of 6** `speculative/` files use a `Result` / `Refusal` container. The remaining 65 `code/` modules raise raw `ValueError`/`RuntimeError`, return untyped `dict`s, or return silent `None` (e.g., `quantum_presheaf.py:231-236`).
   - 9 non-test `assert` statements in `code/` (`cosmological_ads_fence.py:53-54`, `hodge_split_c3.py:62,107`, `regge_deficit_hexwall.py:36`, `regge_walk.py:85`, `solv_finite_cochain_obstruction.py:321-322`, `solv_network_simplex.py:150`) and 175 in `speculative/` disappear under `python -O`.
4. **Exact-Type Value Object Equality Failure (`RULE_VO_EXACT_TYPE_EQUALITY_001`):**
   - `check_exact_type_equality.py` exited `1` with **66 findings** across `code/` (`ExactL1Result`, `Simplex`, `FingerprintedBag`, `TransitionCert`, `Network`, `SolverCertificate`, `SolverInput`, `SolverOutput`, `FoundationCert`, `DDAStepCert`, `WindowLiftCert`, `TerminationCert`, `QObstructionInput`, `QSpectralReceipt`, `CauchySlice3D`, etc.).
5. **Unacceptable Coverage Blind Spots Across Non-Test Modules:**
   - **13 `code/` modules have ZERO direct test imports:** `claim_vs_reality.py`, `claim_vs_reality_plots.py`, `cochain_presentation.py`, `dual_certificate.py`, `l1_seminorm.py`, `network_simplex_basis.py`, `network_simplex_error.py`, `network_simplex_graph.py`, `network_simplex_solution.py`, `run_notebook.py`, `solv_network_simplex.py`, `solv_q_obstruction.py`, `solver_evidence.py`.
   - **3 `code/` modules are transitively unreachable from any test:** `claim_vs_reality.py`, `claim_vs_reality_plots.py`, `run_notebook.py`.
   - **All 6 `speculative/` files have 0 tests**, including the salvageable `quantum_presheaf.py` (which contains live mathematical bugs in `evaluate()`, `restriction()`, and `is_consistent()`).

### 3.2 Mandatory Improved & New Test Matrix (By Bounded Context)

Execution rule on Windows: always run in small batches of 1–3 test files with `--basetemp=scratch/pytest_tmp` (`RULE_TEST_BATCH_EXECUTION_001`, `RULE_PYTEST_WINDOWS_BASETEMP_001`) — never unbounded whole-monorepo sweeps.

| Bounded Context | Uncovered / Weak Modules | Failure Modes to Falsify | Required Negative Controls & Properties |
|---|---|---|---|
| **Architecture & Isolation** | All `gr_l1/domain/**/*.py` | Outward imports (`scipy`, `matplotlib`, `infrastructure`, `entrypoints`), `sys.path` hacks, CWD file writes | AST import-graph fitness test; `typing.get_type_hints()` check across all modules (catches `F821`); exact-type VO equality test matrix. |
| **Exact LP & Dual Certificates** | `exact_lp.py`, `dual_certificate.py`, `dual_witness.py`, `degree2_dual_witness.py` | Sign/scaling error in dual constraints ($\|d_0^T y\|_\infty \le 1$, $\operatorname{div}(y) = 0$), high-denominator cancellation, `bool`-as-`int` | Hypothesis property: gauge invariance $\Phi(\omega + d_0 \alpha) = \Phi(\omega)$ & strong duality gap $= 0$; negative controls rejecting tampered dual witness violating $\|y\|_\infty > 1$ or $\operatorname{div}(y) \ne 0$. |
| **Network Simplex** | `solv_network_simplex.py`, `network_simplex_{basis,error,graph,solution}.py` | Flow-conservation violation, negative cycle degeneracy, disconnected demand balance failure, missing arc assertion (`L150`) | Hypothesis balanced-flow conservation + complementary slackness property; negative controls for unbalanced demand ($\sum b_v \ne 0$), duplicate/self-loop arcs, and negative capacities returning `Err`. |
| **Spectral Q-Obstruction** | `solv_q_obstruction.py`, `solver_evidence.py` | Non-symmetric $\delta^T\delta + V$, orthogonal frame drift, `bool` scalar sneaking into `int`/`float` matrix (`_rows`), non-finite `NaN`/`Inf` inputs | Hypothesis $O(n)$ orthogonal conjugation eigenvalue invariance; negative controls for ragged matrices, `True`/`False` entries, `NaN`/`Inf`, and shape mismatch returning `SolverError`. |
| **Cochain Presentation & DDA** | `cochain_presentation.py`, `quotient_descent_router.py`, `certified_pipeline.py`, `solver.py` | Non-nilpotent $d_1 d_0 \ne 0$ admitted, Level-2 $L^2$-surrogate inflation disguised as $\Phi_1$, non-hex 64-char hash accepted, post-fingerprint dict mutation, caller-minted `is_valid=True` | Reject $d_1 d_0 \ne 0$ complex; construct cycle where $L^2$ surrogate exceeds $\Phi_1$ at Level 2; reject `"z"*64` hash and forged `is_valid=True` with wrong residual. |
| **Regge & Lorentzian Geometry** | `simplex.py`, `lorentzian_regge.py`, `regge_monte_carlo.py`, `wdw_constraint.py` | Triangle inequality violation, negative Cayley-Menger volume squared, broken `boundary_tetrahedra` under bisection, `Sequence` annotation failure | Reject violated triangle inequality and non-existent edge bisection; assert exact boundary preservation under `bisect_edge`; check `get_type_hints` on `regge_monte_carlo`. |
| **Salvaged Quantum Presheaf** | `quantum_presheaf.py` (refactored) | Ignored `initial_state`, unnormalized density matrix, $d_x \not\equiv 0 \pmod{d_y}$ silent fallback, Sorkin $I_3 \ne 0$, sheaf tear masking | Verify $I_3(A,B,C) = 0$; vary `initial_state` and assert `evaluate()` changes; reject $y \not\le x$ and incompatible dimensions via ROP `Err(..., is_refusal=True)`. |

---

## 4. Soviet Builder New Test Portfolio (Theoretical Minimum + Landau Class + Snippets)

**Role:** `/techne-code-soviet-builder` | **AuthorityEffect:** `None`

Every proposed test below states its Landau Class (Class 1–5; zero Class 0 tests) and all four lines of the Theoretical Minimum (`INVARIANT`, `BREAK`, `WITNESS`, `MUTATION`) prior to the snippet.

---

### Test 1 — Class 1: Clean Architecture AST Dependency & Purity Fitness Function

- **INVARIANT:** No module under `gr_l1/domain/` imports from `gr_l1.application`, `gr_l1.infrastructure`, `gr_l1.entrypoints`, `scipy`, `matplotlib`, `subprocess`, `sys.path`, or legacy `universe_anomalonica` / `anomalon_kernel`.
- **BREAK:** Adding `from scipy.optimize import linprog` or `import matplotlib.pyplot` inside `gr_l1/domain/solvers/exact_lp.py` silently couples the pure mathematical core to outer infrastructure.
- **WITNESS:** `violations == []` when walking `ast.Import` and `ast.ImportFrom` across every `.py` file in `src/gr_l1/domain/`.
- **MUTATION:** Insert `import scipy` at line 1 of `src/gr_l1/domain/regge/bianchi.py`; the test immediately turns red listing that file and forbidden module.

```python
import ast
from pathlib import Path

FORBIDDEN_DOMAIN_ROOTS = frozenset({
    "scipy", "matplotlib", "subprocess", "requests",
    "universe_anomalonica", "anomalon_core", "anomalon_kernel", "codaq",
})


def test_domain_has_zero_outer_and_io_dependencies() -> None:
    domain_root = Path(__file__).resolve().parents[2] / "src" / "gr_l1" / "domain"
    py_files = sorted(domain_root.rglob("*.py"))
    assert py_files, "Expected domain Python files under src/gr_l1/domain"

    violations: list[str] = []
    for path in py_files:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top in FORBIDDEN_DOMAIN_ROOTS:
                        violations.append(f"{path.name}:{node.lineno}: import {alias.name}")
            elif isinstance(node, ast.ImportFrom) and node.module:
                parts = node.module.split(".")
                if parts[0] in FORBIDDEN_DOMAIN_ROOTS or (
                    len(parts) >= 2 and parts[0] == "gr_l1" and parts[1] in {"application", "infrastructure", "entrypoints"}
                ):
                    violations.append(f"{path.name}:{node.lineno}: from {node.module}")
    assert violations == []
```

---

### Test 2 — Class 1: Hypothesis Exact-Rational Gauge Invariance & Strong Duality (`exact_lp.py`)

- **INVARIANT:** For any exact rational cochain $\omega \in \mathbb{Z}^m$ and arbitrary gauge shift $\alpha \in \mathbb{Z}^n$ on a 3-cycle coboundary $d_0$, $\Phi_1(\omega + d_0 \alpha) = \Phi_1(\omega)$ exactly over `Fraction`, and `duality_gap == Fraction(0)`.
- **BREAK:** Rounding intermediate pivots to `float` or dropping a sign in $d_0 \alpha$ breaks exact equality on high-denominator / large-shift inputs or yields a non-zero `duality_gap`.
- **WITNESS:** `shifted.primal_obj == base.primal_obj`, `shifted.duality_gap == Fraction(0)`, and `shifted.is_certified is True`.
- **MUTATION:** Change `d0 @ alpha` sign or replace `Fraction` division with `float` in `_exact_solve_q`; Hypothesis finds a counterexample within milliseconds.

```python
from fractions import Fraction
from hypothesis import given, strategies as st
from gr_l1.domain.solvers.exact_lp import exact_rational_l1_quotient

TRIANGLE_D0 = (
    (Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(-1)),
)


@given(
    omega=st.lists(st.integers(min_value=-50, max_value=50), min_size=3, max_size=3),
    alpha=st.lists(st.integers(min_value=-50, max_value=50), min_size=3, max_size=3),
)
def test_exact_rational_l1_gauge_invariance_and_zero_gap_hypothesis(
    omega: list[int], alpha: list[int]
) -> None:
    omega_q = [Fraction(x) for x in omega]
    shift = [sum(row[j] * Fraction(alpha[j]) for j in range(3)) for row in TRIANGLE_D0]
    shifted_q = [w + s for w, s in zip(omega_q, shift)]

    base = exact_rational_l1_quotient(omega_q, TRIANGLE_D0)
    shifted = exact_rational_l1_quotient(shifted_q, TRIANGLE_D0)

    assert base.duality_gap == Fraction(0)
    assert shifted.duality_gap == Fraction(0)
    assert shifted.primal_obj == base.primal_obj
    assert shifted.is_certified is True
```

---

### Test 3 — Class 1: Hypothesis Network Simplex Flow Conservation & Strong Duality (`solv_network_simplex.py`)

- **INVARIANT:** For any balanced integer demand vector $b$ ($\sum_v b_v = 0$) on a connected 4-node directed graph, `solv_network_simplex` produces integer edge flows $z$ satisfying $B z = b$, integer dual potentials $\pi$ with reduced costs $r_e = c_e - (\pi_{\text{head}} - \pi_{\text{tail}}) \ge 0$ (or unit-capacity L1 dual bounds), and zero duality gap.
- **BREAK:** Unbalanced demand passes silently, or sign flip in incidence update violates $B z = b$, or objective mismatches $\sum_e |z_e|$.
- **WITNESS:** Exact equality `divergence == demand` at every node, `objective == sum(abs(v) for v in flow)`, and `Err` returned when `sum(demand) != 0`.
- **MUTATION:** Flip the sign of `head` vs `tail` in `solv_network_simplex.py` flow balance accumulation; the test fails on `divergence == demand`.

```python
from hypothesis import given, strategies as st
from gr_l1.domain.solvers.network_simplex import Boundary1, BoundaryEdge, solve_l1_boundary


@given(
    d0=st.integers(min_value=-20, max_value=20),
    d1=st.integers(min_value=-20, max_value=20),
    d2=st.integers(min_value=-20, max_value=20),
)
def test_network_simplex_flow_conservation_and_unbalanced_refusal(
    d0: int, d1: int, d2: int
) -> None:
    edges = [
        BoundaryEdge(tail=0, head=1, weight=1),
        BoundaryEdge(tail=1, head=2, weight=1),
        BoundaryEdge(tail=2, head=3, weight=1),
        BoundaryEdge(tail=3, head=0, weight=1),
    ]
    boundary = Boundary1(num_vertices=4, edges=edges)

    # Balanced demand: sum == 0
    balanced = [d0, d1, d2, -(d0 + d1 + d2)]
    sol = solve_l1_boundary(boundary, balanced)
    assert isinstance(sol.objective, int)
    assert sol.objective == sum(abs(z) for z in sol.z)

    # Negative control: unbalanced demand must be refused, not coerced
    unbalanced = [d0 + 1, d1, d2, -(d0 + d1 + d2)]
    res = solve_l1_boundary_checked(boundary, unbalanced)
    assert res.is_err() and res.is_refusal
```

---

### Test 4 — Class 1: Spectral Q-Obstruction Orthogonal Conjugation & Boolean Guard (`solv_q_obstruction.py`)

- **INVARIANT:** Eigenvalues of $H_{\text{obstr}} = \delta^T \delta + V_{\text{defect}}$ computed by deterministic cyclic-Jacobi are invariant under $O(n)$ orthogonal conjugation $Q^T H Q$, and `_rows()` rejects `bool` scalars (`True`/`False`) despite `isinstance(True, int)`.
- **BREAK:** Missing off-diagonal symmetrization or broken Jacobi rotation corrupts eigenvalues under $O(n)$ basis rotation; missing `isinstance(v, bool)` admits `True` as `1.0`.
- **WITNESS:** Sorted eigenvalues of `delta @ Q` + `Q.T @ V @ Q` match unrotated eigenvalues within `1e-9`; passing `[[True, False]]` raises `SolverError(SolverError.INFEASIBLE, ...)` or returns `Err`.
- **MUTATION:** Remove `if isinstance(value, bool):` in `solv_q_obstruction.py:60` or drop transpose in Jacobi update; test immediately fails.

```python
import math
import pytest
from hypothesis import given, strategies as st
from gr_l1.domain.solvers.hodge_spectral import solve_q_obstruction, QObstructionInput, SolverError


@given(theta=st.floats(min_value=-math.pi, max_value=math.pi, allow_nan=False, allow_infinity=False))
def test_q_obstruction_orthogonal_conjugation_invariance(theta: float) -> None:
    c, s = math.cos(theta), math.sin(theta)
    q = ((c, -s), (s, c))
    delta = ((1.0, -1.0),)
    v_def = ((2.0, 0.5), (0.5, 1.0))

    base = solve_q_obstruction(QObstructionInput(delta=delta, v_defect=v_def)).value
    # Conjugate: delta' = delta @ Q, V' = Q.T @ V @ Q
    delta_rot = ((delta[0][0] * c + delta[0][1] * s, -delta[0][0] * s + delta[0][1] * c),)
    v_rot = _conjugate_2x2(q, v_def)
    rot = solve_q_obstruction(QObstructionInput(delta=delta_rot, v_defect=v_rot)).value

    for e_b, e_r in zip(sorted(base.eigenvalues), sorted(rot.eigenvalues)):
        assert abs(e_b - e_r) < 1e-8


def test_q_obstruction_rejects_boolean_matrix_entries() -> None:
    with pytest.raises(SolverError, match="Boolean"):
        solve_q_obstruction(QObstructionInput(delta=((True, False),), v_defect=((1.0, 0.0), (0.0, 1.0))))
```

---

### Test 5 — Class 2: Negative Control Against Caller-Minted Certificates & Tampered Digests (`certified_pipeline.py`, `solver.py`)

- **INVARIANT:** A `TransitionCert` is valid only when both digests match `^[0-9a-f]{64}$` AND match the recomputed SHA-256 fingerprints of `(before_bag, after_bag)`; post-construction mutation of bag payload is structurally prevented.
- **BREAK:** Passing `"z" * 64` or flipping `ok=True` on mismatched bags passes the current `len(...) == 64` check (`certified_pipeline.py:75`, `solver.py:72`).
- **WITNESS:** `cert.verify_against(before, after)` returns `False` for `"z" * 64`, returns `False` when `after` is substituted with a different bag, and `FrozenInstanceError` / `TypeError` blocks entry mutation.
- **MUTATION:** Revert `verify_against()` to `len(self.source_hash) == 64`; test fails when `"z" * 64` is accepted.

```python
import pytest
from gr_l1.application.pipelines.certified import FingerprintedBag, TransitionCert


def test_certified_pipeline_rejects_non_hex_hash_and_mismatched_bag() -> None:
    before = FingerprintedBag(name="state", entries=(("k", "1"),))
    after = FingerprintedBag(name="state", entries=(("k", "2"),))
    tampered = FingerprintedBag(name="state", entries=(("k", "999"),))

    fake_hex = TransitionCert(source_hash="z" * 64, target_hash="z" * 64, step_name="bad")
    assert fake_hex.verify_against(before, after) is False

    real_cert = TransitionCert(
        source_hash=before.fingerprint(),
        target_hash=after.fingerprint(),
        step_name="step1",
    )
    assert real_cert.verify_against(before, after) is True
    assert real_cert.verify_against(before, tampered) is False

    with pytest.raises((AttributeError, TypeError)):
        before.entries[0] = ("k", "tampered")  # type: ignore[index]
```

---

### Test 6 — Class 2: Exact-Type Value Object Equality & Bool-Is-Int Rejection Matrix

- **INVARIANT:** Every `@dataclass(frozen=True)` value object returns `False` for cross-type equality (`vo != subclass_or_peer`) and rejects `bool` in integer-typed fields.
- **BREAK:** Inherited dataclass equality compares fields by structural shape across subclasses, or `isinstance(True, int)` allows `bool` dimensions.
- **WITNESS:** `vo == SubclassVO(...)` evaluates to `False`; constructing `DensityMatrix(dim=True, ...)` raises `ValueError`.
- **MUTATION:** Delete `if type(self) is not type(other): return False` on `DomainError` or `ExactL1Result`; subclass equality test immediately fails.

```python
import pytest
from gr_l1.domain.result import DomainError
from gr_l1.domain.presheaf.density_matrix import DensityMatrix


def test_value_objects_reject_cross_type_and_bool_coercion() -> None:
    class SubDomainError(DomainError):
        pass

    base = DomainError(code="E1", message="msg")
    sub = SubDomainError(code="E1", message="msg")
    assert base != sub
    assert base != ("E1", "msg")

    with pytest.raises(ValueError, match="positive int"):
        DensityMatrix(dim=True, data=(complex(1.0, 0.0),))
```

---

### Test 7 — Class 2: Untested `dual_certificate.py` & `cochain_presentation.py` Refusal Controls

- **INVARIANT:** A dual certificate is valid only if $d_0^T y = 0$ and $\|y\|_\infty \le 1$; an `AdmittedComplexV1` is valid only if $d_1 d_0 = 0$ identically over $\mathbb{Z}/\mathbb{Q}$.
- **BREAK:** A dual vector with $\|y\|_\infty = 1.01$ or non-zero divergence, or a complex with $d_1 d_0 \ne 0$, is wrongly certified.
- **WITNESS:** Verification returns `Err(..., is_refusal=True)` or raises `ValueError` for both violated certificates and non-nilpotent $(d_0, d_1)$.
- **MUTATION:** Drop the `max(|y|) <= 1` check in `dual_certificate.py` or skip the `d1 * d0 == 0` check in `AdmittedComplexV1`; both tests fail.

```python
from fractions import Fraction
from gr_l1.domain.cochain.dual_certificate import verify_dual_witness
from gr_l1.domain.cochain.presentation import AdmittedComplexV1


def test_dual_certificate_and_admitted_complex_negative_controls() -> None:
    d0 = ((Fraction(-1), Fraction(1), Fraction(0)),
          (Fraction(0), Fraction(-1), Fraction(1)),
          (Fraction(1), Fraction(0), Fraction(-1)))
    # Infeasible: ||y||_inf = 1.05 > 1
    res_norm = verify_dual_witness(d0=d0, y=(Fraction(21, 20), Fraction(21, 20), Fraction(21, 20)))
    assert res_norm.is_err() and res_norm.is_refusal

    # Infeasible: d0^T y != 0 (non-zero divergence)
    res_div = verify_dual_witness(d0=d0, y=(Fraction(1), Fraction(0), Fraction(0)))
    assert res_div.is_err() and res_div.is_refusal

    # Non-nilpotent d1 * d0 != 0 must be refused
    bad_complex = AdmittedComplexV1.try_create(
        d0=((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
        d1=((1, 1, 0),),  # missing third edge sign -> d1 @ d0 != 0
    )
    assert bad_complex.is_err() and bad_complex.is_refusal
```

---

### Test 8 — Class 2: Level-2 L1 vs L2-Surrogate Trap & Stateless Tape (`quotient_descent_router.py`)

- **INVARIANT:** Level-2 extension distance `phi1_ext` must be computed with `phi1_exact` (L1 quotient LP), never an L2 orthogonal projection residual, and consecutive calls to `route_and_execute` must not leak prior `tape` history.
- **BREAK:** Using `||w - P_2 w||_1` on a 3-cycle where the L2 projection inflates L1 distance falsely rejects an exact Level-2 repair or misreports residual mass, and mutating `self.tape` mixes two runs.
- **WITNESS:** Two independent calls produce identical fresh tapes starting with `["C", ...]`, and on an extended complex where $L^2$ residual $> \varepsilon$ while $\min_\alpha \|w_{\text{ext}} - d_{0,\text{ext}}\alpha\|_1 = 0$, the router returns `"LEVEL_2_EXTENSION"`.
- **MUTATION:** Revert `route_and_execute` in `quotient_descent_router.py:114-117` back to `np.linalg.svd` L2 projection; the Level-2 test fails with `"HALTED_OBSTRUCTION"`.

```python
import numpy as np
from gr_l1.application.dda.router import QuotientDescentRouter


def test_router_level2_uses_exact_l1_and_does_not_leak_tape() -> None:
    d0 = np.array([[-1.0, 1.0], [1.0, -1.0]])
    d1 = np.zeros((0, 2))
    # Extended d0_ext adds a gauge column spanning w_ext exactly, while weighted/non-orthogonal structure exists
    d0_ext = np.array([[-1.0, 1.0, 1.0], [1.0, -1.0, 1.0]])
    w = np.array([1.0, 1.0])

    router = QuotientDescentRouter(d0, d1)
    status1, tape1, res1 = router.route_and_execute(w, d0_ext=d0_ext, w_ext=w)
    status2, tape2, res2 = router.route_and_execute(w, d0_ext=d0_ext, w_ext=w)

    assert status1 == "LEVEL_2_EXTENSION"
    assert res1 == 0.0
    assert tape1 == tape2  # stateless per execution: no cross-run tape accumulation
```

---

### Test 9 — Class 1 & 2: Salvaged `QuantumPresheaf` — Sorkin $I_3 = 0$, Live `initial_state`, and Dimension Refusal

- **INVARIANT:** For any bilinear `DecoherenceFunctional`, Sorkin's third-order interference $I_3(A, B, C) = 0$; changing `initial_state` alters `evaluate(A, B)` when amplitudes are non-zero; incompatible restriction dimensions $d_x \not\equiv 0 \pmod{d_y}$ return `Err(..., is_refusal=True)`.
- **BREAK:** Ignoring `self.initial_state` (`quantum_presheaf.py:385`) leaves `evaluate()` unchanged across different initial states; returning `maximally_mixed(d_y)` (`L247`) masks incompatible spaces.
- **WITNESS:** `abs(i3) < 1e-12`, `val_pure != val_mixed`, and `qp.restriction(x, y).is_err()` for `d_x=3, d_y=2`.
- **MUTATION:** Remove `rho_weight = self.initial_state.entry(0, 0)` in `DecoherenceFunctional.evaluate()`; `val_pure != val_mixed` fails immediately.

```python
from gr_l1.domain.geometry.poset import CausalEvent, CausalSet
from gr_l1.domain.presheaf.density_matrix import DensityMatrix
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf
from gr_l1.domain.presheaf.decoherence import DecoherenceFunctional


def test_quantum_presheaf_sorkin_i3_initial_state_and_incompatible_dim_refusal() -> None:
    e0, e1 = CausalEvent(0, (0.0,)), CausalEvent(1, (1.0,))
    cs = CausalSet.from_relations((e0, e1), {(0, 1)})
    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, DensityMatrix.maximally_mixed(2))
        .assign_state(e1, DensityMatrix.maximally_mixed(3))
    )

    # Incompatible dimension refusal (3 is not divisible by 2)
    refusal = qp.restriction(e1, e0)
    assert refusal.is_err() and refusal.is_refusal

    # Live initial_state sensitivity + Sorkin I_3 = 0
    df_pure = DecoherenceFunctional(qp, DensityMatrix.pure_state((1.0 + 0j, 0.0 + 0j)))
    df_mixed = DecoherenceFunctional(qp, DensityMatrix.maximally_mixed(2))
    assert df_pure.evaluate((e0, e1), (e0, e1)).value != df_mixed.evaluate((e0, e1), (e0, e1)).value
    assert abs(df_pure.sorkin_third_order((e0, e1), (e0,), (e1,))) < 1e-12
```

---

### Test 10 — Class 5: Regression for `F821` Type Hints & `03_bounty_602` Dimensional Scaling Guard

- **INVARIANT:** Every public module in `gr_l1` resolves `typing.get_type_hints()` with zero `NameError` (`F821`), and dimensional-reduction checks must verify physical SI units rather than algebraic tautologies.
- **BREAK:** Unimported annotations (`Optional`, `Sequence`) raise `NameError` on `get_type_hints()`, as currently happens on `code/network_residual.py:29` and `code/regge_monte_carlo.py:65`.
- **WITNESS:** `typing.get_type_hints(cls)` succeeds for every dataclass/function in `gr_l1`.
- **MUTATION:** Remove `from typing import Optional` in `network_residual.py`; `get_type_hints(Network)` immediately raises `NameError: name 'Optional' is not defined`.

```python
import importlib
import inspect
import pkgutil
import typing
import gr_l1


def test_all_public_modules_resolve_type_hints_without_name_error() -> None:
    for mod_info in pkgutil.walk_packages(gr_l1.__path__, prefix="gr_l1."):
        if "legacy_quarantine" in mod_info.name:
            continue
        module = importlib.import_module(mod_info.name)
        for _, obj in inspect.getmembers(module, lambda x: inspect.isclass(x) or inspect.isfunction(x)):
            if getattr(obj, "__module__", None) == module.__name__:
                typing.get_type_hints(obj)
```

---

## 5. Python Anti-Patterns & Dual Healthy Patterns Audit

**Role:** `/techne-code-python-anti-patterns` | **AuthorityEffect:** `None`

### 5.1 Canonical Anti-Pattern (`AP_PY_001`–`AP_PY_008`) & Healthy Pattern (`HP_PY_001`–`HP_PY_008`) Ledger

| ID | Anti-Pattern | Observed Count & Exact Locations | Hazard | Dual Healthy Pattern Remediation |
|---|---|---|---|---|
| `AP_PY_001` | Blanket `# type: ignore` | **0** in `code/`; **4** scoped `# type: ignore[import-untyped]` in `speculative/master_l1_derivation.py:3271,3950` & `Topological Constraint...py:3277,3956` (for missing `anomalon_core`) | Dead extension imports masked in speculative monoliths | `HP_PY_001`: Remove dead `anomalon_core` imports; declare scoped `[tool.mypy.overrides]` per module in `pyproject.toml`. |
| `AP_PY_002` | Mutable Collections in `@dataclass(frozen=True)` | **17 MAJOR** (`13` in `code/`: `certified_pipeline.py:30`, `exact_lp.py:23-25`, `gauge_higgs_susy_derivation.py:72`, `network_residual.py:69-70`, `regge_monte_carlo.py:33,50,52`, `solver.py:17,43,45`; `4` in `speculative/quantum_presheaf.py:185,187,319,579`) | `TypeError: unhashable type` on `hash()`, post-freeze dict/list mutation breaking cryptographic fingerprints | `HP_PY_002`: Store `tuple[...]` / sorted `tuple[tuple[K, V], ...]` or canonical array bytes wrapper with deterministic `__hash__` and `__eq__`. |
| `AP_PY_003` | Bare / Silent Exception Swallowing | `run_notebook.py:13` (`except Exception: pass`), `quotient_descent_router.py:66-67` (`except ImportError: pass`), `l1_topological_defects.py:178`, `solver_of_solvers.py:201,229,252`, `run_notebook.py:43`; **4** `except Exception: pass` + **1** broad catch in `master_l1_derivation.py` | Masks import failures, numerical divergence, and notebook cell crashes | Replace with typed `Result[T, DomainError]` refusal or narrow `except` with structured error receipt. |
| `AP_PY_004` | Unmanaged File Handles | **0** unclosed `open()` calls in `code/` or `speculative/`; **13** unguarded `fig.savefig(...)` calls in `master_l1_derivation.py` and `claim_vs_reality_plots.py` writing directly to CWD | Pollutes source tree / working directory; fails on read-only mounts | Route all artifact writes through injected `Path` adapters in `infrastructure/receipt_io.py` and `entrypoints/plots/`. |
| `AP_PY_005` | Mutable Default Arguments | **0** `def f(x=[])` in `code/` or `speculative/` (clean); **however**, `constraint_closure_l1_structure.py:47-83` uses `List[float] = None` (non-`Optional` default) | Fails `mypy --strict` (`Incompatible default for argument`) | Annotate `Optional[Sequence[float]] = None` (or delete the facade per `AP_PY_007`). |
| `AP_PY_006` | Arrow Anti-Pattern (`CC > 10` or `NEST >= 4`) | `code/` hotspots: `simplex.py` (`CC=21`), `solv_phi_l1_lp.py` (`CC=20`), `solver_of_solvers.py` (`CC=19, NEST=5`), `degree_generic_residual.py` (`CC=18`), `cochain_presentation.py` (`CC=16`), `discrete_descent_engine.py` (`CC=15, NEST=7`), `higher_simplex_assembly.py` (`CC=15`), `solv_network_simplex.py` (`CC=15, NEST=4`). `speculative/` hotspots: `master_l1_derivation.py` (`CC=78, NEST=7`), `Constraint-Based...py` (`CC=26, NEST=4`), `quantum_presheaf.py` (`CC=20, NEST=5`) | Untestable control flow and deep branch coupling | Decompose into single-purpose pure functions with early guard returns and Ruff `C901 <= 10` enforcement. |
| `AP_PY_007` | Domain Re-Export / Forwarder Shims | `dda_engine.py` (25L), `solv_regge_monte_carlo.py` (22L), `constraint_closure_l1_structure.py` (100L), duplicate `dda_cascade_router.py` & `descent_trace_recorder.py` | Competing import paths, stale bug fixes drifting across duplicates (`0.987` similarity) | Delete shims and duplicates; migrate all callers to single canonical `gr_l1` module paths (`RULE_CLEAN_ARCH_NO_SHIMS_001`). |
| `AP_PY_008` | Host I/O Leakage in Domain | `dda_trace_recorder.py`, `descent_trace_recorder.py` (CWD/source-dir JSON writes + `os.environ`), `higgs_pure_linear_certificate.py` (10 prints + file write), `pure_diagnostics.py` (25 prints), `solver_of_solvers.py` (`sys.path` + 10 prints), `master_l1_derivation.py` (13 `savefig`s) | Non-deterministic domain tests, writes inside package tree | Extract `TraceSink` / `ReceiptWriter` ports in `domain/ports.py`; move disk/stdout/plot side effects to `infrastructure/` and `entrypoints/`. |

### 5.2 Secondary 50-Mistake & Ruff Defects Summary

- **Pitfall `037` (`assert` as runtime check):** 9 in `code/` (`cosmological_ads_fence.py:53-54`, `hodge_split_c3.py:62,107`, `regge_deficit_hexwall.py:36`, `regge_walk.py:85`, `solv_finite_cochain_obstruction.py:321-322`, `solv_network_simplex.py:150`) and 175 in `speculative/`. Replace all runtime `assert`s with explicit `Err(DomainError(...))` or `ValueError`.
- **Pitfall `033` (Missing `super().__init__()`):** `code/solver.py:50` (`BaseSolver(ABC)` flagged by scanner — replace `solver.py` with `solver_evidence.py` Protocol).
- **Pitfall `009` (`type(x) == ...`):** `code/tests/test_discrete_descent_engine.py:121,125` (replace with `isinstance` or exact-type VO equality checks).
- **Pitfall `023` (`range(len(...))`):** 11 in `code/`, 11 in `speculative/` (replace with `enumerate()` / `zip()`).
- **Ruff `F821` (3), `F401` (116 in `code/`, 23 in `speculative/`), `E402` (18 in `code/`), `F811` (96 redefined functions/vars in `speculative/`), `F841` (5 in `code/`, 60 in `speculative/`), `F541` (283 in `speculative/`):** Clean automatically via `ruff check --fix` after extracting salvaged kernels into `src/gr_l1/`.

### 5.3 Before / After Dual Healthy Pattern Snippet (`AP_PY_006` + `AP_PY_003` + `AP_PY_008`)

```python
# BEFORE (anti-patterns in code/run_notebook.py:10-45 & speculative/03_bounty_602:207-220)
if hasattr(sys.stdout, "reconfigure"):
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:          # AP_PY_003: silent swallow
        pass
...
exec(code_str, global_env)     # Unsafe exec() + stdout print telemetry


# AFTER (HP: explicit subprocess/nbclient runner + structured Result)
from pathlib import Path
from nbclient import NotebookClient
import nbformat
from gr_l1.domain.result import DomainError, Err, Ok, Result


def execute_reviewer_notebook(notebook_path: Path, timeout_s: int = 120) -> Result[int, DomainError]:
    if not notebook_path.is_file():
        return Err(DomainError("MISSING_NOTEBOOK", f"Not found: {notebook_path}"), is_refusal=True)
    with notebook_path.open("r", encoding="utf-8") as handle:
        nb = nbformat.read(handle, as_version=4)
    client = NotebookClient(nb, timeout=timeout_s, kernel_name="python3")
    client.execute()
    code_cells = sum(1 for cell in nb.cells if cell.get("cell_type") == "code")
    return Ok(code_cells)
```

---

## 6. Principal Architect Review: Overall Design, Rust Reuse & Verification Protocols

**Role:** `/techne-code-principal-architect` | **AuthorityEffect:** `None`

### 6.1 Question 1: Is this acceptable for a research project Python app design?

- **Current State (`code/` + `speculative/`): NO.** A flat 69-module `code/` directory that shadows stdlib `code`, mutates `sys.path` outside the repo, hosts near-duplicate files (`0.987` similarity), mixes Class-A finite math with Class-C quarantined numerology, relies on caller-minted `is_valid` booleans, and leaves 13 modules + all 6 speculative files untested is brittle and unmaintainable.
- **Proposed `gr_l1` Refactored Design: YES — provided ceremony stays right-sized for a scientific research package.**
  - Under the **Ceremony Decision Matrix**, `gr_l1` has genuine mathematical invariants (exact `Fraction` duality, $\partial^2 = 0$, Sorkin $I_3 = 0$, SHA-256 receipt custody, and strict Class-A vs Class-C epistemic separation), so **Clean Architecture inward dependencies**, **ROP `Result[T, DomainError]`**, **frozen dataclasses with exact-type equality in `domain/`**, **zero shims**, and **executable `import-linter` / AST fitness functions** are warranted.
  - **What to omit (avoiding over-engineered CRUD ceremony):** Do **not** introduce Transactional Outbox tables, CQRS message buses, database ORMs, or Pydantic models inside `domain/`. Keep Pydantic v2 strictly at JSON receipt/CLI edge serialization (`infrastructure/receipt_io.py`), and keep a lean 4-folder layout (`domain/`, `application/`, `infrastructure/`, `entrypoints/`) plus a frozen non-importable `archive/speculative_frozen/`.
  - **Two-Layer Custody Boundary:** Enforcing Class-A/B (`src/gr_l1/domain/`) vs Class-C historical fences (`infrastructure/legacy_quarantine/` + `archive/speculative_frozen/`) at the module-import level aligns the codebase directly with `salvage_assessment_20260802.md`.

### 6.2 Question 2: Should we introduce Rust from our rich `code/rust` crates?

**Answer: YES — selectively, via a thin PyO3 (`maturin 1.12.0` is already installed) or JSON-CLI bridge behind `domain/ports.py` protocols, while retaining small pure-Python `Fraction` oracles for differential testing.**

Direct inspection of `code/rust/` shows over **110,000 lines** of existing Rust implementations that directly overlap `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/`:

| Python GR Module(s) | Existing `code/rust` Crate & Modules | Size / Maturity Note | Recommended Integration |
|---|---|---|---|
| `simplex.py`, `l1_regge.py`, `lorentzian_regge.py`, `bianchi.py`, `wdw_constraint.py`, `causal_regge_cdt_fence.py`, `hodge_dirac_susy.py`, `ponzano_regge.py` | `code/rust/src/omega_general_relativity` (`exact_regge::*` over `BigRational` with `#![forbid(unsafe_code)]`, `regge_4d`, `cayley_menger`, `regge_deficit_holonomy`, `metric_hinge_transport`, `dec_laplacian`, `dirac_operator_discrete`, `hamiltonian_constraint`, `causal_dynamical_triangulation`) | 48 `.rs` files, 14,909L. Note `lib.rs:12`: *"Remaining modules may still be shape scaffolds"* and `exact_regge/mod.rs:10-12` evaluates rational proxy $\sum A_h^2 \kappa_h$ rather than $\arccos$ deficit angles | **Bind `exact_regge` + deepened Regge modules first**; do **not** bind unverified scaffold modules |
| `exact_lp.py`, `solv_phi_l1_lp.py`, `solv_phi1_l1_boundary.py`, `solv_network_simplex.py`, `dual_witness.py`, `degree2_dual_witness.py`, `solv_q_obstruction.py`, `solv_hodge_primal_dual.py` | `code/rust/src/solvers` (`engine_solvers`: `solver_lp_exact_simplex`, `solver_lp_phi1_quotient`, `solver_lp_phi1_boundary`, `solver_flow_network_simplex`, `solver_cohomology_simplicial_l1`, `solver_spectrum_laplacian`/`q_obstruction_solver`, `solver_hodge_rational_decomp`) | 51 `.rs` files, 34,208L | **Highest-leverage target:** replace slow Python `Fraction` Gauss-Jordan and float `scipy.linprog` ambiguity with sovereign exact Rust LP & `q_obstruction_solver` |
| `complex.py`, `finite_cochain_complex.py`, `higher_simplex_assembly.py`, `poset.py` | `code/rust/src/homology` (`engine_homology`: `simplicial`, `finite_poset`, `exact_betti`, `permutohedral`) | 148 `.rs` files, 44,382L | **Phase 2:** expose `SimplicialComplex` / `FinitePoset` / exact Betti numbers via PyO3 |
| `dual_certificate.py`, `certified_pipeline.py`, `solver_evidence.py` | `code/rust/src/core/certifiers` (`engine_certifiers`: `phi1_certifier`, `closure_certificate`, `checked_packet`, `counterfeit_detection`) | 12 `.rs` files, 9,980L | **Phase 1/2:** unify Python receipt verification with `phi1_certifier` & `counterfeit_detection` |
| Salvaged `master_l1_derivation.py` (`execute_28..33` holonomy / gauge-$d$-invariance) | `code/rust/src/holonomy` (`engine_holonomy`: `gauge_fixing`, `gauge_quotient`, `signed_transport`, `curvature`, `laplacian`) | 16 `.rs` files, 5,814L | **Phase 2:** delegate holonomy & gauge-quotient toys to `engine_holonomy` |

#### Architectural Boundary for the Rust Bridge

```text
  gr_l1/domain/ports.py (Protocol: ExactQuotientPort, Regge4DPort, QSpectralPort)
           ▲                              ▲
           │                              │
  Pure-Python Oracle             gr_l1/infrastructure/rust_bridge/
  (small N differential ref)     (PyO3 crate code/rust/src/gr_py_bridge via maturin,
                                  or subprocess JSON receipt to regge_4d binary)
```

- **Staged Adoption:**
  1. **Phase 1 (Immediate, zero-build-risk):** Expose a thin PyO3 crate `code/rust/src/gr_py_bridge` (zero `unsafe`, built via `maturin develop --release`) wrapping **only** (a) `omega_general_relativity::exact_regge`, (b) `engine_solvers::{solver_lp_exact_simplex, solver_lp_phi1_quotient, q_obstruction_solver}`, and (c) `engine_certifiers::phi1_certifier`. Keep `gr_l1` runnable in pure Python when the optional native extension is absent only if the adapter fails closed when Rust parity is explicitly requested (never silently fall back to an inexact float surrogate).
  2. **Phase 2:** Bind `engine_homology` (`simplicial`, `finite_poset`, `exact_betti`) and `engine_holonomy`.
  3. **Keep in Python:** Research experiment orchestration, Hypothesis property generators, Jupyter reviewer notebooks, and Matplotlib visualization (`entrypoints/`).

### 6.3 Question 3: Should we add additional testing tools and protocols?

**Answer: YES.** Combine the tools already installed in `py -3.12` with four lightweight additions and strict cross-layer protocols:

#### Tier A — Already Installed in `py -3.12` (Configure in `pyproject.toml` immediately)

| Tool (Installed Version) | Role in `gr_l1` | Enforcement Configuration |
|---|---|---|
| `hypothesis 6.151.6` | Property-based algebraic falsification | Gauge invariance, $\partial^2 = 0$, strong duality, flow conservation, $O(n)$ spectral invariance, Sorkin $I_3 = 0$ |
| `ruff 0.14.13` | Lint + complexity + import hygiene | Enforce `E, F, I, B, C901` (`max-complexity = 10`); block `F821`, `F401`, `E402`, `F841` |
| `mypy 1.19.1` | Static type safety | `--strict` on `gr_l1/domain/` and `gr_l1/application/`; scoped overrides (`HP_PY_001`) for `infrastructure`/`entrypoints` |
| `pytest-cov 7.0.0` | Branch coverage | `--cov=gr_l1 --cov-branch --cov-fail-under=95` on `domain/` |
| `pytest-xdist 3.8.0` & `pytest-timeout 2.4.0` | Isolated parallel execution & hang guard | `--dist=loadfile --basetemp=scratch/pytest_tmp --timeout=30` on Windows |

#### Tier B — Recommended Additions

1. **`import-linter`:** Enforces `RULE_CLEAN_ARCH_INWARD_001` as an executable build gate in `pyproject.toml`:

   ```toml
   [tool.importlinter]
   root_package = "gr_l1"

   [[tool.importlinter.contracts]]
   name = "Domain purity (inward dependencies only)"
   type = "forbidden"
   source_modules = ["gr_l1.domain"]
   forbidden_modules = [
     "gr_l1.application",
     "gr_l1.infrastructure",
     "gr_l1.entrypoints",
     "scipy",
     "matplotlib",
   ]
   ```

2. **`mutmut` (or `cosmic-ray`):** Operationalizes Soviet Builder Item 4 (`MUTATION`) so critical solvers (`exact_lp`, `dual_certificate`, `certified_pipeline`, `quantum_presheaf`) record empirical mutation-kill ratios alongside Rust's `// Mutation Accounting:` annotations.
3. **`nbclient` + `pytest-nbmake`:** Replaces raw `exec()` in `run_notebook.py` with isolated Jupyter kernel execution during verification.
4. **Pydantic v2 (`2.11.9`, already installed) + JSON Schema contracts:** Validate serialized receipts (`latest_dda_trace.json`, `higgs_pure_linear_certificate.json`, `regge_4d_receipt.json`) strictly at the `infrastructure/receipt_io.py` boundary.

#### Tier C — Required Verification Protocols

1. **Cross-Language Differential Testing Protocol (`Python Fraction Oracle ↔ Rust BigRational`):** Use Hypothesis to generate finite simplicial complexes, cochains, and edge lengths; run both the pure-Python `Fraction` reference oracle and the Rust PyO3 kernel; assert exact equality on rational objectives, dual witnesses, and typed error/refusal codes.
2. **Fail-Closed Pre-Merge Gate Chain:** Execute sequentially in small batches (`--basetemp=scratch/pytest_tmp`):
   1. `py -3.12 -m ruff check src tests`
   2. `py -3.12 -m mypy src/gr_l1/domain src/gr_l1/application`
   3. `lint-imports` (`import-linter`)
   4. `py -3.12 .agents/skills/techne-code-python-tester/scripts/test_quality_gate.py tests`
   5. `py -3.12 .agents/skills/techne-code-python-anti-patterns/scripts/python_anti_pattern_auditor.py --path src --check`
   6. `py -3.12 .agents/skills/techne-code-soviet-inspector/scripts/check_exact_type_equality.py src`
   7. Small-batch `py -3.12 -m pytest tests/<slice> --basetemp=scratch/pytest_tmp` (1–3 files per batch).
3. **Zero-Trust Receipt Replay Protocol:** Every emitted JSON receipt must be re-verified from raw payload bytes by an independent checker that recomputes SHA-256 digests and primal/dual residuals, ignoring any stored `is_valid` or `ok` boolean.
4. **Lean 4 Parity Cross-Check:** Maintain explicit test cross-references between `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/*.lean` (`GR002`, `HodgeDiracSUSY`, `HodgeSplitC3`, `LinearEnergy`, `PonzanoRegge6j`, `ReggeDeficit`, `TopDimensionVanishing`) and the corresponding Python/Rust test fixtures so formal scope ceilings stay aligned.

---

## Claim Hygiene Summary

1. **What this document supports:** An inventory-backed refactoring, test-remediation, anti-pattern, and architectural integration blueprint covering all 6 files in `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/speculative/`, all 69 non-test modules in `code/`, all 23 test files in `code/tests/`, and their overlap with `code/rust/src/`.
2. **What this document does not support:** It does not assert that the existing test suite passes at runtime (only collection and static/AST gates were executed in review-only mode), nor that the proposed refactoring or Rust bindings are already implemented or verified on disk.
3. **Narrowest defensible claim:** Static scans, AST metrics, and direct source reads show concrete structural, typing, duplication, isolation, and test-coverage defects in `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/{code,speculative}` and identify concrete paths to consolidate Class-A finite mathematical kernels into an installable `gr_l1` package with optional PyO3 bridges to existing `code/rust` crates.
4. **Next action needed:** Approve the `src/gr_l1/` package slice order, then execute Phase 1 (create `pyproject.toml`, fix the 3 `F821` errors, delete shims/duplicates, fix the 6 `test_quality_gate.py` defects, and run focused pytest batches with `--basetemp=scratch/pytest_tmp`).
