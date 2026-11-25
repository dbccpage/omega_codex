# code bundle for atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics

Part 1. Unique sources: 29.

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py`
- sha256: `0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b`
- words: 1102

```python
"""Verify PO-034 integrity and evidence mappings, with explicit replay modes."""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "code"))
sys.path.insert(0, str(ROOT / "tools"))
from deposit_paths import safe_path  # noqa: E402
from rebuild_release import (  # noqa: E402
    _regular_control,
    archive_path,
    current_entries,
    sha256_file,
    validate,
)
from replay_lean_axiom_census import parse_report  # noqa: E402


def check_evidence(ledger: dict, markdown: str) -> dict[str, int]:
    """Check declared evidence locations without claiming to execute proofs or tests."""
    expected = [
        "PO034-C1", "PO034-C2", "PO034-C3",
        *(f"PO034-C3{letter}" for letter in "abcdef"),
        *(f"PO034-C{i}" for i in range(4, 9)),
    ]
    claims = ledger["claims"]
    if ledger.get("authority_effect") != "None" or [c["id"] for c in claims] != expected:
        raise ValueError("claim IDs or authority scope disagree")
    reported = {d.name for d in parse_report(ROOT)}
    referenced: set[str] = set()
    counts = {"claims": len(claims), "written_only": 0, "numerical_examples": 0}
    for claim in claims:
        if not claim.get("statement") or not claim.get("scope"):
            raise ValueError("claim statement or scope is missing")
        if f"**{claim['id']}**" not in markdown:
            raise ValueError("Markdown ledger is missing a claim")
        evidence = claim["code_evidence"]
        if evidence.get("status") == "not_executed":
            if (
                evidence.get("module") != "none"
                or "functions" in evidence
                or "tests" in evidence
                or not evidence.get("note")
            ):
                raise ValueError("written-only claim advertises numerical evidence")
            written = claim["written_evidence"]
            if not written.get("assumptions") or written.get("execution_status") != "not_executed":
                raise ValueError("written-only assumptions or execution status missing")
            proof = written["proof_location"]
            if proof["path"] != ROOT.name + ".md":
                raise ValueError("written proof must reference the canonical manuscript")
            source = safe_path(ROOT, proof["path"]).read_text(encoding="utf-8")
            heading = proof["heading"]
            expected_lemma = ("### 4.3 Robust product defects and observed cochains (PO034-C8)"
                              if claim["id"] == "PO034-C8" else
                              "### Lemma 4.3" + claim["id"][-1] + " (")
            if not heading.startswith(expected_lemma) or heading not in source.splitlines():
                raise ValueError("written proof heading is missing or belongs to another claim")
            section = source.split(heading, 1)[1].split("\n### ", 1)[0]
            if "**Proof.**" not in section:
                raise ValueError("written proof location lacks a proof")
            counts["written_only"] += 1
        elif evidence.get("status") == "numerical_examples":
            module_name = evidence["module"]
            if not module_name.startswith("coda_higher_cell."):
                raise ValueError("unexpected evidence module")
            module = importlib.import_module(module_name)
            if not evidence.get("functions") or not evidence.get("tests"):
                raise ValueError("numerical evidence lacks functions or regression examples")
            for function in evidence["functions"]:
                if not callable(getattr(module, function, None)):
                    raise ValueError(f"missing numerical function: {module_name}.{function}")
            for test in evidence["tests"]:
                relative, name = test.split("::", 1)
                source_tree = ast.parse(safe_path(ROOT, relative).read_text(encoding="utf-8"))
                names = {
                    node.name for node in source_tree.body
                    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
                }
                if name not in names:
                    raise ValueError(f"missing regression example: {test}")
            counts["numerical_examples"] += 1
        else:
            raise ValueError("unknown numerical evidence status")
        formal = claim["lean4_evidence"]
        if not formal.get("scope"):
            raise ValueError("formal evidence lacks a scope")
        if formal.get("status") == "not_mechanized":
            if "module" in formal or "theorems" in formal:
                raise ValueError("unmechanized claim advertises formal declarations")
        elif formal.get("status") == "conditional_abstract":
            source = safe_path(
                ROOT, "lean4/" + formal["module"].replace(".", "/") + ".lean"
            ).read_text(encoding="utf-8")
            declarations = set(re.findall(r"(?m)^theorem\s+(\w+)", source))
            if not formal.get("theorems"):
                raise ValueError("formal evidence lacks theorem targets")
            for name in formal["theorems"]:
                if name not in reported or name.split(".")[-1] not in declarations:
                    raise ValueError(f"missing conditional Lean declaration: {name}")
                referenced.add(name)
        else:
            raise ValueError("unknown formal evidence status")
    if referenced != reported or len(reported) != 7:
        raise ValueError("formal census inventory disagrees with the claim ledger")
    if counts["written_only"] != 7 or counts["numerical_examples"] != 7:
        raise ValueError("written and numerical claim inventories disagree")
    counts["conditional_lean_targets"] = len(reported)
    return counts


def check_claim_ledger() -> dict[str, int]:
    ledger = yaml.safe_load((ROOT / "claim_ledger.yaml").read_text(encoding="utf-8"))
    md = (ROOT / "claim_ledger.md").read_bytes()
    if md != (ROOT / f"{ROOT.name}_claim_ledger.md").read_bytes():
        raise ValueError("Markdown claim ledger aliases disagree")
    counts = check_evidence(ledger, md.decode("utf-8"))
    if (ROOT / ".zenodo.json").read_bytes() != (ROOT / "zenodo_metadata.json").read_bytes():
        raise ValueError("publication metadata aliases disagree")
    scope = json.loads((ROOT / "lean4/evidence_scope.json").read_text(encoding="utf-8"))
    for entry in scope["sources"]:
        current = hashlib.sha256(safe_path(ROOT, entry["path"]).read_bytes()).hexdigest()
        if current != entry["current_sha256"]:
            raise ValueError("Lean source binding is stale")
    report_digest = hashlib.sha256((ROOT / "lean4/axiom_report.txt").read_bytes()).hexdigest()
    if report_digest != scope["axiom_report_sha256"]:
        raise ValueError("stored axiom-report binding is stale")
    notebook = json.loads(
        (ROOT / "jupyter_notebooks/034_higher_cell_projection_demo.ipynb").read_text(encoding="utf-8")
    )
    sources = [
        {"type": cell["cell_type"], "source": "".join(cell["source"])} for cell in notebook["cells"]
    ]
    digest = hashlib.sha256(json.dumps(sources, sort_keys=True).encode()).hexdigest()
    execution = notebook["metadata"]["po034_execution"]
    if digest != execution["cell_source_sha256"]:
        raise ValueError("recorded notebook source binding is stale")
    receipt = (ROOT / "docs/pdf_build_receipt.md").read_text(encoding="utf-8")
    for label, relative in [
        ("Canonical Markdown", ROOT.name + ".md"),
        ("TeX", ROOT.name + ".tex"),
        ("PDF", ROOT.name + ".pdf"),
        ("Figure", "public_export/fig1_overview.png"),
    ]:
        digest = hashlib.sha256(safe_path(ROOT, relative).read_bytes()).hexdigest()
        if f"{label} SHA-256: {digest}" not in receipt:
            raise ValueError(f"stale {label} build receipt")
    print(
        "PASS claim mappings: 14 claims; 7 written-only; 7 numerical example mappings; "
        "7 stored conditional abstract Lean targets (no fresh execution implied)"
    )
    return counts


def release_snapshot(archive: Path | None = None, extracted: bool = False) -> tuple:
    errors = validate(ROOT, archive, extracted=extracted)
    if errors:
        raise ValueError("\n".join(errors))
    selected = archive or archive_path(ROOT)
    controls = [ROOT / "MANIFEST.sha256", ROOT / "SHA256SUMS"] + ([] if extracted else [selected])
    for control in controls:
        _regular_control(control)
    return tuple(current_entries(ROOT)), tuple((str(p), sha256_file(p)) for p in controls)


def run(command: list[str], label: str, initial: tuple, archive: Path | None, extracted: bool = False) -> bool:
    try:
        env = dict(os.environ, PYTEST_DISABLE_PLUGIN_AUTOLOAD="1")
        result = subprocess.run(
            command, cwd=ROOT, env=env, capture_output=True, text=True, timeout=900 if "tools/replay_projection_bounds.py" in command else 120, check=False
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        print(f"FAIL {label}: {error}")
        return False
    try:
        if release_snapshot(archive, extracted) != initial:
            raise ValueError("release tree or controls changed during replay")
    except (OSError, ValueError) as error:
        print(f"FAIL post-replay custody: {error}")
        return False
    output = (result.stdout + result.stderr).strip()
    print(f"{'PASS' if result.returncode == 0 else 'FAIL'} {label}")
    if output:
        print(output[-4000:])
    return result.returncode == 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--review",
        action="store_true",
        help="numerical review only; fresh Lean/kernel gates remain separate",
    )
    parser.add_argument("--integrity-only", action="store_true", help="check mappings and bytes only")
    parser.add_argument("--archive", type=Path, help="exact release ZIP to qualify")
    parser.add_argument("--extracted", action="store_true", help="Verify extracted payload without claiming its outer ZIP was checked")
    args = parser.parse_args()
    if args.extracted and args.archive:
        parser.error("--extracted and --archive are mutually exclusive")
    archive = args.archive.absolute() if args.archive else None
    try:
        initial = release_snapshot(archive, args.extracted)
        print("PASS complete payload and manifests; outer ZIP not checked in extracted mode" if args.extracted else "PASS complete payload, manifests, and canonical ZIP")
        check_claim_ledger()
    except (OSError, ValueError, KeyError, TypeError, yaml.YAMLError) as error:
        print(f"FAIL package contract: {error}")
        return 1
    if args.integrity_only:
        print("PASS integrity only; tests, notebook execution, and Lean compilation not run")
        return 0

    def replay(command: list[str], label: str) -> bool:
        return run(command, label, initial, archive, args.extracted)

    py = sys.executable
    checks = [
        replay([py, "-m", "pytest", "code/tests", "-q", "--import-mode=importlib"], "numerical regressions"),
        replay([py, "tools/replay_lean_axiom_census.py", "--check"], "static Lean census"),
    ]
    if args.review:
        checks.append(
            replay([py, "scripts/replay_notebook.py", "--direct"], "direct Python notebook replay")
        )
        print("REVIEW MODE: fresh pinned Lean and native Jupyter are not claimed.")
    else:
        checks.append(replay([py, "tools/replay_projection_bounds.py"], "fresh supplemental bounds census"))
        checks.append(
            replay([py, "tools/replay_lean_axiom_census.py", "--replay"], "fresh pinned Lean replay")
        )
        checks.append(replay([py, "scripts/replay_notebook.py"], "native Jupyter replay"))
    passed = all(checks)
    print(
        ("PASS" if passed else "FAIL")
        + (" numerical review" if args.review else " complete replay gate")
        + "; authority effect: None"
    )
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/generate_figures.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/generate_figures.py`
- sha256: `215b89a1d0e3c03e07f913c8391ddd983913fa48fe6189cdc64e6f0a54023d02`
- words: 157

```python
"""Render an analytic GHZ-family defect example, not empirical convergence."""

from __future__ import annotations

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from coda_higher_cell.defect_bounds import (
    evaluate_k_party_trace_defect,
    short_time_k_party_defect_lower_bound,
)


def generate_fig1() -> Path:
    times = np.linspace(0, 1 / 54, 101)
    defects, bounds = [], []
    for t in times:
        psi = np.zeros(8, dtype=complex)
        psi[0], psi[7] = np.cos(t), -1j * np.sin(t)
        defects.append(evaluate_k_party_trace_defect(np.outer(psi, psi.conj()), [2, 2, 2]))
        bounds.append(short_time_k_party_defect_lower_bound(2, 3, 1, float(t))[0])
    fig, ax = plt.subplots(figsize=(7.5, 4.2), constrained_layout=True)
    ax.plot(times, defects, label="Analytic state, numerical trace norm", color="#176b86")
    ax.plot(times, bounds, label="Proved lower bound: 2t - 54t²", color="#ba5a31")
    ax.set(
        xlabel="Time t (g=1)",
        ylabel="Distance to product of marginals",
        title="Three qubits on a degree-2 cell",
    )
    ax.legend()
    ax.grid(alpha=0.25)
    fig.text(
        0.5,
        -0.035,
        "Finite worked example; not a genuine multipartite entanglement test.",
        ha="center",
        fontsize=9,
    )
    out = Path(__file__).resolve().parents[1] / "public_export" / "fig1_overview.png"
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(
        out, dpi=180, bbox_inches="tight", metadata={"Software": "PO-034 numerical example"}
    )
    plt.close(fig)
    return out


if __name__ == "__main__":
    print(generate_fig1())

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/bicomplex_ddc.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/bicomplex_ddc.py`
- sha256: `f3d7fe71757eeee858c621dfc5952ab18366ebed63ae06f402721eca918c2b3e`
- words: 553

```python
"""Finite graded-square examples and a semigroup coefficient calculator.

No non-Abelian structure or automatic quantum-to-cochain bridge is supplied.
The seven-step trace is a schema, not an executed simulation.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import numpy as np

from ._validation import integer, matrix, nonnegative
from .simplicial_complex import SimplicialComplex, simplicial_coboundary_matrix


class DoubleBicomplex:
    """Constant-coefficient commuting double complex used as a baseline.

    Vertical maps alternate identity and zero, so successive vertical maps
    compose to zero. They commute with the horizontal coboundary.
    """

    def __init__(self, complex_: SimplicialComplex, num_memory_grades: int = 3) -> None:
        self.complex = complex_
        self.num_memory_grades = integer(num_memory_grades, "num_memory_grades", 1)

    def horizontal_coboundary(self, p: int) -> np.ndarray:
        return simplicial_coboundary_matrix(self.complex, integer(p, "p"))

    def vertical_differential(self, p: int, q: int) -> np.ndarray:
        p, q = integer(p, "p"), integer(q, "q")
        if q >= self.num_memory_grades:
            raise ValueError("q is outside the memory grades")
        size = self.complex.num_simplices(p)
        if q == self.num_memory_grades - 1 or q % 2:
            return np.zeros((size, size))
        return np.eye(size)


def bicomplex_curvature_tensor(
    d_h_q: np.ndarray,
    d_h_qp1: np.ndarray,
    d_v_p: np.ndarray,
    d_v_pp1: np.ndarray,
) -> np.ndarray:
    """Square defect C = d_h(q+1) d_v(p) - d_v(p+1) d_h(q).

    For D = d_h + (-1)^p d_v, the mixed block of D^2 is (-1)^p C.
    This alone does not establish d_h^2=d_v^2=0.
    Zero-dimensional spaces are allowed in a graded square.
    """
    maps = [np.asarray(x, dtype=complex) for x in (d_h_q, d_h_qp1, d_v_p, d_v_pp1)]
    if any(x.ndim != 2 or not np.isfinite(x).all() for x in maps):
        raise ValueError("graded maps must be finite matrices")
    h0, h1, v0, v1 = maps
    if h1.shape[1] != v0.shape[0] or v1.shape[1] != h0.shape[0]:
        raise ValueError("graded square compositions are undefined")
    if h1.shape[0] != v1.shape[0] or v0.shape[1] != h0.shape[1]:
        raise ValueError("graded square paths have different endpoints")
    return h1 @ v0 - v1 @ h0


def semigroup_defect_tensor(
    tangent_proj: np.ndarray,
    generator: np.ndarray,
    normal_residual: np.ndarray,
    hessian_retraction: np.ndarray,
) -> tuple[np.ndarray, bool]:
    """Assemble P A n + B and numerically check P K=K.

    A true C^2 retraction supplies B=D^2 Pi(Am,n). Arbitrary B is not
    certified as a Hessian. Projector and normal-input conditions are checked.
    """
    p = matrix(tangent_proj, "projector")
    if p.shape[0] != p.shape[1]:
        raise ValueError("projector must be square")
    a = matrix(generator, "generator", p.shape)
    n = np.asarray(normal_residual, dtype=complex)
    b = np.asarray(hessian_retraction, dtype=complex)
    if (
        n.shape != (p.shape[0],)
        or b.shape != n.shape
        or not np.isfinite(n).all()
        or not np.isfinite(b).all()
    ):
        raise ValueError("normal and Hessian vectors must be finite and match the projector")
    if not np.allclose(p @ p, p, atol=1e-10, rtol=0):
        raise ValueError("P must be idempotent")
    if not np.allclose(p @ n, 0, atol=1e-10, rtol=0):
        raise ValueError("n must be in ker(P)")
    result = p @ a @ n + b
    return result, bool(np.allclose(p @ result, result, atol=1e-10, rtol=0))


def ddc_trace_sequence_evaluation(
    k_cell_id: str,
    initial_residual_norm: float,
    budget: int = 100,
) -> dict[str, Any]:
    """Return a seven-label local trace schema, never a verified receipt.

    Each emitted schema entry uses one display-budget slot. No quantum
    contraction, harmonic estimate, or marginal gluing is executed.
    """
    if not isinstance(k_cell_id, str) or not k_cell_id.strip():
        raise ValueError("k_cell_id must be nonempty")
    residual = nonnegative(initial_residual_norm, "initial_residual_norm")
    budget = integer(budget, "budget")
    planned = ["E", "R", "C", "Lambda", "D", "M", "T"]
    operations = [
        "DeclareState",
        "DeclareBoundary",
        "RequireRetraction",
        "RequireLaplacian",
        "RequireEvolution",
        "RequireGluingCheck",
        "RequireReceipt",
    ]
    log = [
        {"step": step, "operation": op, "status": "NOT_EVALUATED"}
        for step, op in zip(planned[:budget], operations[:budget], strict=True)
    ]
    return {
        "k_cell_id": k_cell_id,
        "declared_initial_residual_norm": residual,
        "trace_sequence": [entry["step"] for entry in log],
        "trace_log": log,
        "schema_complete": len(log) == 7,
        "budget_used": len(log),
        "receipt_verified": False,
        "scope": "seven-step schema only",
        "authority_effect": "None",
    }

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/cochain_holonomy_bridge.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/cochain_holonomy_bridge.py`
- sha256: `c3c02e0ace2f209d804fd455e040b1f1aef5e1507940994e2215aa21479397ac`
- words: 1432

```python
"""Cochain Holonomy Bridge linking PO-034 higher-cell projections to PO-035 boundary cochains.

AuthorityEffect: None.

This module formalizes Phase 3 of the Cycles 005-007 integration plan:
1. Product tangent projector P preserves all single-site marginals (PO-034 Theorem C1).
   Tr_{\\setminus j}[P(Z)] = Tr_{\\setminus j}[Z] for all single sites j.
   Consequently, normal defect projector Q = I - P has vanishing single-site marginal traces:
   Tr_{\\setminus j}[Q(Z)] = 0 for all single sites j.
2. Defect velocity nu = ||Q [H, rho]||_1:
   - For 1-local Hamiltonians H = sum_j h_j, Q([H, rho]) = 0 and nu = 0.
   - For 2-site entangling interactions H_{12}, Q([H_{12}, rho]) != 0 and nu > 0.
   - Single-site marginals of Q([H_{12}, rho]) vanish identically, confirming that local
     marginal observers see zero instantaneous change from the entangling defect speed
     (the algebraic core of Cycle 007's no-signalling theorem).
3. Simplicial cochain mapping:
   - Maps 2-site interaction terms on a simplicial complex K (e.g. a 3-simplex cell)
     to an edge 1-cochain delta in C^1(K).
   - Boundary face holonomies Gamma_2 = d^1 delta in C^2(K) measure circulation around faces.
   - Rate of holonomy accumulation across face boundaries is bounded by the entangling
     defect velocities nu_e on boundary edges.
4. Quotient stickiness via HiGHS linear programming (or least squares):
   - inf_alpha ||delta - d^0 alpha||_1 measures irreducible holonomy / projection friction
     that cannot be gauged away by local site phase rotations (PO-035).
5. Discrete-to-continuum membrane firewall (Cycle 006):
   - Rational bone holonomies Gamma_2 in Q/Z (finite torsion) are algebraically fenced
     from continuous U(1) gauge rotation whose kernel lattice ker(exp) = 2*pi*Z is infinite.
   - Forbids identifying discrete torsion with U(1) without an explicit Level-Q membrane contract.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Mapping, Sequence

import numpy as np

from ._validation import integer, matrix, nonnegative, reference
from .defect_bounds import schatten_1_norm
from .k_cell_retraction import (
    embed_local_operator,
    k_cell_normal_projector,
    k_cell_tangent_projector,
    partial_trace_keep_single,
    tensor_product_list,
    verify_marginal_preservation,
)
from .simplicial_complex import (
    SimplicialComplex,
    simplicial_coboundary_matrix,
)

try:
    from scipy.optimize import linprog

    _HAS_SCIPY = True
except ImportError:
    _HAS_SCIPY = False


# ---------------------------------------------------------------------------
# Data Structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DefectVelocityResult:
    """Result of product tangent-normal decomposition on an operator perturbation."""

    defect_velocity_nu: float
    tangent_norm: float
    normal_norm: float
    single_site_marginal_traces_normal: tuple[float, ...]
    marginal_preservation_passed: bool
    normal_annihilation_passed: bool
    evidence_scope: str = "product tangent-normal decomposition (PO-034 Theorem C1, C3)"


@dataclass(frozen=True)
class QuotientStickinessResult:
    """Result of quotient residual repair inf_alpha ||delta - d^0 alpha||_1."""

    raw_norm: float
    quotient_residual: float
    optimal_gauge: np.ndarray
    repaired_cochain: np.ndarray
    curvature_residual: float
    is_pure_gauge: bool
    status: str
    evidence_scope: str = "relational quotient repair (PO-035)"


@dataclass(frozen=True)
class HolonomyAccumulationReport:
    """Report linking higher-cell quantum defect velocity to boundary cochain holonomies."""

    complex_dimension: int
    num_nodes: int
    num_edges: int
    num_faces: int
    edge_cochain: np.ndarray
    face_holonomies: np.ndarray
    defect_velocity_total: float
    max_face_holonomy_rate: float
    quotient_stickiness_l1: float
    is_pure_gauge: bool
    terminal_status: str
    evidence_scope: str = "higher-cell relational cochain holonomy bridge (PO-034 <-> PO-035)"


@dataclass(frozen=True)
class DiscreteContinuumMembrane:
    """Discrete-to-continuum membrane fence distinguishing Q/Z torsion from U(1)."""

    rational_holonomy: tuple[int, int]
    continuous_phase_angle: float
    kernel_lattice: str = "2*pi*Z (infinite non-torsion lattice, Cycle 006)"
    discrete_group: str = "Z_N (finite cyclic torsion group)"
    membrane_authorized: bool = False
    status: str = "REFUSAL"
    refusal_reason: str | None = None
    evidence_scope: str = "discrete-to-continuum membrane fence (Cycle 006 <-> PO-035)"


# ---------------------------------------------------------------------------
# Core Bridge Functions
# ---------------------------------------------------------------------------


def evaluate_hamiltonian_defect_velocity(
    hamiltonian: np.ndarray,
    marginals: Sequence[np.ndarray],
    dims: Sequence[int],
    tol: float = 1e-11,
) -> DefectVelocityResult:
    """Evaluate product tangent-normal decomposition and entangling defect velocity nu.

    Computes Z = -i [H, rho], P(Z), Q(Z), and nu = ||Q(Z)||_1.
    Checks marginal preservation and normal marginal annihilation.
    """
    tol = nonnegative(tol, "tol")
    ds, rhos = reference(marginals, dims)
    size = math.prod(ds)
    h = matrix(hamiltonian, "hamiltonian", (size, size))
    if not np.allclose(h, h.conj().T, atol=tol, rtol=0):
        raise ValueError("Hamiltonian must be Hermitian")

    rho = tensor_product_list(rhos)
    z = -1j * (h @ rho - rho @ h)
    pz = k_cell_tangent_projector(z, rhos, ds)
    qz = k_cell_normal_projector(z, rhos, ds)

    nu = schatten_1_norm(qz)
    t_norm = schatten_1_norm(pz)
    n_norm = nu

    traces = tuple(
        float(np.linalg.norm(partial_trace_keep_single(qz, ds, j), ord="fro"))
        for j in range(len(ds))
    )
    preservation = verify_marginal_preservation(z, rhos, ds, tol=tol)
    annihilation = all(t <= tol for t in traces)

    return DefectVelocityResult(
        defect_velocity_nu=nu,
        tangent_norm=t_norm,
        normal_norm=n_norm,
        single_site_marginal_traces_normal=traces,
        marginal_preservation_passed=preservation,
        normal_annihilation_passed=annihilation,
    )


def build_3simplex_cell_complex() -> SimplicialComplex:
    """Construct canonical 3-simplex cell Delta^3 on 4 vertices {0, 1, 2, 3}."""
    return SimplicialComplex([(0, 1, 2, 3)])


def map_edge_interactions_to_cochain(
    complex_: SimplicialComplex,
    edge_couplings: Mapping[tuple[int, int], float],
) -> np.ndarray:
    """Map pairwise coupling strengths to an oriented 1-cochain delta in C^1(K)."""
    edges = complex_.get_simplices(1)
    edge_index = {e: i for i, e in enumerate(edges)}
    delta = np.zeros(len(edges), dtype=np.float64)

    for (u, v), strength in edge_couplings.items():
        val = float(strength)
        if not math.isfinite(val):
            raise ValueError(f"coupling for edge ({u}, {v}) must be finite")
        if (u, v) in edge_index:
            delta[edge_index[(u, v)]] += val
        elif (v, u) in edge_index:
            delta[edge_index[(v, u)]] -= val
        else:
            raise ValueError(f"edge ({u}, {v}) not found in simplicial complex")

    return delta


def compute_boundary_face_holonomies(
    complex_: SimplicialComplex,
    edge_cochain: np.ndarray,
) -> np.ndarray:
    """Compute face holonomies Gamma_2 = d^1 delta in C^2(K)."""
    d1 = simplicial_coboundary_matrix(complex_, 1)
    cochain = np.asarray(edge_cochain, dtype=np.float64)
    if cochain.shape != (complex_.num_simplices(1),):
        raise ValueError(
            f"edge_cochain shape {cochain.shape} must match num_edges {complex_.num_simplices(1)}"
        )
    return d1 @ cochain


def compute_quotient_stickiness_lp(
    d0: np.ndarray,
    delta: np.ndarray,
    d1: np.ndarray | None = None,
    tol: float = 1e-10,
) -> QuotientStickinessResult:
    """Compute quotient residual inf_alpha ||delta - d^0 alpha||_1 and classify status.

    Uses HiGHS linear programming when SciPy is available, or least-squares fallback.
    """
    tol = nonnegative(tol, "tol")
    delta_arr = np.asarray(delta, dtype=np.float64)
    m_edges, n_nodes = d0.shape
    if delta_arr.shape != (m_edges,):
        raise ValueError(f"delta shape {delta_arr.shape} does not match d0 rows {m_edges}")

    raw_norm = float(np.sum(np.abs(delta_arr)))

    if m_edges == 0 or n_nodes == 0:
        return QuotientStickinessResult(
            raw_norm=raw_norm,
            quotient_residual=raw_norm,
            optimal_gauge=np.zeros(n_nodes, dtype=np.float64),
            repaired_cochain=delta_arr.copy(),
            curvature_residual=0.0,
            is_pure_gauge=bool(raw_norm <= tol),
            status="AUTHORIZED" if raw_norm <= tol else "OBSTRUCTED",
        )

    if _HAS_SCIPY:
        # Variables: x = [alpha_0, ..., alpha_{n-1}, t_0, ..., t_{m-1}]
        # Minimize sum_e t_e subject to:
        #   (d0 alpha)_e - t_e <= delta_e
        #  -(d0 alpha)_e - t_e <= -delta_e
        c = np.concatenate([np.zeros(n_nodes), np.ones(m_edges)])
        a_ub = np.vstack([
            np.hstack([d0, -np.eye(m_edges)]),
            np.hstack([-d0, -np.eye(m_edges)]),
        ])
        b_ub = np.concatenate([delta_arr, -delta_arr])
        bounds = [(None, None)] * n_nodes + [(0.0, None)] * m_edges
        res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise ValueError(f"HiGHS LP solver failed: {res.message}")
        alpha_opt = res.x[:n_nodes]
        t_opt = res.x[n_nodes:]
        quotient_norm = float(np.sum(t_opt))
    else:
        # Least squares fallback projection
        alpha_opt = np.linalg.lstsq(d0, delta_arr, rcond=tol)[0]
        quotient_norm = float(np.sum(np.abs(delta_arr - d0 @ alpha_opt)))

    repaired = delta_arr - d0 @ alpha_opt

    if d1 is not None and d1.shape[0] > 0:
        curv = float(np.sum(np.abs(d1 @ delta_arr)))
    else:
        curv = 0.0

    is_gauge = bool(quotient_norm <= tol)
    if is_gauge:
        status = "AUTHORIZED"
    elif curv <= tol:
        status = "OBSTRUCTED"
    else:
        status = "REFUSAL"

    return QuotientStickinessResult(
        raw_norm=raw_norm,
        quotient_residual=quotient_norm,
        optimal_gauge=alpha_opt,
        repaired_cochain=repaired,
        curvature_residual=curv,
        is_pure_gauge=is_gauge,
        status=status,
    )


def evaluate_cochain_holonomy_bridge(
    complex_: SimplicialComplex,
    edge_hamiltonians: Mapping[tuple[int, int], np.ndarray],
    marginals: Sequence[np.ndarray],
    dims: Sequence[int],
    tol: float = 1e-11,
) -> HolonomyAccumulationReport:
    """Link 2-site entangling Hamiltonian defects to simplicial cochain holonomies."""
    tol = nonnegative(tol, "tol")
    ds, rhos = reference(marginals, dims)
    edges = complex_.get_simplices(1)
    edge_index = {e: i for i, e in enumerate(edges)}

    h_total = np.zeros((math.prod(ds), math.prod(ds)), dtype=complex)
    cochain = np.zeros(len(edges), dtype=np.float64)

    for (u, v), h_local in edge_hamiltonians.items():
        u_idx = integer(u, "u")
        v_idx = integer(v, "v")
        if (u_idx, v_idx) not in edge_index and (v_idx, u_idx) not in edge_index:
            raise ValueError(f"edge ({u_idx}, {v_idx}) not in simplicial complex")

        sign = 1.0 if (u_idx, v_idx) in edge_index else -1.0
        e_pos = edge_index[(u_idx, v_idx)] if sign > 0 else edge_index[(v_idx, u_idx)]

        h_full = embed_local_operator(h_local, [u_idx, v_idx], ds)
        h_total += h_full

        # Defect speed for this specific bond
        res = evaluate_hamiltonian_defect_velocity(h_full, rhos, ds, tol=tol)
        cochain[e_pos] += sign * res.defect_velocity_nu

    total_res = evaluate_hamiltonian_defect_velocity(h_total, rhos, ds, tol=tol)

    d0 = simplicial_coboundary_matrix(complex_, 0)
    d1 = simplicial_coboundary_matrix(complex_, 1)

    face_holonomies = d1 @ cochain
    max_rate = float(np.max(np.abs(face_holonomies))) if face_holonomies.size > 0 else 0.0

    stickiness = compute_quotient_stickiness_lp(d0, cochain, d1, tol=tol)

    return HolonomyAccumulationReport(
        complex_dimension=complex_.max_dimension,
        num_nodes=complex_.num_simplices(0),
        num_edges=len(edges),
        num_faces=complex_.num_simplices(2),
        edge_cochain=cochain,
        face_holonomies=face_holonomies,
        defect_velocity_total=total_res.defect_velocity_nu,
        max_face_holonomy_rate=max_rate,
        quotient_stickiness_l1=stickiness.quotient_residual,
        is_pure_gauge=stickiness.is_pure_gauge,
        terminal_status=stickiness.status,
    )


def evaluate_discrete_continuum_membrane(
    p: int,
    q: int,
    require_membrane_contract: bool = True,
    custom_membrane: dict | None = None,
) -> DiscreteContinuumMembrane:
    """Apply the discrete-to-continuum firewall distinguishing Q/Z torsion from U(1).

    In Cycle 006 (qm_u1_torsion_exclusion.md), Lean 4 verified ker(exp) = 2*pi*Z.
    Rational holonomies in Q/Z cannot be continuously promoted to U(1) without an
    explicitly declared Level-Q membrane contract.
    """
    p_val = integer(p, "p", minimum=-1000000)
    q_val = integer(q, "q", minimum=1)

    if not require_membrane_contract:
        angle = 2.0 * math.pi * (p_val / q_val) % (2.0 * math.pi)
        return DiscreteContinuumMembrane(
            rational_holonomy=(p_val, q_val),
            continuous_phase_angle=angle,
            membrane_authorized=True,
            status="UNFENCED_WARNING",
            refusal_reason="Contract requirement waived; lacks formal continuum boundary fence",
        )

    if custom_membrane is None or custom_membrane.get("contract") != "Level-Q-Membrane-v1":
        return DiscreteContinuumMembrane(
            rational_holonomy=(p_val, q_val),
            continuous_phase_angle=0.0,
            membrane_authorized=False,
            status="REFUSAL",
            refusal_reason=(
                "CONTINUUM_MEMBRANE_REQUIRED: Rational holonomy in Q/Z belongs to a finite "
                "torsion subgroup and cannot be continuously identified with the U(1) infinite "
                "period lattice (2*pi*Z, Cycle 006) without an explicit Level-Q membrane contract."
            ),
        )

    angle = 2.0 * math.pi * (p_val / q_val) % (2.0 * math.pi)
    return DiscreteContinuumMembrane(
        rational_holonomy=(p_val, q_val),
        continuous_phase_angle=angle,
        membrane_authorized=True,
        status="AUTHORIZED",
        refusal_reason=None,
    )

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/defect_bounds.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/defect_bounds.py`
- sha256: `a0b8fe63001b42b2c69de74168a97e3a5798caa09f34794a34d447cdb901298c`
- words: 356

```python
"""Numerical norms and finite-Hamiltonian bound formulas.

The lower bound assumes product initial data and ||H||_op <= g for the
entire closed-system Hamiltonian, not a per-site interaction budget.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Sequence

import numpy as np

from ._validation import integer, matrix, nonnegative
from .k_cell_retraction import k_cell_product_retraction


def schatten_1_norm(matrix_: np.ndarray) -> float:
    """Numerically evaluate the sum of singular values."""
    return float(np.sum(np.linalg.svd(matrix(matrix_, "operator"), compute_uv=False)))


def operator_norm(matrix_: np.ndarray) -> float:
    """Numerically evaluate the largest singular value."""
    return float(np.max(np.linalg.svd(matrix(matrix_, "operator"), compute_uv=False)))


def evaluate_k_party_trace_defect(rho_state: np.ndarray, dims: Sequence[int]) -> float:
    """Distance to the product of marginals; not a separability test."""
    return schatten_1_norm(np.asarray(rho_state) - k_cell_product_retraction(rho_state, dims))


def short_time_k_party_defect_lower_bound(
    nu_sigma: float, k: int, g: float, t: float
) -> tuple[float, float, bool]:
    """Return (nu*t-6*k^2*g^2*t^2, half-slope window, in_window).

    The caller must establish the Hamiltonian norm and product-state
    hypotheses. Zero speed has no positive half-slope window.
    """
    nu = nonnegative(nu_sigma, "nu_sigma")
    count = integer(k, "k", 2)
    bound_g = nonnegative(g, "g")
    time = nonnegative(t, "t")
    if bound_g == 0:
        if nu != 0:
            raise ValueError("g=0 implies nu_sigma=0")
        return 0.0, 0.0, False
    try:
        coefficient = 6 * count**2 * bound_g**2
        if not np.isfinite(coefficient) or coefficient == 0:
            raise ValueError("bound coefficient overflows or underflows")
        t_star = nu / (2 * coefficient)
        value = nu * time - coefficient * time**2
    except OverflowError as error:
        raise ValueError("bound calculation overflows") from error
    if not np.isfinite(value) or not np.isfinite(t_star):
        raise ValueError("bound calculation overflows")
    return float(value), float(t_star), bool(nu > 0 and time <= t_star)


def schatten1_dual_witness(
    residual: np.ndarray, tol: float = 0.0
) -> tuple[np.ndarray, float, float]:
    """Polar partial isometry, operator norm, full complex pairing error.

    tol is an absolute singular-value cutoff; discarded values contribute
    to alignment error. No tangent-annihilator claim is made.
    """
    z = matrix(residual, "residual")
    cutoff = nonnegative(tol, "tol")
    u, singular, vh = np.linalg.svd(z, full_matrices=False)
    active = singular > cutoff
    w = u[:, active] @ vh[active, :]
    error = abs(np.vdot(w, z) - np.sum(singular))
    return w, operator_norm(w), float(error)


def duhamel_observable_certificate(observable: np.ndarray, residuals_integrated: float) -> float:
    """Evaluate ||O||_op times a known Duhamel residual integral.

    Requires unitary exact propagation and an approximate-trajectory
    residual integral. Sampling the initial speed alone is insufficient.
    """
    return operator_norm(observable) * nonnegative(residuals_integrated, "residuals_integrated")

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/k_cell_retraction.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/k_cell_retraction.py`
- sha256: `3870ba4f816316295814062c9ca328a27a0e4b5259fbe89018f210754d792ad2`
- words: 882

```python
"""Product retractions and two distinct correlation projectors.

k counts subsystems, not simplicial dimension. NumPy uses floating-point
arithmetic, not exact rational certification. AuthorityEffect: None.
"""

from __future__ import annotations

import math
from typing import Sequence

import numpy as np

from ._validation import density, dimensions, indices, matrix, nonnegative, reference


def partial_trace_keep_subset(
    matrix_: np.ndarray, dims: Sequence[int], keep_indices: Sequence[int]
) -> np.ndarray:
    """Partial trace with output factors in the requested order.

    Empty keep indices return the total trace as a 1-by-1 matrix.
    """
    ds = dimensions(dims)
    keep = indices(keep_indices, len(ds))
    size = math.prod(ds)
    tensor = matrix(matrix_, "operator", (size, size)).reshape(ds + ds)
    remaining = list(range(len(ds)))
    for i in reversed(range(len(ds))):
        if i not in keep:
            pos = remaining.index(i)
            tensor = np.trace(tensor, axis1=pos, axis2=pos + len(remaining))
            remaining.remove(i)
    order = [remaining.index(i) for i in keep]
    if keep:
        tensor = tensor.transpose(order + [i + len(keep) for i in order])
    out_size = math.prod(ds[i] for i in keep)
    return tensor.reshape(out_size, out_size)


def partial_trace_keep_single(
    matrix_: np.ndarray, dims: Sequence[int], keep_idx: int
) -> np.ndarray:
    """Trace out every subsystem except keep_idx."""
    return partial_trace_keep_subset(matrix_, dims, [keep_idx])


partial_trace_k = partial_trace_keep_single


def tensor_product_list(operators: Sequence[np.ndarray]) -> np.ndarray:
    """Kronecker product of a nonempty list of finite matrices."""
    if not operators:
        raise ValueError("operators must be nonempty")
    result = matrix(operators[0], "operator")
    for op in operators[1:]:
        result = np.kron(result, matrix(op, "operator"))
    return result


def k_cell_product_retraction(rho_state: np.ndarray, dims: Sequence[int]) -> np.ndarray:
    """Pi(rho) is the tensor product of its single-site marginals."""
    ds = dimensions(dims)
    rho = density(rho_state, math.prod(ds))
    return tensor_product_list([partial_trace_keep_single(rho, ds, j) for j in range(len(ds))])


def k_cell_tangent_projector(
    perturbation: np.ndarray, marginals: Sequence[np.ndarray], dims: Sequence[int]
) -> np.ndarray:
    """D Pi on trace-zero directions; D of the homogeneous extension otherwise.

    R(S) = tr(S)^(1-k) tensor_j tr_not_j(S).
    D R(Z) = sum_j iota_j(tau_j Z) - (k-1) tr(Z) rho.
    The full-space image also contains the radial direction rho.
    """
    ds, rhos = reference(marginals, dims)
    size = math.prod(ds)
    z = matrix(perturbation, "perturbation", (size, size))
    result = np.zeros_like(z)
    for j in range(len(ds)):
        ops = list(rhos)
        ops[j] = partial_trace_keep_single(z, ds, j)
        result += tensor_product_list(ops)
    # No threshold: thresholding the trace correction makes the map nonlinear.
    return result - (len(ds) - 1) * np.trace(z) * tensor_product_list(rhos)


def k_cell_normal_projector(
    perturbation: np.ndarray, marginals: Sequence[np.ndarray], dims: Sequence[int]
) -> np.ndarray:
    """Q = I-P: all departure from the fully factorized tangent model."""
    p_z = k_cell_tangent_projector(perturbation, marginals, dims)
    return np.asarray(perturbation) - p_z


def _replacement(
    z: np.ndarray, rhos: Sequence[np.ndarray], ds: Sequence[int], site: int
) -> np.ndarray:
    """E_j Z replaces site j by rho_j while retaining its complement."""
    complement = [i for i in range(len(ds)) if i != site]
    reduced = partial_trace_keep_subset(z, ds, complement)
    order = complement + [site]
    ordered_dims = [ds[i] for i in order]
    tensor = np.kron(reduced, rhos[site]).reshape(ordered_dims + ordered_dims)
    inverse = [order.index(i) for i in range(len(ds))]
    return tensor.transpose(inverse + [i + len(ds) for i in inverse]).reshape(z.shape)


def highest_order_correlation_projector(
    perturbation: np.ndarray, marginals: Sequence[np.ndarray], dims: Sequence[int]
) -> np.ndarray:
    """R_k = product_j (I-E_j), a distinct full-support component projector.

    It annihilates Z_X tensor rho_complement for every proper subset X.
    This algebraic component is not an entanglement certificate.
    """
    ds, rhos = reference(marginals, dims)
    size = math.prod(ds)
    result = matrix(perturbation, "perturbation", (size, size)).copy()
    for j in range(len(ds)):
        result -= _replacement(result, rhos, ds, j)
    return result


def k_cell_boundary_face_projector(
    perturbation: np.ndarray,
    dims: Sequence[int],
    sub_indices_list: Sequence[Sequence[int]],
    marginals: Sequence[np.ndarray] | None = None,
) -> np.ndarray:
    """I-R_k for the complete codimension-one boundary face family.

    Reference marginals are required. A partial face family is rejected.
    """
    ds = dimensions(dims)
    if marginals is None:
        raise ValueError("explicit reference marginals are required")
    faces = [frozenset(indices(face, len(ds))) for face in sub_indices_list]
    expected = {frozenset(set(range(len(ds))) - {j}) for j in range(len(ds))}
    if len(faces) != len(expected) or set(faces) != expected:
        raise ValueError("the complete codimension-one boundary is required")
    return np.asarray(perturbation) - highest_order_correlation_projector(
        perturbation, marginals, ds
    )


def verify_marginal_preservation(
    perturbation: np.ndarray,
    marginals: Sequence[np.ndarray],
    dims: Sequence[int],
    tol: float = 1e-12,
) -> bool:
    """Numerical marginal check using only the absolute tolerance."""
    tol = nonnegative(tol, "tol")
    p_z = k_cell_tangent_projector(perturbation, marginals, dims)
    return all(
        np.allclose(
            partial_trace_keep_single(p_z, dims, j),
            partial_trace_keep_single(perturbation, dims, j),
            atol=tol,
            rtol=0,
        )
        for j in range(len(dims))
    )


def embed_local_operator(
    local_op: np.ndarray, target_indices: Sequence[int], dims: Sequence[int]
) -> np.ndarray:
    """Embed an operator whose tensor factors follow target_indices order."""
    ds = dimensions(dims)
    target = indices(target_indices, len(ds))
    size = math.prod(ds[i] for i in target)
    local = matrix(local_op, "local operator", (size, size))
    rest = [i for i in range(len(ds)) if i not in target]
    order = list(target) + rest
    ordered_dims = [ds[i] for i in order]
    full = np.kron(local, np.eye(math.prod(ds[i] for i in rest))).reshape(
        ordered_dims + ordered_dims
    )
    inverse = [order.index(i) for i in range(len(ds))]
    return full.transpose(inverse + [i + len(ds) for i in inverse]).reshape(
        math.prod(ds), math.prod(ds)
    )


def verify_generalized_tangent_isolation(
    h_sub: np.ndarray,
    sub_indices: Sequence[int],
    marginals: Sequence[np.ndarray],
    dims: Sequence[int],
    tol: float = 1e-12,
) -> bool:
    """Test the actual Q commutator; multi-site proper supports can return False.

    This compatibility name no longer substitutes an untouched-site marginal
    check for tangent isolation.
    """
    tol = nonnegative(tol, "tol")
    ds, rhos = reference(marginals, dims)
    support = indices(sub_indices, len(ds))
    if len(support) >= len(ds):
        raise ValueError("sub_indices must be a proper subset")
    h = embed_local_operator(h_sub, support, ds)
    if not np.allclose(h, h.conj().T, atol=tol, rtol=0):
        raise ValueError("Hamiltonian must be Hermitian")
    rho = tensor_product_list(rhos)
    z = -1j * (h @ rho - rho @ h)
    return bool(np.linalg.norm(k_cell_normal_projector(z, rhos, ds), ord="fro") <= tol)


def verify_1local_tangent_isolation(
    h_single: np.ndarray,
    site_idx: int,
    marginals: Sequence[np.ndarray],
    dims: Sequence[int],
    tol: float = 1e-12,
) -> bool:
    """Numerical test of the valid one-site isolation theorem."""
    return verify_generalized_tangent_isolation(h_single, [site_idx], marginals, dims, tol)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/prime_triad_bridge.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/prime_triad_bridge.py`
- sha256: `9919677b38b7c23ffdff6f6ea7a9637cfc540868319cb644bbb4fd02b70ff5e2`
- words: 593

```python
"""Declared carrier metadata, aligned adapter losses, and local stop policies.

These helpers do not execute external Prime algorithms or grant authority.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

import numpy as np

from ._validation import integer, matrix, nonnegative
from .defect_bounds import schatten_1_norm


@dataclass(frozen=True)
class PrimeTriadCarrier:
    """Carrier metadata: dimension_k is degree p = len(simplex)-1."""

    carrier_id: str
    dimension_k: int
    simplex: tuple[int, ...]
    residual_norm: float
    adapter_loss: float
    witness_verified: bool
    budget_remaining: int
    boundary_map_id: str | None = None
    observation_map_id: str | None = None
    witness_receipt_id: str | None = None
    state_fingerprint: str | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.carrier_id, str) or not self.carrier_id.strip():
            raise ValueError("carrier_id must be nonempty")
        degree = integer(self.dimension_k, "dimension_k")
        if not isinstance(self.simplex, tuple) or len(self.simplex) != degree + 1:
            raise ValueError("dimension_k must equal len(simplex)-1")
        vertices = tuple(integer(v, "vertex") for v in self.simplex)
        if tuple(sorted(set(vertices))) != vertices:
            raise ValueError("simplex vertices must be distinct and increasing")
        nonnegative(self.residual_norm, "residual_norm")
        nonnegative(self.adapter_loss, "adapter_loss")
        integer(self.budget_remaining, "budget_remaining")
        if type(self.witness_verified) is not bool:
            raise ValueError("witness_verified must be a bool")
        for identifier in (
            self.boundary_map_id,
            self.observation_map_id,
            self.witness_receipt_id,
            self.state_fingerprint,
        ):
            if identifier is not None and (
                not isinstance(identifier, str) or not identifier.strip()
            ):
                raise ValueError("optional evidence identifiers must be nonempty strings")


def prime_triad_carrier_declaration(carrier: PrimeTriadCarrier) -> dict[str, Any]:
    """Report metadata completeness; identifiers do not verify map contents."""
    valid = bool(
        carrier.boundary_map_id
        and carrier.observation_map_id
        and carrier.witness_receipt_id
        and carrier.witness_verified
    )
    steps = [
        {
            "step": 1,
            "name": "CarrierDefinition",
            "simplex": carrier.simplex,
            "degree": carrier.dimension_k,
        },
        {"step": 2, "name": "BoundaryMap", "identifier": carrier.boundary_map_id},
        {"step": 3, "name": "ObservationMap", "identifier": carrier.observation_map_id},
        {"step": 4, "name": "ProductNormalProjector", "status": "REQUIRES_IMPLEMENTATION"},
        {
            "step": 5,
            "name": "Witness",
            "identifier": carrier.witness_receipt_id,
            "reported_verified": carrier.witness_verified,
        },
        {"step": 6, "name": "Route", "authority_effect": "None"},
        {"step": 7, "name": "Completion", "status": "METADATA_ONLY"},
    ]
    return {
        "carrier_id": carrier.carrier_id,
        "dimension_k": carrier.dimension_k,
        "declaration_valid": valid,
        "declaration_steps": steps,
        "validation_scope": "metadata completeness; evidence contents not replayed",
        "authority_effect": "None",
    }


def adapter_loss_ledger(
    k_defect: np.ndarray, lifted_boundary_defects: Sequence[np.ndarray]
) -> float:
    """||Z - sum_f E_f Z_f||_1 with supplied common-space lifts.

    A difference of scalar norms is only a lower bound and is not accepted
    as an adapter-loss certificate.
    """
    z = matrix(k_defect, "ambient defect")
    total = np.zeros_like(z)
    for lifted in lifted_boundary_defects:
        total += matrix(lifted, "lifted boundary defect", z.shape)
    return schatten_1_norm(z - total)


def can_continue_predicate(
    carrier: PrimeTriadCarrier,
    max_complex_dim: int,
    stagnation_tol: float = 1e-6,
    history_residuals: list[float] | None = None,
    history_states: Sequence[str] | None = None,
) -> tuple[bool, str]:
    """Apply local stop policies; passing does not establish a higher theorem.

    Equal scalar residuals do not establish repeated carrier states.
    history_states must contain fingerprints of complete declared states
    preceding the current one; carrier.state_fingerprint identifies the current state. The caller supplies that identity evidence.
    """
    cap = integer(max_complex_dim, "max_complex_dim")
    tol = nonnegative(stagnation_tol, "stagnation_tol")
    if history_residuals is not None:
        for value in history_residuals:
            nonnegative(value, "history residual")
    if history_states is not None and any(
        not isinstance(s, str) or not s.strip() for s in history_states
    ):
        raise ValueError("state fingerprints must be nonempty strings")
    if carrier.residual_norm == 0:
        return (
            False,
            "HALT_ZERO_RESIDUAL: first-order speed is zero; future exactness is not established",
        )
    if carrier.dimension_k >= cap:
        return False, "HALT_DIMENSION_CAP: no higher simplicial degree in the declared carrier"
    if carrier.adapter_loss < tol:
        return False, "HALT_STAGNATION: declared adapter loss is below the policy threshold"
    if carrier.budget_remaining == 0:
        return False, "HALT_BUDGET_DEPLETION: declared budget exhausted"
    if (
        history_states is not None
        and carrier.state_fingerprint is not None
        and carrier.state_fingerprint in history_states
    ):
        return False, "HALT_OSCILLATION: supplied full-state fingerprint repeats"
    if not carrier.witness_verified:
        return False, "HALT_UNVERIFIED_PROMOTION: no reported witness verification"
    if not prime_triad_carrier_declaration(carrier)["declaration_valid"]:
        return False, "HALT_MISSING_DECLARATION: evidence identifiers are incomplete"
    return True, "CONTINUE_ASCENT: local policy permits a next check; no authority is granted"

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/simplicial_complex.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/simplicial_complex.py`
- sha256: `161dc0d0a69e627be7344aab9f518435c7396c8a52fad55c01ae39bb325fc556`
- words: 437

```python
"""Finite scalar simplicial cochains with constant coefficients."""

from __future__ import annotations

from typing import Sequence

import numpy as np

from ._validation import integer, nonnegative


class SimplicialComplex:
    """Finite abstract complex; increasing tuples declare orientations."""

    def __init__(self, simplices: Sequence[tuple[int, ...]]) -> None:
        closure: set[tuple[int, ...]] = set()

        def add_faces(simplex: tuple[int, ...]) -> None:
            if simplex in closure:
                return
            closure.add(simplex)
            if len(simplex) > 1:
                for i in range(len(simplex)):
                    add_faces(simplex[:i] + simplex[i + 1 :])

        for raw in simplices:
            if not raw:
                raise ValueError("empty simplices are not supported; use [] for the empty complex")
            vertices = tuple(integer(v, "vertex") for v in raw)
            if len(set(vertices)) != len(vertices):
                raise ValueError("simplex vertices must be distinct")
            add_faces(tuple(sorted(vertices)))
        self.simplices_by_dim: dict[int, list[tuple[int, ...]]] = {}
        max_dim = max((len(s) - 1 for s in closure), default=-1)
        for degree in range(max_dim + 1):
            self.simplices_by_dim[degree] = sorted(s for s in closure if len(s) == degree + 1)

    @property
    def max_dimension(self) -> int:
        return max(self.simplices_by_dim, default=-1)

    def get_simplices(self, dim: int) -> list[tuple[int, ...]]:
        return list(self.simplices_by_dim.get(integer(dim, "dim"), []))

    def num_simplices(self, dim: int) -> int:
        return len(self.get_simplices(dim))


def simplicial_boundary_matrix(complex_: SimplicialComplex, dim: int) -> np.ndarray:
    """Integer oriented incidence: partial_p: C_p -> C_(p-1)."""
    degree = integer(dim, "dim")
    if degree == 0:
        return np.zeros((0, complex_.num_simplices(0)), dtype=int)
    columns = complex_.get_simplices(degree)
    rows = complex_.get_simplices(degree - 1)
    index = {s: i for i, s in enumerate(rows)}
    result = np.zeros((len(rows), len(columns)), dtype=int)
    for col, simplex in enumerate(columns):
        for i in range(len(simplex)):
            result[index[simplex[:i] + simplex[i + 1 :]], col] = (-1) ** i
    return result


def simplicial_coboundary_matrix(complex_: SimplicialComplex, dim: int) -> np.ndarray:
    """d_p = partial_(p+1)^T for Euclidean scalar coefficients."""
    return simplicial_boundary_matrix(complex_, integer(dim, "dim") + 1).T


def simplicial_laplacian(complex_: SimplicialComplex, dim: int) -> np.ndarray:
    """Delta_p = partial_p^T partial_p + partial_(p+1) partial_(p+1)^T."""
    degree = integer(dim, "dim")
    down = simplicial_boundary_matrix(complex_, degree)
    up = simplicial_boundary_matrix(complex_, degree + 1)
    return down.T @ down + up @ up.T


def hodge_decomposition(
    cochain: np.ndarray,
    complex_: SimplicialComplex,
    dim: int,
    tol: float = 1e-10,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Numerical orthogonal components (exact, coexact, harmonic).

    Components are unique; potentials need not be. tol is the relative SVD
    cutoff for the image projections, not a physical entanglement threshold.
    Complex scalar coefficients are supported.
    """
    degree = integer(dim, "dim")
    tol = nonnegative(tol, "tol")
    if not 0 < tol < 1:
        raise ValueError("tol must lie strictly between 0 and 1")
    omega = np.asarray(cochain, dtype=complex)
    count = complex_.num_simplices(degree)
    if omega.shape != (count,) or not np.isfinite(omega).all():
        raise ValueError("cochain must be a finite vector matching the declared degree")

    def image_projection(a: np.ndarray) -> np.ndarray:
        if not a.shape[0] or not a.shape[1]:
            return np.zeros_like(omega)
        potential = np.linalg.lstsq(a, omega, rcond=tol)[0]
        return a @ potential

    exact = image_projection(simplicial_boundary_matrix(complex_, degree).T)
    coexact = image_projection(simplicial_boundary_matrix(complex_, degree + 1))
    return exact, coexact, omega - exact - coexact

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/_validation.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/_validation.py`
- sha256: `161a300c187f6dd39a052f4c992e33a91ea1a27c57437cb3962da85b323fbca5`
- words: 327

```python
"""Finite input contracts for the numerical examples."""

from __future__ import annotations

import math
from numbers import Integral, Real
from typing import Sequence

import numpy as np


def nonnegative(value: float, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, Real):
        raise ValueError(f"{name} must be a finite nonnegative real")
    result = float(value)
    if not math.isfinite(result) or result < 0:
        raise ValueError(f"{name} must be a finite nonnegative real")
    return result


def integer(value: int, name: str, minimum: int = 0) -> int:
    if isinstance(value, bool) or not isinstance(value, Integral) or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return int(value)


def dimensions(dims: Sequence[int]) -> tuple[int, ...]:
    result = tuple(integer(d, "subsystem dimension", 1) for d in dims)
    if not result:
        raise ValueError("dims must be nonempty")
    return result


def indices(keep: Sequence[int], count: int) -> tuple[int, ...]:
    result = tuple(integer(i, "subsystem index") for i in keep)
    if len(set(result)) != len(result) or any(i >= count for i in result):
        raise ValueError("subsystem indices must be unique and in range")
    return result


def matrix(value: np.ndarray, name: str, shape: tuple[int, int] | None = None) -> np.ndarray:
    try:
        result = np.asarray(value, dtype=complex)
    except (TypeError, ValueError) as error:
        raise ValueError(f"{name} must be a finite matrix") from error
    if result.ndim != 2 or min(result.shape) == 0 or not np.isfinite(result).all():
        raise ValueError(f"{name} must be a finite nonempty matrix")
    if shape is not None and result.shape != shape:
        raise ValueError(f"{name} shape {result.shape} != {shape}")
    return result


def density(value: np.ndarray, dim: int, tol: float = 1e-10) -> np.ndarray:
    result = matrix(value, "density matrix", (dim, dim))
    if not np.allclose(result, result.conj().T, atol=tol, rtol=0):
        raise ValueError("density matrix must be Hermitian")
    if abs(np.trace(result) - 1) > tol:
        raise ValueError("density matrix must have unit trace")
    if np.linalg.eigvalsh(result).min() < -tol:
        raise ValueError("density matrix must be positive semidefinite")
    return result


def reference(
    marginals: Sequence[np.ndarray], dims: Sequence[int]
) -> tuple[tuple[int, ...], list[np.ndarray]]:
    ds = dimensions(dims)
    if len(marginals) != len(ds):
        raise ValueError("number of marginals must match dims")
    return ds, [density(rho, d) for rho, d in zip(marginals, ds, strict=True)]

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/coda_higher_cell/__init__.py`
- sha256: `374baa62e55e7519d20a45ab5acd54a28b174c3eade2e1f658ef155636c42d34`
- words: 116

```python
"""coda_higher_cell: Finite product retractions, scalar cochains, and numerical examples.

AuthorityEffect: None.
"""

from .bicomplex_ddc import (
    DoubleBicomplex,
    bicomplex_curvature_tensor,
    ddc_trace_sequence_evaluation,
    semigroup_defect_tensor,
)
from .cochain_holonomy_bridge import (
    DefectVelocityResult,
    DiscreteContinuumMembrane,
    HolonomyAccumulationReport,
    QuotientStickinessResult,
    build_3simplex_cell_complex,
    compute_boundary_face_holonomies,
    compute_quotient_stickiness_lp,
    evaluate_cochain_holonomy_bridge,
    evaluate_discrete_continuum_membrane,
    evaluate_hamiltonian_defect_velocity,
    map_edge_interactions_to_cochain,
)
from .defect_bounds import (
    duhamel_observable_certificate,
    evaluate_k_party_trace_defect,
    schatten1_dual_witness,
    short_time_k_party_defect_lower_bound,
)
from .k_cell_retraction import (
    highest_order_correlation_projector,
    k_cell_normal_projector,
    k_cell_product_retraction,
    k_cell_tangent_projector,
    partial_trace_k,
    verify_generalized_tangent_isolation,
    verify_marginal_preservation,
)
from .prime_triad_bridge import (
    PrimeTriadCarrier,
    adapter_loss_ledger,
    can_continue_predicate,
    prime_triad_carrier_declaration,
)
from .simplicial_complex import (
    SimplicialComplex,
    hodge_decomposition,
    simplicial_boundary_matrix,
    simplicial_coboundary_matrix,
    simplicial_laplacian,
)

__all__ = [
    "highest_order_correlation_projector",
    "k_cell_tangent_projector",
    "k_cell_normal_projector",
    "k_cell_product_retraction",
    "partial_trace_k",
    "verify_marginal_preservation",
    "verify_generalized_tangent_isolation",
    "SimplicialComplex",
    "simplicial_boundary_matrix",
    "simplicial_coboundary_matrix",
    "simplicial_laplacian",
    "hodge_decomposition",
    "evaluate_k_party_trace_defect",
    "short_time_k_party_defect_lower_bound",
    "schatten1_dual_witness",
    "duhamel_observable_certificate",
    "DoubleBicomplex",
    "bicomplex_curvature_tensor",
    "semigroup_defect_tensor",
    "ddc_trace_sequence_evaluation",
    "PrimeTriadCarrier",
    "prime_triad_carrier_declaration",
    "adapter_loss_ledger",
    "can_continue_predicate",
    "DefectVelocityResult",
    "QuotientStickinessResult",
    "HolonomyAccumulationReport",
    "DiscreteContinuumMembrane",
    "evaluate_hamiltonian_defect_velocity",
    "build_3simplex_cell_complex",
    "map_edge_interactions_to_cochain",
    "compute_boundary_face_holonomies",
    "compute_quotient_stickiness_lp",
    "evaluate_cochain_holonomy_bridge",
    "evaluate_discrete_continuum_membrane",
]


```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_bicomplex_and_prime_triad.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_bicomplex_and_prime_triad.py`
- sha256: `2ba9a9193b54bb91d365e38bc2a7cd90187f8ce20b92941f814bf89d3a2a61fd`
- words: 454

```python
"""Typed square signs, truthful schemas, and local policy failures."""

from dataclasses import replace

import numpy as np
import pytest
from coda_higher_cell.bicomplex_ddc import (
    DoubleBicomplex,
    bicomplex_curvature_tensor,
    ddc_trace_sequence_evaluation,
    semigroup_defect_tensor,
)
from coda_higher_cell.prime_triad_bridge import (
    PrimeTriadCarrier,
    adapter_loss_ledger,
    can_continue_predicate,
    prime_triad_carrier_declaration,
)
from coda_higher_cell.simplicial_complex import SimplicialComplex


def carrier(**updates):
    return replace(
        PrimeTriadCarrier(
            "cell",
            2,
            (0, 1, 2),
            0.5,
            0.05,
            True,
            50,
            "boundary:triangle",
            "observation:fixed-B",
            "witness:example",
            "state:current",
        ),
        **updates,
    )


def test_commuting_double_complex_is_nilpotent():
    double = DoubleBicomplex(SimplicialComplex([(0, 1, 2)]), num_memory_grades=4)
    for p in range(3):
        for q in range(2):
            assert np.array_equal(
                double.vertical_differential(p, q + 1) @ double.vertical_differential(p, q),
                np.zeros((double.complex.num_simplices(p),) * 2),
            )
        h = double.horizontal_coboundary(p)
        c = bicomplex_curvature_tensor(
            h, h, double.vertical_differential(p, 0), double.vertical_differential(p + 1, 0)
        )
        assert np.allclose(c, 0)


def test_noncommuting_square_and_totalized_sign():
    h, v0, v1 = np.array([[1.0, -1.0]]), np.eye(2), np.array([[2.0]])
    c = bicomplex_curvature_tensor(h, h, v0, v1)
    assert np.array_equal(c, -h)
    # Block order: (0,0), (1,0), (0,1), (1,1), sizes 2,1,2,1.
    total = np.zeros((6, 6))
    total[2:3, 0:2] = h
    total[3:5, 0:2] = v0
    total[5:6, 2:3] = -v1  # (-1)^p on p=1
    total[5:6, 3:5] = h
    assert np.array_equal((total @ total)[5:6, 0:2], c)
    # Starting at odd horizontal degree reverses the mixed block.
    total[3:5, 0:2] = -v0
    total[5:6, 2:3] = v1
    assert np.array_equal((total @ total)[5:6, 0:2], -c)


def test_semigroup_coefficient_checks_tangency_and_inputs():
    p = np.array([[1.0, 1.0], [0.0, 0.0]])  # genuinely oblique
    a = np.array([[0.0, 1.0], [1.0, 0.0]])
    n = np.array([-1.0, 1.0])
    result, flag = semigroup_defect_tensor(p, a, n, np.zeros(2))
    assert flag and np.array_equal(result, p @ a @ n)
    _, flag = semigroup_defect_tensor(p, a, n, np.array([0.0, 1.0]))
    assert not flag
    with pytest.raises(ValueError):
        semigroup_defect_tensor(p, a, np.ones(2), np.zeros(2))
    with pytest.raises(ValueError):
        semigroup_defect_tensor(2 * np.eye(2), a, n, np.zeros(2))


def test_ddc_schema_never_claims_a_verified_receipt():
    receipt = ddc_trace_sequence_evaluation("triangle", 1.5)
    assert receipt["trace_sequence"] == ["E", "R", "C", "Lambda", "D", "M", "T"]
    assert receipt["schema_complete"] and not receipt["receipt_verified"]
    assert all(row["status"] == "NOT_EVALUATED" for row in receipt["trace_log"])
    limited = ddc_trace_sequence_evaluation("triangle", 1.5, budget=3)
    assert limited["budget_used"] == 3 and not limited["schema_complete"]


def test_carrier_declaration_requires_evidence_identifiers():
    assert prime_triad_carrier_declaration(carrier())["declaration_valid"]
    missing = carrier(observation_map_id=None)
    assert not prime_triad_carrier_declaration(missing)["declaration_valid"]
    assert "HALT_MISSING_DECLARATION" in can_continue_predicate(missing, 4)[1]


def test_adapter_loss_requires_aligned_operators():
    z = np.diag([1, -1])
    assert adapter_loss_ledger(z, [-z]) == pytest.approx(4)
    assert adapter_loss_ledger(z, [z]) == 0
    assert adapter_loss_ledger(z, []) == pytest.approx(2)
    with pytest.raises(ValueError):
        adapter_loss_ledger(z, [np.eye(3)])
    with pytest.raises(ValueError):
        adapter_loss_ledger(1.5, [0.9])


@pytest.mark.parametrize(
    "updates,reason",
    [
        ({"residual_norm": 0}, "HALT_ZERO_RESIDUAL"),
        ({"dimension_k": 4, "simplex": (0, 1, 2, 3, 4)}, "HALT_DIMENSION_CAP"),
        ({"adapter_loss": 1e-8}, "HALT_STAGNATION"),
        ({"budget_remaining": 0}, "HALT_BUDGET_DEPLETION"),
        ({"witness_verified": False}, "HALT_UNVERIFIED_PROMOTION"),
    ],
)
def test_prime_stop_policies(updates, reason):
    allowed, message = can_continue_predicate(carrier(**updates), 4)
    assert not allowed and reason in message


def test_cycle_requires_declared_complete_state_identity():
    c = carrier()
    assert can_continue_predicate(c, 4, history_residuals=[0.5] * 4)[0]
    assert not can_continue_predicate(c, 4, history_states=["state:current"])[0]
    assert can_continue_predicate(c, 4, history_states=["cell"])[0]
    assert can_continue_predicate(carrier(state_fingerprint=None), 4, history_states=["cell"])[0]


@pytest.mark.parametrize(
    "updates",
    [
        {"dimension_k": 3},
        {"simplex": (0, 0, 2)},
        {"residual_norm": np.nan},
        {"adapter_loss": -1},
        {"budget_remaining": -1},
        {"witness_verified": "yes"},
        {"observation_map_id": ""},
        {"carrier_id": ""},
    ],
)
def test_invalid_carriers(updates):
    with pytest.raises(ValueError):
        carrier(**updates)


def test_invalid_square_and_schema_inputs():
    with pytest.raises(ValueError):
        bicomplex_curvature_tensor(np.ones((1, 2)), np.ones((2, 3)), np.eye(2), np.eye(1))
    with pytest.raises(ValueError):
        ddc_trace_sequence_evaluation("triangle", np.nan)
    with pytest.raises(ValueError):
        ddc_trace_sequence_evaluation("triangle", 1, -1)
    with pytest.raises(ValueError):
        DoubleBicomplex(SimplicialComplex([]), 0)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py`
- sha256: `dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879`
- words: 182

```python
"""Regression checks for written-only, numerical and abstract formal evidence."""

import copy
import importlib.util
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("po034_verifier", ROOT / "verify_deposit.py")
verifier = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verifier
spec.loader.exec_module(verifier)


@pytest.fixture
def ledger():
    return yaml.safe_load((ROOT / "claim_ledger.yaml").read_text(encoding="utf-8"))


def check(ledger):
    return verifier.check_evidence(
        ledger, (ROOT / "claim_ledger.md").read_text(encoding="utf-8")
    )


def test_expanded_ledger_keeps_evidence_counts_separate(ledger):
    assert check(ledger) == {
        "claims": 14, "written_only": 7, "numerical_examples": 7,
        "conditional_lean_targets": 7,
    }


def test_written_only_records_do_not_import_modules(ledger, monkeypatch):
    original = verifier.importlib.import_module

    def import_numerical(name):
        assert name != "none"
        return original(name)

    monkeypatch.setattr(verifier.importlib, "import_module", import_numerical)
    assert check(ledger)["written_only"] == 7


@pytest.mark.parametrize("change", ["assumptions", "proof_heading", "proof_path", "execution", "tests"])
def test_written_claims_require_real_proof_locations_and_honest_status(ledger, change):
    claim = ledger["claims"][3]
    if change == "assumptions":
        claim["written_evidence"]["assumptions"] = ""
    elif change == "proof_heading":
        claim["written_evidence"]["proof_location"]["heading"] = "### Lemma 4.3a (Missing)"
    elif change == "proof_path":
        claim["written_evidence"]["proof_location"]["path"] = "../outside.md"
    elif change == "execution":
        claim["written_evidence"]["execution_status"] = "passed"
    else:
        claim["code_evidence"]["tests"] = []
    with pytest.raises(ValueError):
        check(ledger)


def test_unmechanized_scope_cannot_advertise_theorems(ledger):
    formal = ledger["claims"][3]["lean4_evidence"]
    formal.update(module="HigherCell.Theorem41_Idempotence", theorems=["invented"])
    with pytest.raises(ValueError, match="unmechanized"):
        check(ledger)


def test_missing_claim_or_conditional_target_fails(ledger):
    missing_claim = copy.deepcopy(ledger)
    del missing_claim["claims"][3]
    with pytest.raises(ValueError, match="claim IDs"):
        check(missing_claim)
    ledger["claims"][0]["lean4_evidence"]["theorems"].pop()
    with pytest.raises(ValueError, match="census inventory"):
        check(ledger)


def test_numerical_mapping_requires_existing_regression(ledger):
    ledger["claims"][0]["code_evidence"]["tests"] = [
        "code/tests/test_k_cell_retraction.py::nonexistent_test"
    ]
    with pytest.raises(ValueError, match="missing regression"):
        check(ledger)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_defect_bounds.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_defect_bounds.py`
- sha256: `11ca21e6adfa34cc89a8b5214b70ceb7fb598bd2de5fae4b9920212ef829b1e2`
- words: 401

```python
"""Bounds compared with actual trajectories and witness counterexamples."""

import numpy as np
import pytest
from coda_higher_cell.defect_bounds import (
    duhamel_observable_certificate,
    evaluate_k_party_trace_defect,
    operator_norm,
    schatten1_dual_witness,
    schatten_1_norm,
    short_time_k_party_defect_lower_bound,
)
from coda_higher_cell.k_cell_retraction import k_cell_normal_projector


@pytest.mark.parametrize("t", [0, 0.001, 0.005, 1 / 54, 0.05, 0.2])
def test_short_time_bound_against_analytic_ghz_state(t):
    psi = np.zeros(8, dtype=complex)
    psi[0], psi[7] = np.cos(t), -1j * np.sin(t)
    state = np.outer(psi, psi.conj())
    bound, threshold, in_window = short_time_k_party_defect_lower_bound(2, 3, 1, t)
    assert threshold == pytest.approx(1 / 54)
    assert in_window == (t <= threshold)
    assert evaluate_k_party_trace_defect(state, [2] * 3) + 1e-12 >= bound


def test_zero_initial_speed_does_not_imply_future_factorization():
    x, z = np.array([[0, 1], [1, 0]]), np.diag([1, -1])
    h = np.kron(x, np.eye(2)) + np.kron(z, x)
    rho0 = np.diag([1.0, 0.0])
    rho = np.kron(rho0, rho0)
    velocity = -1j * (h @ rho - rho @ h)
    assert np.allclose(k_cell_normal_projector(velocity, [rho0] * 2, [2] * 2), 0)
    t = 0.1
    psi = np.array(
        [
            np.cos(np.sqrt(2) * t),
            -1j * np.sin(np.sqrt(2) * t) / np.sqrt(2),
            -1j * np.sin(np.sqrt(2) * t) / np.sqrt(2),
            0,
        ]
    )
    assert evaluate_k_party_trace_defect(np.outer(psi, psi.conj()), [2, 2]) > 0.01


def test_classical_separable_state_has_defect_one():
    assert evaluate_k_party_trace_defect(np.diag([0.5, 0, 0, 0.5]), [2, 2]) == pytest.approx(1)


def test_polar_witness_does_not_annihilate_tangents():
    rhos = [np.diag([0.75, 0.25]), np.diag([1 / 3, 2 / 3])]
    n = np.diag([1, -1, -1, 1])
    assert np.allclose(k_cell_normal_projector(n, rhos, [2, 2]), n)
    w, norm, error = schatten1_dual_witness(n)
    assert norm == pytest.approx(1)
    assert error < 1e-12
    tangent = np.kron(np.diag([1, -1]), rhos[1])
    assert np.vdot(w, tangent) == pytest.approx(-2 / 3)


@pytest.mark.parametrize("shape", [(4, 4), (3, 2), (2, 3)])
def test_complex_polar_alignment(shape):
    rng = np.random.default_rng(21)
    n = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    w, norm, err = schatten1_dual_witness(n)
    assert norm <= 1 + 1e-12
    assert err < 1e-12
    assert np.vdot(w, n) == pytest.approx(schatten_1_norm(n))


def test_zero_and_thresholded_witness():
    w, norm, error = schatten1_dual_witness(np.zeros((2, 2)))
    assert np.array_equal(w, np.zeros((2, 2))) and norm == 0 and error == 0
    _, _, error = schatten1_dual_witness(np.diag([1, 1e-8]), tol=1e-7)
    assert error == pytest.approx(1e-8)


def test_duhamel_calculation():
    assert duhamel_observable_certificate(np.diag([2, -2]), 0.05) == pytest.approx(0.1)


@pytest.mark.parametrize(
    "args",
    [
        (np.nan, 3, 1, 0),
        (2, 3, np.inf, 0),
        (2, 3, 1, -1),
        (-2, 3, 1, 0),
        (2, 1, 1, 0),
        (2, 2.5, 1, 0),
        (2, 3, 0, 0),
    ],
)
def test_invalid_bound_inputs(args):
    with pytest.raises(ValueError):
        short_time_k_party_defect_lower_bound(*args)


def test_degenerate_bound_inputs():
    assert short_time_k_party_defect_lower_bound(0, 3, 0, 1) == (0, 0, False)
    value, threshold, flag = short_time_k_party_defect_lower_bound(0, 3, 1, 0)
    assert value == 0 and threshold == 0 and not flag
    with pytest.raises(ValueError):
        duhamel_observable_certificate(np.eye(2), -0.1)


@pytest.mark.parametrize("operator", [np.full((2, 2), np.nan), np.array([]), np.ones(2)])
def test_invalid_norm_inputs(operator):
    with pytest.raises(ValueError):
        operator_norm(operator)


@pytest.mark.parametrize("g,t", [(1e300, 1), (1e-300, 1), (1, 1e300)])
def test_unrepresentable_bound_inputs(g, t):
    with pytest.raises(ValueError):
        short_time_k_party_defect_lower_bound(2, 3, g, t)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_holonomy_defect_bridge.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_holonomy_defect_bridge.py`
- sha256: `5890d72339917f2610f51d7f0cd9babf7db766032904bc55890173e273cd4b3c`
- words: 880

```python
"""Tests for the Cochain Holonomy Bridge linking PO-034 to PO-035 and Cycles 005-007.

AuthorityEffect: None.
"""

from __future__ import annotations

import math

import numpy as np
import pytest

from coda_higher_cell.cochain_holonomy_bridge import (
    build_3simplex_cell_complex,
    compute_boundary_face_holonomies,
    compute_quotient_stickiness_lp,
    evaluate_cochain_holonomy_bridge,
    evaluate_discrete_continuum_membrane,
    evaluate_hamiltonian_defect_velocity,
    map_edge_interactions_to_cochain,
)
from coda_higher_cell.k_cell_retraction import embed_local_operator
from coda_higher_cell.simplicial_complex import simplicial_coboundary_matrix

X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z_OP = np.array([[1, 0], [0, -1]], dtype=complex)
RHO0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
RHO_PLUS = np.array([[0.5, 0.5], [0.5, 0.5]], dtype=complex)


def test_single_site_hamiltonian_has_zero_defect_velocity():
    """Single-site Hamiltonians generate purely tangent perturbations with zero defect speed."""
    dims = [2, 2, 2, 2]
    rhos = [RHO0, RHO_PLUS, RHO0, RHO_PLUS]

    # Sum of 1-local operators
    h_single = sum(
        embed_local_operator(op, [site], dims)
        for site, op in enumerate([X, Y, Z_OP, X])
    )

    res = evaluate_hamiltonian_defect_velocity(h_single, rhos, dims)

    assert res.defect_velocity_nu == pytest.approx(0.0, abs=1e-10)
    assert res.normal_norm == pytest.approx(0.0, abs=1e-10)
    assert res.tangent_norm > 0.0
    assert res.marginal_preservation_passed is True
    assert res.normal_annihilation_passed is True
    for trace_val in res.single_site_marginal_traces_normal:
        assert trace_val == pytest.approx(0.0, abs=1e-10)


def test_two_site_interaction_defect_and_marginal_annihilation():
    """2-site entangling interaction generates nu > 0 while single-site marginals vanish.

    This directly demonstrates Cycle 007's no-signalling core: local single-site
    measurements cannot detect the instantaneous entangling defect velocity.
    """
    dims = [2, 2, 2, 2]
    rhos = [RHO0] * 4

    # 2-site interaction on sites (1, 2)
    h_local = np.kron(X, X)
    h12 = embed_local_operator(h_local, [1, 2], dims)

    res = evaluate_hamiltonian_defect_velocity(h12, rhos, dims)

    # Entangling velocity is strictly positive
    assert res.defect_velocity_nu == pytest.approx(2.0, abs=1e-10)
    assert res.normal_norm == pytest.approx(2.0, abs=1e-10)
    assert res.tangent_norm == pytest.approx(0.0, abs=1e-10)

    # All single-site marginals of Q(Z) vanish identically
    assert res.marginal_preservation_passed is True
    assert res.normal_annihilation_passed is True
    for trace_val in res.single_site_marginal_traces_normal:
        assert trace_val == pytest.approx(0.0, abs=1e-10)


def test_3simplex_cochain_mapping_and_face_holonomies():
    """Simplicial 3-simplex cell maps 2-site interaction bonds to boundary face holonomies."""
    k_cell = build_3simplex_cell_complex()

    assert k_cell.num_simplices(0) == 4
    assert k_cell.num_simplices(1) == 6
    assert k_cell.num_simplices(2) == 4
    assert k_cell.num_simplices(3) == 1

    # Isolated bond on edge (1, 2)
    couplings = {(1, 2): 1.5}
    delta = map_edge_interactions_to_cochain(k_cell, couplings)

    assert delta.shape == (6,)
    # Edge (1, 2) is at index 3 in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    assert delta[3] == 1.5

    # Compute boundary face holonomies Gamma_2 = d^1 delta
    gamma2 = compute_boundary_face_holonomies(k_cell, delta)
    assert gamma2.shape == (4,)

    # Faces are: 0: (0, 1, 2), 1: (0, 1, 3), 2: (0, 2, 3), 3: (1, 2, 3)
    # Edge (1, 2) is incident to face 0 and face 3, but not face 1 or face 2
    assert abs(gamma2[0]) > 0.0
    assert abs(gamma2[3]) > 0.0
    assert gamma2[1] == pytest.approx(0.0, abs=1e-14)
    assert gamma2[2] == pytest.approx(0.0, abs=1e-14)

    # Check Bianchi identity d^1 @ d^0 == 0
    d0 = simplicial_coboundary_matrix(k_cell, 0)
    d1 = simplicial_coboundary_matrix(k_cell, 1)
    assert np.allclose(d1 @ d0, 0.0, atol=1e-14)


def test_gauge_invariance_and_quotient_stickiness():
    """Pure gauge 0-cochains produce zero face holonomy; loops produce irreducible stickiness."""
    k_cell = build_3simplex_cell_complex()
    d0 = simplicial_coboundary_matrix(k_cell, 0)
    d1 = simplicial_coboundary_matrix(k_cell, 1)

    # Pure gauge configuration: delta = d^0 alpha (local site rotations)
    alpha = np.array([0.2, -0.4, 0.1, 0.3], dtype=np.float64)
    pure_gauge_delta = d0 @ alpha

    stickiness_gauge = compute_quotient_stickiness_lp(d0, pure_gauge_delta, d1)
    assert stickiness_gauge.is_pure_gauge is True
    assert stickiness_gauge.quotient_residual == pytest.approx(0.0, abs=1e-10)
    assert stickiness_gauge.curvature_residual == pytest.approx(0.0, abs=1e-10)
    assert stickiness_gauge.status == "AUTHORIZED"

    # Non-gauge configuration: closed loop with non-zero circulation on triangle (0, 1, 2)
    # Edges: (0, 1) -> +1.0, (1, 2) -> +1.0, (0, 2) -> -1.0 gives circulation = 3.0
    loop_couplings = {(0, 1): 1.0, (1, 2): 1.0, (0, 2): -1.0}
    loop_delta = map_edge_interactions_to_cochain(k_cell, loop_couplings)

    stickiness_loop = compute_quotient_stickiness_lp(d0, loop_delta, d1)
    assert stickiness_loop.is_pure_gauge is False
    assert stickiness_loop.quotient_residual > 0.0
    assert stickiness_loop.curvature_residual > 0.0
    assert stickiness_loop.status == "REFUSAL"


def test_defect_speed_to_holonomy_rate_bound():
    """Defect velocity nu bounds face circulation accumulation."""
    k_cell = build_3simplex_cell_complex()
    dims = [2, 2, 2, 2]
    rhos = [RHO0] * 4

    h_local = np.kron(X, X)
    edge_hams = {
        (0, 1): 0.5 * h_local,
        (1, 2): 0.8 * h_local,
        (0, 2): 0.3 * h_local,
    }

    report = evaluate_cochain_holonomy_bridge(k_cell, edge_hams, rhos, dims)

    assert report.defect_velocity_total > 0.0
    assert report.max_face_holonomy_rate > 0.0
    assert len(report.edge_cochain) == 6
    assert len(report.face_holonomies) == 4
    assert report.terminal_status in {"AUTHORIZED", "OBSTRUCTED", "REFUSAL"}

    # Individual bond defects bound the face circulation
    faces = k_cell.get_simplices(2)
    edges = k_cell.get_simplices(1)
    edge_idx = {e: i for i, e in enumerate(edges)}

    for f_idx, face in enumerate(faces):
        u, v, w = face
        face_edges = [(u, v), (v, w), (u, w)]
        sum_bond_speeds = sum(abs(report.edge_cochain[edge_idx[e]]) for e in face_edges)
        face_holonomy = abs(report.face_holonomies[f_idx])
        assert face_holonomy <= sum_bond_speeds + 1e-10


def test_discrete_continuum_membrane_firewall():
    """Cycle 006 torsion exclusion firewall rejects continuum identification without membrane."""
    # Without declared membrane contract: REFUSAL
    refused = evaluate_discrete_continuum_membrane(p=1, q=4, require_membrane_contract=True)
    assert refused.membrane_authorized is False
    assert refused.status == "REFUSAL"
    assert "CONTINUUM_MEMBRANE_REQUIRED" in (refused.refusal_reason or "")
    assert "2*pi*Z" in (refused.refusal_reason or "")

    # With declared Level-Q membrane contract: AUTHORIZED
    authorized = evaluate_discrete_continuum_membrane(
        p=1,
        q=4,
        require_membrane_contract=True,
        custom_membrane={"contract": "Level-Q-Membrane-v1", "carrier": "Q/Z"},
    )
    assert authorized.membrane_authorized is True
    assert authorized.status == "AUTHORIZED"
    assert authorized.continuous_phase_angle == pytest.approx(math.pi / 2.0)
    assert authorized.refusal_reason is None


def test_input_guards_fail_closed():
    """Bridge functions fail closed on malformed or non-Hermitian inputs."""
    dims = [2, 2, 2, 2]
    rhos = [RHO0] * 4

    # Non-Hermitian operator on 2 sites (shape 4x4)
    non_hermitian = np.kron(X, np.array([[1, 2], [3, 4]], dtype=complex))
    h_bad = embed_local_operator(non_hermitian, [0, 1], dims)

    with pytest.raises(ValueError, match="Hamiltonian must be Hermitian"):
        evaluate_hamiltonian_defect_velocity(h_bad, rhos, dims)

    # Missing edge in simplicial complex
    k_cell = build_3simplex_cell_complex()
    with pytest.raises(ValueError, match="not found in simplicial complex"):
        map_edge_interactions_to_cochain(k_cell, {(0, 99): 1.0})

    # Non-positive denominator
    with pytest.raises(ValueError, match="q must be an integer >= 1"):
        evaluate_discrete_continuum_membrane(p=1, q=0)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_k_cell_retraction.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_k_cell_retraction.py`
- sha256: `5b433c7fbc58ca2337d0369d22eda43418657160fddbeb64ca475d2a9ed29ed9`
- words: 564

```python
"""Projector regressions, support counterexamples, and tensor ordering."""

import numpy as np
import pytest
from coda_higher_cell.k_cell_retraction import (
    embed_local_operator,
    highest_order_correlation_projector,
    k_cell_boundary_face_projector,
    k_cell_normal_projector,
    k_cell_product_retraction,
    k_cell_tangent_projector,
    partial_trace_keep_single,
    partial_trace_keep_subset,
    tensor_product_list,
    verify_generalized_tangent_isolation,
    verify_marginal_preservation,
)

X = np.array([[0, 1], [1, 0]], dtype=complex)
RHO0 = np.diag([1.0, 0.0])


def random_density(d, rng):
    a = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    rho = a @ a.conj().T
    return rho / np.trace(rho)


@pytest.mark.parametrize("dims", [[2, 2], [2, 3, 2], [2, 2, 2, 2]])
def test_tangent_projector_idempotence_and_marginals(dims):
    rng = np.random.default_rng(11)
    rhos = [random_density(d, rng) for d in dims]
    size = int(np.prod(dims))
    a = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    z = a + a.conj().T
    z -= np.trace(z) * np.eye(size) / size
    pz = k_cell_tangent_projector(z, rhos, dims)
    assert np.allclose(k_cell_tangent_projector(pz, rhos, dims), pz, atol=1e-11, rtol=0)
    assert verify_marginal_preservation(z, rhos, dims)
    qz = k_cell_normal_projector(z, rhos, dims)
    for j in range(len(dims)):
        assert np.allclose(partial_trace_keep_single(qz, dims, j), 0, atol=1e-11, rtol=0)
    rz = highest_order_correlation_projector(z, rhos, dims)
    assert np.allclose(highest_order_correlation_projector(rz, rhos, dims), rz, atol=1e-11, rtol=0)


def test_full_space_extension_derivative_and_tiny_trace_linearity():
    dims, rhos = [2, 2], [np.diag([0.7, 0.3]), np.diag([0.4, 0.6])]
    rho = tensor_product_list(rhos)
    z = np.diag([0.2, -0.3, 0.4, 0.8])

    def extension(s):
        return tensor_product_list(
            [partial_trace_keep_single(s, dims, j) for j in range(2)]
        ) / np.trace(s)

    step = 1e-5
    finite_diff = (extension(rho + step * z) - extension(rho - step * z)) / (2 * step)
    assert np.allclose(k_cell_tangent_projector(z, rhos, dims), finite_diff, atol=1e-9, rtol=0)
    tiny = 1e-16 * rho
    assert np.allclose(k_cell_tangent_projector(tiny, rhos, dims), tiny, atol=0, rtol=1e-12)
    assert verify_marginal_preservation(z, rhos, dims)


def test_product_retraction_and_classical_correlation():
    rho = np.diag([0.5, 0, 0, 0.5])
    assert np.allclose(k_cell_product_retraction(rho, [2, 2]), np.eye(4) / 4)
    product = np.kron(np.diag([0.3, 0.7]), RHO0)
    assert np.allclose(k_cell_product_retraction(product, [2, 2]), product)


@pytest.mark.parametrize("site", range(3))
def test_one_site_tangent_isolation(site):
    assert verify_generalized_tangent_isolation(X, [site], [RHO0] * 3, [2] * 3)


@pytest.mark.parametrize("support", [[0, 1], [0, 2], [2, 1]])
def test_two_body_counterexample_and_highest_order_isolation(support):
    rhos, dims = [RHO0] * 3, [2] * 3
    h = embed_local_operator(np.kron(X, X), support, dims)
    rho = tensor_product_list(rhos)
    velocity = -1j * (h @ rho - rho @ h)
    assert not verify_generalized_tangent_isolation(np.kron(X, X), support, rhos, dims)
    assert np.allclose(k_cell_tangent_projector(velocity, rhos, dims), 0)
    assert np.linalg.svd(
        k_cell_normal_projector(velocity, rhos, dims), compute_uv=False
    ).sum() == pytest.approx(2)
    assert np.allclose(highest_order_correlation_projector(velocity, rhos, dims), 0)


def test_full_support_can_commute():
    z = np.diag([1, -1])
    rho = tensor_product_list([RHO0] * 3)
    h = tensor_product_list([z] * 3)
    assert np.array_equal(h @ rho - rho @ h, np.zeros((8, 8)))


def test_highest_order_not_identity_and_boundary_projector():
    rhos, dims = [RHO0] * 3, [2] * 3
    z = tensor_product_list([np.diag([1, -1])] * 3)
    assert np.array_equal(highest_order_correlation_projector(z, rhos, dims), z)
    assert np.array_equal(
        k_cell_boundary_face_projector(z, dims, [[0, 1], [0, 2], [1, 2]], rhos), np.zeros_like(z)
    )
    with pytest.raises(ValueError):
        k_cell_boundary_face_projector(z, dims, [[0, 1]], rhos)
    with pytest.raises(ValueError):
        k_cell_boundary_face_projector(z, dims, [[0, 1], [0, 2], [1, 2]])


def test_partial_trace_reversed_order_and_empty_keep():
    ops = [np.diag([1, 2]), np.diag([2, 3, 4]), np.diag([5, 6])]
    full = tensor_product_list(ops)
    assert np.array_equal(
        partial_trace_keep_subset(full, [2, 3, 2], [2, 0]), 9 * np.kron(ops[2], ops[0])
    )
    assert partial_trace_keep_subset(full, [2, 3, 2], [])[0, 0] == np.trace(full)
    local = np.kron(ops[2], ops[0])
    embedded = embed_local_operator(local, [2, 0], [2, 3, 2])
    assert np.array_equal(embedded, tensor_product_list([ops[0], np.eye(3), ops[2]]))


@pytest.mark.parametrize("dims", [[], [0, 2], [2.5, 2], [True, 2], [-1, 2]])
def test_invalid_dimensions(dims):
    with pytest.raises(ValueError):
        partial_trace_keep_subset(np.eye(4), dims, [0])


@pytest.mark.parametrize("keep", [[0, 0], [-1], [2], [True]])
def test_invalid_indices(keep):
    with pytest.raises(ValueError):
        partial_trace_keep_subset(np.eye(4), [2, 2], keep)


@pytest.mark.parametrize(
    "rho",
    [np.diag([1, 1]), np.diag([1.1, -0.1]), np.array([[1, 1], [0, 0]]), np.full((2, 2), np.nan)],
)
def test_invalid_reference_densities(rho):
    with pytest.raises(ValueError):
        k_cell_tangent_projector(np.eye(4), [rho, RHO0], [2, 2])


def test_invalid_shapes_and_empty_products():
    with pytest.raises(ValueError):
        partial_trace_keep_single(np.eye(3), [2, 2], 0)
    with pytest.raises(ValueError):
        k_cell_tangent_projector(np.eye(4), [RHO0], [2, 2])
    with pytest.raises(ValueError):
        tensor_product_list([])
    with pytest.raises(ValueError):
        embed_local_operator(np.eye(2), [0, 1], [2, 2])
    with pytest.raises(ValueError):
        verify_generalized_tangent_isolation(np.eye(4), [0, 1], [RHO0] * 2, [2] * 2)
    with pytest.raises(ValueError):
        verify_generalized_tangent_isolation(np.array([[0, 1], [0, 0]]), [0], [RHO0] * 2, [2] * 2)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py`
- sha256: `8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4`
- words: 571

```python
"""Release integrity regressions for complete, canonical envelopes."""

import importlib.util
import json
import os
import stat
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("po034_release", ROOT / "tools/rebuild_release.py")
release = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = release
spec.loader.exec_module(release)


@pytest.fixture
def package(tmp_path):
    p = tmp_path / "sample_paper"
    (p / "code").mkdir(parents=True)
    (p / "code/deposit_paths.py").write_bytes((ROOT / "code/deposit_paths.py").read_bytes())
    (p / "zenodo_metadata.json").write_text(json.dumps({"publication_date": "2026-10-02"}))
    (p / "README.md").write_text("A finite test payload.\n")
    release.refresh(p)
    return p


def test_manifest_and_archive_rebuild_are_complete_and_repeatable(package):
    assert release.validate(package) == []
    archive = release.archive_path(package)
    before = archive.read_bytes()
    release.refresh(package)
    assert archive.read_bytes() == before
    assert release.validate(package) == []


def test_new_unlisted_payload_invalidates_old_envelope(package):
    (package / "new_evidence.md").write_text("New payload.\n")
    assert any("current regular payload" in e for e in release.validate(package))
    release.refresh(package)
    assert release.validate(package) == []


def test_changed_payload_is_not_hidden_by_archive(package):
    (package / "README.md").write_text("Changed.\n")
    errors = release.validate(package)
    assert any("hash mismatch" in e for e in errors)


def test_duplicate_control_records_fail(package):
    sums = package / "SHA256SUMS"
    sums.write_text(sums.read_text() + sums.read_text().splitlines()[0] + "\n")
    assert release.validate(package)


def test_escaping_manifest_path_is_rejected(package):
    (package / "MANIFEST.sha256").write_text("0" * 64 + "  ../outside\n")
    assert release.validate(package)


def test_timestamp_is_pinned_to_metadata_and_old_archive_removed(package):
    metadata = package / "zenodo_metadata.json"
    metadata.write_text(json.dumps({"publication_date": "2026-10-03"}))
    assert any("publication_date" in e for e in release.validate(package))
    release.refresh(package)
    assert release.archive_path(package).name.endswith("_2026-10-03.zip")
    assert len(list(package.glob("*.zip"))) == 1
    assert release.validate(package) == []


def test_control_files_cannot_be_payload_includes(package):
    with pytest.raises(ValueError):
        release.refresh(package, ("SHA256SUMS",))


@pytest.mark.parametrize("mode", ["prefix", "suffix", "duplicate", "case_collision"])
def test_full_archive_envelope_rejects_extra_bytes_and_members(package, mode):
    archive = release.archive_path(package)
    if mode == "prefix":
        archive.write_bytes(b"prefix" + archive.read_bytes())
    elif mode == "suffix":
        archive.write_bytes(archive.read_bytes() + b"suffix")
    else:
        with zipfile.ZipFile(archive, "a") as output:
            name = f"{package.name}/README.md"
            if mode == "case_collision":
                name = f"{package.name}/readme.md"
            output.writestr(name, b"A finite test payload.\n")
    assert release.validate(package)


def test_exact_selected_archive_is_qualified(package, tmp_path):
    selected = tmp_path / release.archive_path(package).name
    selected.write_bytes(release.archive_path(package).read_bytes())
    assert release.validate(package, selected) == []
    selected.write_bytes(selected.read_bytes() + b"not canonical")
    assert release.validate(package, selected)
    selected.unlink()
    assert release.validate(package, selected)


def alter_control_type(path, kind, monkeypatch):
    original_lstat = Path.lstat

    def altered_lstat(item, *args, **kwargs):
        result = original_lstat(item, *args, **kwargs)
        if item == path:
            if kind == "nonregular":
                values = list(result)
                values[0] = stat.S_IFIFO | 0o644
                return os.stat_result(values)
            if kind == "reparse":
                from types import SimpleNamespace

                return SimpleNamespace(st_mode=result.st_mode, st_file_attributes=0x400)
        return result

    original_symlink = Path.is_symlink
    monkeypatch.setattr(Path, "lstat", altered_lstat)
    monkeypatch.setattr(
        Path, "is_symlink",
        lambda item: (item == path and kind == "symlink") or original_symlink(item),
    )


@pytest.mark.parametrize("control", ["MANIFEST.sha256", "SHA256SUMS", "archive"])
@pytest.mark.parametrize("kind", ["symlink", "reparse", "nonregular"])
def test_nonregular_release_controls_are_refused(package, monkeypatch, control, kind):
    path = release.archive_path(package) if control == "archive" else package / control
    alter_control_type(path, kind, monkeypatch)
    assert release.validate(package)


def test_walk_errors_are_fatal(package, monkeypatch):
    spec = importlib.util.spec_from_file_location("po034_paths", package / "code/deposit_paths.py")
    paths = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(paths)

    def inaccessible(*args, **kwargs):
        kwargs["onerror"](PermissionError("retained directory unreadable"))
        return iter(())

    monkeypatch.setattr(os, "walk", inaccessible)
    with pytest.raises(PermissionError, match="unreadable"):
        paths.walk_files(package, set(), set(), set())
    assert release.validate(package)


@pytest.mark.parametrize("mutation", ["payload", "unlisted", "manifest", "sums", "archive"])
def test_post_replay_custody_refuses_successful_mutating_process(package, monkeypatch, mutation):
    spec = importlib.util.spec_from_file_location("po034_custody", ROOT / "verify_deposit.py")
    verifier = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = verifier
    spec.loader.exec_module(verifier)
    monkeypatch.setattr(verifier, "ROOT", package)
    initial = verifier.release_snapshot()

    def mutate(*args, **kwargs):
        target = {
            "payload": package / "README.md", "unlisted": package / "new.txt",
            "manifest": package / "MANIFEST.sha256", "sums": package / "SHA256SUMS",
            "archive": release.archive_path(package),
        }[mutation]
        target.write_bytes(target.read_bytes() + b"drift" if target.exists() else b"new")
        return subprocess.CompletedProcess(args[0], 0, stdout="success", stderr="")

    monkeypatch.setattr(verifier.subprocess, "run", mutate)
    assert not verifier.run(["synthetic-replay"], "mutation probe", initial, None)


@pytest.mark.parametrize("control", ["MANIFEST.sha256", "SHA256SUMS", "archive"])
@pytest.mark.parametrize("kind", ["symlink", "reparse", "nonregular"])
def test_post_replay_refuses_same_byte_control_type_changes(package, monkeypatch, control, kind):
    spec = importlib.util.spec_from_file_location("po034_control_custody", ROOT / "verify_deposit.py")
    verifier = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = verifier
    spec.loader.exec_module(verifier)
    monkeypatch.setattr(verifier, "ROOT", package)
    initial = verifier.release_snapshot()
    path = release.archive_path(package) if control == "archive" else package / control
    before = path.read_bytes()

    def replace_control(*args, **kwargs):
        alter_control_type(path, kind, monkeypatch)
        # Content bytes remain identical; changed file type alone must refuse.
        return subprocess.CompletedProcess(args[0], 0, stdout="success", stderr="")

    monkeypatch.setattr(verifier.subprocess, "run", replace_control)
    assert not verifier.run(["synthetic-replay"], "same-byte control probe", initial, None)
    assert path.read_bytes() == before


def test_extracted_mode_is_explicit_and_still_checks_payload(package):
    release.archive_path(package).unlink()
    assert release.validate(package)
    assert release.validate(package, extracted=True) == []
    (package / "tampered.txt").write_text("not in manifest")
    assert release.validate(package, extracted=True)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_simplicial_laplacian.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_simplicial_laplacian.py`
- sha256: `3b506bf31f949e36765535a0de684e7fa2fbfc9953c47f8152c5aadac8d904e9`
- words: 292

```python
"""Exact incidence identities and numerical scalar Hodge decompositions."""

import numpy as np
import pytest
from coda_higher_cell.simplicial_complex import (
    SimplicialComplex,
    hodge_decomposition,
    simplicial_boundary_matrix,
    simplicial_coboundary_matrix,
    simplicial_laplacian,
)


@pytest.mark.parametrize("simplices", [[(0, 1, 2)], [(0, 1, 2, 3)]])
def test_incidence_nilpotence(simplices):
    k = SimplicialComplex(simplices)
    for p in range(1, k.max_dimension):
        b0, b1 = simplicial_boundary_matrix(k, p), simplicial_boundary_matrix(k, p + 1)
        assert np.array_equal(b0 @ b1, np.zeros((b0.shape[0], b1.shape[1]), dtype=int))
        assert np.array_equal(
            simplicial_coboundary_matrix(k, p) @ simplicial_coboundary_matrix(k, p - 1), (b0 @ b1).T
        )


def test_hollow_filled_triangle_and_complex_hodge():
    hollow = SimplicialComplex([(0, 1), (0, 2), (1, 2)])
    filled = SimplicialComplex([(0, 1, 2)])
    cycle = np.array([1, -1, 1], dtype=complex)
    lap = simplicial_laplacian(hollow, 1)
    assert np.array_equal(lap @ cycle, np.zeros(3))
    assert np.array_equal(simplicial_laplacian(filled, 1), 3 * np.eye(3))
    omega = cycle * (1 + 2j) + np.array([1, 2, 1])
    exact, coexact, harmonic = hodge_decomposition(omega, hollow, 1)
    assert np.allclose(harmonic, (1 + 2j) * cycle)
    assert np.allclose(exact + coexact + harmonic, omega)
    for a, b in [(exact, coexact), (exact, harmonic), (coexact, harmonic)]:
        assert abs(np.vdot(a, b)) < 1e-10
    assert np.allclose(lap @ harmonic, 0)
    _, coexact_f, harmonic_f = hodge_decomposition(cycle, filled, 1)
    assert np.allclose(coexact_f, cycle)
    assert np.allclose(harmonic_f, 0)


def test_degree_zero_empty_and_missing_degree():
    k = SimplicialComplex([(0,), (1,)])
    exact, coexact, harmonic = hodge_decomposition(np.array([1, 2]), k, 0)
    assert np.array_equal(exact, [0, 0]) and np.array_equal(coexact, [0, 0])
    assert np.array_equal(harmonic, [1, 2])
    empty = SimplicialComplex([])
    assert empty.max_dimension == -1
    assert simplicial_laplacian(empty, 0).shape == (0, 0)
    assert all(x.shape == (0,) for x in hodge_decomposition(np.array([]), empty, 0))
    assert simplicial_laplacian(k, 4).shape == (0, 0)


@pytest.mark.parametrize("simplices", [[()], [(1, 1)], [(-1, 2)], [(True, 2)]])
def test_invalid_complex(simplices):
    with pytest.raises(ValueError):
        SimplicialComplex(simplices)


@pytest.mark.parametrize(
    "cochain,tol",
    [
        (np.array([1, 2]), 1e-10),
        (np.ones((3, 1)), 1e-10),
        (np.array([1, np.nan, 3]), 1e-10),
        (np.ones(3), 0),
        (np.ones(3), np.nan),
        (np.ones(3), 1),
    ],
)
def test_invalid_hodge_inputs(cochain, tol):
    with pytest.raises(ValueError):
        hodge_decomposition(cochain, SimplicialComplex([(0, 1, 2)]), 1, tol)


def test_negative_degree_and_orientation_canonicalization():
    k = SimplicialComplex([(2, 0, 1), (0, 1, 2)])
    assert k.get_simplices(2) == [(0, 1, 2)]
    with pytest.raises(ValueError):
        simplicial_boundary_matrix(k, -1)

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/Census.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/Census.lean`
- sha256: `d98fcfb9560c744d11db675bf417b891d932a37018ff4d74a58d859d1442e61d`
- words: 45

```lean
/-
Deterministic census generated by replay_lean_axiom_census.py.
Replays declarations named in lean4/axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
-/
import HigherCell

#print axioms HigherCell.theorem41_marginal_preservation
#print axioms HigherCell.theorem41_idempotence
#print axioms HigherCell.theorem41_normal_annihilates_tangent
#print axioms HigherCell.theorem42_P_sigma_one_local
#print axioms HigherCell.theorem42_one_local_isolation
#print axioms HigherCell.theorem42_tangent_isolation
#print axioms HigherCell.theorem42_tangent_fixed

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell.lean`
- sha256: `0729a50443d03446faa1969e956df84d2e2df0da7680fd6567fd949588cc6070`
- words: 36

```lean
import HigherCell.Core
import HigherCell.Theorem41_Idempotence
import HigherCell.Theorem42_Isolation
import HigherCell.AxiomAudit

/-!
  # HigherCell — Master Module for PO-034
  Conditional abstract projector, marginal, and one-site isolation identities.
  No concrete density-matrix or cochain model is instantiated here.
  AuthorityEffect: None.
-/

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean`
- sha256: `5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083`
- words: 21

```lean
import Lake
open Lake DSL

package "coda_higher_cell_lean" where
  version := v!"0.1.0"

@[default_target]
lean_lib «HigherCell» where
  srcDir := "."
  roots := #[`HigherCell]

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/AxiomAudit.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/AxiomAudit.lean`
- sha256: `eb0244865fef6931efc446224082aacdc48fb5d30e7664dbdc79e03c6543afe6`
- words: 88

```lean
import HigherCell.Core
import HigherCell.Theorem41_Idempotence
import HigherCell.Theorem42_Isolation

/-!
  # HigherCell.AxiomAudit — Axiom and Sorry Totality Audit
  Audits the seven named conditional abstract projector declarations below.
  Structure fields remain mathematical hypotheses even when no global axioms appear.
  Compilation is required for a fresh result; the report in this package is stored evidence.
  AuthorityEffect: None.
-/

namespace HigherCell

-- Theorem 4.1 Axiom Audits
#print axioms theorem41_marginal_preservation
#print axioms theorem41_idempotence
#print axioms theorem41_normal_annihilates_tangent

-- Theorem 4.2 Axiom Audits
#print axioms theorem42_P_sigma_one_local
#print axioms theorem42_one_local_isolation
#print axioms theorem42_tangent_isolation
#print axioms theorem42_tangent_fixed

end HigherCell

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/Core.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/Core.lean`
- sha256: `9b94f5c269c5104a87fead1700c9d492615b73a1e71d0e92217becf9ef9d1777`
- words: 541

```lean
/-!
  # HigherCell.Core — Abstract Additive Trace/Embedding Assumptions
  Explicit hypotheses for k-site additive perturbation spaces, trace maps,
  and tangent embeddings. This is not a concrete density-matrix model.
  AuthorityEffect: None.
-/

namespace HigherCell

/-- Abstract operator space representing perturbations on a k-simplex. -/
structure SimplexOperatorSpace where
  k : Nat
  E : Type
  add : E → E → E
  zero : E
  neg : E → E
  sub : E → E → E

  -- Group axioms
  add_assoc : ∀ a b c : E, add (add a b) c = add a (add b c)
  zero_add : ∀ a : E, add zero a = a
  add_zero : ∀ a : E, add a zero = a
  add_left_neg : ∀ a : E, add (neg a) a = zero
  sub_eq_add_neg : ∀ a b : E, sub a b = add a (neg b)
  add_comm : ∀ a b : E, add a b = add b a
  sub_self : ∀ a : E, sub a a = zero

  -- Local single-site perturbation spaces and maps for each site j < k
  Ej : Nat → Type
  tau : (j : Nat) → E → Ej j
  iota : (j : Nat) → Ej j → E
  zero_Ej : (j : Nat) → Ej j
  add_Ej : (j : Nat) → Ej j → Ej j → Ej j
  zero_add_Ej : ∀ (j : Nat) (a : Ej j), add_Ej j (zero_Ej j) a = a
  add_zero_Ej : ∀ (j : Nat) (a : Ej j), add_Ej j a (zero_Ej j) = a

  -- Additivity of partial traces and embeddings
  tau_add : ∀ (j : Nat) (x y : E), tau j (add x y) = add_Ej j (tau j x) (tau j y)
  tau_zero : ∀ (j : Nat), tau j zero = zero_Ej j
  iota_add : ∀ (j : Nat) (u v : Ej j), iota j (add_Ej j u v) = add (iota j u) (iota j v)
  iota_zero : ∀ (j : Nat), iota j (zero_Ej j) = zero

  -- Fundamental trace-embedding commutation on product states:
  -- Tr_j(iota_j(u)) = u, while Tr_l(iota_j(u)) = 0 for l ≠ j
  tau_iota_same : ∀ (j : Nat) (u : Ej j), tau j (iota j u) = u
  tau_iota_diff : ∀ (j l : Nat) (u : Ej j), j ≠ l → tau l (iota j u) = zero_Ej l

namespace SimplexOperatorSpace

variable (V : SimplexOperatorSpace)

/-- Infix notation helpers for readability. -/
instance : Add V.E where add := V.add
instance : Zero V.E where zero := V.zero
instance : Neg V.E where neg := V.neg
instance : Sub V.E where sub := V.sub

/-- Partial sum of tangent components up to index m: ∑_{j=0}^{m-1} iota_j(tau_j(Z)). -/
def sumTangent (m : Nat) (Z : V.E) : V.E :=
  match m with
  | 0 => V.zero
  | n + 1 => V.add (sumTangent n Z) (V.iota n (V.tau n Z))

/-- The k-cell oblique tangent projector P_sigma(Z) = ∑_{j=0}^{k-1} iota_j(tau_j(Z)). -/
def P_sigma (Z : V.E) : V.E :=
  V.sumTangent V.k Z

/-- The complementary normal projector Q_sigma(Z) = Z - P_sigma(Z). -/
def Q_sigma (Z : V.E) : V.E :=
  V.sub Z (V.P_sigma Z)

end SimplexOperatorSpace

end HigherCell

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/Theorem41_Idempotence.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/Theorem41_Idempotence.lean`
- sha256: `e227bd726f269a3aa9dd3348e62ac01ece8ae9b267456d7b23e2b5b828780759`
- words: 529

```lean
import HigherCell.Core

/-!
  # HigherCell.Theorem41_Idempotence — Theorem 4.1 Formalization
  Formal proofs for:
  1. Exact Marginal Preservation: tau_j(P_sigma(Z)) = tau_j(Z) for all j < k
  2. Idempotence: P_sigma(P_sigma(Z)) = P_sigma(Z)
  3. Tangent Annihilation: Q_sigma(P_sigma(Z)) = 0
  AuthorityEffect: None.
-/

namespace HigherCell

open SimplexOperatorSpace

variable (V : SimplexOperatorSpace)

/-- Lemma: Partial trace at site l of sumTangent m Z vanishes when m ≤ l. -/
theorem partial_trace_sumTangent_ge (Z : V.E) :
    ∀ (m l : Nat), m ≤ l → V.tau l (V.sumTangent m Z) = V.zero_Ej l
  | 0, l, _ => by
    dsimp [sumTangent]
    exact V.tau_zero l
  | m + 1, l, h => by
    dsimp [sumTangent]
    rw [V.tau_add]
    have h_ml : m ≤ l := Nat.le_of_succ_le h
    have h_ih := partial_trace_sumTangent_ge Z m l h_ml
    rw [h_ih]
    have h_ne : m ≠ l := Nat.ne_of_lt (Nat.lt_of_succ_le h)
    have h_diff := V.tau_iota_diff m l (V.tau m Z) h_ne
    rw [h_diff]
    exact V.zero_add_Ej l (V.zero_Ej l)

/-- Lemma: Partial trace at site l of sumTangent m Z preserves the marginal tau l Z when l < m. -/
theorem partial_trace_sumTangent_lt (Z : V.E) :
    ∀ (m l : Nat), l < m → V.tau l (V.sumTangent m Z) = V.tau l Z
  | 0, l, h => by
    cases h
  | m + 1, l, h => by
    dsimp [sumTangent]
    rw [V.tau_add]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl h_eq =>
      subst h_eq
      have h_ge := partial_trace_sumTangent_ge V Z l l (Nat.le_refl l)
      rw [h_ge]
      rw [V.tau_iota_same]
      exact V.zero_add_Ej l (V.tau l Z)
    | inr h_lt =>
      have h_ih := partial_trace_sumTangent_lt Z m l h_lt
      rw [h_ih]
      have h_ne : m ≠ l := Nat.ne_of_gt h_lt
      have h_diff := V.tau_iota_diff m l (V.tau m Z) h_ne
      rw [h_diff]
      exact V.add_zero_Ej l (V.tau l Z)

/-- Theorem 4.1 Part 1 (Exact Marginal Preservation):
    The oblique tangent projector P_sigma preserves all single-site reduced marginals exactly:
    tau_j(P_sigma(Z)) = tau_j(Z) for all j < k. -/
theorem theorem41_marginal_preservation (Z : V.E) (j : Nat) (h : j < V.k) :
    V.tau j (V.P_sigma Z) = V.tau j Z := by
  dsimp [P_sigma]
  exact partial_trace_sumTangent_lt V Z V.k j h

/-- Lemma: sumTangent evaluated on P_sigma Z equals sumTangent evaluated on Z for m ≤ k. -/
theorem sumTangent_P_sigma_eq (Z : V.E) :
    ∀ (m : Nat), m ≤ V.k → V.sumTangent m (V.P_sigma Z) = V.sumTangent m Z
  | 0, _ => by
    dsimp [sumTangent]
  | m + 1, h => by
    dsimp [sumTangent]
    have h_m_le : m ≤ V.k := Nat.le_of_succ_le h
    have h_ih := sumTangent_P_sigma_eq Z m h_m_le
    rw [h_ih]
    have h_m_lt : m < V.k := h
    have h_marg := theorem41_marginal_preservation V Z m h_m_lt
    rw [h_marg]

/-- Theorem 4.1 Part 2 (Tangent Projector Idempotence):
    P_sigma is an idempotent oblique projection:
    P_sigma(P_sigma(Z)) = P_sigma(Z). -/
theorem theorem41_idempotence (Z : V.E) :
    V.P_sigma (V.P_sigma Z) = V.P_sigma Z := by
  dsimp [P_sigma]
  exact sumTangent_P_sigma_eq V Z V.k (Nat.le_refl V.k)

/-- Theorem 4.1 Part 3 (Tangent Annihilation):
    The complementary normal projector Q_sigma annihilates the tangent space:
    Q_sigma(P_sigma(Z)) = 0. -/
theorem theorem41_normal_annihilates_tangent (Z : V.E) :
    V.Q_sigma (V.P_sigma Z) = V.zero := by
  dsimp [Q_sigma]
  rw [theorem41_idempotence]
  exact V.sub_self (V.P_sigma Z)

end HigherCell

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/Theorem42_Isolation.lean.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/HigherCell/Theorem42_Isolation.lean`
- sha256: `8a450e9903a80ea1123e72264cfe2a7f84dca75b8ab6e18d8812077c8fc7e575`
- words: 540

```lean
import HigherCell.Core
import HigherCell.Theorem41_Idempotence

/-!
  # HigherCell.Theorem42_Isolation — Conditional One-Site and Tangent Isolation
  Formal proofs for:
  1. 1-Local Tangent Isolation: Q_sigma(iota_v u) = 0 for any single-site variation v < k
  2. Conditional Tangent Isolation: A perturbation assumed to lie in im(P_sigma)
     is annihilated by Q_sigma. Proper support alone does not establish this premise.
  AuthorityEffect: None.
-/

namespace HigherCell

open SimplexOperatorSpace

variable (V : SimplexOperatorSpace)

/-- Lemma: sumTangent m on an elementary 1-local operator iota v u vanishes when m ≤ v. -/
theorem sumTangent_iota_ge (v : Nat) (u : V.Ej v) :
    ∀ (m : Nat), m ≤ v → V.sumTangent m (V.iota v u) = V.zero
  | 0, _ => by
    dsimp [sumTangent]
  | m + 1, h => by
    dsimp [sumTangent]
    have h_m_le : m ≤ v := Nat.le_of_succ_le h
    have h_ih := sumTangent_iota_ge v u m h_m_le
    rw [h_ih]
    have h_ne : v ≠ m := Nat.ne_of_gt (Nat.lt_of_succ_le h)
    have h_diff := V.tau_iota_diff v m u h_ne
    rw [h_diff, V.iota_zero]
    exact V.zero_add V.zero

/-- Lemma: sumTangent m on an elementary 1-local operator iota v u recovers iota v u when v < m. -/
theorem sumTangent_iota_lt (v : Nat) (u : V.Ej v) :
    ∀ (m : Nat), v < m → V.sumTangent m (V.iota v u) = V.iota v u
  | 0, h => by
    cases h
  | m + 1, h => by
    dsimp [sumTangent]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl h_eq =>
      subst h_eq
      have h_ge := sumTangent_iota_ge V v u v (Nat.le_refl v)
      rw [h_ge]
      rw [V.tau_iota_same]
      exact V.zero_add (V.iota v u)
    | inr h_lt =>
      have h_ih := sumTangent_iota_lt v u m h_lt
      rw [h_ih]
      have h_ne : v ≠ m := Nat.ne_of_lt h_lt
      have h_diff := V.tau_iota_diff v m u h_ne
      rw [h_diff, V.iota_zero]
      exact V.add_zero (V.iota v u)

/-- Theorem 4.2 Part 1 (1-Local Projector Identification):
    P_sigma acts as the identity on any single-site variation iota v u (v < k). -/
theorem theorem42_P_sigma_one_local (v : Nat) (hv : v < V.k) (u : V.Ej v) :
    V.P_sigma (V.iota v u) = V.iota v u := by
  dsimp [P_sigma]
  exact sumTangent_iota_lt V v u V.k hv

/-- Theorem 4.2 Part 2 (1-Local Tangent Isolation):
    Every single-site Hamiltonian variation is annihilated by Q_sigma:
    Q_sigma(iota_v u) = 0 for all v < k. -/
theorem theorem42_one_local_isolation (v : Nat) (hv : v < V.k) (u : V.Ej v) :
    V.Q_sigma (V.iota v u) = V.zero := by
  dsimp [Q_sigma]
  rw [theorem42_P_sigma_one_local V v hv u]
  exact V.sub_self (V.iota v u)

/-- Definition: A perturbation Z is Tangent-Decomposable if it lies in im(P_sigma). -/
def IsTangentVector (Z : V.E) : Prop :=
  ∃ Y : V.E, Z = V.P_sigma Y

/-- Theorem 4.2 Part 3 (Generalized Tangent Isolation):
    Every perturbation Z assumed to be tangent
    satisfies P_sigma(Z) = Z and is annihilated by Q_sigma: Q_sigma(Z) = 0. -/
theorem theorem42_tangent_isolation (Z : V.E) (hZ : IsTangentVector V Z) :
    V.Q_sigma Z = V.zero := by
  rcases hZ with ⟨Y, rfl⟩
  exact theorem41_normal_annihilates_tangent V Y

/-- Theorem 4.2 Part 4 (Tangent Vector Identity): -/
theorem theorem42_tangent_fixed (Z : V.E) (hZ : IsTangentVector V Z) :
    V.P_sigma Z = Z := by
  rcases hZ with ⟨Y, rfl⟩
  exact theorem41_idempotence V Y

end HigherCell

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_deposit_zip.py`
- sha256: `c4f3f9cac6af13e9d3a426f9945b5c39e0c357a878815ed430b097d081184bbb`
- words: 49
- also_byte_identical:
  - `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/regen_sha256sums.py`

```python
"""Compatibility entry point for the shared manifest/archive contract.

Without --check this refreshes both manifests and the deterministic archive.
With --check it verifies the exhaustive payload and complete archive.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from rebuild_release import main

if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py`
- sha256: `bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094`
- words: 293

```python
"""Build the corrected PO-034 manuscript; typesetting is not mathematical evidence."""

from __future__ import annotations

import argparse
import datetime
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STEM = ROOT.name


def build(tex_only: bool = False) -> None:
    metadata = json.loads((ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
    source = (ROOT / f"{STEM}.md").read_text(encoding="utf-8").split("\n", 1)[1]
    source = re.sub(r"(?m)^\*\*Jeremy H\. Carroll\*\*.*\n", "", source)
    source = re.sub(r"(?m)^\*\*Date:\*\*.*\n", "", source)
    day = datetime.date.fromisoformat(metadata["publication_date"])
    epoch = int(datetime.datetime.combine(day, datetime.time(), datetime.timezone.utc).timestamp())
    with tempfile.TemporaryDirectory(prefix="po034-pdf-") as raw:
        work = Path(raw)
        (work / "body.md").write_text(source, encoding="utf-8")
        shutil.copytree(ROOT / "public_export", work / "public_export")
        subprocess.run(
            [
                "pandoc",
                "body.md",
                "--from",
                "markdown+tex_math_single_backslash",
                "--to",
                "latex",
                "--standalone",
                "--wrap",
                "preserve",
                "--include-in-header",
                str(ROOT / "scripts/obstruction-preamble.tex"),
                "--lua-filter",
                str(ROOT / "scripts/latex_inline_code.lua"),
                "--metadata",
                "title=" + metadata["title"],
                "--metadata",
                "author=Jeremy H. Carroll",
                "--metadata",
                "date=Technical preprint v0.3, " + day.isoformat(),
                "-V",
                "fontsize=11pt",
                "-V",
                "geometry:margin=1in",
                "-V",
                "colorlinks=true",
                "-V",
                "linkcolor=RoyalBlue",
                "-o",
                f"{STEM}.tex",
            ],
            cwd=work,
            check=True,
            capture_output=True,
            text=True,
            timeout=60,
        )
        tex = (work / f"{STEM}.tex").read_text(encoding="utf-8")
        if tex_only:
            (ROOT / f"{STEM}.tex").write_text(tex, encoding="utf-8", newline="\n")
            print("TeX regenerated; PDF has not been rebuilt")
            return
        env = dict(os.environ, SOURCE_DATE_EPOCH=str(epoch), FORCE_SOURCE_DATE="1")
        for _ in range(2):
            result = subprocess.run(
                [
                    "xelatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    f"{STEM}.tex",
                ],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if result.returncode:
                raise RuntimeError(result.stdout[-7000:] + result.stderr)
        log = (work / f"{STEM}.log").read_text(errors="replace")
        bad = [
            line for line in log.splitlines() if "Overfull" in line or "Missing character" in line
        ]
        if bad:
            raise RuntimeError("Layout diagnostics:\n" + "\n".join(bad))
        if "Output written on" not in log:
            raise RuntimeError("no PDF completion in the XeLaTeX log")
        (ROOT / f"{STEM}.tex").write_text(tex, encoding="utf-8", newline="\n")
        (ROOT / f"{STEM}.pdf").write_bytes((work / f"{STEM}.pdf").read_bytes())
        for suffix in (".log", ".aux", ".toc"):
            output = work / f"{STEM}{suffix}"
            if output.exists():
                shutil.copyfile(output, ROOT / output.name)
        print("PASS: TeX/PDF rebuilt; no overfull boxes or missing characters")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    build(parser.parse_args().tex_only)


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/replay_notebook.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/replay_notebook.py`
- sha256: `33d1853779fbe542a1782212ba100bb23d0b8d6c0bcbef048031d2532be995fc`
- words: 363

```python
"""Replay PO-034's notebook, explicitly separating kernel and direct modes."""

from __future__ import annotations

import argparse
import atexit
import contextlib
import hashlib
import io
import json
import os
import platform
import sys
import tempfile
from datetime import date
from pathlib import Path

import nbformat

ROOT = Path(__file__).resolve().parents[1]
NOTEBOOK = ROOT / "jupyter_notebooks/034_higher_cell_projection_demo.ipynb"


def source_digest(nb) -> str:
    source = [{"type": c.cell_type, "source": c.source} for c in nb.cells]
    return hashlib.sha256(json.dumps(source, sort_keys=True).encode()).hexdigest()


def replay(direct: bool, record: bool) -> None:
    nb = nbformat.read(NOTEBOOK, as_version=4)
    nbformat.validate(nb)
    digest = source_digest(nb)
    code = str(ROOT / "code")
    with tempfile.TemporaryDirectory(prefix="po034-notebook-") as raw:
        work = Path(raw)
        if direct:
            namespace = {"__name__": "__main__"}
            sys.path.insert(0, code)
            old_cwd = Path.cwd()
            count = 0
            try:
                os.chdir(work)
                for i, cell in enumerate(nb.cells):
                    if cell.cell_type != "code":
                        continue
                    if any(
                        line.lstrip().startswith(("%", "!")) for line in cell.source.splitlines()
                    ):
                        raise ValueError("direct mode does not support IPython magics")
                    count += 1
                    output = io.StringIO()
                    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
                        exec(compile(cell.source, f"{NOTEBOOK.name}:cell-{i}", "exec"), namespace)
                    cell.execution_count = count
                    cell.outputs = (
                        [nbformat.v4.new_output("stream", name="stdout", text=output.getvalue())]
                        if output.getvalue()
                        else []
                    )
            finally:
                os.chdir(old_cwd)
                sys.path.remove(code)
            method = "direct-python-exec"
        else:
            from jupyter_client import AsyncKernelManager
            from jupyter_client.kernelspec import KernelSpecManager
            from nbclient import NotebookClient

            kernel = work / "kernels/po034"
            kernel.mkdir(parents=True)
            (kernel / "kernel.json").write_text(
                json.dumps(
                    {
                        "argv": [
                            sys.executable,
                            "-m",
                            "ipykernel_launcher",
                            "-f",
                            "{connection_file}",
                        ],
                        "display_name": "PO-034 pinned Python",
                        "language": "python",
                    }
                )
            )

            class PinnedKernelManager(AsyncKernelManager):
                def __init__(self, **kwargs):
                    kwargs["kernel_spec_manager"] = KernelSpecManager(
                        kernel_dirs=[str(kernel.parent)]
                    )
                    super().__init__(**kwargs)

            client = NotebookClient(
                nb,
                kernel_name="po034",
                kernel_manager_class=PinnedKernelManager,
                timeout=45,
                resources={"metadata": {"path": str(work)}},
            )
            try:
                environment = dict(os.environ)
                environment["PYTHONPATH"] = code
                client.execute(env=environment)
            finally:
                # Avoid a duplicate atexit cleanup after the manager is closed.
                if client.km is None:
                    atexit.unregister(client._cleanup_kernel)
            count = sum(c.cell_type == "code" for c in nb.cells)
            method = "native-jupyter-kernel"
    nb.metadata["po034_execution"] = {
        "method": method,
        "kernel_replay": not direct,
        "date": date.today().isoformat(),
        "python": platform.python_version(),
        "cell_source_sha256": digest,
        "code_cells": count,
    }
    nbformat.validate(nb)
    if record:
        nbformat.write(nb, NOTEBOOK)
    print(f"PASS {method}: {count} code cells; source {digest}; recorded={record}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--direct", action="store_true", help="explicit direct Python mode, not a kernel fallback"
    )
    parser.add_argument(
        "--record", action="store_true", help="write outputs only after successful execution"
    )
    args = parser.parse_args()
    try:
        replay(args.direct, args.record)
    except Exception as error:
        print(
            f"FAIL {'direct Python' if args.direct else 'native Jupyter'}: {type(error).__name__}: {error}",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py`
- sha256: `1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498`
- words: 1192

```python
#!/usr/bin/env python3
"""Refresh and verify a paper package's pinned deterministic release archive.

The current regular payload tree defines the release file set. Both manifests
and the archive are checked against that exhaustive set.
An explicit ``--include`` extends that set with a package-relative file. A hash
match certifies byte identity only; it does not promote any claim.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import io
import json
import re
import stat
import sys
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

LINE = re.compile(r"^([0-9a-f]{64})  (.+)$")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import read_manifest as shared_read_manifest  # noqa: E402
from deposit_paths import safe_path  # noqa: E402


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        attributes = path.lstat()
    except FileNotFoundError:
        return False
    return path.is_symlink() or bool(getattr(attributes, "st_file_attributes", 0) & 0x400)


def _regular_control(path: Path) -> None:
    attributes = path.lstat()
    if not stat.S_ISREG(attributes.st_mode) or _is_reparse(path):
        raise ValueError(f"non-regular release control: {path.name}")


def safe_file(package: Path, relative: str) -> Path:
    path = safe_path(package, relative)
    if path.suffix.lower() == ".zip":
        raise ValueError(f"unsupported manifest path: {relative}")
    return path


def read_manifest(path: Path, package: Path) -> list[tuple[str, str]]:
    _regular_control(path)
    entries = shared_read_manifest(package, path)
    if not entries:
        raise ValueError(f"empty manifest: {path.name}")
    return entries


def render(entries: list[tuple[str, str]]) -> bytes:
    return ("\n".join(f"{digest}  {relative}" for relative, digest in entries) + "\n").encode()


def current_entries(package: Path, includes: tuple[str, ...] = ()) -> list[tuple[str, str]]:
    paths: list[str] = []
    sys_path = package / "code" / "deposit_paths.py"
    if sys_path.is_file():
        import importlib.util

        spec = importlib.util.spec_from_file_location("deposit_paths", sys_path)
        if spec and spec.loader:
            dp = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(dp)
            excluded_dirs = {
                ".git",
                ".venv",
                "venv",
                "__pycache__",
                ".pytest_cache",
                ".mypy_cache",
                ".ruff_cache",
                ".ipynb_checkpoints",
                ".lake",
                "dist",
                "build",
                "htmlcov",
                "dev_rips",
                "rt",
                "target",
                "b",
                "scratch",
                "_support",
                "evidence",
                "reconstruction_v1",
            }
            excluded_names = {
                "SHA256SUMS",
                "MANIFEST.sha256",
                ".coverage",
                ".env",
                "DEPOSIT_CHECKLIST.md",
                ".gitkeep",
            }
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp"}
            paths = [
                p.relative_to(package).as_posix()
                for p in dp.walk_files(package, excluded_dirs, excluded_names, excluded_suffixes)
            ]
    elif (package / "MANIFEST.sha256").is_file():
        paths = [relative for relative, _ in read_manifest(package / "MANIFEST.sha256", package)]

    folded = {relative.casefold(): relative for relative in paths}
    for relative in includes:
        if relative in {"MANIFEST.sha256", "SHA256SUMS"}:
            raise ValueError("control files cannot be included as payload")
        safe_file(package, relative)
        prior = folded.get(relative.casefold())
        if prior is not None and prior != relative:
            raise ValueError(f"case-folded include collision: {relative} and {prior}")
        if prior is None:
            paths.append(relative)
            folded[relative.casefold()] = relative
    paths.sort()
    refreshed: list[tuple[str, str]] = []
    for relative in paths:
        path = safe_file(package, relative)
        if not path.is_file():
            raise ValueError(f"missing release file: {relative}")
        refreshed.append((relative, sha256_file(path)))
    return refreshed


def archive_path(package: Path) -> Path:
    archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(archives) == 1 and not archives[0].is_symlink():
        return archives[0]
    if archives:
        raise ValueError(f"expected one regular release ZIP, found {[p.name for p in archives]}")
    return package / f"{package.name}_{datetime.date.today().isoformat()}.zip"


def dated_archive_path(package: Path) -> Path:
    metadata = json.loads((package / "zenodo_metadata.json").read_text(encoding="utf-8"))
    day = datetime.date.fromisoformat(metadata["publication_date"])
    return package / f"{package.name}_{day.isoformat()}.zip"


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    match = re.fullmatch(rf"{re.escape(package.name)}_(\d{{4}}-\d{{2}}-\d{{2}})\.zip", archive.name)
    if match is None:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(match.group(1))
    return (day.year, day.month, day.day, 12, 0, 0)


def refresh(package: Path, includes: tuple[str, ...] = ()) -> None:
    old_archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(old_archives) > 1 or any(p.is_symlink() for p in old_archives):
        raise ValueError("expected at most one regular release ZIP before refresh")
    for old in old_archives:
        zip_date_from_name(package, old)
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    for control in (manifest, sums):
        if control.exists() or _is_reparse(control):
            _regular_control(control)
    entries = current_entries(package, includes)
    manifest.write_bytes(render(entries))
    sums_entries = entries + [(manifest.name, sha256_file(manifest))]
    sums_entries.sort(key=lambda item: item[0])
    sums.write_bytes(render(sums_entries))
    archive_entries = list(sums_entries)
    archive_entries.append((sums.name, sha256_file(sums)))
    archive_entries.sort(key=lambda item: item[0])
    target_archive = dated_archive_path(package)
    build_archive(package, target_archive, archive_entries)
    for old in old_archives:
        if old != target_archive:
            old.unlink()


def build_archive(package: Path, archive_path_: Path, entries: list[tuple[str, str]]) -> None:
    with tempfile.NamedTemporaryFile(
        prefix=f".{archive_path_.stem}-", suffix=".zip", dir=package, delete=False
    ) as handle:
        temporary = Path(handle.name)
    try:
        with zipfile.ZipFile(
            temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
        ) as archive:
            _write_archive_entries(
                archive, package, entries, zip_date_from_name(package, archive_path_)
            )
        temporary.replace(archive_path_)
    finally:
        temporary.unlink(missing_ok=True)


def _write_archive_entries(
    archive: zipfile.ZipFile,
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> None:
    for relative, expected in sorted(entries):
        path = safe_file(package, relative)
        data = path.read_bytes()
        if sha256_bytes(data) != expected:
            raise ValueError(f"hash changed while building archive: {relative}")
        info = zipfile.ZipInfo(f"{package.name}/{relative}", date_time=zip_date)
        info.create_system = 3
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compresslevel=9)


def _canonical_archive_bytes(
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> bytes:
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        _write_archive_entries(archive, package, entries, zip_date)
    return output.getvalue()


def validate(package: Path, selected_archive: Path | None = None, *, extracted: bool = False) -> list[str]:
    errors: list[str] = []
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    try:
        manifest_entries = read_manifest(manifest, package)
        sums_entries = read_manifest(sums, package)
    except (OSError, UnicodeError, ValueError) as error:
        return [str(error)]

    try:
        fresh = current_entries(package)
    except (OSError, ValueError) as error:
        return [str(error)]
    if manifest_entries != fresh or manifest.read_bytes() != render(fresh):
        errors.append("MANIFEST.sha256 does not exactly cover the current regular payload tree")
    expected_sums = {relative: digest for relative, digest in manifest_entries}
    expected_sums[manifest.name] = sha256_file(manifest)
    if dict(sums_entries) != dict(sorted(expected_sums.items())):
        errors.append("SHA256SUMS does not equal MANIFEST.sha256 plus its digest")
    if sums.read_bytes() != render(sorted(expected_sums.items())):
        errors.append("SHA256SUMS is not canonical")
    for relative, digest in sums_entries:
        path = safe_file(package, relative)
        if not path.is_file():
            errors.append(f"missing release file: {relative}")
        elif sha256_file(path) != digest:
            errors.append(f"local hash mismatch: {relative}")

    if extracted:
        if selected_archive is not None:
            errors.append("extracted mode cannot claim an archive check")
        return errors

    try:
        archive_path_ = selected_archive if selected_archive is not None else archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        expected_zip_date = zip_date_from_name(package, archive_path_)
        release_day = datetime.date(*expected_zip_date[:3]).isoformat()
        metadata_path = package / "zenodo_metadata.json"
        if metadata_path.is_file():
            metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
            if metadata.get("publication_date") != release_day:
                errors.append("metadata publication_date differs from release ZIP date")
        cff_path = package / "CITATION.cff"
        if cff_path.is_file():
            match = re.search(
                r"(?m)^date-released:\s*(\d{4}-\d{2}-\d{2})\s*$",
                cff_path.read_text(encoding="utf-8"),
            )
            if match is not None and match.group(1) != release_day:
                errors.append("CITATION.cff date-released differs from release ZIP date")
        with zipfile.ZipFile(archive_path_) as archive:
            infos = archive.infolist()
            names = [info.filename for info in infos]
            archive_entries = list(sums_entries)
            archive_entries.append(("SHA256SUMS", sha256_file(sums)))
            archive_entries.sort(key=lambda item: item[0])
            expected_names = [
                f"{package.name}/{relative}" for relative, _ in sorted(archive_entries)
            ]
            if names != expected_names:
                errors.append("ZIP membership or ordering differs from SHA256SUMS")
            if len({name.casefold() for name in names}) != len(names):
                errors.append("ZIP contains duplicate case-folded members")
            for info, (relative, digest) in zip(infos, sorted(archive_entries)):
                pure = PurePosixPath(info.filename)
                if pure.is_absolute() or ".." in pure.parts:
                    errors.append(f"unsafe ZIP member: {info.filename}")
                if info.date_time != expected_zip_date:
                    errors.append(f"noncanonical ZIP timestamp: {info.filename}")
                if sha256_bytes(archive.read(info)) != digest:
                    errors.append(f"ZIP member hash mismatch: {relative}")
        if archive_path_.read_bytes() != _canonical_archive_bytes(
            package, archive_entries, expected_zip_date
        ):
            errors.append("ZIP envelope differs from canonical deterministic build")
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        errors.append(str(error))
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic release rebuild tool.")
    parser.add_argument("package_path", nargs="?", default=".", help="Paper directory path")
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--include",
        action="append",
        default=[],
        help="package-relative file to add deliberately to each release set",
    )
    args = parser.parse_args()
    package = Path(args.package_path).resolve()
    if not package.is_dir():
        print(f"FAIL: invalid directory: {package}")
        return 1

    try:
        if not args.check:
            refresh(package, tuple(args.include))
        errors = validate(package)
    except (OSError, UnicodeError, ValueError) as error:
        errors = [str(error)]

    if errors:
        for error in errors:
            print(f"FAIL {package.name}: {error}")
        return 1
    print(f"OK {package.name}: manifests and deterministic ZIP agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py`
- sha256: `a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e`
- words: 838

```python
#!/usr/bin/env python3
"""Generate and replay named Lean declarations in research paper axiom reports.

The reports are the pinned expected result. The generated ``Census.lean``
imports the package's declared Lake roots and issues one ``#print axioms``
command for every reported declaration. Replay compares declaration names
and normalized axiom sets; it does not infer broader source coverage.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import tempfile
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

DEPENDENCY_LINE = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]$")
NO_DEPENDENCY_LINE = re.compile(r"^'(.+)' does not depend on any axioms$")
HEADER_NUMBER = re.compile(
    r"^(Declarations listed|Declarations with no axioms|"
    r"Declarations with axiom dependencies): (\d+)$"
)
LAKE_ROOTS = re.compile(r"roots\s*:=\s*#\[(.*?)\]", re.DOTALL)
AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice", "choice"})


@dataclass(frozen=True)
class Declaration:
    name: str
    axioms: frozenset[str]


def _declarations(text: str, source: Path | str) -> list[Declaration]:
    declarations: list[Declaration] = []
    for line in text.splitlines():
        no_dependency = NO_DEPENDENCY_LINE.fullmatch(line)
        dependency = DEPENDENCY_LINE.fullmatch(line)
        if no_dependency is not None:
            declarations.append(Declaration(no_dependency.group(1), frozenset()))
        elif dependency is not None:
            axioms = frozenset(
                axiom.strip() for axiom in dependency.group(2).split(",") if axiom.strip()
            )
            if not axioms:
                raise ValueError(f"empty axiom list in {source}: {line}")
            declarations.append(Declaration(dependency.group(1), axioms))
    names = [declaration.name for declaration in declarations]
    if len(names) != len(set(names)):
        raise ValueError(f"duplicate declaration in {source}")
    return declarations


def parse_report(paper_dir: Path) -> list[Declaration]:
    report = paper_dir / "lean4" / "axiom_report.txt"
    if not report.is_file():
        raise FileNotFoundError(f"axiom_report.txt not found at {report}")
    text = report.read_text(encoding="utf-8")
    declarations = _declarations(text, report)
    header_matches = [
        match for line in text.splitlines() if (match := HEADER_NUMBER.fullmatch(line)) is not None
    ]
    headers = {match.group(1): int(match.group(2)) for match in header_matches}
    required = {
        "Declarations listed",
        "Declarations with no axioms",
        "Declarations with axiom dependencies",
    }
    if len(header_matches) == len(required) and headers.keys() == required:
        without_axioms = sum(not declaration.axioms for declaration in declarations)
        with_axioms = len(declarations) - without_axioms
        actual_counts = (len(declarations), without_axioms, with_axioms)
        reported_counts = (
            headers["Declarations listed"],
            headers["Declarations with no axioms"],
            headers["Declarations with axiom dependencies"],
        )
        if actual_counts != reported_counts:
            raise ValueError(
                f"report counts disagree in {report}: {reported_counts} != {actual_counts}"
            )
    return declarations


def import_roots(paper_dir: Path) -> list[str]:
    lean_root = paper_dir / "lean4"
    lakefile = lean_root / "lakefile.lean"
    if not lakefile.is_file():
        return ["Core"]
    text = lakefile.read_text(encoding="utf-8")
    match = LAKE_ROOTS.search(text)
    if match is not None:
        roots = re.findall(r"`([A-Za-z0-9_.]+)", match.group(1))
        if roots:
            return roots
    lean_files = sorted(
        f.stem for f in lean_root.glob("*.lean") if f.name not in ("Census.lean", "lakefile.lean")
    )
    return lean_files or ["Core"]


def render_census(paper_dir: Path) -> str:
    declarations = parse_report(paper_dir)
    lines = [
        "/-",
        "Deterministic census generated by replay_lean_axiom_census.py.",
        "Replays declarations named in lean4/axiom_report.txt.",
        "Standalone build: lake build",
        "Standalone replay: lake env lean Census.lean",
        "-/",
    ]
    for root in import_roots(paper_dir):
        lines.append(f"import {root}")
    lines.append("")
    for dec in declarations:
        lines.append(f"#print axioms {dec.name}")
    return "\n".join(lines) + "\n"


def census_path(paper_dir: Path) -> Path:
    return paper_dir / "lean4" / "Census.lean"


def write_census(paper_dir: Path) -> None:
    path = census_path(paper_dir)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(render_census(paper_dir))


def check_census(paper_dir: Path) -> None:
    path = census_path(paper_dir)
    if not path.is_file():
        raise FileNotFoundError(f"Census.lean missing at {path}")
    actual = path.read_text(encoding="utf-8")
    expected = render_census(paper_dir)
    if actual != expected:
        raise ValueError(f"stale generated census: {path}")


def replay_census(paper_dir: Path, timeout_seconds: int = 120) -> None:
    check_census(paper_dir)
    lean_root = paper_dir / "lean4"
    pin = (lean_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if pin != "leanprover/lean4:v4.35.0":
        raise ValueError(f"unexpected compiler pin: {pin}")
    # A short, fresh root avoids Windows path limits and stale build artifacts.
    # Resolve a host compiler even when the review child has no PATH.
    homes = [Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan"))), Path.home() / ".elan"]
    suffix = "lake.exe" if os.name == "nt" else "lake"
    tools = [home / "toolchains/leanprover--lean4---v4.35.0/bin" / suffix for home in homes]
    lake = next((tool.resolve() for tool in tools if tool.is_file()), None)
    if lake is None or lake.is_relative_to(paper_dir):
        raise ValueError("the pinned host Lake 4.35.0 executable is unavailable")
    version = subprocess.run([str(lake), "--version"], capture_output=True, text=True, check=True).stdout
    if "Lean version 4.35.0" not in version:
        raise ValueError(f"compiler version disagrees with pin: {version}")
    sources = [p for p in lean_root.rglob("*") if p.is_file() and ".lake" not in p.parts and (p.suffix == ".lean" or p.name in {"lean-toolchain", "lake-manifest.json"})]
    snapshot = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    with tempfile.TemporaryDirectory(prefix="po034-lean-") as temporary:
        work = Path(temporary)
        for source in sources:
            target = work / source.relative_to(lean_root)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.read_bytes())
        environment = dict(os.environ)
        environment["PATH"] = str(lake.parent) + os.pathsep + environment.get("PATH", "")
        for arguments in (["build"], ["env", "lean", "Census.lean"]):
            completed = subprocess.run([str(lake), *arguments], cwd=work, env=environment, capture_output=True, text=True, encoding="utf-8", timeout=timeout_seconds)
            if completed.returncode != 0:
                raise ValueError(f"fresh pinned Lean replay failed: {completed.stdout}\n{completed.stderr}")
        expected = parse_report(paper_dir)
        actual = _declarations(completed.stdout, f"Lean replay for {paper_dir.name}")
        if actual != expected:
            raise ValueError(f"Lean replay declaration mismatch for {paper_dir.name}")
    if snapshot != {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}:
        raise ValueError("proof sources changed during the fresh replay")


def main() -> int:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate Census.lean")
    mode.add_argument("--replay", action="store_true", help="run Lean and compare output")
    mode.add_argument("--check", action="store_true", help="check generated files (default)")
    parser.add_argument("--timeout-seconds", type=int, default=120)
    parser.add_argument("package_path", nargs="?", default=".", help="Paper directory path")
    args = parser.parse_args()

    paper_dir = Path(args.package_path).resolve()
    try:
        if args.write:
            write_census(paper_dir)
            print(f"OK {paper_dir.name}: generated Census.lean")
        elif args.replay:
            replay_census(paper_dir, args.timeout_seconds)
            print(f"OK {paper_dir.name}: replayed census successfully")
        else:
            check_census(paper_dir)
            print(f"OK {paper_dir.name}: Census.lean is up to date")
    except Exception as error:
        print(f"FAIL {paper_dir.name}: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```
