"""DDA0 First-Principles Hodge Solver & Trace Generator.

Implements the upgraded DDA_0 specification (Pass 3):
1. Discrete Helmholtz-Hodge split: Δω = Δ_E + Δ_C + Δ_H ∈ Im(d⁰) ⊕ Im(δ¹) ⊕ ℋ¹(K).
2. Distinguishes Gauge/Representative Repair (Δ_E) from Co-exact Boundary Closure (Δ_C).
3. Emits product-typed RuntimeStep records bound to AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import List, Tuple, Dict, Any, Optional

from .cochain import (
    CoboundaryComplex,
    apply_d0,
    apply_d1,
    gamma2_of,
    phi1_brute,
)
from .integer_lattice_solver import solve_integer_coexact_cvp, classify_h1_cohomology


def transpose(matrix: Tuple[Tuple[int, ...], ...]) -> Tuple[Tuple[int, ...], ...]:
    if not matrix:
        return ()
    n_rows = len(matrix)
    n_cols = len(matrix[0])
    return tuple(tuple(matrix[r][c] for r in range(n_rows)) for c in range(n_cols))

    return tuple(tuple(row[i] for row in matrix) for i in range(len(matrix[0])))


def apply_matrix(
    matrix: Tuple[Tuple[int, ...], ...], vector: Tuple[int, ...]
) -> Tuple[int, ...]:
    return tuple(
        sum(matrix[r][c] * vector[c] for c in range(len(vector)))
        for r in range(len(matrix))
    )


def lie_bracket(
    a: Tuple[Tuple[int, ...], ...], b: Tuple[Tuple[int, ...], ...]
) -> Tuple[Tuple[int, ...], ...]:
    """Computes Lie bracket [A, B] = AB - BA for two square endomorphism matrices."""
    from .cochain import mat_mul

    ab = mat_mul(a, b)
    ba = mat_mul(b, a)
    return tuple(
        tuple(ab[i][j] - ba[i][j] for j in range(len(a[0]))) for i in range(len(a))
    )


@dataclass(frozen=True)
class HodgeIncrement:
    """Discrete Helmholtz-Hodge increment: Δω = Δ_E + Δ_C + Δ_H."""

    delta_e: Tuple[int, ...]
    delta_c: Tuple[int, ...]
    delta_h: Tuple[int, ...]

    def __post_init__(self) -> None:
        if not (len(self.delta_e) == len(self.delta_c) == len(self.delta_h)):
            raise ValueError(
                "All Hodge increment components must have equal dimensions"
            )

    @property
    def total(self) -> Tuple[int, ...]:
        return tuple(
            e + c + h for e, c, h in zip(self.delta_e, self.delta_c, self.delta_h)
        )


@dataclass(frozen=True)
class RuntimeStepRecord:
    """Product-typed DDA_0 transition record bound to AuthorityEffect: None."""

    step_id: str
    macro_letter: str
    input_state: Tuple[int, ...]
    output_state: Tuple[int, ...]
    hodge_increment: HodgeIncrement
    struct_effect: str
    prov_effect: str
    loss_effect: Optional[str]
    control_effect: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError(
                f"DDA RuntimeStep must have authority_effect=='None', got '{self.authority_effect}'"
            )

    def input_hash(self) -> str:
        s = json.dumps(list(self.input_state), sort_keys=True)
        return hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]

    def output_hash(self) -> str:
        s = json.dumps(list(self.output_state), sort_keys=True)
        return hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]


class DdaHodgeEngine:
    """Runtime engine for discrete Helmholtz-Hodge step solving and trace generation."""

    def __init__(
        self, complex_obj: CoboundaryComplex, carrier_name: str = "Unspecified"
    ):
        self.complex = complex_obj
        self.carrier_name = carrier_name
        self.steps: List[RuntimeStepRecord] = []
        self.is_terminalized: bool = False

    def delta1(self) -> Tuple[Tuple[int, ...], ...]:
        """Returns coboundary map d1 transpose as co-differential δ1 matrix."""
        return transpose(self.complex.d1)

    def compute_coexact_closure_heuristic(
        self, omega: Tuple[int, ...]
    ) -> Tuple[int, ...]:
        """Diagnostic baseline 1D gradient-line search heuristic."""
        if self.complex.dim_c2 == 0:
            return tuple([0] * self.complex.dim_c1)

        d1_omega = apply_d1(self.complex, list(omega))
        if all(x == 0 for x in d1_omega):
            return tuple([0] * self.complex.dim_c1)

        coexact_dir = apply_matrix(self.delta1(), tuple(d1_omega))
        best_delta_c = tuple([0] * self.complex.dim_c1)
        best_gamma = gamma2_of(self.complex, list(omega))

        for k in range(-5, 6):
            if k == 0:
                continue
            cand_delta = tuple(-k * v for v in coexact_dir)
            cand_state = tuple(w + d for w, d in zip(omega, cand_delta))
            cand_gamma = gamma2_of(self.complex, list(cand_state))
            if cand_gamma < best_gamma:
                best_gamma = cand_gamma
                best_delta_c = cand_delta

        return best_delta_c

    def compute_coexact_closure(self, omega: Tuple[int, ...]) -> Tuple[int, ...]:
        """Finds co-exact integer increment Δ_C ∈ Im(δ¹) that minimizes face defect Γ₂ = ‖d₁(ω + Δ_C)‖₁
        using the HNF/SNF integer lattice CVP/ILP solver.
        """
        res = solve_integer_coexact_cvp(self.complex, omega, search_radius=4)
        return res.delta_c

    def compute_exact_gauge(self, omega: Tuple[int, ...]) -> Tuple[int, ...]:
        """Finds gauge increment Δ_E ∈ Im(d0) that minimizes ‖ω + Δ_E‖₁."""
        if self.complex.dim_c0 == 0:
            return tuple([0] * self.complex.dim_c1)

        best_delta_e = tuple([0] * self.complex.dim_c1)
        best_norm = sum(abs(x) for x in omega)

        from itertools import product

        ranges = [range(-3, 4) for _ in range(self.complex.dim_c0)]
        for alpha in product(*ranges):
            d0a = tuple(apply_d0(self.complex, list(alpha)))
            cand_state = tuple(w - d for w, d in zip(omega, d0a))
            cand_norm = sum(abs(x) for x in cand_state)
            if cand_norm < best_norm:
                best_norm = cand_norm
                best_delta_e = tuple(-d for d in d0a)

        return best_delta_e

    def solve_step(
        self, current_omega: Tuple[int, ...]
    ) -> Tuple[Tuple[int, ...], RuntimeStepRecord]:
        if self.is_terminalized:
            raise RuntimeError("Engine is terminalized.")

        step_idx = len(self.steps) + 1
        step_id = f"DDA0_STEP_{step_idx:03d}"

        phi_before = phi1_brute(self.complex, list(current_omega), c0_radius=3)

        # 1. Check co-exact closure first (reduces Γ₂)
        delta_c = self.compute_coexact_closure(current_omega)

        # 2. Check exact gauge adjustment (leaves Γ₂ invariant, minimizes ‖ω‖₁)
        omega_after_c = tuple(w + c for w, c in zip(current_omega, delta_c))
        delta_e = self.compute_exact_gauge(omega_after_c)

        # 3. Harmonic / Torsion residual extraction via SNF H1 classification
        omega_next = tuple(
            w + c + e for w, c, e in zip(current_omega, delta_c, delta_e)
        )
        h1_class = classify_h1_cohomology(self.complex, omega_next)
        delta_h = tuple([0] * self.complex.dim_c1)
        if h1_class.is_closed and (
            h1_class.is_torsion_residual or h1_class.h1_free_betti > 0
        ):
            delta_h = omega_next

        hodge_inc = HodgeIncrement(delta_e=delta_e, delta_c=delta_c, delta_h=delta_h)

        # Assign macro letter based on Hodge update
        if any(c != 0 for c in delta_c):
            macro = "C_close"  # Co-exact boundary closure
            struct_eff = "CoexactClosure"
        elif any(e != 0 for e in delta_e):
            macro = "E"  # Exact gauge repair
            struct_eff = "ExactGaugeRepair"
        elif h1_class.is_torsion_residual:
            macro = "R"  # Torsion residual projection
            struct_eff = f"TorsionResidual{h1_class.torsion_coords}"
        elif phi_before > 0 or h1_class.h1_free_betti > 0:
            macro = "R"  # Harmonic residual routing
            struct_eff = "HarmonicResidual"
        else:
            macro = "T"  # Terminalization
            struct_eff = "Terminalized"
            self.is_terminalized = True

        rec = RuntimeStepRecord(
            step_id=step_id,
            macro_letter=macro,
            input_state=current_omega,
            output_state=omega_next,
            hodge_increment=hodge_inc,
            struct_effect=struct_eff,
            prov_effect=f"Receipt_{step_id}",
            loss_effect=None,
            control_effect="Continue" if macro != "T" else "Terminal",
            authority_effect="None",
        )
        self.steps.append(rec)
        return omega_next, rec

    def solve_full(
        self, initial_omega: Tuple[int, ...], max_steps: int = 5
    ) -> Dict[str, Any]:
        curr = initial_omega
        for _ in range(max_steps):
            if self.is_terminalized:
                break
            curr, _ = self.solve_step(curr)

        if not self.is_terminalized:
            # Emit final T step
            self.solve_step(curr)

        tape_str = " · ".join(s.macro_letter for s in self.steps)
        return {
            "carrier": self.carrier_name,
            "initial_state": initial_omega,
            "final_state": curr,
            "final_gamma2": gamma2_of(self.complex, list(curr)),
            "final_phi1": phi1_brute(self.complex, list(curr), c0_radius=3),
            "step_count": len(self.steps),
            "macro_tape": tape_str,
            "all_authority_none": all(s.authority_effect == "None" for s in self.steps),
            "steps": [
                {
                    "step_id": s.step_id,
                    "macro": s.macro_letter,
                    "input": s.input_state,
                    "output": s.output_state,
                    "delta_c (Co-exact)": s.hodge_increment.delta_c,
                    "delta_e (Gauge)": s.hodge_increment.delta_e,
                    "delta_h (Harmonic)": s.hodge_increment.delta_h,
                    "authority": s.authority_effect,
                }
                for s in self.steps
            ],
        }


# --- Round 3 & 4: dg-Lie Maurer-Cartan Deformation Controller ---


def mat_add(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    n = len(a)
    m = len(a[0]) if n > 0 else 0
    return [[a[i][j] + b[i][j] for j in range(m)] for i in range(n)]


def mat_is_zero(a: Sequence[Sequence[int]]) -> bool:
    return all(x == 0 for row in a for x in row)


def mc_obstruction(
    d0: Sequence[Sequence[int]],
    d1: Sequence[Sequence[int]],
    mu0: Sequence[Sequence[int]],
    mu1: Sequence[Sequence[int]],
) -> List[List[int]]:
    """Computes Maurer-Cartan obstruction O(μ) = d¹ μ⁰ + μ¹ d⁰ + μ¹ μ⁰.
    Valid cochain deformation iff O(μ) == 0 and original d¹ d⁰ == 0.
    """
    from .cochain import mat_mul

    term1 = mat_mul(d1, mu0)
    term2 = mat_mul(mu1, d0)
    term3 = mat_mul(mu1, mu0)
    return mat_add(mat_add(term1, term2), term3)


def classify_deformation(
    d0: Sequence[Sequence[int]],
    d1: Sequence[Sequence[int]],
    mu0: Sequence[Sequence[int]],
    mu1: Sequence[Sequence[int]],
) -> str:
    """Classifies a cochain deformation μ under the Maurer-Cartan obstruction equation."""
    from .cochain import mat_mul

    if d0 and d1 and not mat_is_zero(mat_mul(d1, d0)):
        return "ORIGINAL_COMPLEX_INVALID"

    linear = mat_add(mat_mul(d1, mu0), mat_mul(mu1, d0))
    quadratic = mat_mul(mu1, mu0)
    total = mat_add(linear, quadratic)

    if mat_is_zero(total):
        return "MC_VALID_DEFORMATION"
    if mat_is_zero(linear) and not mat_is_zero(quadratic):
        return "SECOND_ORDER_OBSTRUCTION"
    return "FIRST_ORDER_OBSTRUCTION"


# --- Round 3 & 4: Receipt DAG Normalization for Strong Trace Monoids ---


@dataclass(frozen=True)
class ReceiptDagNode:
    schema: str  # "DDA_RECEIPT_NODE_V1"
    kind: str  # "base" | "step" | "merge" | "terminal"
    payload_hash: str
    causal_parent_hashes: Tuple[str, ...]  # sorted
    node_hash: str


@dataclass(frozen=True)
class StepPayload:
    carrier_hash: str
    input_state_hash: str
    output_state_hash: str
    hodge_increment_hash: str
    diagnostic_before_hash: str
    diagnostic_after_hash: str
    loss_effect_hash: str
    control_effect: str
    authority_effect: str
    read_set: Tuple[str, ...]
    write_set: Tuple[str, ...]
    witness_hash: str
    payload_kind: str


def compute_dag_cid(
    schema: str, kind: str, payload_dict: dict, parents: Tuple[str, ...]
) -> str:
    canonical = json.dumps(
        {
            "schema": schema,
            "kind": kind,
            "payload": payload_dict,
            "parents": sorted(parents),
        },
        sort_keys=True,
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def base_receipt_node(state_hash: str) -> ReceiptDagNode:
    payload = {"state_hash": state_hash, "authority_effect": "None"}
    p_hash = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()[:16]
    n_hash = compute_dag_cid("DDA_RECEIPT_NODE_V1", "base", payload, ())
    return ReceiptDagNode(
        schema="DDA_RECEIPT_NODE_V1",
        kind="base",
        payload_hash=p_hash,
        causal_parent_hashes=(),
        node_hash=n_hash,
    )


def step_node(
    base: ReceiptDagNode,
    read_set: Tuple[str, ...],
    write_set: Tuple[str, ...],
    payload_kind: str,
    parents: Optional[Tuple[str, ...]] = None,
    extra_payload: Optional[Dict[str, Any]] = None,
) -> ReceiptDagNode:
    p_parents = parents if parents is not None else (base.node_hash,)
    payload_dict = {
        "read_set": sorted(read_set),
        "write_set": sorted(write_set),
        "payload_kind": payload_kind,
        "authority_effect": "None",
    }
    if extra_payload:
        payload_dict.update(extra_payload)

    p_hash = hashlib.sha256(
        json.dumps(payload_dict, sort_keys=True).encode("utf-8")
    ).hexdigest()[:16]
    n_hash = compute_dag_cid("DDA_RECEIPT_NODE_V1", "step", payload_dict, p_parents)
    return ReceiptDagNode(
        schema="DDA_RECEIPT_NODE_V1",
        kind="step",
        payload_hash=p_hash,
        causal_parent_hashes=tuple(sorted(p_parents)),
        node_hash=n_hash,
    )


def receipt_dag_root(base: ReceiptDagNode, nodes: Sequence[ReceiptDagNode]) -> str:
    sorted_node_hashes = sorted([n.node_hash for n in nodes])
    payload = {"base": base.node_hash, "nodes": sorted_node_hashes}
    return compute_dag_cid("DDA_RECEIPT_DAG_V1", "merge", payload, (base.node_hash,))


def run_dda_hodge_solver_demo() -> Dict[str, Any]:
    """Runs DDA_0 solver over two canonical complexes:
    1. LGGR Triangle with non-zero face defect Γ₂ > 0 (Co-exact closure demo).
    2. Path Graph with exact gauge updates.
    """
    # Demo 1: LGGR Triangle with initial defect field (1, 1, 1), Γ₂ = 3
    tri_cx = CoboundaryComplex.triangle_lggr_z2()
    solver_tri = DdaHodgeEngine(tri_cx, "LGGR_Triangle")
    res_tri = solver_tri.solve_full((1, 1, 1))

    # Demo 2: Path Graph with potential gauge offset (2, 2)
    path_cx = CoboundaryComplex.path_graph_exact(3)
    solver_path = DdaHodgeEngine(path_cx, "Path_Graph_N3")
    res_path = solver_path.solve_full((2, 2))

    return {
        "solver_version": "DDA_0_v1.0",
        "lggr_triangle_results": res_tri,
        "path_graph_results": res_path,
    }


if __name__ == "__main__":
    import json

    out = run_dda_hodge_solver_demo()
    print(json.dumps(out, indent=2))
