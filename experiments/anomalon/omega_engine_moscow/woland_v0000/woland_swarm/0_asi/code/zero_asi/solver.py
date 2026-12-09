"""Unified 3-phase Woland Zero-ASI Solver (Phase 1 WIR -> Phase 2 Repair -> Phase 3 Structure + DDC Tape)."""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Optional, Sequence

from .conflict_chromatic import minimum_report_width_check
from .open_terms_bisim import (
    FiniteAdaptiveSystem,
    check_pair,
    make_destructive_two_bit_system,
    make_lamp_system,
    make_open_terms_witness_system,
)
from .quantum_finite import (
    Matrix,
    apply,
    authority_envelope,
    edge_swap,
    maxent_qubit,
    path_laplacian,
    ridge_weights,
    squared_uniform_overlap,
    tripotent_identity_holds,
)
from .types import (
    AUTHORITY_EFFECT,
    DdcTapeEntry,
    DiagnosticMasses,
    Refusal,
    ZeroAsiReceipt,
    require_fraction,
    require_int,
)
from .witness_tower import (
    StepRequest,
    budget_covers,
    fiber_descent,
    one_step,
    triangle_boundary,
)


@dataclass(frozen=True)
class ProblemEnvelope:
    """Explicit input terms envelope before running Phase 1 / Phase 2 / Phase 3."""

    problem_id: str
    report: dict[str, str]
    demand: dict[str, str]
    step_request: StepRequest
    triangle_coeffs: Optional[tuple[int, int, int]] = None
    tasks_info: Optional[tuple[int, Sequence[Sequence[tuple[int, Any]]], Sequence[Any]]] = None
    adaptive_pair: Optional[tuple[FiniteAdaptiveSystem[Any, Any], Any, Any]] = None
    quantum_rule: Optional[Matrix] = None
    lift_costs: tuple[int, ...] = ()
    budget: int = 0
    phi_1_hint: Fraction = field(default_factory=lambda: Fraction(0))


def _compute_masses(envelope: ProblemEnvelope, descent_ok: bool) -> DiagnosticMasses:
    phi_1 = require_fraction(envelope.phi_1_hint, "phi_1_hint")
    if not descent_ok and phi_1 == 0:
        phi_1 = Fraction(1)
    gamma_2 = Fraction(0)
    if envelope.triangle_coeffs is not None:
        coeffs = envelope.triangle_coeffs
        gamma_2 = Fraction(abs(coeffs[0] + coeffs[1] + coeffs[2]), 1)
    return DiagnosticMasses(phi_1=phi_1, gamma_2=gamma_2)


def solve_problem(envelope: ProblemEnvelope) -> ZeroAsiReceipt:
    """Run Phase 1 (WIR) -> Phase 2 (Repair) -> Phase 3 (Structure / Seal) strictly fail-closed."""
    tape: list[DdcTapeEntry] = []

    # Phase 1: WIR / Obstruction detection
    tape.append(DdcTapeEntry(letter="E", phase=1, summary=f"Envelope declared for {envelope.problem_id}"))
    descent = fiber_descent(envelope.report, envelope.demand)
    findings: dict[str, Any] = {"fiber_descent": descent}

    if envelope.tasks_info is not None:
        n_v, tasks, rho = envelope.tasks_info
        findings["chromatic_check"] = minimum_report_width_check(n_v, tasks, rho)

    if envelope.adaptive_pair is not None:
        sys_a, s0, t0 = envelope.adaptive_pair
        findings["adaptive_check"] = check_pair(sys_a, s0, t0)

    if envelope.quantum_rule is not None:
        findings["quantum_tripotent"] = tripotent_identity_holds(envelope.quantum_rule)

    masses = _compute_masses(envelope, bool(descent["constant_on_fibers"]))
    tape.append(DdcTapeEntry(letter="C", phase=1, summary=f"Checked carrier & masses {masses.to_dict()}"))
    tape.append(DdcTapeEntry(letter="I", phase=1, summary="Isolated witness & boundary invariants"))

    # Phase 2: Repair / Witness Tower step
    tower_result = one_step(envelope.step_request)
    if tower_result["move"] == "refuse":
        tape.append(DdcTapeEntry(letter="M", phase=2, summary=f"Refused: {tower_result['reason']}"))
        tape.append(DdcTapeEntry(letter="T", phase=3, summary="Terminal refusal under declared terms"))
        status = "REFUSED"
    else:
        tape.append(DdcTapeEntry(letter="D", phase=2, summary=f"Witness-tower move accepted: {tower_result['move']}"))
        # Phase 3: Budget & structural lift
        try:
            require_int(envelope.budget, "budget")
            ok_budget = budget_covers(envelope.budget, envelope.lift_costs)
        except Refusal as exc:
            tape.append(DdcTapeEntry(letter="M", phase=3, summary=f"Budget refused: {exc.code}"))
            return ZeroAsiReceipt(
                problem_id=envelope.problem_id,
                status="BUDGET_REFUSED",
                masses=masses,
                tape=tuple(tape),
                findings=findings,
                tower_result=tower_result,
                authority_effect=AUTHORITY_EFFECT,
                authorized=False,
                proposal_is_execution=False,
            )
        findings["budget_covers"] = ok_budget
        if not ok_budget:
            tape.append(DdcTapeEntry(letter="M", phase=3, summary="Cost exceeds declared lift budget"))
            status = "OVER_BUDGET"
        else:
            tape.append(DdcTapeEntry(letter="T", phase=3, summary="Closed finite check with AuthorityEffect=None"))
            status = "PASS"

    return ZeroAsiReceipt(
        problem_id=envelope.problem_id,
        status=status,
        masses=masses,
        tape=tuple(tape),
        findings=findings,
        tower_result=tower_result,
        authority_effect=AUTHORITY_EFFECT,
        authorized=False,
        proposal_is_execution=False,
    )


def run_integrated_suite() -> dict[str, Any]:
    """Execute the integrated verification bundle spanning all three source programs."""
    # 1. Unified DDC solve on a witnessed-clear discharge + C5 conflict lower bound
    c5_tasks = [[(i, 0), ((i + 1) % 5, 1)] for i in range(5)]
    env_ok = ProblemEnvelope(
        problem_id="integrated_c5_witness_clear",
        report={"a": "r0", "b": "r1"},
        demand={"a": "0", "b": "1"},
        step_request=StepRequest(
            move="discharge",
            previous=frozenset({"obs_c5"}),
            discharged=frozenset({"obs_c5"}),
            repair="witnessed_clear",
            report=(("a", "r0"), ("b", "r1")),
            answer=(("a", "0"), ("b", "1")),
            judge_reads_same_report=True,
            external_judge=True,
        ),
        triangle_coeffs=(1, 1, 1),
        tasks_info=(5, c5_tasks, [0, 1, 0, 1, 2]),
        quantum_rule=edge_swap(4, 0, 1),
        lift_costs=(1, 1),
        budget=2,
    )
    res_ok = solve_problem(env_ok)

    # 2. Split-fiber refusal under external judge reading same report
    env_refuse = ProblemEnvelope(
        problem_id="integrated_split_fiber_refusal",
        report={"x": "r", "y": "r"},
        demand={"x": "0", "y": "1"},
        step_request=StepRequest(
            move="discharge",
            previous=frozenset({"need"}),
            discharged=frozenset({"need"}),
            repair="witnessed_clear",
            report=(("x", "r"), ("y", "r")),
            answer=(("x", "0"), ("y", "1")),
            judge_reads_same_report=True,
            external_judge=True,
        ),
    )
    res_refuse = solve_problem(env_refuse)

    # 3. OpenTerms finite window + lamp + destructive two-bit complementarity checks
    ot_sys = make_open_terms_witness_system(max_addr=3)
    ot_sealed = check_pair(ot_sys, (None, False, 0), (None, True, 0))
    ot_revealed = check_pair(ot_sys, (None, True, 0), (1, True, 0))
    lamp_sep = check_pair(make_lamp_system(), (True, False), (False, False))
    destr_sys = make_destructive_two_bit_system()
    destr_sep = check_pair(destr_sys, (True, False), (False, True))

    # 4. QM Reasoner exact arithmetic summary
    lap_path = path_laplacian()
    const_zero = apply(lap_path, [Fraction(1), Fraction(1), Fraction(1)])
    rw = ridge_weights()
    maxent = maxent_qubit(Fraction(1, 2))
    auth_none = authority_envelope("none", "0_asi_suite")

    return {
        "program": "0_asi",
        "authority_effect": AUTHORITY_EFFECT,
        "authorized": False,
        "proposal_is_execution": False,
        "provenance": "VerifierProduced",
        "integrated_pass": res_ok.to_dict(),
        "integrated_refusal": res_refuse.to_dict(),
        "open_terms_and_bisim": {
            "sealed_blind_status": ot_sealed["status"],
            "revealed_addr1_status": ot_revealed["status"],
            "lamp_wired_status": lamp_sep["status"],
            "destructive_two_bit_status": destr_sep["status"],
        },
        "quantum_checks": {
            "path_constant_zero_mode": [str(x) for x in const_zero],
            "ridge_weights": [str(x) for x in rw],
            "maxent_half": [str(x) for x in maxent],
            "overlap_equal": str(squared_uniform_overlap({0, 1}, {0, 1})),
            "envelope": list(auth_none),
        },
    }
