"""C016, C028, C029: the two checkers agree on every judge case and hostile mutation.

M5 (2026-10-27) logged CHECKER_DEFECT on these three because the second checker graded
only the verdict or the optimum and ignored (or crashed on) the answer's certificate.
"""

import copy
import importlib
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
PACKETS = {
    "c016": (
        "omega_engine_pfp/tests/demo_004/b_cohomology/c016_cohomology_ring_cup_products",
        ("algebraic_cup_checker", "check_algebraic_cup_certificate"),
        ("independent_checker", "check_independent_cup_products"),
    ),
    "c028": (
        "omega_engine_pfp/tests/demo_004/c_quantum/c028_jordan_wigner_majorana_mapping",
        ("exact_checker", "verify_exact"),
        ("independent_checker", "verify_independent"),
    ),
    "c029": (
        "omega_engine_pfp/tests/demo_004/c_quantum/c029_surface_code_min_weight_decoding",
        ("exact_checker", "verify_exact"),
        ("independent_checker", "verify_independent"),
    ),
}


def packet(key):
    rel, *judges = PACKETS[key]
    module = rel.replace("/", ".")
    checkers = [
        getattr(importlib.import_module(f"{module}.judge_packet.checkers.{m}"), f)
        for m, f in judges
    ]
    solve = importlib.import_module(f"{module}.reference_solver.solver").solve

    def answer(case):
        value = solve(case)
        return value[0] if isinstance(value, tuple) else value

    return ROOT / rel, checkers, answer


def verdicts(checkers, case, answer):
    return [bool(check(case, answer)[0]) for check in checkers]


def case_file(key, name):
    root, _, _ = packet(key)
    return json.loads(next((root / "judge_packet/cases").rglob(name)).read_text())


@pytest.mark.parametrize("key", sorted(PACKETS))
def test_both_checkers_accept_every_reference_answer_and_reject_every_mutation(key):
    root, checkers, answer = packet(key)
    for path in sorted((root / "judge_packet/cases").rglob("*.json")):
        case = json.loads(path.read_text())
        assert verdicts(checkers, case, answer(case)) == [True, True], path.name
    mutations = sorted((root / "judge_packet/mutation_suite").rglob("*.json"))
    assert mutations
    for path in mutations:
        fixture = json.loads(path.read_text())
        bad = next(fixture[k] for k in ("mutated_answer", "corrupted_result") if k in fixture)
        assert verdicts(checkers, fixture["case"], bad) == [False, False], path.name


def test_c028_short_pauli_strings_are_rejected_by_both_without_a_crash():
    _, checkers, answer = packet("c028")
    case = case_file("c028", "base_04.json")
    bad = copy.deepcopy(answer(case))
    bad["majoranas"] = [m[:-1] for m in bad["majoranas"][:4]]
    bad["hamiltonian"] = [[p[:-1], c] for p, c in bad["hamiltonian"]]
    assert verdicts(checkers, case, bad) == [False, False]


def test_c016_right_ranks_with_a_non_cocycle_basis_are_rejected_by_both():
    _, checkers, answer = packet("c016")
    root, _, _ = packet("c016")
    for path in sorted((root / "judge_packet/cases/base").glob("*.json")):
        case = json.loads(path.read_text())
        good = answer(case)
        if good.get("status") == "SOLVED" and good["X"].get("basis_p"):
            break
    bad = copy.deepcopy(good)
    cochain = bad["X"]["basis_p"][0]
    # Every edge of the triangulated X lies in a triangle, so adding one elementary
    # cochain to a cocycle leaves a cochain whose coboundary is not zero.
    edge = next(str(list(e)) for e in case_edges(case) if str(list(e)) not in cochain)
    cochain[edge] = "1"
    assert verdicts(checkers, case, bad) == [False, False]


def case_edges(case):
    edges = set()
    for simplex in case["X"]["maximal_simplices"]:
        verts = sorted(simplex)
        edges.update((a, b) for i, a in enumerate(verts) for b in verts[i + 1 :])
    return sorted(edges)


def test_c029_optimal_correction_with_a_wrong_dual_count_is_rejected_by_both():
    _, checkers, answer = packet("c029")
    root, _, _ = packet("c029")
    for path in sorted((root / "judge_packet/cases").glob("base_*.json")):
        case = json.loads(path.read_text())
        good = answer(case)
        if good.get("status") == "SOLVED" and good["certificate"]["vertex_duals"]:
            break
    bad = copy.deepcopy(good)
    bad["certificate"]["vertex_duals"] = bad["certificate"]["vertex_duals"] * 2
    assert verdicts(checkers, case, bad) == [False, False]
