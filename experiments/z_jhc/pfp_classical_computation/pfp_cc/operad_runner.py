"""Coloured planar operad audit and WF56 host-executed body verification with unseen probes.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any

import yaml

from .canonical import sha256_bytes
from .oracles import (
    apply_swap_moves,
    canon_finite_wire,
    check_chart_family,
    eval_zero_sum_free,
    fs_cycle_mismatch,
)

REPO_ROOT = Path(__file__).resolve().parents[4]
PFP_OPERADS_DIR = REPO_ROOT / "experiments" / "pfp" / "operads" / "code"


def _ensure_pfp_operads() -> Any:
    if str(PFP_OPERADS_DIR) not in sys.path:
        sys.path.insert(0, str(PFP_OPERADS_DIR))
    import pfp_operads
    return pfp_operads


def _body_orbit_parity(inp: dict[str, Any]) -> bool:
    p = inp["partner_map"]
    k = inp["step"]
    a = inp["anchor"]
    cur = a
    for _ in range(k):
        cur = p[cur]
    covers = len({a, p[a]}) == len(p)
    return cur == inp["expected_state"] and covers == inp["expected_covers"]


def _body_swap_normalize(inp: dict[str, Any]) -> str | None:
    return apply_swap_moves(inp["word"], inp["moves"])


def _body_finite_wire_canon(inp: dict[str, Any]) -> list[str]:
    return canon_finite_wire(inp["support"])


def _body_fs_mismatch(inp: dict[str, Any]) -> int | None:
    return fs_cycle_mismatch(inp["n1"], inp["n2"])["first_mismatch_step"]


def _body_zero_sum_free_support(inp: dict[str, Any]) -> bool:
    return eval_zero_sum_free(inp["monoid_id"])["faithful_support_exists"]


def _body_chart_gluing(inp: dict[str, Any]) -> tuple[bool, bool]:
    res = check_chart_family(inp["num_charts"], inp["links"])
    return (res["two_colorable"], res["partner_descent_exists"])


def _body_coincidental_always_2121(inp: dict[str, Any]) -> str | None:
    """Deliberate WF56 decoy body that agrees on `1212` by coincidence but fails unseen probes."""
    return "2121"


OPERAD_BODIES: dict[str, dict[str, Any]] = {
    "orbit_parity_classify": {
        "fn": _body_orbit_parity,
        "public_cases": [
            ({"partner_map": [1, 0], "anchor": 0, "step": 2, "expected_state": 0, "expected_covers": True}, True),
        ],
        "unseen_probes": [
            ({"partner_map": [1, 0, 3, 2], "anchor": 0, "step": 7, "expected_state": 1, "expected_covers": False}, True),
            ({"partner_map": [1, 0, 3, 2], "anchor": 0, "step": 7, "expected_state": 1, "expected_covers": True}, False),
        ],
    },
    "chart_gluing_decide": {
        "fn": _body_chart_gluing,
        "public_cases": [
            ({"num_charts": 1, "links": []}, (True, True)),
        ],
        "unseen_probes": [
            ({"num_charts": 3, "links": [[0, False, 2, False], [2, True, 1, False], [1, True, 0, True]]}, (False, False)),
            ({"num_charts": 4, "links": [[0, False, 3, False], [0, True, 1, False], [1, True, 2, False], [2, True, 3, True]]}, (True, False)),
        ],
    },
    "disjoint_swap_normalize": {
        "fn": _body_swap_normalize,
        "public_cases": [
            ({"word": "1212", "moves": [0, 2]}, "2121"),
        ],
        "unseen_probes": [
            ({"word": "1122", "moves": [1, 0, 2]}, "2121"),
            ({"word": "12", "moves": [1]}, None),
        ],
    },
    "finite_wire_canon": {
        "fn": _body_finite_wire_canon,
        "public_cases": [
            ({"support": ["10", "10", "01"]}, ["01"]),
        ],
        "unseen_probes": [
            ({"support": ["101", "01", "101", "11", "01"]}, ["11"]),
        ],
    },
    "fs_generator_mismatch": {
        "fn": _body_fs_mismatch,
        "public_cases": [
            ({"n1": 2, "n2": 3}, 1),
        ],
        "unseen_probes": [
            ({"n1": 6, "n2": 4}, 3),
            ({"n1": 5, "n2": 5}, None),
        ],
    },
    "zero_sum_free_support_check": {
        "fn": _body_zero_sum_free_support,
        "public_cases": [
            ({"monoid_id": "Bool_OR"}, True),
        ],
        "unseen_probes": [
            ({"monoid_id": "F2_XOR"}, False),
            ({"monoid_id": "Int_Add"}, False),
            ({"monoid_id": "Tropical_Nat_Min"}, True),
        ],
    },
    "coincidental_swap_decoy": {
        "fn": _body_coincidental_always_2121,
        "public_cases": [
            ({"word": "1212", "moves": [0, 2]}, "2121"),
        ],
        "unseen_probes": [
            ({"word": "12", "moves": [0]}, "21"),
            ({"word": "12", "moves": [1]}, None),
        ],
    },
}


def verify_operad_body_with_probes(body_name: str, expected_fn_name: str) -> dict[str, Any]:
    """WF56 verification: check candidate body on public cases AND unseen host probes."""
    if body_name not in OPERAD_BODIES or expected_fn_name not in OPERAD_BODIES:
        return {"body": body_name, "status": "UNVERIFIED_CANDIDATE", "reason": "unknown body"}
    spec = OPERAD_BODIES[body_name]
    oracle_spec = OPERAD_BODIES[expected_fn_name]
    fn = spec["fn"]
    pub_ok = all(fn(inp) == exp for inp, exp in oracle_spec["public_cases"])
    probe_ok = all(fn(inp) == exp for inp, exp in oracle_spec["unseen_probes"])
    if pub_ok and probe_ok:
        status = "HOST_VERIFIED"
    else:
        status = "REFUSED"
    return {
        "body": body_name,
        "expected": expected_fn_name,
        "public_passed": pub_ok,
        "unseen_probes_passed": probe_ok,
        "status": status,
    }


def audit_operad_catalog(catalog_path: Path) -> dict[str, Any]:
    """Verify operad_catalog.yaml colours, planar wiring laws via `pfp_operads`, and WF56 bodies."""
    pfp_op = _ensure_pfp_operads()
    data = yaml.safe_load(catalog_path.read_text(encoding="utf-8"))
    valid_colours = set(data["colour_universe"])
    ops = data["operations"]
    colour_errors: list[str] = []
    seen_ids: set[str] = set()
    for op in ops:
        oid = op["id"]
        if oid in seen_ids:
            colour_errors.append(f"duplicate op id: {oid}")
        seen_ids.add(oid)
        if op["target"] not in valid_colours:
            colour_errors.append(f"{oid}: invalid target colour {op['target']}")
        for s in op["sources"]:
            if s not in valid_colours:
                colour_errors.append(f"{oid}: invalid source colour {s}")
        if len(op["sources"]) != op["arity"]:
            colour_errors.append(f"{oid}: arity mismatch")

    # Verify canonical planar graft & associativity using `pfp_operads`
    c_state = pfp_op.Colour.STATE
    c_code = pfp_op.Colour.CODE
    c_contract = pfp_op.Colour.CONTRACT
    c_proof = pfp_op.Colour.PROOF
    c_receipt = pfp_op.Colour.RECEIPT
    op_mark = pfp_op.OperadOp(
        op_id="OP_MARK_TO_LICENSE",
        inputs=(c_state, c_contract),
        output=c_proof,
        terms=pfp_op.Terms(holds_on=("T1_CarrierLicense",)),
    )
    op_supp = pfp_op.OperadOp(
        op_id="OP_SUPPORT_HOMOMORPHISM_TEST",
        inputs=(c_proof, c_code),
        output=c_receipt,
        terms=pfp_op.Terms(holds_on=("T3_ZeroSumFreeSemiring",)),
    )
    res_ok = pfp_op.compose_at(pfp_op.corolla(op_supp), 0, pfp_op.corolla(op_mark))
    if not isinstance(res_ok, pfp_op.Ok):
        raise RuntimeError(f"Expected valid planar graft, got {res_ok!r}")
    grafted = res_ok.value
    graft_sources = [c.value if hasattr(c, "value") else str(c) for c in grafted.leaf_colours]
    graft_target = grafted.op.output.value if hasattr(grafted.op.output, "value") else str(grafted.op.output)
    graft_digest_res = pfp_op.tree_digest(grafted)
    graft_digest = graft_digest_res.value if isinstance(graft_digest_res, pfp_op.Ok) else str(graft_digest_res)

    # Reject intentionally ill-typed composition (Proof output grafted into Code slot 1)
    res_bad = pfp_op.compose_at(pfp_op.corolla(op_supp), 1, pfp_op.corolla(op_mark))
    ill_typed_refused = isinstance(res_bad, pfp_op.Refusal)

    wf56_checks = [
        verify_operad_body_with_probes("orbit_parity_classify", "orbit_parity_classify"),
        verify_operad_body_with_probes("chart_gluing_decide", "chart_gluing_decide"),
        verify_operad_body_with_probes("disjoint_swap_normalize", "disjoint_swap_normalize"),
        verify_operad_body_with_probes("finite_wire_canon", "finite_wire_canon"),
        verify_operad_body_with_probes("fs_generator_mismatch", "fs_generator_mismatch"),
        verify_operad_body_with_probes("zero_sum_free_support_check", "zero_sum_free_support_check"),
        verify_operad_body_with_probes("coincidental_swap_decoy", "disjoint_swap_normalize"),
    ]
    all_core_ok = all(r["status"] == "HOST_VERIFIED" for r in wf56_checks[:-1])
    decoy_refused = wf56_checks[-1]["status"] == "REFUSED" and wf56_checks[-1]["public_passed"] and not wf56_checks[-1]["unseen_probes_passed"]

    return {
        "schema_id": "omega.pfp.operad-catalog-audit.v1",
        "authority_effect": "None",
        "catalog_sha256": sha256_bytes(catalog_path.read_bytes()),
        "operation_count": len(ops),
        "colour_errors": colour_errors,
        "planar_graft_check": {
            "composed_name": f"{grafted.op.op_id}(leaf_0={op_mark.op_id})",
            "sources": graft_sources,
            "target": graft_target,
            "tree_digest": graft_digest,
            "ill_typed_composition_refused": ill_typed_refused,
        },
        "wf56_body_probe_checks": wf56_checks,
        "all_checks_passed": (not colour_errors) and ill_typed_refused and all_core_ok and decoy_refused,
    }
