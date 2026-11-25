"""Coloured planar operad audit and WF56 host-executed body verification with unseen probes.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any

import yaml

from .canonical import is_exact_int, sha256_bytes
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


def _body_mark_license_check(inp: dict[str, Any]) -> bool:
    p = inp["partner_map"]
    a = inp["anchor"]
    if inp.get("frame") != "3c3e" or not isinstance(p, list) or not is_exact_int(a):
        return False
    n = len(p)
    if a < 0 or a >= n:
        return False
    for x in range(n):
        y = p[x]
        if not is_exact_int(y) or y < 0 or y >= n or y == x or p[y] != x:
            return False
    return len({a, p[a]}) == n


def _body_orbit_parity(inp: dict[str, Any]) -> bool:
    p = inp["partner_map"]
    k = inp["step"]
    a = inp["anchor"]
    cur = a
    for _ in range(k):
        cur = p[cur]
    covers = len({a, p[a]}) == len(p)
    return cur == inp["expected_state"] and covers == inp["expected_covers"]


def _body_chart_gluing(inp: dict[str, Any]) -> tuple[bool, bool]:
    res = check_chart_family(inp["num_charts"], inp["links"])
    return (res["two_colorable"], res["partner_descent_exists"])


def _body_swap_normalize(inp: dict[str, Any]) -> str | None:
    return apply_swap_moves(inp["word"], inp["moves"])


def _body_finite_wire_canon(inp: dict[str, Any]) -> list[str]:
    return canon_finite_wire(inp["support"])


def _body_fs_mismatch(inp: dict[str, Any]) -> int | None:
    return fs_cycle_mismatch(inp["n1"], inp["n2"])["first_mismatch_step"]


def _body_transcript_twin_split(inp: dict[str, Any]) -> int:
    queried = inp["queried"]
    return (max(queried) + 1) if queried else 0


def _body_fibre_pushforward_exact(inp: dict[str, Any]) -> Any:
    monoid_id = inp["monoid_id"]
    weights = inp["weights"]
    boundaries = inp["boundaries"]
    target = inp["target"]
    fibre = [w for w, b in zip(weights, boundaries) if b == target]
    if monoid_id == "Bool_OR":
        return any(bool(w) for w in fibre)
    if monoid_id == "Nat_Add":
        return sum(int(w) for w in fibre)
    if monoid_id == "Int_Add":
        return sum(int(w) for w in fibre)
    if monoid_id == "F2_XOR":
        acc = False
        for w in fibre:
            acc = acc ^ bool(w)
        return acc
    if monoid_id == "Tropical_Nat_Min":
        finite = [w for w in fibre if w is not None]
        return min(finite) if finite else None
    if monoid_id == "Z_i_Add":
        re_acc = 0
        im_acc = 0
        for re_v, im_v in fibre:
            re_acc += int(re_v)
            im_acc += int(im_v)
        return [re_acc, im_acc]
    raise ValueError(f"Unsupported monoid_id: {monoid_id!r}")


def _body_zero_sum_free_support(inp: dict[str, Any]) -> bool:
    return eval_zero_sum_free(inp["monoid_id"])["faithful_support_exists"]


def _body_grammar_cost_check(inp: dict[str, Any]) -> bool:
    return (
        isinstance(inp.get("grammar"), str)
        and inp["grammar"] in ("fnModel", "bqModel", "oOutLenModel")
        and is_exact_int(inp.get("step_cost"))
        and inp["step_cost"] > 0
        and isinstance(inp.get("endpoint_quotient"), bool)
    )


def _body_coincidental_always_2121(inp: dict[str, Any]) -> str | None:
    """Deliberate WF56 decoy body that agrees on `1212` by coincidence but fails unseen probes."""
    return "2121"


OPERAD_BODIES: dict[str, dict[str, Any]] = {
    "mark_license_check": {
        "fn": _body_mark_license_check,
        "public_cases": [
            ({"frame": "3c3e", "partner_map": [1, 0], "anchor": 0}, True),
        ],
        "unseen_probes": [
            ({"frame": "3c3e", "partner_map": [1, 0, 3, 2], "anchor": 0}, False),
            ({"frame": "bad", "partner_map": [1, 0], "anchor": 0}, False),
        ],
    },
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
    "transcript_twin_split": {
        "fn": _body_transcript_twin_split,
        "public_cases": [
            ({"queried": [0, 3]}, 4),
        ],
        "unseen_probes": [
            ({"queried": [0, 3, 5, 9]}, 10),
            ({"queried": []}, 0),
        ],
    },
    "fibre_pushforward_exact": {
        "fn": _body_fibre_pushforward_exact,
        "public_cases": [
            ({"monoid_id": "Nat_Add", "weights": [1, 1], "boundaries": ["D", "D"], "target": "D"}, 2),
        ],
        "unseen_probes": [
            ({"monoid_id": "Int_Add", "weights": [1, -1], "boundaries": ["D", "D"], "target": "D"}, 0),
            ({"monoid_id": "Tropical_Nat_Min", "weights": [None, 3, None], "boundaries": ["D", "D", "D"], "target": "D"}, 3),
            ({"monoid_id": "Z_i_Add", "weights": [[0, 1], [0, -1]], "boundaries": ["D", "D"], "target": "D"}, [0, 0]),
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
    "grammar_cost_check": {
        "fn": _body_grammar_cost_check,
        "public_cases": [
            ({"grammar": "fnModel", "step_cost": 1, "endpoint_quotient": False}, True),
        ],
        "unseen_probes": [
            ({"grammar": "bqModel", "step_cost": 0, "endpoint_quotient": True}, False),
            ({"grammar": "unknown", "step_cost": 1, "endpoint_quotient": False}, False),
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

OP_EXPECTED_SPEC_BY_ID: dict[str, dict[str, Any]] = {
    "OP_MARK_TO_LICENSE": {
        "sources": ("State", "Contract"),
        "target": "Proof",
        "arity": 2,
        "term_slot": "T1_CarrierLicense",
        "host_body": "mark_license_check",
    },
    "OP_ORBIT_PARITY_CLASSIFY": {
        "sources": ("State", "Code"),
        "target": "Proof",
        "arity": 2,
        "term_slot": "T1_CarrierLicense",
        "host_body": "orbit_parity_classify",
    },
    "OP_CHART_GLUING": {
        "sources": ("State", "Contract"),
        "target": "Audit",
        "arity": 2,
        "term_slot": "T1_CarrierLicense",
        "host_body": "chart_gluing_decide",
    },
    "OP_DISJOINT_SWAP_NORMALIZE": {
        "sources": ("Code", "Contract"),
        "target": "State",
        "arity": 2,
        "term_slot": "T2_RewriteAndCost",
        "host_body": "disjoint_swap_normalize",
    },
    "OP_FINITE_WIRE_CANON": {
        "sources": ("Code", "State"),
        "target": "Proof",
        "arity": 2,
        "term_slot": "T2_RewriteAndCost",
        "host_body": "finite_wire_canon",
    },
    "OP_FS_GENERATOR_BISIM": {
        "sources": ("Code", "Contract"),
        "target": "Receipt",
        "arity": 2,
        "term_slot": "T2_RewriteAndCost",
        "host_body": "fs_generator_mismatch",
    },
    "OP_TRANSCRIPT_PREFIX_SPLIT": {
        "sources": ("Proof", "State"),
        "target": "Audit",
        "arity": 2,
        "term_slot": "T2_RewriteAndCost",
        "host_body": "transcript_twin_split",
    },
    "OP_FIBRE_PUSHFORWARD": {
        "sources": ("Code", "Contract"),
        "target": "State",
        "arity": 2,
        "term_slot": "T3_ZeroSumFreeSemiring",
        "host_body": "fibre_pushforward_exact",
    },
    "OP_SUPPORT_HOMOMORPHISM_TEST": {
        "sources": ("Proof", "Code"),
        "target": "Receipt",
        "arity": 2,
        "term_slot": "T3_ZeroSumFreeSemiring",
        "host_body": "zero_sum_free_support_check",
    },
    "OP_GRAMMAR_COST_SEPARATION": {
        "sources": ("Contract", "Receipt"),
        "target": "Ledger",
        "arity": 2,
        "term_slot": "T4_BoundaryReadout",
        "host_body": "grammar_cost_check",
    },
}

OP_EXPECTED_BODY_BY_ID: dict[str, str] = {
    oid: str(spec["host_body"]) for oid, spec in OP_EXPECTED_SPEC_BY_ID.items()
}


def verify_operad_body_with_probes(
    body_name: str,
    expected_fn_name: str,
    *,
    op_id: str | None = None,
) -> dict[str, Any]:
    """WF56 verification: resolve `body_name` dynamically and check public + unseen host probes."""
    if expected_fn_name not in OPERAD_BODIES:
        rec = {
            "body": body_name,
            "expected": expected_fn_name,
            "public_passed": False,
            "unseen_probes_passed": False,
            "status": "UNSPECIFIED_OPERATION",
        }
        if op_id is not None:
            rec["op_id"] = op_id
        return rec
    if body_name not in OPERAD_BODIES:
        rec = {
            "body": body_name,
            "expected": expected_fn_name,
            "public_passed": False,
            "unseen_probes_passed": False,
            "status": "UNIMPLEMENTED_OR_MISSING_BODY",
        }
        if op_id is not None:
            rec["op_id"] = op_id
        return rec
    spec = OPERAD_BODIES[body_name]
    oracle_spec = OPERAD_BODIES[expected_fn_name]
    fn = spec["fn"]
    try:
        pub_ok = all(fn(inp) == exp for inp, exp in oracle_spec["public_cases"])
        probe_ok = all(fn(inp) == exp for inp, exp in oracle_spec["unseen_probes"])
    except Exception:
        pub_ok = False
        probe_ok = False
    status = "HOST_VERIFIED" if (pub_ok and probe_ok) else "REFUSED"
    rec = {
        "body": body_name,
        "expected": expected_fn_name,
        "public_passed": pub_ok,
        "unseen_probes_passed": probe_ok,
        "status": status,
    }
    if op_id is not None:
        rec["op_id"] = op_id
    return rec


def audit_operad_catalog(catalog_path: Path) -> dict[str, Any]:
    """Verify operad_catalog.yaml colours, host specs, parsed planar wiring laws, and every bound host_body."""
    pfp_op = _ensure_pfp_operads()
    data = yaml.safe_load(catalog_path.read_text(encoding="utf-8"))
    valid_colours = set(data["colour_universe"])
    colour_by_name = {c.value: c for c in pfp_op.Colour}
    ops = data["operations"]
    colour_errors: list[str] = []
    seen_ids: set[str] = set()
    catalog_body_checks: list[dict[str, Any]] = []
    parsed_ops: dict[str, Any] = {}

    for op in ops:
        oid = str(op["id"])
        if oid in seen_ids:
            colour_errors.append(f"duplicate op id: {oid}")
        seen_ids.add(oid)
        sources = list(op.get("sources") or [])
        target = str(op.get("target", ""))
        arity = op.get("arity")
        term_slot = str(op.get("term_slot", ""))

        if target not in valid_colours or target not in colour_by_name:
            colour_errors.append(f"{oid}: invalid target colour {target}")
        for s in sources:
            if s not in valid_colours or s not in colour_by_name:
                colour_errors.append(f"{oid}: invalid source colour {s}")
        if len(sources) != arity:
            colour_errors.append(f"{oid}: arity mismatch")

        host_spec = OP_EXPECTED_SPEC_BY_ID.get(oid)
        if host_spec is None:
            colour_errors.append(f"{oid}: unregistered operation id")
            expected_body = "__UNSPECIFIED__"
        else:
            expected_body = str(host_spec["host_body"])
            if tuple(sources) != host_spec["sources"]:
                colour_errors.append(
                    f"{oid}: sources mismatch (got {tuple(sources)}, expected {host_spec['sources']})"
                )
            if target != host_spec["target"]:
                colour_errors.append(
                    f"{oid}: target mismatch (got {target!r}, expected {host_spec['target']!r})"
                )
            if arity != host_spec["arity"]:
                colour_errors.append(f"{oid}: host arity mismatch (got {arity!r}, expected {host_spec['arity']!r})")
            if term_slot != host_spec["term_slot"]:
                colour_errors.append(
                    f"{oid}: term_slot mismatch (got {term_slot!r}, expected {host_spec['term_slot']!r})"
                )

        if target in colour_by_name and all(s in colour_by_name for s in sources):
            parsed_ops[oid] = pfp_op.OperadOp(
                op_id=oid,
                inputs=tuple(colour_by_name[s] for s in sources),
                output=colour_by_name[target],
                terms=pfp_op.Terms(holds_on=(term_slot,) if term_slot else ()),
            )

        catalog_body_checks.append(
            verify_operad_body_with_probes(str(op.get("host_body", "")), expected_body, op_id=oid)
        )

    missing_required = sorted(set(OP_EXPECTED_SPEC_BY_ID) - seen_ids)
    for mid in missing_required:
        colour_errors.append(f"missing required operation: {mid}")

    graft_valid = False
    ill_typed_refused = False
    graft_sources: list[str] = []
    graft_target = ""
    graft_digest = ""
    composed_name = "OP_SUPPORT_HOMOMORPHISM_TEST(leaf_0=OP_MARK_TO_LICENSE)"

    op_mark = parsed_ops.get("OP_MARK_TO_LICENSE")
    op_supp = parsed_ops.get("OP_SUPPORT_HOMOMORPHISM_TEST")
    if op_mark is None or op_supp is None:
        colour_errors.append("missing parsed operations required for planar graft check")
    else:
        res_ok = pfp_op.compose_at(pfp_op.corolla(op_supp), 0, pfp_op.corolla(op_mark))
        if isinstance(res_ok, pfp_op.Ok):
            graft_valid = True
            grafted = res_ok.value
            composed_name = f"{grafted.op.op_id}(leaf_0={op_mark.op_id})"
            graft_sources = [c.value if hasattr(c, "value") else str(c) for c in grafted.leaf_colours]
            graft_target = grafted.op.output.value if hasattr(grafted.op.output, "value") else str(grafted.op.output)
            graft_digest_res = pfp_op.tree_digest(grafted)
            graft_digest = graft_digest_res.value if isinstance(graft_digest_res, pfp_op.Ok) else str(graft_digest_res)
        else:
            colour_errors.append(f"planar graft OP_SUPPORT_HOMOMORPHISM_TEST(leaf_0=OP_MARK_TO_LICENSE) refused: {res_ok!r}")

        res_bad = pfp_op.compose_at(pfp_op.corolla(op_supp), 1, pfp_op.corolla(op_mark))
        ill_typed_refused = isinstance(res_bad, pfp_op.Refusal)

    decoy_check = verify_operad_body_with_probes(
        "coincidental_swap_decoy", "disjoint_swap_normalize", op_id="NEGATIVE_CONTROL_DECOY"
    )
    all_catalog_ok = bool(catalog_body_checks) and all(r["status"] == "HOST_VERIFIED" for r in catalog_body_checks)
    decoy_refused = (
        decoy_check["status"] == "REFUSED"
        and decoy_check["public_passed"]
        and not decoy_check["unseen_probes_passed"]
    )

    return {
        "schema_id": "omega.pfp.operad-catalog-audit.v1",
        "authority_effect": "None",
        "catalog_sha256": sha256_bytes(catalog_path.read_bytes()),
        "operation_count": len(ops),
        "verified_operation_count": sum(1 for r in catalog_body_checks if r["status"] == "HOST_VERIFIED"),
        "colour_errors": colour_errors,
        "planar_graft_check": {
            "composed_name": composed_name,
            "valid_graft_accepted": graft_valid,
            "sources": graft_sources,
            "target": graft_target,
            "tree_digest": graft_digest,
            "ill_typed_composition_refused": ill_typed_refused,
        },
        "wf56_body_probe_checks": catalog_body_checks,
        "negative_control_checks": [decoy_check],
        "all_checks_passed": (not colour_errors) and graft_valid and ill_typed_refused and all_catalog_ok and decoy_refused,
    }
