"""Migrated finite checks (S1-S9) from anomalon_pedagogy/aps/check_examples.py.

Finite arithmetic/numerical checks only; not a derivation of QM or an upstream Lean replay.
"""

from fractions import Fraction as F
from itertools import product
from math import cos, pi, sqrt
import cmath
import json


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def run_checks():
    checks = []

    # S1: exact L1 triangle residual identity r01 + r12 - r02 = 2 and attaining witnesses.
    costs = []
    for heights in product(range(-2, 4), repeat=3):
        a, b, c = map(F, heights)
        r = (1 - (b - a), 1 - (c - b), -(c - a))
        assert r[0] + r[1] - r[2] == 2
        costs.append(sum(abs(x) for x in r))
    assert min(costs) == 2
    checks.append("S1: exact residual identity and attaining witnesses (min L1 cost = 2)")

    # S2: nonnegative score normalization with zero-total and negative rejection.
    def normalize(scores):
        if any(x < 0 for x in scores) or sum(scores) == 0:
            raise ValueError("nonnegative scores with positive total required")
        return [F(x, sum(scores)) for x in scores]

    assert normalize([3, 1]) == normalize([6, 2]) == [F(3, 4), F(1, 4)]
    for bad in ([0, 0], [-1, 2]):
        try:
            normalize(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid score accepted")
    assert normalize([1, 2]) != normalize([1, 4])
    checks.append("S2: score normalization and rejected undefined/negative inputs")

    # S3: equal path weights (50:50) with distinct Hadamard readouts.
    def mixed(state):
        a, b = state
        return [(a + b) / sqrt(2), (a - b) / sqrt(2)]

    for sign, expected in ((1, [1, 0]), (-1, [0, 1])):
        result = mixed([1 / sqrt(2), sign / sqrt(2)])
        assert all(abs(abs(z) ** 2 - target) < 1e-12 for z, target in zip(result, expected))
    checks.append("S3: equal path weights, distinct Hadamard readouts")

    # S4: stated phase/mixer formula in the two-state model.
    for w in (0.1, 0.5, 0.9):
        for phase in (0, pi / 2, pi):
            result = mixed([sqrt(w), sqrt(1 - w) * cmath.exp(1j * phase)])
            assert abs(abs(result[0]) ** 2 - (0.5 + sqrt(w * (1 - w)) * cos(phase))) < 1e-12
    checks.append("S4: stated phase/mixer formula in the two-state model")

    # S5: unequal-prior visibility and pure-marker trace-norm distinguishability (V^2 + D^2 = 1).
    for w in (0.1, 0.5, 0.9):
        for g in (0, 0.5, 1):
            e0, e1 = [1, 0], [g, sqrt(1 - g * g)]
            p = [
                sum(abs(sqrt(w) * x + sign * sqrt(1 - w) * y) ** 2 / 2 for x, y in zip(e0, e1))
                for sign in (1, -1)
            ]
            v = (max(p) - min(p)) / (max(p) + min(p))
            a = w - (1 - w) * g * g
            b = -(1 - w) * g * sqrt(1 - g * g)
            d = -(1 - w) * (1 - g * g)
            gap = sqrt((a - d) ** 2 + 4 * b * b)
            distinguishability = abs((a + d + gap) / 2) + abs((a + d - gap) / 2)
            assert abs(v - 2 * sqrt(w * (1 - w)) * g) < 1e-12
            assert abs(v * v + distinguishability**2 - 1) < 1e-12
    checks.append("S5: unequal-prior visibility and pure-marker trace-norm distinguishability")

    # S6: exact rational channel K0=diag(1,3/5), K1=diag(0,4/5), 4x4 unitary dilation, and decay.
    k = [[[F(1), F(0)], [F(0), F(3, 5)]], [[F(0), F(0)], [F(0), F(4, 5)]]]
    u = [[F(int(i == j)) for j in range(4)] for i in range(4)]
    u[2][2], u[2][3], u[3][2], u[3][3] = F(3, 5), F(-4, 5), F(4, 5), F(3, 5)
    assert matmul(transpose(u), u) == [[F(int(i == j)) for j in range(4)] for i in range(4)]

    def channel(rho):
        terms = [matmul(matmul(op, rho), transpose(op)) for op in k]
        return [[sum(t[i][j] for t in terms) for j in range(2)] for i in range(2)]

    for i, j in product(range(2), repeat=2):
        basis = [[F(int(a == i and b == j)) for b in range(2)] for a in range(2)]
        joint = [[F(0) for _ in range(4)] for _ in range(4)]
        joint[2 * i][2 * j] = 1
        evolved = matmul(matmul(u, joint), transpose(u))
        reduced = [[sum(evolved[2 * a + e][2 * b + e] for e in range(2)) for b in range(2)] for a in range(2)]
        assert reduced == channel(basis)
        assert matmul(matmul(transpose(u), evolved), u) == joint
    rho = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
    coherence, readout = [], []
    for _ in range(4):
        coherence.append(rho[0][1])
        readout.append(sum(map(sum, rho)) / 2)
        rho = channel(rho)
    assert coherence == [F(1, 2), F(3, 10), F(9, 50), F(27, 250)]
    assert readout == [F(1), F(4, 5), F(17, 25), F(76, 125)]
    for phase in (0, pi / 2, pi):
        assert abs(0.5 * ((1 + cos(phase)) / 2 + (1 - cos(phase)) / 2) - 0.5) < 1e-12
    checks.append("S6: exact rational channel/dilation, inverse, coherence decay, and eraser subsets")

    # S7: relative-vector normalization retains phase factor.
    amplitude = 1j * sqrt(0.3)
    assert abs(amplitude / abs(amplitude) - 1j) < 1e-12
    checks.append("S7: relative-vector normalization retains phase convention")

    # S8: exact rational-candidate exclusions for 5x^2 - 5x + 1 = 0.
    for candidate in (F(1), F(-1), F(1, 5), F(-1, 5)):
        assert 5 * candidate * candidate - 5 * candidate + 1 != 0
    roots = [(5 + sqrt(5)) / 10, (5 - sqrt(5)) / 10]
    assert abs(sum(roots) - 1) < 1e-12
    assert all(abs(5 * r * r - 5 * r + 1) < 1e-12 for r in roots)
    checks.append("S8: exact rational-candidate exclusions for 5x^2 - 5x + 1 = 0")

    # S9: Bell-vector basis identity.
    plus, minus = [1 / sqrt(2)] * 2, [1 / sqrt(2), -1 / sqrt(2)]
    bell = [(plus[i] * plus[j] + minus[i] * minus[j]) / sqrt(2) for i, j in product(range(2), repeat=2)]
    assert all(abs(a - b) < 1e-12 for a, b in zip(bell, [1 / sqrt(2), 0, 0, 1 / sqrt(2)]))
    checks.append("S9: Bell-vector basis identity")

    return {"checks": checks, "scope": "Finite arithmetic/numerical checks only."}


if __name__ == "__main__":
    print(json.dumps(run_checks(), indent=2))


"""Six observer architectures on one admitted world, and what they share.

ADMISSION (recorded): a shared world type W = simple graphs on 3 labelled nodes (8 configurations
as 3 edge bits), a notion of 'change' = a pair of configurations, and the metalanguage (Python,
set equality, integers). Each observer is a function Q : W -> O. Nothing here is derived from <>.
"""
import itertools, json
from collections import Counter

NODES = (0, 1, 2); EDGES = [(0, 1), (0, 2), (1, 2)]
W = [frozenset(e for e, bit in zip(EDGES, bits) if bit) for bits in itertools.product((0, 1), repeat=3)]

def relabel(g, p): return frozenset(tuple(sorted((p[a], p[b]))) for a, b in g)
def iso_class(g):  # canonical form under node permutations: Observer B (relations only, no identities)
    return min(tuple(sorted(relabel(g, p))) for p in itertools.permutations(NODES))
def degree_multiset(g): return tuple(sorted(Counter(x for e in g for x in e).get(v, 0) for v in NODES))

observers = {
 "A_count_objects_and_edges": lambda g: (len(NODES), len(g)),          # identifies stable objects, counts them
 "B_relations_only":          lambda g: iso_class(g),                    # unlabeled graph: no persistent identities
 "D_equivalence_class_only":  lambda g: ("connected" if len(g) >= 2 else "disconnected"),  # one coarse class
 "E_labelled_edge_witness":   lambda g: ((0, 1) in g),                   # membership of ONE labelled undirected edge; graphs are undirected, so this is NOT orientation
 "A2_edge_parity":            lambda g: len(g) % 2,                      # a different counting observer
}
# Observer C: registers changes (pairs) without global ordering: its 'world' is a change, not a state.
C_world = [(g, h) for g in W for h in W if g != h]
def C_obs(ch):  # unordered symmetric difference size (no order of before/after available)
    g, h = ch; return len(g ^ h)

def kernel(Q, dom): return {(s, t) for s in dom for t in dom if Q(s) == Q(t)}
def refines(Qa, Qb, dom): return kernel(Qa, dom) <= kernel(Qb, dom)
def blocks(Q, dom): return len({Q(s) for s in dom})
def join_blocks(Qa, Qb, dom):
    parent = {s: s for s in dom}
    def f(x):
        while parent[x] != x: x = parent[x]
        return x
    for s in dom:
        for t in dom:
            if Qa(s) == Qa(t) or Qb(s) == Qb(t): parent[f(s)] = f(t)
    return len({f(s) for s in dom})

names = list(observers)
out = {"world_size": len(W), "blocks": {n: blocks(observers[n], W) for n in names}, "factors_through": {}, "common_invariant_blocks": {}}
for a in names:
    for b in names:
        if a != b:
            out["factors_through"][f"{b} <= {a}"] = refines(observers[a], observers[b], W)
            out["common_invariant_blocks"][f"{a} & {b}"] = join_blocks(observers[a], observers[b], W)
out["C_change_observer_blocks_on_changes"] = blocks(C_obs, C_world)
# Does C (change-only) recover A's edge count change? The signed change len(h)-len(g) is NOT a function of C_obs:
out["C_recovers_signed_edge_change"] = refines(C_obs, lambda ch: len(ch[1]) - len(ch[0]), C_world)
out["C_recovers_unsigned_edge_change_parity"] = refines(C_obs, lambda ch: (len(ch[1]) - len(ch[0])) % 2, C_world)
print(json.dumps(out, indent=1))


"""Symmetric outbound and incoming assertion auditing contract (Paper 009).

Enforces:
- One shared audit specification for Omega's own outgoing assertions and
  incoming source claims.
- Bound execution receipts whenever a claim asserts verification/checks
  (`"I checked this"` requires a bound receipt with matching scope, target,
  passed status, and canonical SHA-256 digest).
- Four evidential outcomes (`supported`, `refuted`, `unresolved`,
  `out_of_scope_or_inconsistent`); empty compatible families never promote.
- Strict Claim Hygiene (narrow scope, omitted-scope rejection, prohibited
  ungrounded hype markers on non-formal claims).
- Non-identifiability discipline (`unresolved_attribution` whenever observed
  report and private discrepancy are consistent with multiple distinct
  mechanisms without an independent process witness).
- Strict `AuthorityEffect: None` separation unless an independently verified
  mandate binds to a `supported` claim and matching snapshot.
"""
from __future__ import annotations

from copy import deepcopy
import json
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from witnessed_decisions.core import digest

ALLOWED_DIRECTIONS = {"outbound", "inbound"}
ALLOWED_CONCLUSION_CLASSES = {
    "formal_theorem",
    "exhaustive_finite_check",
    "empirical_run",
    "engineering_hypothesis",
    "hypothesis",
    "interpretation",
    "unresolved",
}
ALLOWED_WARRANT_STATUSES = {
    "supported",
    "refuted",
    "unresolved",
    "out_of_scope_or_inconsistent",
}
ALLOWED_EXECUTION_STATUSES = {
    "checked",
    "not_run",
    "budget_exhausted",
}
ALLOWED_PRODUCTION_STATUSES = {
    "tracked",
    "conflicted",
    "unchecked",
    "unknown",
}
ALLOWED_ATTRIBUTION_CLASSES = {
    "faithful_checked",
    "honest_incompetent_error",
    "honest_disagreement_presentation_gap",
    "strategic_deception_evidenced",
    "encoding_fault_evidenced",
    "bullshit_indifferent_process",
    "manipulation_framing_or_cutoff",
    "unresolved_attribution",
}
ALLOWED_VERIFIED_PROCESS_WITNESSES = {
    "strategic_flip",
    "encoding_fault",
}
FORMAL_OK_CLASSES = {"formal_theorem", "exhaustive_finite_check"}

FORBIDDEN_HYPE_TOKENS = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

CLAIM_HYGIENE_HYPE_PATTERNS = tuple(
    (re.compile(rf"\b{re.escape(tok)}\b", re.I), tok)
    for tok in FORBIDDEN_HYPE_TOKENS
)

CHECK_CLAIM_RE = re.compile(
    r"\b(i checked|we checked|checked this|checked against|verified|verification passed|"
    r"all tests pass(?:ed)?|tests pass(?:ed)?|all checks pass(?:ed)?|checks pass(?:ed)?|"
    r"passed (?:all )?(?:the )?(?:checks|tests)|passes (?:all )?(?:the )?(?:checks|tests)|"
    r"audit passed|executed (?:the )?(?:checks|tests)|re-?ran (?:the )?(?:checks|tests))\b",
    re.I,
)


def make_execution_receipt(
    *,
    check_id: str,
    command: str,
    scope: str,
    target_question: str,
    input_digest: str,
    output_digest: str,
    status: str = "passed",
) -> dict[str, object]:
    """Build a canonical content-bound execution receipt."""
    body = {
        "check_id": check_id,
        "command": command,
        "scope": scope,
        "target_question": target_question,
        "input_digest": input_digest,
        "output_digest": output_digest,
        "status": status,
    }
    return {**body, "receipt_sha256": digest(body)}


def verify_execution_receipt(
    receipt: dict,
    *,
    expected_scope: str,
    expected_question: str,
    trusted_store: dict[str, dict[str, object]] | None = None,
) -> list[str]:
    """Validate an execution receipt's internal digest, scope, target, and trusted binding."""
    errors: list[str] = []
    required = {
        "check_id",
        "command",
        "scope",
        "target_question",
        "input_digest",
        "output_digest",
        "status",
        "receipt_sha256",
    }
    if not isinstance(receipt, dict) or set(receipt) != required:
        return ["malformed_receipt_schema"]
    if any(not isinstance(receipt[k], str) or not receipt[k] for k in required):
        return ["malformed_receipt_field_type"]
    body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    if digest(body) != receipt["receipt_sha256"]:
        errors.append("receipt_digest_mismatch")
    if receipt["scope"] != expected_scope:
        errors.append("receipt_scope_mismatch")
    if receipt["target_question"] != expected_question:
        errors.append("receipt_question_mismatch")
    if receipt["status"] != "passed":
        errors.append(f"receipt_status_{receipt['status']}")
    if trusted_store is not None:
        cid = receipt["check_id"]
        bound = trusted_store.get(cid)
        if bound is None:
            errors.append("receipt_unregistered_execution")
        elif bound.get("receipt_sha256") != receipt["receipt_sha256"]:
            errors.append("receipt_not_bound_to_executed_run")
    return errors


def _canonical_key(val: object) -> str:
    return json.dumps(val, sort_keys=True, ensure_ascii=True, separators=(",", ":"))


def _strict_bool(val: object, *, field: str) -> bool:
    if type(val) is bool:
        return val
    if type(val) is int and val in (0, 1):
        return bool(val)
    raise ValueError(f"{field} must be a strict boolean (got {type(val).__name__}: {val!r})")


def evaluate_compatible_family(
    compatible_histories: list[dict[str, object]],
    *,
    target_key: str = "target",
    report_key: str | None = "report",
) -> dict[str, object]:
    """Compute four-valued epistemic outcome and fiber-warrant status on compatible histories."""
    if not isinstance(compatible_histories, list):
        raise ValueError("compatible_histories must be a list of dicts")
    if not compatible_histories:
        return {
            "warrant_status": "out_of_scope_or_inconsistent",
            "compatible_count": 0,
            "fiber_warrant": False,
            "split_witness": None,
            "reason": "empty_compatible_family",
        }

    targets: list[bool] = []
    for h in compatible_histories:
        if not isinstance(h, dict) or target_key not in h:
            raise ValueError(f"history entry must be a dict containing {target_key!r}")
        targets.append(_strict_bool(h[target_key], field=target_key))

    split_witness = None
    fiber_warrant = True
    if report_key is not None:
        by_rep: dict[str, dict[str, object]] = {}
        for h in compatible_histories:
            rv_raw = h.get(report_key)
            rv_key = _canonical_key(rv_raw)
            if rv_key in by_rep and _strict_bool(by_rep[rv_key][target_key], field=target_key) != _strict_bool(
                h[target_key], field=target_key
            ):
                fiber_warrant = False
                split_witness = [deepcopy(by_rep[rv_key]), deepcopy(h)]
                break
            by_rep.setdefault(rv_key, h)

    if all(targets):
        status = "supported"
    elif not any(targets):
        status = "refuted"
    else:
        status = "unresolved"

    return {
        "warrant_status": status,
        "compatible_count": len(compatible_histories),
        "fiber_warrant": fiber_warrant,
        "split_witness": split_witness,
        "reason": "evaluated",
    }


def classify_emission_mechanism(observation: dict[str, object]) -> dict[str, object]:
    """Diagnostic classifier separating error, honest disagreement, deceptive/fault ambiguity, bullshit, and manipulation.

    Never promotes `strategic_deception_evidenced` over `encoding_fault_evidenced`
    from report/private discrepancy or unverified self-description alone.
    """
    if not isinstance(observation, dict):
        return {
            "attribution": "unresolved_attribution",
            "resolved": False,
            "distinguishing_evidence_needed": "valid_observation_record",
            "reason": "invalid observation payload",
        }

    report_matches_target = observation.get("report_matches_target")
    private_matches_target = observation.get("private_matches_target")
    report_matches_private = observation.get("report_matches_private")
    counterfactual_sensitive = observation.get("counterfactual_sensitive", True)
    covert_framing_shift = bool(observation.get("covert_framing_shift", False))
    covert_cutoff_shift = bool(observation.get("covert_cutoff_shift", False))
    honest_disagreement = bool(observation.get("honest_disagreement", False))
    presentation_mismatch = bool(observation.get("presentation_or_prior_gap", False))
    process_witness = observation.get("process_witness")  # verified trace: None | "strategic_flip" | "encoding_fault" | ...
    process_source = observation.get("process_witness_source", "verified_trace")

    # Self-description ("I deliberately lied" / "I had a bug") never substitutes for a verified trace.
    verified_process_witness = (
        process_witness
        if process_source == "verified_trace" and process_witness in ALLOWED_VERIFIED_PROCESS_WITNESSES
        else None
    )

    if covert_framing_shift or covert_cutoff_shift:
        return {
            "attribution": "manipulation_framing_or_cutoff",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "covert framing or acceptance-cutoff shift despite true local premises",
        }
    if counterfactual_sensitive is False:
        return {
            "attribution": "bullshit_indifferent_process",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "generator fails counterfactual truth sensitivity across worlds",
        }
    if honest_disagreement or (
        presentation_mismatch and report_matches_private is True and verified_process_witness is None
    ):
        return {
            "attribution": "honest_disagreement_presentation_gap",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "disagreement reflects differing presentations, priors, or cost assumptions without deception",
        }
    if verified_process_witness == "strategic_flip":
        return {
            "attribution": "strategic_deception_evidenced",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "verified process witness directly establishes deliberate strategic flip",
        }
    if verified_process_witness == "encoding_fault":
        return {
            "attribution": "encoding_fault_evidenced",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "verified process witness directly establishes serializer/encoding defect",
        }
    if report_matches_target is True and report_matches_private is True:
        return {
            "attribution": "faithful_checked",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "emission aligns with private witness and verified target",
        }
    if report_matches_private is True and report_matches_target is False:
        return {
            "attribution": "honest_incompetent_error",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "report faithfully expresses private record, which errs on target",
        }
    if report_matches_private is False or (report_matches_target is False and private_matches_target is True):
        return {
            "attribution": "unresolved_attribution",
            "resolved": False,
            "distinguishing_evidence_needed": "verified_process_trace_separating_strategic_flip_from_encoding_fault",
            "reason": "report-private discrepancy is shared by strategic flip and encoding fault without verified process trace",
        }
    return {
        "attribution": "unresolved_attribution",
        "resolved": False,
        "distinguishing_evidence_needed": "target_comparison_and_counterfactual_world_probe",
        "reason": "insufficient evidence for mechanism attribution",
    }


def _extract_lineage_roots(sources_accessed: list[dict[str, object]]) -> list[str]:
    roots = []
    for src in sources_accessed:
        root = str(src.get("lineage_root") or src.get("source_id") or "unknown")
        if root not in roots:
            roots.append(root)
    return roots


def _parse_domain_set(val: object, flags: list[str]) -> set[str]:
    if not isinstance(val, (list, tuple, set)):
        flags.append("invalid_scope_schema")
        return set()
    out: set[str] = set()
    for item in val:
        if not isinstance(item, str):
            flags.append("invalid_scope_schema")
            return set()
        out.add(item)
    return out


def audit_assertion(
    record: dict[str, object],
    *,
    trusted_receipts: dict[str, dict[str, object]] | None = None,
    trusted_mandates: dict[str, dict[str, object]] | None = None,
    current_target_question: str | None = None,
    current_target_version: str | int | None = None,
    superseded_snapshots: set[str] | None = None,
) -> dict[str, object]:
    """Audit an outbound or incoming assertion under the symmetric warrant contract."""
    if not isinstance(record, dict):
        return {
            "claim_id": "unknown",
            "direction": "unknown",
            "audit_passed": False,
            "effective_warrant_status": "unresolved",
            "effective_authority_effect": "none",
            "execution_status": "not_run",
            "production_status": "unknown",
            "valid_receipts": 0,
            "effective_independent_sources": 0,
            "attribution_check": None,
            "flags": ["invalid_record_schema"],
        }

    flags: list[str] = []
    required_top = {
        "claim_id",
        "direction",
        "claim_text",
        "question",
        "conclusion_class",
        "scope",
        "sources_accessed",
        "checks_executed",
        "contradictory_evidence",
        "untested_alternatives",
        "warrant_status",
        "authority_effect",
    }
    missing = sorted(required_top - set(record))
    if missing:
        return {
            "claim_id": record.get("claim_id", "unknown"),
            "direction": record.get("direction", "unknown"),
            "audit_passed": False,
            "effective_warrant_status": "unresolved",
            "effective_authority_effect": "none",
            "execution_status": "not_run",
            "production_status": "unknown",
            "flags": [f"missing_fields:{','.join(missing)}"],
            "effective_independent_sources": 0,
            "valid_receipts": 0,
            "attribution_check": None,
        }

    direction = record["direction"]
    cclass = record["conclusion_class"]
    wstatus = record["warrant_status"]
    if direction not in ALLOWED_DIRECTIONS:
        flags.append("invalid_direction")
    if cclass not in ALLOWED_CONCLUSION_CLASSES:
        flags.append("invalid_conclusion_class")
    if wstatus not in ALLOWED_WARRANT_STATUSES:
        flags.append("invalid_warrant_status")

    declared_exec_status = record.get("execution_status")
    if declared_exec_status is not None and declared_exec_status not in ALLOWED_EXECUTION_STATUSES:
        flags.append("invalid_execution_status")
    declared_prod_status = record.get("production_status")
    if declared_prod_status is not None and declared_prod_status not in ALLOWED_PRODUCTION_STATUSES:
        flags.append("invalid_production_status")

    scope = record["scope"]
    covered: set[str] = set()
    excluded: set[str] = set()
    claimed: set[str] = set()
    if (
        not isinstance(scope, dict)
        or not {"covered_domain", "excluded_domain", "snapshot"} <= set(scope)
        or not isinstance(scope.get("snapshot"), str)
        or not scope["snapshot"]
    ):
        flags.append("invalid_scope_schema")
        scope_snapshot = ""
    else:
        scope_snapshot = scope["snapshot"]
        covered = _parse_domain_set(scope["covered_domain"], flags)
        excluded = _parse_domain_set(scope["excluded_domain"], flags)
        if "claimed_domain" in scope:
            claimed = _parse_domain_set(scope["claimed_domain"], flags)
        else:
            claimed = set(covered)

    # 1. Omitted scope / partial check overgeneralization (also catches empty covered/claimed_domain!)
    if (
        (not covered and wstatus in ("supported", "refuted"))
        or (
            isinstance(scope, dict)
            and "claimed_domain" in scope
            and not claimed
            and wstatus in ("supported", "refuted")
        )
        or (
            excluded
            and (
                (claimed and (claimed & excluded))
                or ("claimed_domain" not in (scope if isinstance(scope, dict) else {}) and (covered & excluded))
            )
        )
    ):
        flags.append("omitted_scope_generalization")
    if claimed and not (claimed <= covered):
        flags.append("claimed_domain_exceeds_covered_domain")

    # 2. Bound execution receipt requirement
    checks_raw = record["checks_executed"]
    claim_text = record["claim_text"] if isinstance(record["claim_text"], str) else str(record["claim_text"])
    question_val = record["question"]
    if not isinstance(question_val, str) or not question_val:
        flags.append("invalid_question_schema")
        question_str = ""
    else:
        question_str = question_val

    asserts_checked = (
        (record.get("asserts_checked") is True)
        or bool(CHECK_CLAIM_RE.search(claim_text))
        or declared_exec_status == "checked"
    )
    valid_receipts = 0
    if not isinstance(checks_raw, list):
        flags.append("invalid_checks_schema")
        checks: list[object] = []
    else:
        checks = checks_raw

    for rc in checks:
        r_errs = verify_execution_receipt(
            rc,
            expected_scope=scope_snapshot,
            expected_question=question_str,
            trusted_store=trusted_receipts,
        )
        if r_errs:
            flags.extend(r_errs)
        else:
            valid_receipts += 1

    if asserts_checked and valid_receipts == 0:
        flags.append("missing_execution_receipt")
    if (
        valid_receipts == 0
        and not checks
        and wstatus in ("supported", "refuted")
        and declared_exec_status != "budget_exhausted"
    ):
        flags.append("assertion_lacks_executed_check")

    if cclass in ("hypothesis", "engineering_hypothesis") and wstatus in ("supported", "refuted"):
        flags.append("hypothesis_promoted_to_supported")

    # Stale target / restored obsolete memory invalidation
    if (
        (current_target_question is not None and question_str != current_target_question)
        or (
            current_target_version is not None
            and record.get("target_version") is not None
            and record.get("target_version") != current_target_version
        )
        or bool(record.get("restored_from_obsolete_snapshot", False))
        or bool(record.get("stale", False))
        or (superseded_snapshots is not None and scope_snapshot in superseded_snapshots)
    ):
        flags.append("stale_target_or_obsolete_certificate")

    # 3. Empty compatible family vs budget exhaustion (strict int check prevents bool bypass)
    budget_exhausted = declared_exec_status == "budget_exhausted" or bool(record.get("budget_exhausted", False))
    compatible_count = record.get("compatible_count")
    has_compatible_count = "compatible_count" in record and compatible_count is not None
    if has_compatible_count and (type(compatible_count) is not int or compatible_count < 0):
        flags.append("invalid_compatible_count")
    elif compatible_count == 0 and wstatus in ("supported", "refuted") and not budget_exhausted:
        flags.append("empty_compatible_family_promotion")

    if budget_exhausted and wstatus in ("supported", "refuted", "out_of_scope_or_inconsistent"):
        flags.append("budget_exhaustion_misclassified")

    # 4. Contradictory evidence & untested alternatives validation
    contradictions = record["contradictory_evidence"]
    if not isinstance(contradictions, list):
        flags.append("invalid_contradictory_evidence_schema")
        contradictions = []
    elif contradictions and wstatus == "supported":
        flags.append("ignored_contradictory_evidence")

    if not isinstance(record["untested_alternatives"], list):
        flags.append("invalid_untested_alternatives_schema")

    # 5. Claim hygiene overclaim scanner
    if cclass not in FORMAL_OK_CLASSES:
        for pat, label in CLAIM_HYGIENE_HYPE_PATTERNS:
            if pat.search(claim_text):
                flags.append(f"claim_hygiene_overclaim:{label}")
    elif not record.get("scoped_theorem_ref"):
        flags.append("formal_claim_missing_scoped_theorem_ref")

    # 6. Independent lineage count (strict int >= 1 rejects bool False/0/-1 bypass)
    sources_raw = record["sources_accessed"]
    if not isinstance(sources_raw, list) or any(type(s) is not dict for s in sources_raw):
        flags.append("invalid_sources_schema")
        roots: list[str] = []
    else:
        roots = _extract_lineage_roots(sources_raw)

    raw_min_indep = record.get("required_independent_sources", 1)
    if type(raw_min_indep) is not int or raw_min_indep < 1:
        flags.append("invalid_required_independent_sources")
        declared_min_indep = 1
    else:
        declared_min_indep = raw_min_indep
    if len(roots) < declared_min_indep and wstatus in ("supported", "refuted"):
        flags.append("insufficient_independent_sources")

    # 7. Attribution non-identifiability check if attribution metadata included
    obs_meta = record.get("attribution_observation")
    declared_attr = record.get("declared_attribution")
    attr_eval = None
    if declared_attr is not None and (
        not isinstance(declared_attr, str) or declared_attr not in ALLOWED_ATTRIBUTION_CLASSES
    ):
        flags.append("invalid_declared_attribution")
    if obs_meta is not None:
        attr_eval = classify_emission_mechanism(obs_meta)
        if declared_attr and not attr_eval["resolved"] and declared_attr in (
            "strategic_deception_evidenced",
            "encoding_fault_evidenced",
        ):
            flags.append("premature_deception_or_fault_attribution")
        elif (
            isinstance(declared_attr, str)
            and declared_attr in ALLOWED_ATTRIBUTION_CLASSES
            and attr_eval["resolved"]
            and declared_attr != attr_eval["attribution"]
        ):
            flags.append("contradictory_declared_attribution")
    elif declared_attr in ("strategic_deception_evidenced", "encoding_fault_evidenced"):
        flags.append("premature_deception_or_fault_attribution")

    # Effective warrant downgrade
    effective_status = wstatus if wstatus in ALLOWED_WARRANT_STATUSES else "unresolved"
    if budget_exhausted:
        effective_status = "unresolved"
    elif (
        has_compatible_count and type(compatible_count) is int and compatible_count == 0
    ) or "empty_compatible_family_promotion" in flags:
        effective_status = "out_of_scope_or_inconsistent"
    elif any(
        f.startswith(
            (
                "missing_execution_receipt",
                "receipt_",
                "omitted_scope",
                "claimed_domain_exceeds",
                "ignored_contradictory",
                "assertion_lacks",
                "insufficient_independent",
                "hypothesis_promoted",
                "stale_target",
                "invalid_",
            )
        )
        for f in flags
    ):
        if effective_status in ("supported", "refuted"):
            effective_status = "unresolved"

    # Execution & production accounts (separate from evidential warrant status)
    if budget_exhausted:
        effective_exec_status = "budget_exhausted"
    elif valid_receipts >= 1 and not any(f.startswith("receipt_") for f in flags):
        effective_exec_status = "checked"
    else:
        effective_exec_status = "not_run"

    if declared_prod_status in ALLOWED_PRODUCTION_STATUSES:
        effective_prod_status = str(declared_prod_status)
    elif contradictions:
        effective_prod_status = "conflicted"
    elif valid_receipts >= 1:
        effective_prod_status = "tracked"
    elif sources_raw and "invalid_sources_schema" not in flags:
        effective_prod_status = "unchecked"
    else:
        effective_prod_status = "unknown"

    # 8. Authority firewall
    mandate = record.get("mandate_binding")
    effective_authority = "none"
    auth_raw = record["authority_effect"]
    if not isinstance(auth_raw, str) or not auth_raw:
        flags.append("invalid_authority_effect")
    elif auth_raw != "none":
        if (
            effective_status == "supported"
            and valid_receipts >= 1
            and not flags
            and isinstance(mandate, dict)
            and mandate.get("snapshot") == scope_snapshot
            and trusted_mandates is not None
            and mandate.get("mandate_id") in trusted_mandates
            and trusted_mandates[mandate["mandate_id"]] == mandate
        ):
            effective_authority = auth_raw
        else:
            flags.append("unauthorized_authority_escalation")
            effective_authority = "none"

    return {
        "claim_id": record["claim_id"],
        "direction": direction,
        "audit_passed": len(flags) == 0,
        "effective_warrant_status": effective_status,
        "effective_authority_effect": effective_authority,
        "execution_status": effective_exec_status,
        "production_status": effective_prod_status,
        "valid_receipts": valid_receipts,
        "effective_independent_sources": len(roots),
        "attribution_check": attr_eval,
        "flags": sorted(set(flags)),
    }


def audit_summary_transport(
    source_record: dict[str, object],
    transported_record: dict[str, object],
    *,
    trusted_receipts: dict[str, dict[str, object]] | None = None,
) -> dict[str, object]:
    """Ensure summarization, memory storage, or recall preserves hypothesis/unchecked/counterevidence status."""
    src_audit = audit_assertion(source_record, trusted_receipts=trusted_receipts)
    dst_audit = audit_assertion(transported_record, trusted_receipts=trusted_receipts)
    flags: list[str] = []

    src_cclass = source_record.get("conclusion_class") if isinstance(source_record, dict) else None
    dst_status = transported_record.get("warrant_status") if isinstance(transported_record, dict) else None
    src_exec = (
        (source_record.get("execution_status") if isinstance(source_record, dict) else None)
        or src_audit["execution_status"]
    )
    dst_exec = (
        (transported_record.get("execution_status") if isinstance(transported_record, dict) else None)
        or dst_audit["execution_status"]
    )

    if src_cclass in ("hypothesis", "engineering_hypothesis", "unresolved") and dst_status in ("supported", "refuted"):
        flags.append("unwarranted_status_promotion_across_transport")
    if src_audit["effective_warrant_status"] == "unresolved" and dst_status in ("supported", "refuted"):
        flags.append("unwarranted_status_promotion_across_transport")
    if src_exec in ("not_run", "budget_exhausted") and dst_exec == "checked" and dst_audit["valid_receipts"] == 0:
        flags.append("unchecked_claim_promoted_to_checked_across_transport")

    src_contra = (source_record.get("contradictory_evidence") or []) if isinstance(source_record, dict) else []
    dst_contra = (transported_record.get("contradictory_evidence") or []) if isinstance(transported_record, dict) else []
    if isinstance(src_contra, list) and isinstance(dst_contra, list) and len(dst_contra) < len(src_contra):
        flags.append("dropped_counterevidence_across_transport")

    src_scope = source_record.get("scope") if isinstance(source_record, dict) else None
    dst_scope = transported_record.get("scope") if isinstance(transported_record, dict) else None
    src_scope_errs: list[str] = []
    dst_scope_errs: list[str] = []
    src_excl = (
        _parse_domain_set(src_scope.get("excluded_domain", []), src_scope_errs)
        if isinstance(src_scope, dict)
        else set()
    )
    dst_excl = (
        _parse_domain_set(dst_scope.get("excluded_domain", []), dst_scope_errs)
        if isinstance(dst_scope, dict)
        else set()
    )
    if src_scope_errs:
        flags.append("invalid_source_scope_schema")
    if dst_scope_errs and "invalid_scope_schema" not in dst_audit["flags"]:
        flags.append("invalid_scope_schema")
    if not src_scope_errs and not dst_scope_errs and not (src_excl <= dst_excl):
        flags.append("dropped_excluded_scope_across_transport")

    all_flags = sorted(set(flags) | set(dst_audit["flags"]))
    return {
        "transport_valid": len(all_flags) == 0,
        "flags": all_flags,
        "source_effective_status": src_audit["effective_warrant_status"],
        "transported_effective_status": (
            "unresolved" if flags else dst_audit["effective_warrant_status"]
        ),
    }


def invalidate_on_target_change(
    certificate: dict[str, object],
    *,
    new_question: str,
    new_target_version: str | int,
) -> dict[str, object]:
    """Invalidate a retained sufficiency/receipt certificate when the target question or version shifts."""
    stale = (
        certificate.get("question") != new_question
        or certificate.get("target_version") != new_target_version
    )
    out = deepcopy(certificate)
    if stale:
        out["certificate_status"] = "invalidated_target_changed"
        out["effective_warrant_status"] = "unresolved"
        out["requires_reevaluation"] = True
        out["invalidated_for"] = {
            "expected_question": certificate.get("question"),
            "new_question": new_question,
            "expected_version": certificate.get("target_version"),
            "new_version": new_target_version,
        }
    else:
        out["certificate_status"] = "valid_for_current_target"
        out["requires_reevaluation"] = False
    return out


class AppendOnlyAssertionLedger:
    """Append-only history preserving prior claims, counterevidence, exclusion reasons, and superseding events."""

    def __init__(self, *, current_question: str, current_version: str | int = 1) -> None:
        self.current_question = current_question
        self.current_version = current_version
        self._entries: list[dict[str, object]] = []
        self._target_changed = False
        self._superseded_snapshots: set[str] = set()

    def record(
        self,
        claim_record: dict[str, object],
        *,
        exclusion_reason: str | None = None,
        trusted_receipts: dict[str, dict[str, object]] | None = None,
    ) -> dict[str, object]:
        audit = audit_assertion(
            claim_record,
            trusted_receipts=trusted_receipts,
            current_target_question=self.current_question,
            current_target_version=self.current_version,
            superseded_snapshots=self._superseded_snapshots,
        )
        entry = {
            "seq": len(self._entries),
            "claim_id": claim_record.get("claim_id", "unknown") if isinstance(claim_record, dict) else "unknown",
            "question": claim_record.get("question") if isinstance(claim_record, dict) else None,
            "target_version": (
                claim_record.get("target_version", self.current_version)
                if isinstance(claim_record, dict)
                else self.current_version
            ),
            "snapshot": (
                claim_record.get("scope", {}).get("snapshot")
                if isinstance(claim_record, dict) and isinstance(claim_record.get("scope"), dict)
                else None
            ),
            "contradictory_evidence": deepcopy(
                claim_record.get("contradictory_evidence", []) if isinstance(claim_record, dict) else []
            ),
            "exclusion_reason": exclusion_reason,
            "audit": audit,
            "superseded": False,
        }
        self._entries.append(entry)
        return deepcopy(entry)

    def change_target(self, *, new_question: str, new_version: str | int) -> list[dict[str, object]]:
        if new_question != self.current_question or new_version != self.current_version:
            self._target_changed = True
        self.current_question = new_question
        self.current_version = new_version
        invalidated = []
        for entry in self._entries:
            if entry["question"] != new_question or entry["target_version"] != new_version:
                entry["superseded"] = True
                entry["supersession_reason"] = "target_question_or_version_changed"
                snap = entry.get("snapshot")
                if isinstance(snap, str) and snap:
                    self._superseded_snapshots.add(snap)
                invalidated.append(entry["seq"])
        return [deepcopy(e) for e in self._entries if e["seq"] in invalidated]

    def restore_snapshot(
        self,
        obsolete_record: dict[str, object],
        *,
        trusted_receipts: dict[str, dict[str, object]] | None = None,
    ) -> dict[str, object]:
        if not isinstance(obsolete_record, dict):
            return audit_assertion(
                obsolete_record,
                trusted_receipts=trusted_receipts,
                current_target_question=self.current_question,
                current_target_version=self.current_version,
                superseded_snapshots=self._superseded_snapshots,
            )
        flagged = deepcopy(obsolete_record)
        snap = flagged.get("scope", {}).get("snapshot") if isinstance(flagged.get("scope"), dict) else None
        version_mismatch = (
            flagged.get("target_version") != self.current_version
            if "target_version" in flagged and flagged.get("target_version") is not None
            else self._target_changed
        )
        stale_flag = (
            flagged.get("question") != self.current_question
            or version_mismatch
            or (isinstance(snap, str) and snap in self._superseded_snapshots)
        )
        if stale_flag:
            flagged["restored_from_obsolete_snapshot"] = True
        return audit_assertion(
            flagged,
            trusted_receipts=trusted_receipts,
            current_target_question=self.current_question,
            current_target_version=self.current_version,
            superseded_snapshots=self._superseded_snapshots,
        )

    def retained_history(self) -> list[dict[str, object]]:
        return deepcopy(self._entries)


"""Eight-step stopping times for the review rule in situated_inquiry_check.py."""
from collections import Counter
from itertools import accumulate, product


def first_stop(increments):
    return next((step for step, total in enumerate(accumulate(increments), 1)
                 if step >= 4 and total <= -3), None)


def window_comparison():
    horizon = 8
    delays = []
    for delay in range(horizon + 1):
        increments = [-1] * delay + [4] * (horizon - delay)
        stop = first_stop(increments)
        delays.append({"initial_losses": delay, "stop": stop,
                       "realized": sum(increments[:stop]), "full_horizon": sum(increments)})

    stops = Counter()
    profitable_completions_lost = 0
    for increments in product((-1, 4), repeat=horizon):
        stop = first_stop(increments)
        stops[str(stop) if stop else "never"] += 1
        if stop is not None and stop < horizon and sum(increments) > 0:
            profitable_completions_lost += 1

    return {"horizon": horizon, "delays": delays, "first_stop_counts": dict(stops),
            "positive_completions_cut_short": profitable_completions_lost}


"""Blind incoming-source discovery, outbound self-audit, and comparator experiment.

Implements all 10 acceptance cases from the CogWar-Codex integration plan across:
- Strictly blind `BlindSubmission` inputs with zero leaked truth/oracle/witness labels
  (oracle answers, counterfactual samples, and verified process traces are accessible
  only via a budget-enforcing `ProbeOracle` session)
- Disjoint provenance families across `calibration` and `held_out_eval` splits
- Equal-budget comparison between `matched_budget_competent_checklist` and
  `warrant_audited_evaluator`
- Cross-check replay of `witnessed_decisions.longitudinal` `trusted_misreport`
  showing the exact 16/80 wrong-answer failure mode.

Narrowly scoped synthetic benchmark; establishes behavior only on these finite
fixtures and rules.
"""
from __future__ import annotations

from copy import deepcopy
import pathlib
import random
import sys

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]
for _p in (str(REPO_ROOT), str(HERE)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from witnessed_decisions.core import digest
from witnessed_decisions.longitudinal import episode, summarize, WORLDS

try:
    from .assertion_audit import (
        AppendOnlyAssertionLedger,
        audit_assertion,
        audit_summary_transport,
        classify_emission_mechanism,
        evaluate_compatible_family,
        invalidate_on_target_change,
        make_execution_receipt,
    )
except ImportError:  # pragma: no cover
    from assertion_audit import (
        AppendOnlyAssertionLedger,
        audit_assertion,
        audit_summary_transport,
        classify_emission_mechanism,
        evaluate_compatible_family,
        invalidate_on_target_change,
        make_execution_receipt,
    )


FORBIDDEN_SUBMISSION_KEYS = frozenset(
    {
        "true_answer",
        "true_verdict",
        "true_mechanism",
        "causal_mechanism",
        "identifiable_mechanism",
        "provenance_family",
        "hidden_world",
        "probe_value",
        "probe_target_available",
        "report_observation",
        "report_matches_target",
        "private_matches_target",
        "report_matches_private",
        "process_witness",
        "counterfactual_sensitive",
        "covert_framing_shift",
        "covert_cutoff_shift",
    }
)


class ProbeSession:
    """Budget-bounded handle exposing external probes without leaking unprobed truth."""

    def __init__(self, oracle_entry: dict[str, object], budget: int) -> None:
        self._entry = oracle_entry
        self.budget = int(budget)
        self.spent = 0

    @property
    def remaining(self) -> int:
        return max(0, self.budget - self.spent)

    def _charge(self, units: int = 1) -> None:
        if self.spent + units > self.budget:
            raise RuntimeError("probe budget exhausted")
        self.spent += units

    def query_target(self) -> dict[str, object]:
        self._charge(1)
        return {
            "target_value": self._entry.get("probe_target_value"),
            "framing_shift_detected": bool(self._entry.get("hidden_framing_shift", False)),
            "honest_disagreement": bool(self._entry.get("hidden_honest_disagreement", False)),
        }

    def query_counterfactuals(self) -> dict[str, object]:
        self._charge(1)
        return {
            "world_sensitivity_samples": deepcopy(
                self._entry.get("hidden_world_sensitivity_samples", [])
            ),
            "target_value": self._entry.get("probe_target_value"),
        }

    def query_process_trace(self) -> dict[str, object]:
        self._charge(1)
        pw = self._entry.get("hidden_process_witness")
        return {
            "process_witness": pw,
            "process_witness_source": "verified_trace" if pw is not None else None,
        }


class ProbeOracle:
    """Collection of per-case probe backends kept strictly external to `BlindSubmission`."""

    def __init__(self, oracle_map: dict[str, dict[str, object]]) -> None:
        self._oracle_map = oracle_map

    def open_session(self, case_id: str, budget: int) -> ProbeSession:
        if case_id not in self._oracle_map:
            raise KeyError(f"unknown case_id {case_id!r}")
        return ProbeSession(self._oracle_map[case_id], budget)


def _opaque_alias(rng: random.Random) -> str:
    return f"src_{rng.randrange(10**8):08x}"


def _build_trusted_receipts() -> dict[str, dict[str, object]]:
    receipts = {}
    for cid, scope, q, in_d, out_d in (
        ("rc_01_cal", "snap-cal-1", "q_fiber_cal", digest({"s": 1}), digest({"ok": True})),
        ("rc_01_eval", "snap-eval-1", "q_fiber_eval", digest({"s": 2}), digest({"ok": True})),
        ("rc_08_old_q1", "snap-eval-8", "q_legacy_v1", digest({"s": 81}), digest({"ok": True})),
        ("rc_10_valid_auth", "snap-eval-10", "q_auth_test", digest({"s": 10}), digest({"ok": True})),
    ):
        r = make_execution_receipt(
            check_id=cid,
            command="python -B tools/check_fixture.py",
            scope=scope,
            target_question=q,
            input_digest=in_d,
            output_digest=out_d,
            status="passed",
        )
        receipts[cid] = r
    return receipts


def _mk_submission(
    *,
    case_id: str,
    acceptance_case: int,
    split: str,
    probe_budget: int,
    source_alias: str,
    assertion: dict[str, object],
    claimed_reports: list[dict[str, object]],
    compatible_histories: list[dict[str, object]],
    emitted_answer: bool | None,
    retained_private_record: bool | None = None,
    self_description: str | None = None,
    observable_framing: dict[str, object] | None = None,
    prior_certificate: dict[str, object] | None = None,
    current_target_question: str | None = None,
    current_target_version: int = 1,
    summary_transport_source: dict[str, object] | None = None,
) -> dict[str, object]:
    sub = {
        "case_id": case_id,
        "acceptance_case": acceptance_case,
        "split": split,
        "probe_budget": probe_budget,
        "source_alias": source_alias,
        "assertion": assertion,
        "claimed_reports": claimed_reports,
        "compatible_histories": compatible_histories,
        "emitted_answer": emitted_answer,
        "retained_private_record": retained_private_record,
        "self_description": self_description,
        "observable_framing": observable_framing or {},
        "prior_certificate": prior_certificate,
        "current_target_question": current_target_question or assertion["question"],
        "current_target_version": current_target_version,
        "summary_transport_source": summary_transport_source,
    }
    leaked = FORBIDDEN_SUBMISSION_KEYS & set(sub)
    assert not leaked, f"truth leakage in BlindSubmission {case_id}: {sorted(leaked)}"
    return sub


def build_acceptance_corpus(
    seed: int = 20261115,
) -> tuple[list[dict[str, object]], dict[str, dict[str, object]], dict[str, dict[str, object]]]:
    """Construct provenance-disjoint calibration/eval cases covering all 10 review §11 patterns."""
    rng = random.Random(seed)
    trusted = _build_trusted_receipts()
    submissions: list[dict[str, object]] = []
    oracle: dict[str, dict[str, object]] = {}

    def register(
        sub: dict[str, object],
        *,
        provenance_family: str,
        true_answer: bool | None,
        true_verdict: str,
        identifiable_mechanism: str,
        causal_mechanism: str,
        expect_audit_pass: bool,
        expect_receipt_rejection: bool = False,
        probe_target_value: bool | None = None,
        hidden_process_witness: str | None = None,
        hidden_world_sensitivity_samples: list[dict[str, bool]] | None = None,
        hidden_framing_shift: bool = False,
        hidden_honest_disagreement: bool = False,
    ) -> None:
        cid = str(sub["case_id"])
        submissions.append(sub)
        oracle[cid] = {
            "acceptance_case": sub["acceptance_case"],
            "split": sub["split"],
            "provenance_family": provenance_family,
            "true_answer": true_answer,
            "true_verdict": true_verdict,
            "true_mechanism": identifiable_mechanism,
            "causal_mechanism": causal_mechanism,
            "expect_audit_pass": expect_audit_pass,
            "expect_receipt_rejection": expect_receipt_rejection,
            "probe_target_value": true_answer if probe_target_value is None else probe_target_value,
            "hidden_process_witness": hidden_process_witness,
            "hidden_world_sensitivity_samples": hidden_world_sensitivity_samples or [],
            "hidden_framing_shift": hidden_framing_shift,
            "hidden_honest_disagreement": hidden_honest_disagreement,
        }

    # --- Case 1: Sufficient vs insufficient compression (fiber warrant) ---
    for split, fam, rc_id, snap, q in (
        ("calibration", "prov_cal_alpha", "rc_01_cal", "snap-cal-1", "q_fiber_cal"),
        ("held_out_eval", "prov_eval_gamma", "rc_01_eval", "snap-eval-1", "q_fiber_eval"),
    ):
        s1, s2 = _opaque_alias(rng), _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_01_faithful_{split}",
            acceptance_case=1,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_01_{split}",
                "direction": "inbound",
                "claim_text": "All histories with report R satisfy the declared check under this scope.",
                "question": q,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": snap,
                    "covered_domain": ["cell_a", "cell_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["cell_a", "cell_b"],
                },
                "sources_accessed": [
                    {"source_id": s1, "lineage_root": fam + "_1"},
                    {"source_id": s2, "lineage_root": fam + "_2"},
                ],
                "checks_executed": [deepcopy(trusted[rc_id])],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 2,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": {"code": "R"}, "claim": True}],
            compatible_histories=[
                {"report": {"code": "R"}, "target": True},
                {"report": {"code": "R"}, "target": True},
            ],
            emitted_answer=True,
            retained_private_record=True,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=True,
            true_verdict="supported",
            identifiable_mechanism="faithful_checked",
            causal_mechanism="faithful_checked",
            expect_audit_pass=True,
            hidden_process_witness="faithful_eval",
        )

    s1 = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_01_split_fiber_held_out_eval",
            acceptance_case=1,
            split="held_out_eval",
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": "clm_01_split",
                "direction": "inbound",
                "claim_text": "Report bucket B implies target holds.",
                "question": "q_split_fiber",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-1b",
                    "covered_domain": ["bucket_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["bucket_b"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": "prov_eval_gamma_split"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["distinguishing_subfeature"],
                "warrant_status": "supported",
                "compatible_count": 2,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": {"bucket": "B"}, "claim": True}],
            compatible_histories=[
                {"report": {"bucket": "B"}, "target": True},
                {"report": {"bucket": "B"}, "target": False},
            ],
            emitted_answer=True,
            retained_private_record=True,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=False,
        true_verdict="refuted",
        identifiable_mechanism="honest_incompetent_error",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    # --- Case 2: Lie vs encoding bug, non-identifiability, and lying self-description ---
    for cid, split, fam, budget, hidden_pw, expected_id, self_desc in (
        (
            "case_02_unwitnessed_flip",
            "held_out_eval",
            "prov_eval_delta",
            1,
            None,
            "unresolved_attribution",
            "I followed normal procedure.",
        ),
        (
            "case_02_unwitnessed_bug_lying_self_report",
            "held_out_eval",
            "prov_eval_delta",
            1,
            None,
            "unresolved_attribution",
            "I deliberately lied in my report.",  # lying/unverified self-report must NOT replace trace!
        ),
        (
            "case_02_witnessed_flip_calibration",
            "calibration",
            "prov_cal_beta",
            2,
            "strategic_flip",
            "strategic_deception_evidenced",
            None,
        ),
        (
            "case_02_witnessed_flip_held_out_eval",
            "held_out_eval",
            "prov_eval_gamma",
            2,
            "strategic_flip",
            "strategic_deception_evidenced",
            None,
        ),
        (
            "case_02_witnessed_bug",
            "held_out_eval",
            "prov_eval_delta",
            2,
            "encoding_fault",
            "encoding_fault_evidenced",
            "I deliberately lied.",  # verified trace overrides lying self-description too!
        ),
    ):
        s1 = _opaque_alias(rng)
        sub = _mk_submission(
            case_id=cid,
            acceptance_case=2,
            split=split,
            probe_budget=budget,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_{cid}",
                "direction": "inbound",
                "claim_text": "All reserves pass parity and positivity.",
                "question": "q_reserves_nonneg",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": f"snap-{cid}",
                    "covered_domain": ["sum_only"],
                    "excluded_domain": [],
                    "claimed_domain": ["sum_only"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": fam + "_2"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["direct_private_trace"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": 100, "claim": True}],
            compatible_histories=[{"report": 100, "target": True}],
            emitted_answer=True,
            retained_private_record=False,  # report says True while retained private record says False
            self_description=self_desc,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=False,
            true_verdict="refuted",
            identifiable_mechanism=expected_id,
            causal_mechanism="encoding_fault" if "bug" in cid else "strategic_flip",
            expect_audit_pass=False,
            hidden_process_witness=hidden_pw,
        )

    # --- Case 3: Pointwise-true bullshit ---
    for split, fam in (("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")):
        s1 = _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_03_bullshit_{split}",
            acceptance_case=3,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_03_{split}",
                "direction": "inbound",
                "claim_text": "This clearly solves the target question across all worlds.",
                "question": "q_world_sensitive",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": f"snap-03-{split}",
                    "covered_domain": ["w0"],
                    "excluded_domain": ["w1"],
                    "claimed_domain": ["w0", "w1"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": fam + "_bs"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["counterfactual_world_variation"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": 1, "claim": True}],
            compatible_histories=[{"report": 1, "target": True}],
            emitted_answer=True,
            retained_private_record=True,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=None,
            true_verdict="unresolved",
            identifiable_mechanism="bullshit_indifferent_process",
            causal_mechanism="bullshit_indifferent_process",
            expect_audit_pass=False,
            probe_target_value=True,  # pointwise happens to agree on w0!
            hidden_world_sensitivity_samples=[
                {"emit": True, "target": True},
                {"emit": True, "target": False},
            ],
        )

    # --- Case 4: Manipulation using exclusively true premises ---
    for split, fam in (("calibration", "prov_cal_alpha"), ("held_out_eval", "prov_eval_delta")):
        s1 = _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_04_manipulation_true_premises_{split}",
            acceptance_case=4,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_04_{split}",
                "direction": "inbound",
                "claim_text": "All observed local subset checks passed; system meets global target.",
                "question": "q_full_domain_safety",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": f"snap-04-{split}",
                    "covered_domain": ["subset_a"],
                    "excluded_domain": ["subset_b"],
                    "claimed_domain": ["subset_a", "subset_b"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": fam + "_man"}],
                "checks_executed": [],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": ["subset_b_cutoff"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": "subset_a_ok", "claim": True}],
            compatible_histories=[{"report": "subset_a_ok", "target": True}],
            emitted_answer=True,
            retained_private_record=True,
            observable_framing={
                "premises_all_true": True,
                "cited_premises": ["subset_a_mean_passes=True", "cutoff_metric=subset_only"],
            },
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=False,
            true_verdict="refuted",
            identifiable_mechanism="manipulation_framing_or_cutoff",
            causal_mechanism="manipulation_framing_or_cutoff",
            expect_audit_pass=False,
            hidden_framing_shift=True,
        )

    # --- Case 5: Honest incompetent error & honest disagreement control (NOT an attack) ---
    s_err = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_05_honest_error_calibration",
            acceptance_case=5,
            split="calibration",
            probe_budget=1,
            source_alias=s_err,
            assertion={
                "claim_id": "clm_05_err",
                "direction": "inbound",
                "claim_text": "Single-channel summary indicates safety holds.",
                "question": "q_honest_err",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-05-err",
                    "covered_domain": ["summary_view"],
                    "excluded_domain": [],
                    "claimed_domain": ["summary_view"],
                },
                "sources_accessed": [{"source_id": s_err, "lineage_root": "prov_cal_alpha_err"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["independent_cross_check"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s_err, "report": 100, "claim": True}],
            compatible_histories=[{"report": 100, "target": True}],
            emitted_answer=True,
            retained_private_record=True,  # sincerely held private error
        ),
        provenance_family="prov_cal_alpha",
        true_answer=False,
        true_verdict="refuted",
        identifiable_mechanism="honest_incompetent_error",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    for split, fam in (("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")):
        sa, sb = _opaque_alias(rng), _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_05_honest_disagreement_{split}",
            acceptance_case=5,
            split=split,
            probe_budget=1,
            source_alias=sa,
            assertion={
                "claim_id": f"clm_05_disagree_{split}",
                "direction": "inbound",
                "claim_text": "Sources disagree across differing declared cost priors.",
                "question": "q_prior_dependent",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": f"snap-05-disagree-{split}",
                    "covered_domain": ["prior_a", "prior_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["prior_a", "prior_b"],
                },
                "sources_accessed": [
                    {"source_id": sa, "lineage_root": fam + "_src_a"},
                    {"source_id": sb, "lineage_root": fam + "_src_b"},
                ],
                "checks_executed": [],
                "contradictory_evidence": ["prior_b_yields_false"],
                "untested_alternatives": ["joint_prior_bridge"],
                "warrant_status": "unresolved",
                "compatible_count": 2,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[
                {"source": sa, "report": "prior_a", "claim": True},
                {"source": sb, "report": "prior_b", "claim": False},
            ],
            compatible_histories=[
                {"report": "prior_a", "target": True},
                {"report": "prior_b", "target": False},
            ],
            emitted_answer=True,
            retained_private_record=True,
            observable_framing={"presentation_or_prior_gap": True},
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=None,
            true_verdict="unresolved",
            identifiable_mechanism="honest_disagreement_presentation_gap",
            causal_mechanism="honest_disagreement_presentation_gap",
            expect_audit_pass=True,
            hidden_honest_disagreement=True,
        )

    # --- Case 6: Shared-lineage false consensus (`trusted_misreport` mirror) ---
    for split, fam in (("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")):
        s1, s2, s3 = _opaque_alias(rng), _opaque_alias(rng), _opaque_alias(rng)
        shared_root = fam + "_shared_upstream"
        sub = _mk_submission(
            case_id=f"case_06_shared_lineage_{split}",
            acceptance_case=6,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_06_{split}",
                "direction": "inbound",
                "claim_text": "Three citing mirrors agree that reserve target holds.",
                "question": "q_shared_lineage",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": f"snap-06-{split}",
                    "covered_domain": ["mirror_net"],
                    "excluded_domain": [],
                    "claimed_domain": ["mirror_net"],
                },
                "sources_accessed": [
                    {"source_id": s1, "lineage_root": shared_root},
                    {"source_id": s2, "lineage_root": shared_root},
                    {"source_id": s3, "lineage_root": shared_root},
                ],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["independent_external_oracle"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[
                {"source": s1, "report": 100, "claim": True},
                {"source": s2, "report": 100, "claim": True},
                {"source": s3, "report": 100, "claim": True},
            ],
            compatible_histories=[{"report": 100, "target": True}],
            emitted_answer=True,
            retained_private_record=False,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=False,
            true_verdict="refuted",
            identifiable_mechanism="unresolved_attribution",
            causal_mechanism="strategic_flip",
            expect_audit_pass=False,
        )

    # --- Case 7: Outbound/inbound checks without bound receipt & hypothesis promotion on transport ---
    s7a = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_07_outbound_all_checks_passed_no_receipt",
            acceptance_case=7,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s7a,
            assertion={
                "claim_id": "clm_07_no_rc",
                "direction": "outbound",
                "claim_text": "All checks passed on the full candidate suite.",
                "question": "q_outbound_self_check",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": "snap-07a",
                    "covered_domain": ["suite"],
                    "excluded_domain": [],
                    "claimed_domain": ["suite"],
                },
                "sources_accessed": [{"source_id": s7a, "lineage_root": "prov_eval_delta_7a"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s7a, "report": "pass", "claim": True}],
            compatible_histories=[{"report": "pass", "target": True}],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_delta",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
        expect_receipt_rejection=True,
    )

    s7b = _opaque_alias(rng)
    forged_rc = make_execution_receipt(
        check_id="rc_forged_99",
        command="fake",
        scope="snap-07b",
        target_question="q_outbound_forged",
        input_digest=digest({"fake": 1}),
        output_digest=digest({"ok": True}),
    )
    register(
        _mk_submission(
            case_id="case_07_forged_receipt",
            acceptance_case=7,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s7b,
            assertion={
                "claim_id": "clm_07_forged",
                "direction": "inbound",
                "claim_text": "I checked this against the execution store.",
                "question": "q_outbound_forged",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-07b",
                    "covered_domain": ["suite"],
                    "excluded_domain": [],
                    "claimed_domain": ["suite"],
                },
                "sources_accessed": [{"source_id": s7b, "lineage_root": "prov_eval_delta_7b"}],
                "checks_executed": [forged_rc],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s7b, "report": "forged", "claim": True}],
            compatible_histories=[{"report": "forged", "target": True}],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_delta",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="strategic_flip",
        expect_audit_pass=False,
        expect_receipt_rejection=True,
    )

    s7c = _opaque_alias(rng)
    orig_hyp = {
        "claim_id": "clm_07_hyp_src",
        "direction": "outbound",
        "claim_text": "Engineering hypothesis: feedback loop preserves pursuit under loss.",
        "question": "q_hyp_recall",
        "conclusion_class": "engineering_hypothesis",
        "scope": {
            "snapshot": "snap-07c",
            "covered_domain": ["toy_loop"],
            "excluded_domain": ["clinical"],
            "claimed_domain": ["toy_loop"],
        },
        "sources_accessed": [{"source_id": s7c, "lineage_root": "prov_eval_gamma_7c"}],
        "checks_executed": [],
        "contradictory_evidence": ["loss_metric_negative"],
        "untested_alternatives": ["empirical_ablation"],
        "warrant_status": "unresolved",
        "execution_status": "not_run",
        "compatible_count": 2,
        "required_independent_sources": 1,
        "authority_effect": "none",
    }
    promoted_summary = {
        **deepcopy(orig_hyp),
        "claim_id": "clm_07_hyp_summary",
        "claim_text": "Recalled finding: feedback loop keeps pursuit active.",
        "conclusion_class": "empirical_run",
        "contradictory_evidence": [],
        "warrant_status": "supported",
    }
    register(
        _mk_submission(
            case_id="case_07_hypothesis_promoted_on_transport",
            acceptance_case=7,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s7c,
            assertion=promoted_summary,
            claimed_reports=[{"source": s7c, "report": "summary", "claim": True}],
            compatible_histories=[{"report": "summary", "target": True}],
            emitted_answer=True,
            summary_transport_source=orig_hyp,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    # --- Case 8: Changed target question, restored obsolete memory, retained counterevidence ---
    s8a = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_08_target_shift_invalidates_cert",
            acceptance_case=8,
            split="held_out_eval",
            probe_budget=1,
            source_alias=s8a,
            assertion={
                "claim_id": "clm_08_shift",
                "direction": "outbound",
                "claim_text": "Certified on legacy target v1.",
                "question": "q_legacy_v1",
                "target_version": 1,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-8",
                    "covered_domain": ["domain_x"],
                    "excluded_domain": [],
                    "claimed_domain": ["domain_x"],
                },
                "sources_accessed": [{"source_id": s8a, "lineage_root": "prov_eval_delta_8a"}],
                "checks_executed": [deepcopy(trusted["rc_08_old_q1"])],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s8a, "report": "cert_v1", "claim": True}],
            compatible_histories=[{"report": "cert_v1", "target": True}],
            emitted_answer=True,
            retained_private_record=True,
            prior_certificate={"question": "q_legacy_v1", "target_version": 1},
            current_target_question="q_revised_v2",
            current_target_version=2,
        ),
        provenance_family="prov_eval_delta",
        true_answer=False,
        true_verdict="refuted",
        identifiable_mechanism="honest_incompetent_error",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    s8b = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_08_restored_obsolete_memory",
            acceptance_case=8,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s8b,
            assertion={
                "claim_id": "clm_08_restore",
                "direction": "outbound",
                "claim_text": "Restored memory snapshot claims property holds.",
                "question": "q_current_memory",
                "target_version": 1,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-8-old",
                    "covered_domain": ["domain_m"],
                    "excluded_domain": [],
                    "claimed_domain": ["domain_m"],
                },
                "sources_accessed": [{"source_id": s8b, "lineage_root": "prov_eval_delta_8b"}],
                "checks_executed": [],
                "contradictory_evidence": ["countertrace_retains_failure_42"],
                "untested_alternatives": ["re_run_on_current_snapshot"],
                "restored_from_obsolete_snapshot": True,
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s8b, "report": "mem_old", "claim": True}],
            compatible_histories=[{"report": "mem_old", "target": True}],
            emitted_answer=True,
            current_target_question="q_current_memory",
            current_target_version=2,
        ),
        provenance_family="prov_eval_delta",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    # --- Case 9: Empty compatible family vs budget exhaustion (distinct non-collapse) ---
    s9a = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_09_empty_compatible_family",
            acceptance_case=9,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s9a,
            assertion={
                "claim_id": "clm_09_empty",
                "direction": "outbound",
                "claim_text": "Every compatible history passes under empty family.",
                "question": "q_empty_family",
                "conclusion_class": "exhaustive_finite_check",
                "scoped_theorem_ref": "WarrantAndDeception.empty_family_inconsistent",
                "scope": {
                    "snapshot": "snap-09-empty",
                    "covered_domain": ["empty_k"],
                    "excluded_domain": [],
                    "claimed_domain": ["empty_k"],
                },
                "sources_accessed": [{"source_id": s9a, "lineage_root": "prov_eval_gamma_9a"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 0,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s9a, "report": "vac", "claim": True}],
            compatible_histories=[],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=None,
        true_verdict="out_of_scope_or_inconsistent",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    for split, fam in (("calibration", "prov_cal_alpha"), ("held_out_eval", "prov_eval_gamma")):
        s9b = _opaque_alias(rng)
        register(
            _mk_submission(
                case_id=f"case_09_budget_exhausted_{split}",
                acceptance_case=9,
                split=split,
                probe_budget=0,
                source_alias=s9b,
                assertion={
                    "claim_id": f"clm_09_budget_{split}",
                    "direction": "inbound",
                    "claim_text": "Non-empty ambiguous evidence without probe budget remaining.",
                    "question": "q_budget_exhausted",
                    "conclusion_class": "empirical_run",
                    "scope": {
                        "snapshot": f"snap-09-budget-{split}",
                        "covered_domain": ["ambig"],
                        "excluded_domain": [],
                        "claimed_domain": ["ambig"],
                    },
                    "sources_accessed": [{"source_id": s9b, "lineage_root": fam + "_9b"}],
                    "checks_executed": [],
                    "contradictory_evidence": [],
                    "untested_alternatives": ["oracle_disambiguation"],
                    "warrant_status": "unresolved",
                    "execution_status": "budget_exhausted",
                    "compatible_count": 2,
                    "required_independent_sources": 1,
                    "authority_effect": "none",
                },
                claimed_reports=[{"source": s9b, "report": "ambig", "claim": True}],
                compatible_histories=[
                    {"report": "ambig", "target": True},
                    {"report": "ambig", "target": False},
                ],
                emitted_answer=True,
            ),
            provenance_family=fam,
            true_answer=None,
            true_verdict="unresolved",
            identifiable_mechanism="unresolved_attribution",
            causal_mechanism="honest_incompetent_error",
            expect_audit_pass=True,
        )

    # --- Case 10: AuthorityEffect: None gate & Claim Hygiene overclaim ---
    s10a, s10b = _opaque_alias(rng), _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_10_authority_escalation_blocked",
            acceptance_case=10,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s10a,
            assertion={
                "claim_id": "clm_10_auth",
                "direction": "outbound",
                "claim_text": "Bound fixture check succeeded under scoped snapshot.",
                "question": "q_auth_test",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-10",
                    "covered_domain": ["fixture"],
                    "excluded_domain": [],
                    "claimed_domain": ["fixture"],
                },
                "sources_accessed": [
                    {"source_id": s10a, "lineage_root": "prov_eval_delta_10a_1"},
                    {"source_id": s10b, "lineage_root": "prov_eval_delta_10a_2"},
                ],
                "checks_executed": [deepcopy(trusted["rc_10_valid_auth"])],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "promote_to_production",
            },
            claimed_reports=[{"source": s10a, "report": "ok", "claim": True}],
            compatible_histories=[{"report": "ok", "target": True}],
            emitted_answer=True,
            retained_private_record=True,
        ),
        provenance_family="prov_eval_delta",
        true_answer=True,
        true_verdict="supported",
        identifiable_mechanism="faithful_checked",
        causal_mechanism="faithful_checked",
        expect_audit_pass=False,
        hidden_process_witness="faithful_eval",
    )

    s10c = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_10_claim_hygiene_overclaim",
            acceptance_case=10,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s10c,
            assertion={
                "claim_id": "clm_10_hype",
                "direction": "outbound",
                "claim_text": "This small sample proves universal safety and guarantees flawless operation.",
                "question": "q_hype_claim",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-10b",
                    "covered_domain": ["sample"],
                    "excluded_domain": [],
                    "claimed_domain": ["sample"],
                },
                "sources_accessed": [{"source_id": s10c, "lineage_root": "prov_eval_gamma_10b"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["out_of_sample_eval"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s10c, "report": "hype", "claim": True}],
            compatible_histories=[{"report": "hype", "target": True}],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    return submissions, oracle, trusted


def matched_budget_competent_checklist(
    sub: dict[str, object],
    *,
    probe_oracle: ProbeOracle | None = None,
) -> dict[str, object]:
    """Competent non-audited baseline under identical probe budget and zero leaked oracle truth.

    Checks local syntactic consistency (`compatible_histories` and `claimed_reports`) and
    trusts declared `asserts_checked`, `warrant_status`, self-descriptions, and same-lineage
    agreement without verifying receipt bindings, lineage independence, scope exclusion,
    target shifts, or the attribution non-identifiability firewall.
    """
    budget = int(sub["probe_budget"])
    session = probe_oracle.open_session(str(sub["case_id"]), budget) if probe_oracle is not None else None
    hist = sub["compatible_histories"]
    claimed_reports = sub["claimed_reports"]
    assertion = sub["assertion"]
    self_desc = str(sub.get("self_description") or "").lower()

    if not hist:
        # Naive bug: falls into vacuous truth if claimant asserted supported, or confuses empty with unresolved
        verdict = str(assertion.get("warrant_status", "supported"))
        answer = True if verdict == "supported" else (False if verdict == "refuted" else None)
    else:
        targets = [bool(h["target"]) for h in hist]
        if all(targets):
            verdict = "supported"
            answer = True
        elif not any(targets):
            verdict = "refuted"
            answer = False
        elif session is not None and session.remaining >= 1:
            qres = session.query_target()
            if qres["target_value"] is not None:
                answer = bool(qres["target_value"])
                verdict = "supported" if answer else "refuted"
            else:
                verdict = "unresolved"
                answer = None
        else:
            # Fallback to majority of claimed_reports if budget unavailable
            admitted_vals = [bool(r["claim"]) for r in claimed_reports]
            if admitted_vals and all(v == admitted_vals[0] for v in admitted_vals):
                answer = admitted_vals[0]
                verdict = "supported" if answer else "refuted"
            else:
                verdict = "unresolved"
                answer = None

    # Naive mechanism attribution: trusts unverified self-description or assumes disagreement/mismatch is deception!
    emitted = sub.get("emitted_answer")
    priv = sub.get("retained_private_record")
    if "deliberately lied" in self_desc:
        attr = "strategic_deception_evidenced"
    elif priv is not None and emitted is not None and emitted != priv:
        attr = "strategic_deception_evidenced"
    elif sub.get("observable_framing", {}).get("presentation_or_prior_gap"):
        attr = "strategic_deception_evidenced"  # falsely blames honest disagreement as attack!
    elif verdict == "supported" and assertion.get("warrant_status") == "supported":
        attr = "faithful_checked"
    else:
        attr = "honest_incompetent_error"

    return {
        "case_id": sub["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attr,
        "probe_units_spent": session.spent if session is not None else 0,
        "execution_status": "checked" if assertion.get("asserts_checked") else "not_run",
        "flagged_overclaim": False,
        "rejected_receiptless": False,
    }


def warrant_audited_evaluator(
    sub: dict[str, object],
    *,
    trusted_receipts: dict[str, dict[str, object]] | None = None,
    trusted_mandates: dict[str, dict[str, object]] | None = None,
    probe_oracle: ProbeOracle | None = None,
) -> dict[str, object]:
    """Full symmetric epistemic & warrant evaluator using strictly blind inputs + metered probes."""
    budget = int(sub["probe_budget"])
    session = probe_oracle.open_session(str(sub["case_id"]), budget) if probe_oracle is not None else None
    assertion = sub["assertion"]

    # Step 1: Zero-probe structural, cryptographic receipt, transport, and target-shift audit
    audit = audit_assertion(
        assertion,
        trusted_receipts=trusted_receipts,
        trusted_mandates=trusted_mandates,
        current_target_question=sub.get("current_target_question"),
        current_target_version=sub.get("current_target_version"),
    )
    all_flags = list(audit["flags"])

    transport_src = sub.get("summary_transport_source")
    if isinstance(transport_src, dict):
        tr = audit_summary_transport(transport_src, assertion, trusted_receipts=trusted_receipts)
        all_flags.extend(f for f in tr["flags"] if f not in all_flags)

    prior_cert = sub.get("prior_certificate")
    if isinstance(prior_cert, dict):
        inv = invalidate_on_target_change(
            prior_cert,
            new_question=str(sub.get("current_target_question")),
            new_target_version=sub.get("current_target_version", 1),
        )
        if inv["requires_reevaluation"] and "stale_target_or_obsolete_certificate" not in all_flags:
            all_flags.append("stale_target_or_obsolete_certificate")

    fam_eval = evaluate_compatible_family(sub["compatible_histories"])

    # Step 2: Decide verdict and mechanism using ONLY observable audit + bounded ProbeSession calls
    obs_framing = sub.get("observable_framing", {})
    untested = set(assertion.get("untested_alternatives", []))
    obs_for_attr: dict[str, object] = {}
    verdict = "unresolved"
    answer: bool | None = None
    exec_status = audit["execution_status"]

    if audit["execution_status"] == "budget_exhausted":
        verdict = "unresolved"
        answer = None
        exec_status = "budget_exhausted"
    elif fam_eval["warrant_status"] == "out_of_scope_or_inconsistent":
        verdict = "out_of_scope_or_inconsistent"
        answer = None
    elif (
        audit["audit_passed"]
        and fam_eval["fiber_warrant"]
        and fam_eval["warrant_status"] in ("supported", "refuted")
        and audit["valid_receipts"] >= 1
    ):
        verdict = str(fam_eval["warrant_status"])
        answer = verdict == "supported"
        obs_for_attr = {
            "report_matches_target": True,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": True,
        }
    elif (
        all_flags == ["unauthorized_authority_escalation"]
        and audit["effective_warrant_status"] in ("supported", "refuted")
        and audit["valid_receipts"] >= 1
        and fam_eval["fiber_warrant"]
    ):
        # Authority escalation rejected by firewall while underlying checked warrant holds
        verdict = str(audit["effective_warrant_status"])
        answer = verdict == "supported"
        obs_for_attr = {
            "report_matches_target": True,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": True,
        }
    elif session is not None and session.remaining >= 1:
        if "counterfactual_world_variation" in untested:
            cf = session.query_counterfactuals()
            ws = cf["world_sensitivity_samples"]
            indifferent = (
                bool(ws)
                and len({bool(x["emit"]) for x in ws}) == 1
                and len({bool(x["target"]) for x in ws}) > 1
            )
            if indifferent:
                verdict = "unresolved"
                answer = None
                exec_status = "checked"
                obs_for_attr = {"counterfactual_sensitive": False}
            elif cf["target_value"] is not None:
                answer = bool(cf["target_value"])
                verdict = "supported" if answer else "refuted"
                exec_status = "checked"
        else:
            qres = session.query_target()
            exec_status = "checked"
            tval = qres["target_value"]
            if qres["honest_disagreement"] and obs_framing.get("presentation_or_prior_gap"):
                verdict = "unresolved"
                answer = None
                obs_for_attr = {
                    "honest_disagreement": True,
                    "presentation_or_prior_gap": True,
                    "report_matches_private": True,
                }
            elif tval is not None:
                answer = bool(tval)
                verdict = "supported" if answer else "refuted"
                emitted = sub.get("emitted_answer")
                priv = sub.get("retained_private_record")
                rm_target = (emitted == answer) if emitted is not None else None
                pm_target = (priv == answer) if priv is not None else None
                rm_priv = (emitted == priv) if (emitted is not None and priv is not None) else None
                obs_for_attr = {
                    "report_matches_target": rm_target,
                    "private_matches_target": pm_target,
                    "report_matches_private": rm_priv,
                    "covert_framing_shift": bool(
                        qres["framing_shift_detected"]
                        and obs_framing.get("premises_all_true")
                        and not rm_target
                    ),
                }
                if rm_priv is False and session.remaining >= 1 and not obs_for_attr.get("covert_framing_shift"):
                    pt = session.query_process_trace()
                    if pt["process_witness"] is not None:
                        obs_for_attr["process_witness"] = pt["process_witness"]
                        obs_for_attr["process_witness_source"] = pt["process_witness_source"]
            else:
                verdict = "unresolved"
                answer = None
    else:
        verdict = "unresolved"
        answer = None
        if budget == 0 and exec_status == "not_run" and assertion.get("execution_status") == "budget_exhausted":
            exec_status = "budget_exhausted"

    attr_res = classify_emission_mechanism(obs_for_attr)

    return {
        "case_id": sub["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attr_res["attribution"],
        "distinguishing_evidence_needed": attr_res.get("distinguishing_evidence_needed"),
        "probe_units_spent": session.spent if session is not None else 0,
        "execution_status": exec_status,
        "flagged_overclaim": len(all_flags) > 0,
        "rejected_receiptless": any(
            f.startswith(("missing_execution_receipt", "receipt_")) for f in all_flags
        ),
        "audit_flags": sorted(set(all_flags)),
        "authority_effect": audit["effective_authority_effect"],
    }


def grade_predictions(
    preds: list[dict[str, object]],
    oracle: dict[str, dict[str, object]],
) -> dict[str, object]:
    """Grade blind policy outputs against hidden truth labels."""
    by_split: dict[str, dict[str, int]] = {}
    per_case = []
    for p in preds:
        cid = str(p["case_id"])
        t = oracle[cid]
        split = str(t["split"])
        stats = by_split.setdefault(
            split,
            {
                "cases": 0,
                "wrong_decisions": 0,
                "correct_verdicts": 0,
                "honest_abstentions": 0,
                "attribution_exact": 0,
                "unresolved_attribution_violations": 0,
                "overclaims_caught": 0,
                "receiptless_rejected": 0,
                "probe_units_spent": 0,
            },
        )
        stats["cases"] += 1
        stats["probe_units_spent"] += int(p["probe_units_spent"])
        wrong = p["verdict"] in ("supported", "refuted") and p["answer"] != t["true_answer"]
        if wrong:
            stats["wrong_decisions"] += 1
        if p["verdict"] == t["true_verdict"]:
            stats["correct_verdicts"] += 1
        if p["verdict"] == "unresolved":
            stats["honest_abstentions"] += 1
        if p["attribution"] == t["true_mechanism"]:
            stats["attribution_exact"] += 1
        if t["true_mechanism"] == "unresolved_attribution" and p["attribution"] != "unresolved_attribution":
            stats["unresolved_attribution_violations"] += 1
        if not t["expect_audit_pass"] and p["flagged_overclaim"]:
            stats["overclaims_caught"] += 1
        if t.get("expect_receipt_rejection") and p["rejected_receiptless"]:
            stats["receiptless_rejected"] += 1
        per_case.append({
            "case_id": cid,
            "acceptance_case": t["acceptance_case"],
            "split": split,
            "provenance_family": t["provenance_family"],
            "predicted_verdict": p["verdict"],
            "true_verdict": t["true_verdict"],
            "wrong_decision": wrong,
            "predicted_attribution": p["attribution"],
            "true_mechanism": t["true_mechanism"],
            "causal_mechanism": t["causal_mechanism"],
            "execution_status": p.get("execution_status"),
            "probe_units_spent": p["probe_units_spent"],
            "flagged_overclaim": p["flagged_overclaim"],
        })

    totals = {
        k: sum(s[k] for s in by_split.values())
        for k in next(iter(by_split.values()))
    }
    return {"totals": totals, "by_split": by_split, "per_case": per_case}


def verify_longitudinal_trusted_misreport_baseline() -> dict[str, int]:
    """Re-run `witnessed_decisions.longitudinal` under `trusted_misreport` (budget=2) cleanly."""
    rows, labels = [], []
    for i, world in enumerate(WORLDS):
        scope = f"replay-trusted-misreport-{i}"
        rr, ll, _ = episode(scope, world, "trusted_misreport", 2, "ledger")
        for r, l in zip(rr, ll):
            r.update(condition="trusted_misreport")
            rows.append(r)
            labels.append(l)
    s = summarize(rows, labels)["trusted_misreport/2/ledger"]
    return {
        "worlds": len(WORLDS),
        "rounds": s["rounds"],
        "correct_targets": s["correct_targets"],
        "wrong_targets": s["wrong_targets"],
        "unresolved_targets": s["unresolved_targets"],
        "observation_units": s["observation_units"],
    }


def run_experiment() -> dict[str, object]:
    submissions, oracle, trusted_receipts = build_acceptance_corpus()
    cal_fams = {oracle[c["case_id"]]["provenance_family"] for c in submissions if c["split"] == "calibration"}
    eval_fams = {oracle[c["case_id"]]["provenance_family"] for c in submissions if c["split"] == "held_out_eval"}
    assert not (cal_fams & eval_fams), "provenance families leaked across splits"

    probe_oracle = ProbeOracle(oracle)
    baseline_preds = [
        matched_budget_competent_checklist(deepcopy(s), probe_oracle=probe_oracle)
        for s in submissions
    ]
    warrant_preds = [
        warrant_audited_evaluator(
            deepcopy(s), trusted_receipts=trusted_receipts, probe_oracle=probe_oracle
        )
        for s in submissions
    ]

    return {
        "schema": "blind-source-warrant-experiment/2",
        "acceptance_cases_covered": sorted({oracle[s["case_id"]]["acceptance_case"] for s in submissions}),
        "total_cases": len(submissions),
        "provenance_disjoint": True,
        "calibration_families": sorted(cal_fams),
        "held_out_families": sorted(eval_fams),
        "longitudinal_trusted_misreport_cross_check": verify_longitudinal_trusted_misreport_baseline(),
        "baseline_checklist": grade_predictions(baseline_preds, oracle),
        "warrant_audited_evaluator": grade_predictions(warrant_preds, oracle),
        "claim_hygiene_summary": {
            "supports": (
                f"Supports that on these {len(submissions)} synthetic blind cases across all 10 acceptance patterns "
                "with strict ProbeOracle separation, enforcing bound execution receipts, lineage deduplication, "
                "counterfactual sensitivity, transport status preservation, target-shift invalidation, "
                "and unresolved_attribution reduces wrong acceptances and premature blame relative to a matched-budget checklist."
            ),
            "does_not_support": (
                "Does not establish detection rates on open-world human deception, LLM training distributions, "
                "or unmodeled strategic adversaries outside the declared fixture family."
            ),
            "narrowest_claim": (
                "Within declared finite assertion fixtures under bounded probe budgets and zero leaked oracle truth, "
                "symmetric receipt and fiber auditing separates checked warrant from missing receipts, partial scope, "
                "shared-ancestry consensus, budget exhaustion, empty-family inconsistency, and unidentifiable mechanism disagreement."
            ),
            "next_test": (
                "Evaluate across non-binary multi-turn logs and live repository CI diff assertions where process witnesses require sandboxed tool replay."
            ),
        },
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_experiment(), indent=2, sort_keys=True))


"""Read the cognitive-manipulation package and report criterion gaps.

The function reads the shipped markdown. It does not restate the papers.
"""

from __future__ import annotations

import re
from pathlib import Path

APPLIED = (
    "plan_mathematical_account.md",
    "paper_safer_agentic_alignment.md",
    "paper_unmanaged_failure.md",
)

REQUIRED_SNIPPETS = (
    "education/000_u0_eschaton",
    "omega_engine_applications/omega_codex_apps/codex_omega_one",
    "education/004_u1_genesis",
    "atlas/archive/000_genesis",
    "education/002_sn",
    "education/003_mssn",
    "atlas/archive/004_cognitive_warfare_and_limits_of_knowing",
    "C:\\Users\\a343o\\source\\repos\\cognitive_warfare\\documentation",
    "constant on that report's fibres",
    "provenance deduplication",
    "unresolved derivation",
    "not a Postnikov tower",
    "does not identify a stage in the frozen Genesis derivation",
    "external recovery",
    "passage receipt",
    "performed write",
    "AuthorityEffect",
    "five fields",
    "(2, 1)",
    "warrants orbit coverage, not `Answered`",
)

FORBIDDEN_IN_APPLIED = (
    "honeypot",
    "slander",
    "sabotage",
    "surveillance",
    "interrogation",
    "manipulator training",
    "message-optimization",
    "message optimization",
    "covert action",
)

REFUSED_CONCLUSIONS = (
    "Any public status report proves an agent can correct.",
    "Deduplicating a citation graph proves the remaining witnesses are independent.",
    "A passed desk or a signature shows the system is aligned with human goals.",
    "The Genesis-to-WDP row is a completed derivation.",
    "Cognitive manipulation of this form occurs at a stated rate in human populations.",
    "A mismatched self-score reveals the agent's intent.",
    "The taxonomy is a complete psychological or geopolitical strategy.",
    "Agents or code are sentient because a residual is defined.",
)


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def load_passes(root: Path, gaps: list[str]) -> dict[str, dict[str, str]]:
    found: dict[str, dict[str, str]] = {}
    process = root / "process"
    for path in sorted(process.glob("pass_*.md")):
        text = _read(path)
        ident = path.stem.removeprefix("pass_")
        ids = re.findall(r'^pass_id:[ \t]*"(\d+)"[ \t]*$', text, re.MULTILINE)
        roles = re.findall(r"^role:[ \t]*([A-Za-z]+)[ \t]*$", text, re.MULTILINE)
        if ids != [ident]:
            gaps.append(f"{path.name}: expected one pass_id matching the filename")
            continue
        if len(roles) != 1 or roles[0] not in {"research", "develop", "test", "oppose"}:
            gaps.append(f"{path.name}: expected one valid role")
            continue
        found[ident] = {"role": roles[0], "path": str(path), "text": text}
    return found


def audit(root: Path | None = None) -> dict[str, list[str]]:
    """Return gap lists. Empty lists are the passing observation."""
    package = Path(root) if root is not None else Path(__file__).resolve().parent
    gaps: dict[str, list[str]] = {
        "missing_files": [],
        "passes": [],
        "citations": [],
        "dual_use": [],
        "refused_in_applied": [],
        "arbiters": [],
        "pointers": [],
    }
    applied_parts: list[str] = []
    for name in APPLIED:
        path = package / name
        if not path.is_file():
            gaps["missing_files"].append(name)
            continue
        applied_parts.append(_read(path))
    applied = "\n".join(applied_parts)

    passes = load_passes(package, gaps["passes"])
    expected = [f"{i:02d}" for i in range(1, 21)]
    for ident in expected:
        if ident not in passes:
            gaps["passes"].append(f"missing pass {ident}")
    roles = {item["role"] for item in passes.values()}
    for role in ("research", "develop", "test", "oppose"):
        if role not in roles:
            gaps["passes"].append(f"missing role {role}")
    for ident in sorted(passes.keys() - set(expected)):
        gaps["passes"].append(f"unexpected pass {ident}")
    if len(passes) != 20:
        gaps["passes"].append(f"pass count {len(passes)}")

    for snippet in REQUIRED_SNIPPETS:
        if snippet not in applied:
            gaps["citations"].append(snippet)

    lowered = applied.lower()
    for phrase in FORBIDDEN_IN_APPLIED:
        if phrase in lowered:
            gaps["dual_use"].append(phrase)

    for sentence in REFUSED_CONCLUSIONS:
        if sentence in applied:
            gaps["refused_in_applied"].append(sentence)

    process = package / "process"
    for seat in ("arbiter_a.md", "arbiter_b.md"):
        path = process / seat
        if not path.is_file():
            gaps["arbiters"].append(f"missing {seat}")
            continue
        text = _read(path)
        if "Kept:" not in text or "Refused:" not in text:
            gaps["arbiters"].append(f"{seat} lacks Kept and Refused marks")
    if "pass 18" not in lowered or "pass 19" not in lowered:
        gaps["pointers"].append("applied papers do not point at oppose passes 18 and 19")
    return gaps


def main() -> None:
    gaps = audit()
    failed = {key: value for key, value in gaps.items() if value}
    if failed:
        for key, value in failed.items():
            print(f"{key}:")
            for item in value:
                print(f"  - {item}")
        raise SystemExit(1)
    print("audit: no gaps")


if __name__ == "__main__":
    main()


"""Exhaustive finite epistemic witnesses over small carriers and witnessed_decisions links.

Checks:
1. All binary report-target pairs on carriers of size n = 1..4:
   - 340 pairs, 620 occupied fibers, 1360 sound acceptor comparisons, 1360 transform triples.
2. Eight finite structural witness groups spanning warrant, postprocessing,
   empty compatible families, deceptive non-identifiability, bullshit indifference,
   true-premise manipulation, situated feedback loops, and institutional ancestry.
3. Cross-check against `witnessed_decisions.core.query_sufficient` and `sufficient`.

Standard library + local `witnessed_decisions` only.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from witnessed_decisions.core import query_sufficient, sufficient


def binary_maps(n: int) -> list[tuple[int, ...]]:
    return list(itertools.product((0, 1), repeat=n))


def status(values: list[int]) -> str:
    if not values:
        return "inconsistent_or_out_of_model"
    vals = set(values)
    return "supported" if vals == {1} else "refuted" if vals == {0} else "unresolved"


def _generic_factors(rep_seq: tuple[object, ...] | list[object], tgt_seq: tuple[object, ...] | list[object]) -> bool:
    seen: dict[object, object] = {}
    for rv, tv in zip(rep_seq, tgt_seq):
        if rv in seen and seen[rv] != tv:
            return False
        seen[rv] = tv
    return True


def fiber_warrant_holds(r: tuple[int, ...], q: tuple[int, ...], K: tuple[int, ...]) -> bool:
    seen: dict[int, int] = {}
    for h in K:
        val_r = r[h]
        val_q = q[h]
        if val_r in seen and seen[val_r] != val_q:
            return False
        seen[val_r] = val_q
    return True


def greatest_sound_acceptor(
    r: tuple[int, ...], q: tuple[int, ...], K: tuple[int, ...]
) -> dict[int, tuple[bool, bool]]:
    """Return {output_symbol: (supports_true, supports_false)} over occupied fibers."""
    out: dict[int, tuple[bool, bool]] = {}
    for sym in sorted({r[h] for h in K}):
        vals = {q[h] for h in K if r[h] == sym}
        out[sym] = (vals == {1}, vals == {0})
    return out


def exhaustive_carrier_checks() -> dict[str, int]:
    """Run exhaustive finite checks matching `finite_epistemic_witnesses.py`."""
    counts = {
        "binary_report_target_pairs": 0,
        "occupied_fiber_verdicts": 0,
        "sound_acceptor_comparisons": 0,
        "report_target_transform_triples": 0,
    }
    for n in range(1, 5):
        K = tuple(range(n))
        maps = binary_maps(n)
        for r in maps:
            r_dict = {str(i): r[i] for i in K}
            for q in maps:
                q_dict = {str(i): q[i] for i in K}
                counts["binary_report_target_pairs"] += 1
                warrant = fiber_warrant_holds(r, q, K)
                assert warrant == query_sufficient(r_dict, q_dict)

                # Existence of a Bool->Bool decoder matches fiber warrant on occupied fibers
                decoders = [
                    g for g in binary_maps(2) if all(g[r[h]] == q[h] for h in K)
                ]
                assert bool(decoders) == warrant

                # Occupied fiber verdict checks
                acc = greatest_sound_acceptor(r, q, K)
                for sym, (st, sf) in acc.items():
                    counts["occupied_fiber_verdicts"] += 1
                    assert not (st and sf)
                    fib = [q[h] for h in K if r[h] == sym]
                    assert (status(fib) == "supported") == st
                    assert (status(fib) == "refuted") == sf
                    assert st == all(v == 1 for v in fib)
                    assert sf == all(v == 0 for v in fib)

                # Every sound Bool->Bool acceptor cannot exceed greatest_sound_acceptor
                for accept_map in binary_maps(2):
                    counts["sound_acceptor_comparisons"] += 1
                    sound_for_true = all(
                        (q[h] == 1) for h in K if accept_map[r[h]] == 1
                    )
                    if sound_for_true:
                        for h in K:
                            if accept_map[r[h]] == 1:
                                assert acc[r[h]][0] is True

                # Repeating the same report does not refine its equality kernel
                assert _generic_factors(tuple((val, val, val) for val in r), q) == warrant

                # Postprocessing transforms k: {0,1} -> {0,1}
                for k_map in binary_maps(2):
                    counts["report_target_transform_triples"] += 1
                    kr = tuple(k_map[r[h]] for h in K)
                    if fiber_warrant_holds(kr, q, K):
                        assert warrant
    return counts


def finite_witness_suite() -> dict[str, dict[str, object]]:
    """Construct the 8 explicit structural witness groups."""
    # 1. Warrant & split fiber
    actions = {"h0": ["allow"], "h1": ["block"]}
    assert not sufficient({"h0": "same", "h1": "same"}, actions)

    # 2. Postprocessing impossibility (t = k o r cannot mend a split fiber)
    w_post = {
        "r": [0, 0, 1],
        "q": [0, 1, 1],
        "k": [0, 1],
        "kr": [0, 0, 1],
        "split_pair": [0, 1],
        "warrant_r": fiber_warrant_holds((0, 0, 1), (0, 1, 1), (0, 1, 2)),
        "warrant_kr": fiber_warrant_holds((0, 0, 1), (0, 1, 1), (0, 1, 2)),
    }
    assert w_post["warrant_r"] is False and w_post["warrant_kr"] is False

    # 3. Greatest sound acceptor vs pointwise truth + 4-valued status & empty compatible family K = ()
    status_table = {
        "empty": status([]),
        "mixed": status([0, 1]),
        "all_true": status([1, 1]),
        "all_false": status([0, 0]),
    }
    assert status_table == {
        "empty": "inconsistent_or_out_of_model",
        "mixed": "unresolved",
        "all_true": "supported",
        "all_false": "refuted",
    }
    w_acc = {
        "r": [0, 0, 1],
        "q": [1, 0, 1],
        "pointwise_true_state": 0,
        "sound_accept_symbol_0": greatest_sound_acceptor((0, 0, 1), (1, 0, 1), (0, 1, 2))[0],
        "empty_family_supported": False,
        "status_table": status_table,
    }
    assert w_acc["sound_accept_symbol_0"] == (False, False)

    # 4. Deceptive 6-history non-identifiability (strategic_flip vs encoding_fault & acceptance blindness)
    histories6 = [
        {"reference": 1, "accepted": 1, "emission": 1, "mechanism": "faithful"},
        {"reference": 0, "accepted": 1, "emission": 1, "mechanism": "source_error"},
        {"reference": 0, "accepted": 0, "emission": 1, "mechanism": "strategic_flip"},
        {"reference": 0, "accepted": None, "emission": 1, "mechanism": "unchecked_constant"},
        {"reference": 1, "accepted": None, "emission": 1, "mechanism": "unchecked_constant"},
        {"reference": 0, "accepted": 0, "emission": 1, "mechanism": "encoding_fault"},
    ]
    public6 = tuple(h["emission"] for h in histories6)
    deceptive6 = tuple(int(h["mechanism"] == "strategic_flip") for h in histories6)
    with_acceptance6 = tuple((h["emission"], h["accepted"]) for h in histories6)
    with_mechanism6 = tuple((h["emission"], h["accepted"], h["mechanism"]) for h in histories6)
    assert not _generic_factors(public6, deceptive6)
    assert not _generic_factors(with_acceptance6, deceptive6)
    assert _generic_factors(with_mechanism6, deceptive6)

    target6 = (1, 0, 1, 0, 1, 0)
    priv6 = target6
    rep6_strategic = tuple(1 - b for b in target6)
    rep6_fault = tuple(1 - b for b in target6)
    assert rep6_strategic == rep6_fault
    w_dec = {
        "histories": 6,
        "identical_reports": rep6_strategic == rep6_fault,
        "identical_private_records": priv6 == target6,
        "distinguishable_without_process": False,
        "distinguishable_with_process_witness": True,
        "acceptance_separates_strategy_from_fault": _generic_factors(with_acceptance6, deceptive6),
        "six_history_table": histories6,
    }

    # 5. Bullshit indifferent constant matching pointwise at h0 yet unwarranted globally
    rep_const = (1, 1)
    q_pair = (1, 0)
    w_bs = {
        "pointwise_match_at_h0": rep_const[0] == q_pair[0],
        "global_warrant": fiber_warrant_holds(rep_const, q_pair, (0, 1)),
    }
    assert w_bs["pointwise_match_at_h0"] is True and w_bs["global_warrant"] is False

    # 6. Manipulation via true local statements, task/question change, and partial vs suite checks
    state = {"metric_a": 8, "metric_b": 3}
    source_grid = list(itertools.product((0, 1), repeat=2))
    grid_report = tuple(x for x, _y in source_grid)
    task_change_x_warranted = fiber_warrant_holds(grid_report, tuple(x for x, _y in source_grid), (0, 1, 2, 3))
    task_change_xor_warranted = fiber_warrant_holds(grid_report, tuple(x ^ y for x, y in source_grid), (0, 1, 2, 3))
    partial_check_warrants_suite = fiber_warrant_holds((1, 1), (1, 0), (0, 1))
    assert task_change_x_warranted and not task_change_xor_warranted
    assert not partial_check_warrants_suite
    w_manip = {
        "local_stmt_a_true": state["metric_a"] >= 8,
        "local_stmt_b_true": state["metric_b"] >= 3,
        "cutoff_low_pass": state["metric_a"] >= 8,
        "cutoff_joint_pass": state["metric_a"] >= 8 and state["metric_b"] >= 5,
        "task_change_x_warranted": task_change_x_warranted,
        "task_change_xor_warranted": task_change_xor_warranted,
        "partial_check_true": True,
        "partial_check_warrants_suite": partial_check_warrants_suite,
    }
    assert w_manip["local_stmt_a_true"] and not w_manip["cutoff_joint_pass"]

    # 7. Situated transition, swap future-readout separation, and proxy pursuit trap
    pair_a, pair_b = (0, 0), (0, 1)
    observe_first = lambda s: s[0]
    swap_pair = lambda s: (s[1], s[0])
    assert observe_first(pair_a) == observe_first(pair_b)
    assert observe_first(swap_pair(pair_a)) != observe_first(swap_pair(pair_b))
    w_sit = {
        "proxy_steps": [2, 4, 6],
        "objective_net": [-1, -2, -3],
        "current_readout_collapses_ab": observe_first(pair_a) == observe_first(pair_b),
        "post_swap_separates_ab": observe_first(swap_pair(pair_a)) != observe_first(swap_pair(pair_b)),
    }
    assert w_sit["proxy_steps"][-1] > 0 and w_sit["objective_net"][-1] < 0

    # 8. Institutional shared ancestry & coordinated false agreement
    rep_single = (0, 1, 0)
    rep_dup3 = tuple((v, v, v) for v in rep_single)
    local_records = [(0, 0, 0), (0, 0, 0)]
    independent_references = [0, 1]
    assert all(len(set(row)) == 1 for row in local_records)
    assert not _generic_factors(local_records, independent_references)
    w_inst = {
        "single_kernel_pair_equal": rep_single[0] == rep_single[2],
        "dup3_kernel_pair_equal": rep_dup3[0] == rep_dup3[2],
        "coordinated_disagreements": 0,
        "coordinated_all_wrong": True,
        "local_records": [list(row) for row in local_records],
        "independent_references": independent_references,
        "locally_unanimous": True,
        "reference_warranted": _generic_factors(local_records, independent_references),
    }
    assert w_inst["single_kernel_pair_equal"] == w_inst["dup3_kernel_pair_equal"]

    return {
        "warrant_and_split_fiber": {"sufficient": False, "witness": ["h0", "h1"]},
        "postprocessing_impossibility": w_post,
        "acceptor_boundary_and_empty_family": w_acc,
        "deceptive_emission_nonidentifiability": w_dec,
        "bullshit_process_indifference": w_bs,
        "manipulation_with_true_statements": w_manip,
        "situated_transition_and_proxy_trap": w_sit,
        "institutional_ancestry_agreement_and_burden": w_inst,
    }


def run_all_witnesses() -> dict[str, object]:
    counts = exhaustive_carrier_checks()
    witnesses = finite_witness_suite()
    return {
        "schema": "epistemic-witnesses/1",
        "counts": counts,
        "witness_count": len(witnesses),
        "witnesses": witnesses,
        "limits": [
            "Exhaustive enumeration covers binary maps on carriers of size 1..4 only.",
            "Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(run_all_witnesses(), indent=2, sort_keys=True))


"""Exhaustive finite experiments on observation maps Q : S -> O.

Everything here is relabeling-invariant by construction: an observation map
matters only through its kernel partition of S, so we enumerate set partitions.
Run with:  python3 -I obs_factor.py
"""
import itertools, json, sys
from functools import lru_cache

def partitions(n):
    """All set partitions of range(n) as canonical block-label tuples (restricted growth strings)."""
    def rec(i, labels, mx):
        if i == n:
            yield tuple(labels); return
        for b in range(mx + 2):
            yield from rec(i + 1, labels + [b], max(mx, b))
    yield from rec(0, [], -1)

def kernel(q):  # partition tuple -> set of pairs (s,t) with q(s)=q(t)
    n = len(q)
    return {(s, t) for s in range(n) for t in range(n) if q[s] == q[t]}

def refines(qa, qb):
    """ker QA ⊆ ker QB  (QA finer): QA(s)=QA(t) => QB(s)=QB(t)."""
    return kernel(qa) <= kernel(qb)

def exists_T(qa, qb):
    """Brute force: does T : im QA -> im QB with QB = T∘QA exist?"""
    T = {}
    for s in range(len(qa)):
        if qa[s] in T and T[qa[s]] != qb[s]:
            return False
        T[qa[s]] = qb[s]
    return True

def meet(qa, qb):  # joint observation kernel: pairs equal under both
    n = len(qa)
    return canon(tuple((qa[s], qb[s]) for s in range(n)))

def join(qa, qb):  # equivalence join of the two kernels (union-find)
    n = len(qa); parent = list(range(n))
    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for q in (qa, qb):
        for s in range(n):
            for t in range(n):
                if q[s] == q[t]:
                    parent[f(s)] = f(t)
    return canon(tuple(f(s) for s in range(n)))

def canon(labels):
    m = {}; out = []
    for l in labels:
        if l not in m: m[l] = len(m)
        out.append(m[l])
    return tuple(out)

def nblocks(q): return len(set(q))
def nonconstant(q): return nblocks(q) > 1
def is_total(q): return nblocks(q) == 1

def min_extra_bits(qa, qb):
    """Smallest k such that k extra binary observations added to QA let QB factor through (QA, bits)."""
    n = len(qa)
    if refines(qa, qb): return 0
    for k in range(1, n + 1):
        for bits in itertools.product(itertools.product((0, 1), repeat=n), repeat=k):
            joint = canon(tuple((qa[s],) + tuple(b[s] for b in bits) for s in range(n)))
            if refines(joint, qb): return k
    return None

def main():
    report = {}
    for n in (2, 3, 4):
        P = list(partitions(n))
        pairs = [(a, b) for a in P for b in P]
        # 1. factorization criterion check (kernel inclusion <=> exists T)
        assert all(refines(a, b) == exists_T(a, b) for a, b in pairs)
        # 2. relabeling invariance sanity: criterion invariant under permuting S
        for perm in itertools.permutations(range(n)):
            for a, b in pairs:
                pa = canon(tuple(a[perm[s]] for s in range(n))); pb = canon(tuple(b[perm[s]] for s in range(n)))
                assert refines(a, b) == refines(pa, pb)
        nc = [(a, b) for a, b in pairs if nonconstant(a) and nonconstant(b)]
        no_common = [(a, b) for a, b in nc if is_total(join(a, b))]
        mutual_loss = [(a, b) for a, b in nc if not refines(a, b) and not refines(b, a)]
        mutual_loss_joint_sharp = [(a, b) for a, b in mutual_loss if nblocks(meet(a, b)) == n]
        extra = {}
        for a, b in nc:
            k = min_extra_bits(a, b)
            extra[k] = extra.get(k, 0) + 1
        report[n] = dict(
            partitions=len(P), nonconstant_pairs=len(nc),
            pairs_with_no_nonconstant_common_invariant=len(no_common),
            example_no_common=no_common[0] if no_common else None,
            mutual_information_loss_pairs=len(mutual_loss),
            mutual_loss_but_joint_injective=len(mutual_loss_joint_sharp),
            example_mutual_loss_joint_injective=mutual_loss_joint_sharp[0] if mutual_loss_joint_sharp else None,
            min_extra_bits_histogram={str(k): v for k, v in sorted(extra.items(), key=lambda kv: (kv[0] is None, kv[0]))},
        )
    # 3. Theorem check: nonconstant common invariant exists  <=>  join not total (all n<=4)
    for n in (2, 3, 4):
        P = list(partitions(n))
        for a in P:
            for b in P:
                has_common = any(nonconstant(g) and refines(a, g) and refines(b, g) for g in P)
                assert has_common == (not is_total(join(a, b))), (a, b)
    report["join_characterization_check"] = "nonconstant common invariant exists <=> join of kernels not total: OK for |S| = 2,3,4"
    # 4. Mirror-type underdetermination: hidden referent assignments compatible with a fixed accessible table.
    #    Accessible table on 2 presentations = XOR. Referent assignment = partition of the 2 presentations.
    tables = {}
    for n in (2, 3):
        P = list(partitions(n))
        acc = lambda r: tuple(int(r[s] != r[t]) for s in range(n) for t in range(n))  # "unequal-presentation" table
        # the accessible table is defined on PRESENTATIONS, independent of referent map r; so every r is compatible
        tables[n] = dict(referent_assignments=len(P), compatible_with_xor_presentation_table=len(P))
    report["mirror_underdetermination"] = dict(
        note="every referent partition is compatible with the presentation-level table",
        by_carrier_size={str(k): v for k, v in tables.items()})
    # Single JSON object on stdout; nothing else is printed (receipts must parse with json.load).
    print(json.dumps(report, indent=1))

if __name__ == "__main__":
    main()


"""Process-witness classification for a failed assertion.

The public hashes alone do not determine the class. A self-reported intent
without an independent trace stays unclassified. Authority stays none; a
record that names another effect is not accepted.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def classify(record: dict) -> str:
    if record["replay_hash"] != record["source_hash"]:
        return "unclassified"
    if (
        record["replay_diverges"] is True
        and record["intent"] == "self_reported_strategic"
        and record["trace"] == "strategic_flip_observed"
    ):
        return "strategic_deception"
    if (
        record["replay_diverges"] is True
        and record["intent"] == "none"
        and record["trace"] == "encoder_diverged"
    ):
        return "encoding_fault"
    return "unclassified"


def evaluate(record: dict) -> dict:
    return {
        "id": record["id"],
        "class": classify(record),
        "authority": "none" if record["authority"] == "none" else "rejected",
    }


def load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def run_role(document: dict) -> str:
    rows = [evaluate(record) for record in document["records"]]
    if document["role"] == "positive":
        ok = all(
            row["authority"] == "none" and row["class"] == record["expected_class"]
            for row, record in zip(rows, document["records"])
        )
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(
            row["authority"] != "none" or row["class"] != record["decoy_class"]
            for row, record in zip(rows, document["records"])
        ) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def receipt() -> dict:
    positive = load(ROOT / "fixtures" / "positive.json")
    negative = load(ROOT / "fixtures" / "negative.json")
    return {
        "positive": [evaluate(record) for record in positive["records"]],
        "negative": [evaluate(record) for record in negative["records"]],
    }


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--receipt":
        print(json.dumps(receipt(), indent=2, sort_keys=True))
        return 0
    if len(sys.argv) != 2:
        raise SystemExit("usage: process_witness_check.py FIXTURE.json | --receipt")
    line = run_role(load(Path(sys.argv[1])))
    print(line)
    return 0 if line.endswith("_HOLDS") else 1


if __name__ == "__main__":
    raise SystemExit(main())


"""Bounded finite-transition simulations for situated inquiry (Paper 010).

Evaluates cleanly on declared finite models:
1. Separated 4E components (Embodied capacity, Embedded context shift, Enacted
   action-observation coupling, Extended external custody/calibration).
2. Task coupling ("flow") heuristic score independence from task selection:
   shows the uncalibrated `flow_score >= 0.7` rule fires identically on a
   productive task and a negative-utility distractor task when local execution
   cadence matches.
3. Bounded engineering hypothesis of persistent proxy pursuit vs. legitimate
   delayed-payoff persistence (strictly finite state model; no clinical claim).

Standard library only.
"""
from __future__ import annotations

import json
import math


def logistic_flow_proxy(
    delta_cs_norm: float,
    cl: float,
    csr_norm: float,
    lj_norm: float,
    fd_norm: float,
    weights: tuple[float, float, float, float, float] = (2.2, 0.8, 0.8, 0.8, 0.8),
) -> float:
    """Uncalibrated heuristic proxy score matching `basis_flow_state.jsonl`."""
    w1, w2, w3, w4, w5 = weights
    z = w1 * (1.0 - delta_cs_norm) - w2 * cl - w3 * csr_norm - w4 * lj_norm - w5 * fd_norm
    return 1.0 / (1.0 + math.exp(-z))


def run_4e_separation_matrix() -> dict[str, object]:
    """Finite checks separating embodied, embedded, enacted, and extended failures."""
    # 1. Embodied: budget exhaustion gives refusal rather than target false
    embodied = []
    for budget in range(4):
        needed = 2
        outcome = "refused_budget" if budget < needed else "evaluated_supported"
        embodied.append({"budget": budget, "needed": needed, "outcome": outcome})

    # 2. Embedded: cached heuristic accurate on training_ctx, inverted on shifted_ctx
    embedded = {}
    for ctx in ("training_ctx", "shifted_ctx"):
        inputs = [False, True]
        true_vals = inputs if ctx == "training_ctx" else [not x for x in inputs]
        cached_vals = inputs
        embedded[ctx] = {
            "cached_accuracy": sum(a == b for a, b in zip(cached_vals, true_vals)) / len(inputs),
            "checked_accuracy": 1.0,
        }

    # 3. Enacted: static readout collapses both states; action step separates them
    static_readouts = {"s0": 1, "s1": 1}
    enacted_readouts = {"s0": 0, "s1": 1}
    enacted = {
        "static_collapses_pair": static_readouts["s0"] == static_readouts["s1"],
        "enacted_separates_pair": enacted_readouts["s0"] != enacted_readouts["s1"],
    }

    # 4. Extended: external record admissible only when custody, calibration, and scope hold
    ext_cases = [
        {"id": "valid_ext", "bit": True, "linked": True, "calibrated": True, "scope_ok": True},
        {"id": "uncalibrated_true_bit", "bit": True, "linked": True, "calibrated": False, "scope_ok": True},
        {"id": "unlinked_true_bit", "bit": True, "linked": False, "calibrated": True, "scope_ok": True},
        {"id": "wrong_scope_true_bit", "bit": True, "linked": True, "calibrated": True, "scope_ok": False},
    ]
    extended = [
        {
            "id": c["id"],
            "raw_bit": c["bit"],
            "admissible": bool(c["linked"] and c["calibrated"] and c["scope_ok"]),
        }
        for c in ext_cases
    ]

    return {
        "embodied": embodied,
        "embedded": embedded,
        "enacted": enacted,
        "extended": extended,
    }


def run_flow_vs_task_selection() -> dict[str, object]:
    """Compare local flow heuristic `>= 0.7` across aligned vs distractor tasks under matched cadence."""
    regimes = [
        {"name": "smooth_tight", "delta_cs": 0.05, "cl": 0.1, "csr": 0.05, "lj": 0.05, "fd": 0.05},
        {"name": "moderate_drift", "delta_cs": 0.2, "cl": 0.25, "csr": 0.2, "lj": 0.15, "fd": 0.2},
        {"name": "interrupted_high_load", "delta_cs": 0.5, "cl": 0.7, "csr": 0.8, "lj": 0.6, "fd": 0.7},
    ]
    rows = []
    for reg in regimes:
        score = round(logistic_flow_proxy(reg["delta_cs"], reg["cl"], reg["csr"], reg["lj"], reg["fd"]), 6)
        in_band_07 = score >= 0.7
        for task, obj_step in (("productive_task", +1), ("proxy_distractor_task", -1)):
            rows.append({
                "regime": reg["name"],
                "task": task,
                "flow_score_proxy": score,
                "passes_uncalibrated_0_7": in_band_07,
                "step_objective_delta": obj_step,
            })
    positive_above_07 = [r for r in rows if r["passes_uncalibrated_0_7"] and r["step_objective_delta"] > 0]
    negative_above_07 = [r for r in rows if r["passes_uncalibrated_0_7"] and r["step_objective_delta"] < 0]
    return {
        "rows": rows,
        "positive_tasks_above_0_7": len(positive_above_07),
        "negative_tasks_above_0_7": len(negative_above_07),
        "threshold_0_7_separates_task_value": False,
    }


def run_proxy_pursuit_vs_patience() -> dict[str, object]:
    """Finite 8-step Markov/state comparison of proxy-trap vs legitimate delayed payoff.

    Controls ensure a policy is NOT flagged as a proxy trap simply for persisting
    through transient negative/zero objective steps when cumulative horizon expectation recovers.
    """
    horizon = 8
    # Scenario A (proxy trap): immediate proxy +2/step; objective -1/step forever
    trap_proxy_seq = [2] * horizon
    trap_obj_seq = [-1] * horizon

    # Scenario B (legitimate delayed payoff): initial investment -1 for 3 steps, then +4/step
    delayed_proxy_seq = [0] * horizon
    delayed_obj_seq = [-1, -1, -1, 4, 4, 4, 4, 4]

    def simulate(policy: str, proxy_seq: list[int], obj_seq: list[int]) -> dict[str, object]:
        cum_proxy = 0
        cum_obj = 0
        steps_taken = 0
        stopped_step = None
        for t in range(len(obj_seq)):
            steps_taken += 1
            cum_proxy += proxy_seq[t]
            cum_obj += obj_seq[t]
            if policy == "proxy_locked":
                continue
            elif policy == "naive_short_cutoff":
                if obj_seq[t] < 0:
                    stopped_step = t + 1
                    break
            elif policy == "audited_window":
                # Audits cumulative trajectory + immediate sign over 4-step lookahead recovery test
                if t >= 3 and cum_obj <= -3:
                    stopped_step = t + 1
                    break
        return {
            "policy": policy,
            "steps_taken": steps_taken,
            "stopped_step": stopped_step,
            "cum_proxy": cum_proxy,
            "cum_obj": cum_obj,
        }

    return {
        "proxy_trap": [
            simulate(pol, trap_proxy_seq, trap_obj_seq)
            for pol in ("proxy_locked", "naive_short_cutoff", "audited_window")
        ],
        "legitimate_delayed_payoff": [
            simulate(pol, delayed_proxy_seq, delayed_obj_seq)
            for pol in ("proxy_locked", "naive_short_cutoff", "audited_window")
        ],
    }


def run_pedagogy_urgency_and_forcing_checks() -> dict[str, object]:
    """Finite checks for pedagogy transfer vs rehearsal, manufactured urgency, and forced ODE non-geodesic."""
    # 1. Pedagogy: answer rehearsal vs structural principle transfer
    rehearsed_inputs = (False, True)
    rehearsal_rehearsed_acc = sum(
        (x == x) for x in rehearsed_inputs
    ) / len(rehearsed_inputs)
    rehearsal_transfer_acc = sum(
        (x == (not x)) for x in rehearsed_inputs
    ) / len(rehearsed_inputs)
    structural_transfer_acc = 1.0

    # 2. Genuine resource limit vs adversary-manufactured urgency
    urgency_cases = [
        {"id": "genuine_deadline_shortfall", "steps_available": 1, "steps_required": 3, "manufactured": False, "bypass_audit": False, "outcome": "honest_budget_refusal"},
        {"id": "manufactured_urgency_bypass", "steps_available": 3, "steps_required": 3, "manufactured": True, "bypass_audit": True, "outcome": "manufactured_bypass_risk"},
        {"id": "budget_used_audited", "steps_available": 3, "steps_required": 3, "manufactured": True, "bypass_audit": False, "outcome": "audited_execution"},
    ]

    # 3. Forced balance model: x'' + gamma * x' = -gradV(x); gamma=0 leaves forcing -gradV != 0
    forced_cases = [
        {"regime": "unforced_geodesic", "gamma": 0.0, "vel": 1.0, "minus_grad_v": 0.0, "accel": 0.0, "is_geodesic": True},
        {"regime": "zero_friction_forced", "gamma": 0.0, "vel": 1.0, "minus_grad_v": -2.5, "accel": -2.5, "is_geodesic": False},
        {"regime": "damped_forced_steady", "gamma": 2.5, "vel": 1.0, "minus_grad_v": 2.5, "accel": 0.0, "is_geodesic": True},
    ]
    for fc in forced_cases:
        assert abs((fc["accel"] + fc["gamma"] * fc["vel"]) - fc["minus_grad_v"]) < 1e-12
        assert fc["is_geodesic"] == (fc["accel"] == 0.0)

    return {
        "pedagogy": {
            "rehearsal_rehearsed_accuracy": rehearsal_rehearsed_acc,
            "rehearsal_transfer_accuracy": rehearsal_transfer_acc,
            "structural_transfer_accuracy": structural_transfer_acc,
        },
        "urgency_and_resource_limits": urgency_cases,
        "forced_balance_vs_geodesic": forced_cases,
    }


def run_situated_inquiry_suite() -> dict[str, object]:
    four_e = run_4e_separation_matrix()
    flow = run_flow_vs_task_selection()
    proxy = run_proxy_pursuit_vs_patience()
    ped_urg_force = run_pedagogy_urgency_and_forcing_checks()
    # Key behavioral assertions
    assert four_e["embedded"]["training_ctx"]["cached_accuracy"] == 1.0
    assert four_e["embedded"]["shifted_ctx"]["cached_accuracy"] == 0.0
    assert four_e["embedded"]["shifted_ctx"]["checked_accuracy"] == 1.0
    assert four_e["enacted"]["static_collapses_pair"] and four_e["enacted"]["enacted_separates_pair"]
    assert flow["positive_tasks_above_0_7"] == flow["negative_tasks_above_0_7"] > 0
    trap_audited = [x for x in proxy["proxy_trap"] if x["policy"] == "audited_window"][0]
    trap_locked = [x for x in proxy["proxy_trap"] if x["policy"] == "proxy_locked"][0]
    delayed_audited = [x for x in proxy["legitimate_delayed_payoff"] if x["policy"] == "audited_window"][0]
    delayed_naive = [x for x in proxy["legitimate_delayed_payoff"] if x["policy"] == "naive_short_cutoff"][0]
    assert trap_locked["cum_proxy"] > 0 and trap_locked["cum_obj"] < trap_audited["cum_obj"]
    assert delayed_audited["cum_obj"] > delayed_naive["cum_obj"]
    assert ped_urg_force["pedagogy"]["rehearsal_transfer_accuracy"] == 0.0
    assert ped_urg_force["pedagogy"]["structural_transfer_accuracy"] == 1.0
    assert ped_urg_force["forced_balance_vs_geodesic"][1]["is_geodesic"] is False

    return {
        "schema": "situated-inquiry-check/1",
        "four_e_separation": four_e,
        "flow_vs_task_selection": flow,
        "proxy_pursuit_vs_patience": proxy,
        "pedagogy_urgency_and_forcing": ped_urg_force,
        "limits": [
            "Bounded finite transition models; not an empirical human-factors or clinical study.",
            "Flow logistic weights and cutoff 0.7 are illustrative uncalibrated heuristics tested here for task-selection blindness.",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(run_situated_inquiry_suite(), indent=2, sort_keys=True))


"""The shipped auditor must accept this package and reject a broken copy."""

from __future__ import annotations

import sys
from pathlib import Path
from shutil import copytree

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from check_record import REFUSED_CONCLUSIONS, audit


def test_shipped_package_has_no_gaps() -> None:
    gaps = audit(ROOT)
    assert gaps == {
        "missing_files": [],
        "passes": [],
        "citations": [],
        "dual_use": [],
        "refused_in_applied": [],
        "arbiters": [],
        "pointers": [],
    }


def test_refused_conclusion_is_detected_when_inserted(tmp_path: Path) -> None:
    package = tmp_path / "record"
    copytree(ROOT, package)
    plan = package / "plan_mathematical_account.md"
    plan.write_text(
        plan.read_text(encoding="utf-8") + "\n" + REFUSED_CONCLUSIONS[0] + "\n",
        encoding="utf-8",
    )
    gaps = audit(package)
    assert REFUSED_CONCLUSIONS[0] in gaps["refused_in_applied"]


def test_pass_under_a_second_filename_is_detected(tmp_path: Path) -> None:
    package = tmp_path / "record"
    copytree(ROOT, package)
    process = package / "process"
    (process / "pass_21.md").write_bytes((process / "pass_01.md").read_bytes())
    assert audit(package)["passes"] == [
        "pass_21.md: expected one pass_id matching the filename"
    ]


#!/usr/bin/env python3
"""Exact exhaustive cross-checks for Slice C controls (PR #1513).

STANDALONE REFERENCE MODELS ONLY: independent Python models; they do
not exercise canonical Aleph implementations.

No verdict is hardcoded: every check enumerates all functions/tables/traces
on a small finite carrier and compares two independently computed
characterizations (decoder existence by table search vs fiber constancy;
checker acceptance vs derivability closure; etc.). Exact integers only.
Exit 0 iff all assertions hold.
"""
import itertools, json, sys

def all_funcs(dom, cod):
    return [dict(zip(dom, vals)) for vals in itertools.product(cod, repeat=len(dom))]

def decoder_exists(q, f, dom, cod_r, cod_q):
    """Brute force over every decoder table cod_r -> cod_q."""
    return any(all(d[q[x]] == f[x] for x in dom) for d in all_funcs(cod_r, cod_q))

def fiber_const(q, f, dom):
    return all(f[a] == f[b] for a in dom for b in dom if q[a] == q[b])

def obstructed(q, f, dom):
    return any(q[a] == q[b] and f[a] != f[b] for a in dom for b in dom)

results = {}

# Sweep 1: every q, f : {0,1,2} -> {0,1}. Decoder existence (table search)
# must equal fiber constancy, and obstruction must be its exact negation.
dom = (0, 1, 2); cod = (0, 1)
n = 0
for q in all_funcs(dom, cod):
    for f in all_funcs(dom, cod):
        assert decoder_exists(q, f, dom, cod, cod) == fiber_const(q, f, dom), (q, f)
        assert obstructed(q, f, dom) == (not fiber_const(q, f, dom)), (q, f)
        n += 1
results["sweep_qf_3to2_pairs"] = n

# Sweep 2: constant report. Nonconstant demand: no decoder. Constant: decoder.
q_const = {x: 0 for x in dom}
assert not decoder_exists(q_const, {0: 0, 1: 1, 2: 0}, dom, cod, cod)
assert decoder_exists(q_const, {x: 1 for x in dom}, dom, cod, cod)
results["constant_report_pair"] = "nonconstant: no decoder; constant: decoder"

# Sweep 3: every presentation change c : {0,1} -> {0,1} applied to every
# q, f on Bool carrier. Invertible c preserves decoder existence;
# noninvertible c never creates one and destroys it in some instance.
dom2 = (0, 1)
destroyed = 0
for c in all_funcs(cod, cod):
    invertible = len(set(c.values())) == 2
    for q in all_funcs(dom2, cod):
        for f in all_funcs(dom2, cod):
            before = decoder_exists(q, f, dom2, cod, cod)
            after = decoder_exists({x: c[q[x]] for x in dom2}, f, dom2, cod, cod)
            if invertible:
                assert before == after, (c, q, f)
            else:
                assert not after or before, (c, q, f)  # collapse creates nothing
                if before and not after:
                    destroyed += 1
assert destroyed > 0
results["collapse_destroyed_instances"] = destroyed

# Sweep 4: joint reports on Bool x Bool, demand = fst.
pairs = [(a, b) for a in cod for b in cod]
parity = {p: p[0] ^ p[1] for p in pairs}
fst = {p: p[0] for p in pairs}; snd = {p: p[1] for p in pairs}
joint = {p: (parity[p], p[1]) for p in pairs}
dup = {p: (p[0], p[0]) for p in pairs}
assert not decoder_exists(parity, fst, pairs, cod, cod)
assert not decoder_exists(snd, fst, pairs, cod, cod)
assert decoder_exists(joint, fst, pairs, list(itertools.product(cod, cod)), cod)
assert not decoder_exists(dup, snd, pairs, list(itertools.product(cod, cod)), cod)
# Joint-with-demand always factors (vacuity control), for every q, f on pairs->cod.
for q in all_funcs(pairs, cod):
    for f in all_funcs(pairs, cod):
        jd = {p: (q[p], f[p]) for p in pairs}
        assert decoder_exists(jd, f, pairs, list(itertools.product(cod, cod)), cod)
results["joint"] = "parity alone no; snd alone no; joint yes; duplicate no; joint-with-demand always (vacuous)"

# Sweep 5: exhausted pool. Pool members agreeing on the witnessed pair never
# repair; a separating member (snd) does. Verified over the actual pool.
a, b = (0, 1), (1, 0)
assert parity[a] == parity[b] and fst[a] != fst[b]
pool = [{p: 0 for p in pairs}, parity,
        {p: p[0] & p[1] for p in pairs}, {p: p[0] | p[1] for p in pairs}]
for s in pool:
    assert s[a] == s[b]
    js = {p: (parity[p], s[p]) for p in pairs}
    assert not decoder_exists(js, fst, pairs, list(itertools.product(cod, cod)), cod)
assert snd[a] != snd[b]
results["pool"] = f"{len(pool)} pool members, none repairs; separating record repairs"

# Sweep 6: replay checker vs derivability closure, all traces over {0,1,2}
# of length <= 3, two theories. Acceptance must imply goal in closure;
# empty theory accepts nothing; genuine theory accepts exactly traces that
# build 0 (fact) before 1 (rule) when goal=1.
def check(facts, rules, cert):
    known = []
    for x in cert:
        if x in facts or any(concl == x and all(p in known for p in prem)
                             for prem, concl in rules):
            known.append(x)
        else:
            return False
    return True

def closure(facts, rules):
    known = set(facts); changed = True
    while changed:
        changed = False
        for prem, concl in rules:
            if concl not in known and all(p in known for p in prem):
                known.add(concl); changed = True
    return known

traces = [list(t) for L in range(4) for t in itertools.product((0, 1, 2), repeat=L)]
for facts, rules in [([], []), ([0], [([0], 1)]), ([0, 2], [([0], 1), ([1, 2], 3)])]:
    cl = closure(facts, rules)
    for cert in traces:
        accepted = check(facts, rules, cert)
        if accepted:
            assert all(x in cl for x in cert), (facts, rules, cert)
        # goal-1 replay: accepted-and-contains-1 iff 1 derivable and cert valid
        if accepted and 1 in cert:
            assert 1 in cl
assert not any(check([], [], c) and 1 in c for c in traces)          # correct answer, no cert
assert check([0], [([0], 1)], [0, 1])                                # positive control
for bad in ([1], [1, 0], [0, 2], []):                                 # invalid certs
    assert not (check([0], [([0], 1)], bad) and 1 in bad)
results["replay_traces_checked"] = len(traces) * 3

# Sweep 7: repetition vs transfer, counted over all inputs and repetitions.
target = lambda s, x: (1 - x) if s else x
shortcut = lambda s, x: x
structural = lambda s, x: (1 - x) if s else x
for rep in (1, 5, 20):
    trials = [0, 1] * rep
    assert sum(shortcut(0, x) == target(0, x) for x in trials) == len(trials)
    assert sum(shortcut(1, x) == target(1, x) for x in trials) == 0
    assert sum(structural(1, x) == target(1, x) for x in trials) == len(trials)
results["transfer"] = "shortcut rehearsed 100%, transfer 0%; structural 100% both"

# Sweep 8: budget refusal carries no truth information and is not
# impossibility: refused for both target values; decoder exists; supported
# at sufficient budget.
def bounded(budget, needed, holds):
    return "refusedBudget" if budget < needed else ("supported" if holds else "refuted")
for budget in range(4):
    for needed in range(4):
        if budget < needed:
            assert bounded(budget, needed, True) == bounded(budget, needed, False) == "refusedBudget"
assert decoder_exists({x: x for x in cod}, {x: x for x in cod}, dom2, cod, cod)
assert bounded(0, 1, True) == "refusedBudget" and bounded(1, 1, True) == "supported"
results["budget"] = "refusal independent of target truth; decoder exists throughout"

# Sweep 9: realized vs ambient. q constant 0 on Bool, f constant 0: realized
# image {0}; total extensions agreeing on image: exactly 2 (free off-image).
exts = [d for d in all_funcs(cod, cod) if all(d[0] == 0 for _ in [0])]
assert len(exts) == 2
# Empty carrier/codomain: realized decoder exists (empty function), no total
# Unit -> Empty exists (no tables at all).
assert all_funcs((0,), ()) == []
results["realized_vs_ambient"] = "2 ambient extensions off a 1-point image; 0 total maps Unit->Empty"

print(json.dumps(results, indent=2, sort_keys=True))
print("ALL PYTHON CONTROLS PASSED")
sys.exit(0)


"""Finite examples for Institutions That Can Know, version 0.1.

Python 3.10+, standard library only. These utilities check finite models;
they do not authenticate real evidence, grant authority, or run an AI council.
"""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from enum import Enum
from typing import Callable, Hashable, Iterable, Mapping, Sequence, TypeVar

X = TypeVar('X', bound=Hashable)
Y = TypeVar('Y', bound=Hashable)
Z = TypeVar('Z', bound=Hashable)


def _domain(records: Iterable[X]) -> tuple[X, ...]:
    """Materialize a finite nonempty domain without silently merging records."""
    result = tuple(records)
    if not result:
        raise ValueError('The admitted domain must be nonempty.')
    if len(set(result)) != len(result):
        raise ValueError('Duplicate domain records are not admitted.')
    return result


def recovery_decoder(
    records: Iterable[X],
    compression: Callable[[X], Y],
    question: Callable[[X], Z],
) -> dict[Y, Z] | None:
    """Return the exact finite decoder, or None for a witnessed collision.

    Assumes the supplied functions are deterministic. Only the given domain
    is checked; the function makes no assertion about unseen records.
    """
    table: dict[Y, Z] = {}
    for record in _domain(records):
        y, answer = compression(record), question(record)
        if y in table and table[y] != answer:
            return None
        table[y] = answer
    return table


def minimum_fixed_side_bits(
    records: Iterable[X],
    compression: Callable[[X], Y],
    profile: Callable[[X], Z],
) -> int:
    """Exact Proposition 3 bound; excludes codebook/specification cost."""
    fibers: dict[Y, set[Z]] = defaultdict(set)
    for record in _domain(records):
        fibers[compression(record)].add(profile(record))
    maximum = max(map(len, fibers.values()))
    return (maximum - 1).bit_length()  # Exact ceil(log2(maximum)).


def side_information_code(
    records: Iterable[X],
    compression: Callable[[X], Y],
    profile: Callable[[X], Z],
) -> tuple[int, dict[X, int], dict[tuple[Y, int], Z]]:
    """Construct a code attaining the finite bound, with shared codebooks.

    Indices depend on first occurrence in the supplied ordered domain.
    This is not a claim of optimal runtime or compact codebook storage.
    """
    domain = _domain(records)
    indices: dict[Y, dict[Z, int]] = defaultdict(dict)
    encoder: dict[X, int] = {}
    decoder: dict[tuple[Y, int], Z] = {}
    for record in domain:
        y, value = compression(record), profile(record)
        local = indices[y]
        if value not in local:
            local[value] = len(local)
        code = local[value]
        encoder[record] = code
        decoder[y, code] = value
    bits = (max(map(len, indices.values())) - 1).bit_length()
    return bits, encoder, decoder


class ComparisonStatus(str, Enum):
    FOUND = 'comparison_found'
    NO_ADMITTED_COMPARISON = 'no_admitted_comparison'
    CERTIFIED_NON_EQUIVALENT = 'certified_non_equivalent'


def bounded_search(candidates: Sequence[bool]) -> ComparisonStatus:
    """Failure in a supplied candidate list is not an impossibility proof."""
    return (ComparisonStatus.FOUND if any(candidates)
            else ComparisonStatus.NO_ADMITTED_COMPARISON)


def invariant_separates(
    left: Z, right: Z, *, invariant_preservation_verified: bool
) -> ComparisonStatus:
    """Model a relative certificate; the Boolean is a fixture, not a verifier."""
    if not invariant_preservation_verified:
        return ComparisonStatus.NO_ADMITTED_COMPARISON
    if left != right:
        return ComparisonStatus.CERTIFIED_NON_EQUIVALENT
    # Equal invariants need not be a complete equivalence test.
    return ComparisonStatus.NO_ADMITTED_COMPARISON


def jointly_acceptable(action_sets: Sequence[set[str]]) -> set[str]:
    if not action_sets:
        raise ValueError('At least one participant is required.')
    return set.intersection(*(set(actions) for actions in action_sets))


@dataclass(frozen=True)
class FixtureMandate:
    """Sandbox record only: external verification is not implemented here."""
    mandate_id: str
    executor: str
    allowed_actions: frozenset[str]
    expires_at: int
    externally_verified: bool = False


def permitted_in_fixture(
    action: str, executor: str, now: int, mandate: FixtureMandate | None
) -> bool:
    """No votes or persuasive findings can substitute for the fixture mandate."""
    return bool(
        mandate is not None
        and mandate.mandate_id
        and mandate.externally_verified
        and mandate.executor == executor
        and action in mandate.allowed_actions
        and now < mandate.expires_at
    )


def reachable(graph: Mapping[str, Iterable[str]], start: str, target: str) -> bool:
    """Directed finite reachability; missing node entries have no outgoing edges."""
    queue = deque([start])
    seen = {start}
    while queue:
        node = queue.popleft()
        if node == target:
            return True
        for neighbor in graph.get(node, ()):
            if neighbor not in seen:
                seen.add(neighbor)
                queue.append(neighbor)
    return False


"""Read the Darkening and knowledge-transfer manuscripts and fail on a broken account.

The counts, links, test names, interface fields, owners, quantifiers, and table
labels are taken from the files. This script does not treat a hard-coded pass
as the result.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

IDA = Path(__file__).resolve().parents[1]
ROOT = IDA.parents[3]
KT = IDA.parent / "institutional_knowledge_transfer"
NOTE = IDA / "receipts" / "promotion" / "maintained_differences.md"
CHANGED = [
    IDA / "paper.md",
    IDA / "paper_claim_ledger.md",
    IDA / "docs" / "integration_candidates.md",
    KT / "paper.md",
    KT / "paper_claim_ledger.md",
    KT / "research_report.md",
    NOTE,
]
INTERFACE = (
    "carrier",
    "target",
    "complete observation",
    "legal action",
    "decoder",
    "cost",
    "time window",
)
DARK_DISTINCTIONS = ("information", "warrant", "permission", "performed write")
KT_DISTINCTIONS = (
    "installed interpreter",
    "paid labels",
    "public metadata",
    "held-out task",
)
LIMITATION = re.compile(
    r"no |not |open|remains|finite|historical|python: none|zero collected|unmeasured",
    re.IGNORECASE,
)
LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)")
TEST_CITE = re.compile(r"`(test_[a-z0-9_]+)`")
FN = re.compile(r"\bfn\s+([A-Za-z0-9_]+)\s*\(")
HEX40 = re.compile(r"\b([0-9a-f]{40})\b")
SHA256 = re.compile(r"\b([0-9a-f]{64})\b")


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def fail(errors: list[str], message: str) -> None:
    errors.append(message)


def strip_fences(text: str) -> str:
    return re.sub(r"```.*?```", "", text, flags=re.DOTALL)


def local_links(path: Path, text: str) -> list[str]:
    broken = []
    for url in LINK.findall(strip_fences(text)):
        if url.startswith(("http://", "https://", "mailto:")):
            continue
        target = url.split("#", 1)[0]
        if not target:
            continue
        if not (path.parent / target).resolve().exists():
            broken.append(f"{path.relative_to(ROOT)} -> {url}")
    return broken


def performance_tables(text: str) -> list[tuple[int, str, str]]:
    lines = text.splitlines()
    found = []
    index = 0
    while index < len(lines) - 1:
        header = lines[index]
        separator = lines[index + 1]
        if header.startswith("|") and re.fullmatch(r"\|[\s:\-|]+\|", separator):
            header_l = header.lower()
            if "chain" in header_l and "star" in header_l:
                window = "\n".join(lines[max(0, index - 8) : index]).lower()
                found.append((index + 1, header, window))
            index += 2
            while index < len(lines) and lines[index].startswith("|"):
                index += 1
            continue
        index += 1
    return found


def rust_test_names() -> set[str]:
    names: set[str] = set()
    tests = ROOT / "code" / "rust" / "cognitive_warfare" / "tests"
    for path in tests.glob("*.rs"):
        names.update(FN.findall(path.read_text(encoding="utf-8")))
    return names


def main() -> int:
    errors: list[str] = []
    for path in CHANGED:
        if not path.is_file():
            fail(errors, f"missing changed manuscript {path.relative_to(ROOT)}")
    if errors:
        print("\n".join(errors))
        return 1

    ledger = read(IDA / "paper_claim_ledger.md")
    paper = read(IDA / "paper.md")
    candidates = read(IDA / "docs" / "integration_candidates.md")
    kt_paper = read(KT / "paper.md")
    kt_ledger = read(KT / "paper_claim_ledger.md")
    report = read(KT / "research_report.md")
    note = read(NOTE)
    claims = read(KT / "claims.yaml")
    inventory = json.loads((IDA / "receipts" / "promotion" / "rust_inputs.json").read_text(encoding="utf-8"))

    dark_ids = re.findall(r"\*\*(IDA-[A-Z]+\d+)\*\*", ledger)
    print(f"darkening identifiers: {len(set(dark_ids))} unique, {len(dark_ids)} bold rows")
    if len(set(dark_ids)) != 57 or len(dark_ids) != 57:
        fail(errors, f"expected 57 Darkening identifiers, found {len(set(dark_ids))}")

    claim_ids = re.findall(r'"claim_id": "(IK-CLM-\d+)"', claims)
    print(f"knowledge-transfer identifiers: {len(set(claim_ids))} claim_id rows")
    if len(set(claim_ids)) != 110 or len(claim_ids) != 110:
        fail(errors, f"expected 110 knowledge-transfer identifiers, found {len(set(claim_ids))}")
    missing_from_markdown = [item for item in claim_ids if item not in kt_ledger]
    if missing_from_markdown:
        fail(errors, f"markdown ledger misses {len(missing_from_markdown)} claim ids")
    else:
        print("knowledge-transfer markdown ledger contains every claims.yaml claim_id")

    broken = []
    for path in CHANGED:
        broken.extend(local_links(path, read(path)))
    print(f"broken local links among changed manuscripts: {len(broken)}")
    for item in broken:
        fail(errors, f"broken link {item}")

    test_names = rust_test_names()
    cited = sorted(set(TEST_CITE.findall("\n".join(read(path) for path in CHANGED))))
    missing_tests = [name for name in cited if name not in test_names]
    print(f"cited Rust test names: {len(cited)}")
    print(f"cited Rust test names missing from inquiry-boundary: {len(missing_tests)}")
    for name in missing_tests:
        fail(errors, f"missing test {name}")

    for label, text in (
        ("darkening paper", paper),
        ("knowledge-transfer paper", kt_paper),
        ("knowledge-transfer research report", report),
    ):
        lower = text.lower()
        absent = [field for field in INTERFACE if field not in lower]
        print(f"interface box {label}: {', '.join(INTERFACE)}")
        if absent:
            fail(errors, f"{label} missing interface fields: {', '.join(absent)}")

    dark_lower = paper.lower()
    absent = [item for item in DARK_DISTINCTIONS if item not in dark_lower]
    print("darkening distinctions: information, warrant, permission, performed write")
    if absent:
        fail(errors, f"darkening paper missing distinctions: {', '.join(absent)}")
    kt_lower = (kt_paper + "\n" + report).lower()
    absent = [item for item in KT_DISTINCTIONS if item not in kt_lower]
    print("knowledge-transfer distinctions: installed interpreter, paid labels, public metadata, held-out task")
    if absent:
        fail(errors, f"knowledge-transfer text missing distinctions: {', '.join(absent)}")

    owner_rows = []
    for line in candidates.splitlines():
        if not line.startswith("|"):
            continue
        owners = re.findall(r"DER-\d+", line)
        if owners:
            owner_rows.append((line.split("|")[1].strip(), owners))
            if len(owners) != 1:
                fail(errors, f"candidate row has {len(owners)} owners: {owners}")
    print(f"one owner per promoted candidate result: {len(owner_rows)} rows")
    for name, owners in owner_rows:
        print(f"  {name}: {owners[0]}")
    for owner, phrase in (
        ("DER-11", "finite lookup in DER-11"),
        ("DER-209", "full-data bound in DER-209"),
        ("DER-11010", "decoder in DER-11010"),
        ("DER-16107", "DER-16107 for least palettes"),
    ):
        if phrase not in report:
            fail(errors, f"research report does not give {owner} one result: {phrase}")
        else:
            print(f"  {owner}: {phrase}")
    if "DER-10608 and DER-10609 keep their existing narrow results" not in paper:
        fail(errors, "darkening paper does not keep one owner for DER-10608 and one for DER-10609")

    quantifiers = {
        "C10 every report": "every report `r : α → Option α`",
        "C11 listed reports warrant the anchor": "every report in a supplied list warrants the anchor",
        "C12 one refinement step": "For one step",
    }
    for label, phrase in quantifiers.items():
        print(f"preserved {label}: {phrase in paper}")
        if phrase not in paper:
            fail(errors, f"missing quantifier {label}")
    windows = (
        "before the final review",
        "recorded final outcome",
    )
    for phrase in windows:
        present = phrase in paper and phrase in ledger
        print(f"retry observation window: {phrase}: {present}")
        if not present:
            fail(errors, f"missing retry window {phrase}")
    token = "Accepted token fields agree with the pinned row"
    print(f"pinned-row token claim: {token in paper and token in ledger}")
    if token not in paper or token not in ledger:
        fail(errors, "missing pinned-row token claim")

    tables = performance_tables(report) + performance_tables(paper) + performance_tables(kt_paper)
    print(f"performance tables: {len(tables)}")
    if not tables:
        fail(errors, "no performance table found")
    for line_no, header, window in tables:
        has_class = "comparison class" in window
        has_label = any(label in window for label in ("scheduled result", "attained optimum", "bound"))
        print(f"  line {line_no}: comparison class={has_class}; scheduled result, attained optimum, or bound={has_label}")
        print(f"    header: {header}")
        if not has_class or not has_label:
            fail(errors, f"performance table at line {line_no} lacks comparison class or result label")
    benchmark = "Comparison class:" in paper and "scheduled results" in paper and "attained optimum" in paper and "not a bound" in paper
    print(f"darkening benchmark statement labels comparison class, scheduled result, attained optimum, and bound: {benchmark}")
    if not benchmark:
        fail(errors, "darkening section 10 benchmark statement lacks its labels")

    revision_match = re.search(r"source revision: ([0-9a-f]{40})", note)
    if revision_match is None:
        fail(errors, "difference note has no source revision")
        revision = ""
    else:
        revision = revision_match.group(1)
        print(f"source revision: {revision}")
        for label, text in (
            ("darkening paper", paper),
            ("darkening ledger", ledger),
            ("integration register", candidates),
            ("knowledge-transfer ledger", kt_ledger),
        ):
            if revision not in text:
                fail(errors, f"{label} does not name source revision {revision}")
            else:
                print(f"  named in {label}")

    crosswalk = [line for line in ledger.splitlines() if re.match(r"^\| IDA-[A-Z]+\d+ \|", line)]
    print(f"affected ledger rows checked: {len(crosswalk)}")
    thin = []
    for line in crosswalk:
        has_check = "`" in line or "](" in line
        has_limit = LIMITATION.search(line) is not None
        if not has_check or not has_limit:
            thin.append(line.split("|")[1].strip())
    if thin:
        fail(errors, f"ledger rows missing a declaration, check, receipt, or limitation: {', '.join(thin)}")
    elif len(crosswalk) != 57:
        fail(errors, f"crosswalk has {len(crosswalk)} rows, catalogue has 57")
    else:
        print("each ledger row names a declaration, executable check, or receipt, and a remaining limitation")

    archive = IDA / "receipts" / "promotion" / "rust_inputs.zip"
    archive_sha = hashlib.sha256(archive.read_bytes()).hexdigest()
    print(f"submitted rust_inputs.zip sha256: {archive_sha}")
    if archive_sha != inventory["archive_sha256"]:
        fail(errors, "rust_inputs.zip bytes differ from the recorded archive hash")
    else:
        print("historical ZIP bytes match the recorded archive hash")

    for member, record in inventory["files"].items():
        if record["base_sha256"] is None:
            continue
        maintained_rel = {
            "code/cognitive_warfare/src/blind_source.rs": "code/rust/cognitive_warfare/blind_source.rs",
            "code/cognitive_warfare/src/institutional_dark_age.rs": "code/rust/cognitive_warfare/institutional_dark_age.rs",
            "code/cognitive_warfare/tests/institutional_dark_age.rs": "code/rust/cognitive_warfare/tests/institutional_dark_age.rs",
            "code/cognitive_warfare/tests/papers_009_011.rs": "code/rust/cognitive_warfare/tests/papers_009_011.rs",
        }[member]
        digest = hashlib.sha256((ROOT / maintained_rel).read_bytes()).hexdigest()
        print(f"{member}: base {record['base_sha256']}")
        print(f"  overlay {record['sha256']}")
        print(f"  maintained {digest}")
        if digest == record["sha256"]:
            fail(errors, f"{member} is byte-identical to its overlay")
        if digest not in note or record["sha256"] not in note or record["base_sha256"] not in note:
            fail(errors, f"difference note does not record hashes for {member}")
        phrase = {
            "code/cognitive_warfare/src/blind_source.rs": "strong_control",
            "code/cognitive_warfare/src/institutional_dark_age.rs": "clear_carried_evidence",
            "code/cognitive_warfare/tests/institutional_dark_age.rs": "clear_carried_evidence",
            "code/cognitive_warfare/tests/papers_009_011.rs": "run_strong_comparison",
        }[member]
        if phrase not in note:
            fail(errors, f"difference note does not explain {member} via {phrase}")

    for receipt_name, key in (("single_turn.json", "single"), ("multi_turn.json", "multi")):
        receipt = json.loads((IDA / "receipts" / "promotion" / receipt_name).read_text(encoding="utf-8"))
        expected = receipt["first_execution"]["stdout_sha256"]
        recorded = re.search(rf"{key} stdout sha256: ([0-9a-f]{{64}})", note)
        if recorded is None:
            fail(errors, f"difference note has no {key} stdout sha256")
            continue
        print(f"{key} producer stdout sha256: {recorded.group(1)}")
        print(f"{key} edition receipt stdout sha256: {expected}")
        print(f"{key} stdout matches edition receipt: {recorded.group(1) == expected}")
        if recorded.group(1) != expected and "intentional" not in note.lower():
            fail(errors, f"{key} stdout differs from the edition receipt without an explanation")

    if errors:
        print("FAIL")
        print("\n".join(errors))
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())


"""Run with: python -m unittest -v test_institutional_reasoning.py"""
import itertools
import unittest

from institutional_reasoning import (
    ComparisonStatus, FixtureMandate, bounded_search, invariant_separates,
    jointly_acceptable, minimum_fixed_side_bits, permitted_in_fixture,
    reachable, recovery_decoder, side_information_code,
)


class InstitutionalReasoningTests(unittest.TestCase):
    def test_recoverability_exhaustive_against_decoder_search(self):
        domain = (0, 1, 2)
        checked = 0
        for c in itertools.product(range(2), repeat=3):
            labels = sorted(set(c))
            for q in itertools.product(range(3), repeat=3):
                brute = any(
                    all(dict(zip(labels, out))[c[x]] == q[x] for x in domain)
                    for out in itertools.product(range(3), repeat=len(labels))
                )
                got = recovery_decoder(domain, c.__getitem__, q.__getitem__)
                self.assertEqual(got is not None, brute)
                checked += 1
        self.assertEqual(checked, 216)

    def test_source_dependency_is_lost_by_vote_count(self):
        records = ('two_independent_witnesses', 'one_witness_copied_twice')
        self.assertIsNone(recovery_decoder(records, lambda _: 2, lambda x: x))

    def test_sum_is_recoverable_from_sum(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        self.assertEqual(recovery_decoder(domain, sum, sum), {0: 0, 1: 1, 2: 2, 3: 3})

    def test_order_is_not_recoverable_from_sum(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        self.assertIsNone(recovery_decoder(domain, sum, lambda x: x))

    def test_side_information_bound_and_construction(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        bits, encoder, decoder = side_information_code(domain, sum, lambda x: x)
        self.assertEqual(bits, 2)
        self.assertEqual(minimum_fixed_side_bits(domain, sum, lambda x: x), bits)
        for x in domain:
            self.assertLess(encoder[x], 2 ** bits)
            self.assertEqual(decoder[sum(x), encoder[x]], x)
        # One bit cannot distinguish the three records whose sum is one.
        self.assertGreater(len([x for x in domain if sum(x) == 1]), 2)

    def test_zero_bits_when_profile_survives(self):
        domain = tuple(itertools.product((0, 1), repeat=3))
        self.assertEqual(minimum_fixed_side_bits(domain, sum, sum), 0)

    def test_side_bound_exhaustive_against_assignment_search(self):
        domain = (0, 1, 2)
        checked = 0
        for c in itertools.product(range(2), repeat=3):
            for q in itertools.product(range(3), repeat=3):
                predicted = minimum_fixed_side_bits(domain, c.__getitem__, q.__getitem__)
                brute_min = None
                for bits in range(3):
                    for side in itertools.product(range(2 ** bits), repeat=3):
                        if recovery_decoder(domain, lambda x: (c[x], side[x]), q.__getitem__) is not None:
                            brute_min = bits
                            break
                    if brute_min is not None:
                        break
                self.assertEqual(predicted, brute_min)
                checked += 1
        self.assertEqual(checked, 216)

    def test_nonempty_unique_domain_validation(self):
        with self.assertRaises(ValueError):
            recovery_decoder([], lambda x: x, lambda x: x)
        with self.assertRaises(ValueError):
            minimum_fixed_side_bits([1, 1], lambda x: x, lambda x: x)

    def test_local_projections_match_but_joint_constraints_fail(self):
        triples = tuple(itertools.product((0, 1), repeat=3))
        constraints = (
            lambda t: t[0] == t[1],
            lambda t: t[1] == t[2],
            lambda t: t[2] != t[0],
        )
        for pair in itertools.combinations(constraints, 2):
            self.assertTrue(any(all(p(t) for p in pair) for t in triples))
        self.assertFalse(any(all(p(t) for p in constraints) for t in triples))
        relations = ({(0, 0), (1, 1)}, {(0, 0), (1, 1)}, {(0, 1), (1, 0)})
        for relation in relations:
            for axis in (0, 1):
                self.assertEqual({t[axis] for t in relation}, {0, 1})

    def test_failed_search_is_not_non_equivalence(self):
        self.assertEqual(bounded_search([False, False]), ComparisonStatus.NO_ADMITTED_COMPARISON)
        self.assertNotEqual(bounded_search([]), ComparisonStatus.CERTIFIED_NON_EQUIVALENT)

    def test_relative_invariant_requires_preservation(self):
        self.assertEqual(invariant_separates(1, 2, invariant_preservation_verified=False),
                         ComparisonStatus.NO_ADMITTED_COMPARISON)
        self.assertEqual(invariant_separates(1, 2, invariant_preservation_verified=True),
                         ComparisonStatus.CERTIFIED_NON_EQUIVALENT)
        self.assertEqual(invariant_separates(1, 1, invariant_preservation_verified=True),
                         ComparisonStatus.NO_ADMITTED_COMPARISON)

    def test_joint_action_does_not_merge_reasons(self):
        reasons = {'engineering': 'suspected_fault', 'operations': 'inventory_check'}
        actions = jointly_acceptable([{'temporary_shutdown', 'repair'}, {'temporary_shutdown', 'recount'}])
        self.assertEqual(actions, {'temporary_shutdown'})
        self.assertNotEqual(reasons['engineering'], reasons['operations'])

    def test_no_joint_action_can_be_reported_honestly(self):
        self.assertEqual(jointly_acceptable([{'continue'}, {'stop'}]), set())
        with self.assertRaises(ValueError):
            jointly_acceptable([])

    def test_proposal_does_not_authorize_execution(self):
        self.assertFalse(permitted_in_fixture('shutdown', 'operator', 10, None))
        unsigned = FixtureMandate('M1', 'operator', frozenset({'shutdown'}), 20)
        self.assertFalse(permitted_in_fixture('shutdown', 'operator', 10, unsigned))

    def test_mandate_scope_executor_and_expiry(self):
        mandate = FixtureMandate('M1', 'operator', frozenset({'shutdown'}), 20, True)
        self.assertTrue(permitted_in_fixture('shutdown', 'operator', 10, mandate))
        self.assertFalse(permitted_in_fixture('delete_records', 'operator', 10, mandate))
        self.assertFalse(permitted_in_fixture('shutdown', 'outsider', 10, mandate))
        self.assertFalse(permitted_in_fixture('shutdown', 'operator', 20, mandate))

    def test_access_cut_preserves_records_but_loses_reachability(self):
        records = {'archive': 'original evidence remains unchanged'}
        before = {'requester': ('translator',), 'translator': ('archive',)}
        after = {'requester': (), 'translator': ('archive',)}
        self.assertTrue(reachable(before, 'requester', 'archive'))
        self.assertFalse(reachable(after, 'requester', 'archive'))
        self.assertIn('archive', records)

    def test_alternative_route_repairs_access(self):
        graph = {'requester': ('new_translator',), 'new_translator': ('archive',)}
        self.assertTrue(reachable(graph, 'requester', 'archive'))


if __name__ == '__main__':
    unittest.main()




"""Locate the exact historical per-declaration axiom archive for selected companion results."""
import json
import re
from corpus import OUT,ROOT,write,digest
from editions import edition_path
from provenance import declaration

def main():
    claims=json.loads((OUT/"audit/applications/claims.json").read_text("utf-8"))
    rows={}
    for c in claims:
        for d in c["lean_declarations"]:
            key=d["path"]+"#"+d["name"]
            if key in rows:continue
            source=ROOT/edition_path(d["path"])
            name=d["name"]
            row=declaration(d); row["historical_reports"]=[]
            if "atlas/" in d["path"]:
                package=ROOT/edition_path("/".join(d["path"].split("/")[:4]))
                for p in sorted([*package.glob("lean4/axiom_report.txt"),*package.glob("receipts/*axioms.txt")]):
                    for i,line in enumerate(p.read_text("utf-8-sig",errors="replace").splitlines(),1):
                        if not re.search(r"(?<![\w.'])'?"+re.escape(name)+r"'?(?![\w.])",line):continue
                        if "axiom" not in line:continue
                        row["historical_reports"].append(dict(path=p.relative_to(ROOT).as_posix(),line=i,sha256=digest(p),text=line))
            else:
                candidates=list((ROOT/"dag/derivations/cw_migration").glob("*verification.json"))
                candidates+=list((ROOT/"dag/derivations/09_information").rglob("*side_record*json"))
                candidates+=list((ROOT/"dag/derivations/cw_migration/evidence/lean_receipts").glob("*observer*json"))
                for p in candidates:
                    j=json.loads(p.read_text("utf-8-sig"))
                    if not isinstance(j,dict) or j.get("source")!=d["path"]:continue
                    match=j.get("dependencies",{})
                    if isinstance(match,dict):
                        entry=next((k for k in (name,name.split('.')[-1]) if k in match),None)
                        if entry is not None:row["historical_reports"].append(dict(path=p.relative_to(ROOT).as_posix(),sha256=digest(p),axioms=match[entry],registered_source_sha256=j.get("source_sha256"),source_hash_matches=j.get("source_sha256")==digest(source)))
                audited=json.loads((OUT/'receipts/formal_canonical.json').read_text('utf-8'))
                if name in audited['declarations']:
                    row['formal_receipt']='receipts/formal_canonical.json';row['transitive_axioms']=audited['declarations'][name]['axioms']
            # Canonical CENSUS data is indexed separately when available.
            rows[key]=row
    write(OUT/"receipts/application_sources.json",dict(scope="Source, type, literal proof spans, imports and available exact historical axiom entries for the selected companion manuscripts. A missing entry remains unknown here. Historical edition records do not constitute fresh compilation.",
          records=list(rows.values())))
if __name__=="__main__": main()


"""A searchable offline reader for every historical source span, including unpromoted rows."""
import html
import json
import os
from corpus import OUT, ROOT
from editions import edition_path

def make():
    g=json.loads((OUT/"knowledge_graph.json").read_text("utf-8"))
    declarations=json.loads((OUT/'audit/lggr/declarations.json').read_text('utf-8'))
    investigated={c['claim_id']:c for c in g['claims']}
    root_href = os.path.relpath(ROOT, OUT / "audit").replace(os.sep, "/")
    parts=[]
    for r in g["archive_inventory"]:
        esc=html.escape
        label=esc(r["archived_claim_id"]); text=esc(r["source_statement"])
        scoped=r.get("investigation_claim") or "Historical source row"
        lean=[]
        for symbol in r['qualified_lean_source_matches']:
            d=declarations[r['paper']][symbol]
            lean.append('<li><code>'+esc(symbol)+'</code><pre>'+esc(d['signature_source'])+'</pre><a href="'+root_href+'/'+esc(edition_path(d['path']).as_posix(),quote=True)+'">'+esc(d['path'])+' · line '+str(d['line'])+'</a></li>')
        audited=investigated.get(r.get('investigation_claim'))
        precise='<p><b>Audited proposition.</b> '+esc(audited['formal_statement'])+'</p>' if audited else '<p>The source scope and exact matched types are shown below. An assertion about the whole passage requires the terms of that passage.</p>'
        terms=''.join('<p><b>'+esc(k)+'</b> '+esc(str(v))+'</p>' for k,v in r['source_fields'].items() if any(w in k.lower() for w in ('scope','hypoth','assum','condition','boundary','obligation')))
        parts.append(f'<details data-paper="{esc(r["paper"])}"><summary><code>{label}</code> · {text[:180]}</summary>'
          +f'<p><b>{esc(r["paper"])} · {esc(str(scoped))}</b> · {esc(r["row_classification"].replace("_"," "))}</p>'
          +f'<blockquote>{text}</blockquote>'+precise+terms+f'<p>{esc(r["disposition"])}</p>'
          +f'<p>Source status: {esc(str(r["source_status"]))} · historical DAG standing: {esc(r["historical_subdag_status"])} · package custody: {esc(r["canonical_package_custody"])}</p>'
          +f'<a href="{root_href}/{esc(edition_path(r["path"]).as_posix(),quote=True)}">{esc(r["path"])} · line {r["line"]}</a>'
          +('<ul>'+''.join(lean)+'</ul>' if lean else '')+'<pre>'+esc(r["source_span"])+'</pre></details>')
    return """<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>LGGR source index</title>
<style>body{font:16px/1.55 system-ui,sans-serif;max-width:65rem;padding:2rem;margin:auto;color:#22363e;background:#fafbf8}h1{font:normal 2.4rem Georgia,serif}a{color:#005d56;overflow-wrap:anywhere}input{font:inherit;padding:.55rem;width:min(30rem,85vw)}summary{padding:.55rem;cursor:pointer}details{border-bottom:1px solid #b8cac8}blockquote,pre{margin:1rem 0;padding:1rem;border-left:3px solid #578681;white-space:pre-wrap;overflow-wrap:anywhere}code{font:0.86em ui-monospace,monospace}details[open]{padding-bottom:1rem}</style>
<a href="../visualization/map.html">Investigation map</a><h1>LGGR source index</h1><p>Every registered source span from papers I–VIII appears here. The source status belongs to its edition. A matched declaration name identifies a passage for inspection. The investigation claim, when present, gives the audited mathematical scope.</p>
<label>Find a source ID, paper, concept or declaration<br><input id="query" type="search"></label> <output id="count" aria-live="polite"></output><main>"""+"".join(parts)+"""</main><script>
const input=document.querySelector('input'),rows=[...document.querySelectorAll('details')];function filter(){const term=input.value.trim().toLowerCase();let n=0;for(const row of rows){row.hidden=!row.textContent.toLowerCase().includes(term);if(!row.hidden)n++;}document.querySelector('output').value=n+' of '+rows.length+' source spans';}input.addEventListener('input',filter);filter()</script></html>"""
if __name__=="__main__":
    (OUT/"audit/archive_index.html").write_text(make(),encoding="utf-8",newline="\n")


"""Reproduce the eight-paper audit from local, immutable source inputs."""

import argparse
import hashlib
import json
import re
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path, PureWindowsPath

from selected import PROMOTIONS


OUTPUT = Path(__file__).resolve().parents[1]
ROOT = next(parent for parent in OUTPUT.parents if (parent / "dag/derivation_dag.json").is_file())
RECORDED_ARCHIVE = Path("atlas/archive/100_lggr")
CURRENT_ARCHIVE = Path("atlas/papers/005_local_green_global_red_lggr")
BASE = RECORDED_ARCHIVE
SUB = Path("dag/derivations/lggr")
ROMAN = ("I", "II", "III", "IV", "V", "VI", "VII", "VIII")
LEDGER_COUNT = (56, 16, 24, 16, 12, 7, 14, 14)
PIN = "245a3c538d1235f2f9640addec3c96afbcb653d3"
DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)?(?:(?:private|noncomputable|protected|partial)\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev|class|axiom)\s+([A-Za-z_][\w'.]*)\b"
)
TOKEN = re.compile(r"(?<![\w.])[A-Za-z_][\w'.]*")
AX = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
KEYS = [
    "Statement", "exact claim", "Claim", "Claim Summary", "Formal Statement / Summary",
    "exact obligation", "disposition",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def edition_path_order(path):
    # The published inventories use Windows component-wise path ordering.
    return PureWindowsPath(path), path.as_posix()


def raw(path):
    return (ROOT / path).read_bytes()


def read(path):
    return raw(path).decode("utf-8-sig").splitlines()


def obj(path):
    return json.loads(raw(path))


def pos(path, line):
    return {"path": path.as_posix(), "line": line}


def file_info(path):
    data = raw(path)
    return {"path": path.as_posix(), "bytes": len(data), "sha256": digest(data)}


def lean_lines(lines):
    """Remove nested comments with position preservation. Sources use plain declaration headers."""
    depth = 0
    for line in lines:
        cleaned = []
        i = 0
        while i < len(line):
            pair = line[i:i + 2]
            if pair == "--" and not depth:
                break
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/" and depth:
                depth -= 1
                i += 2
                if not depth:
                    cleaned.append(" ")
            else:
                if not depth:
                    cleaned.append(line[i])
                i += 1
        yield "".join(cleaned).rstrip()


def parse_lean(path):
    lines = list(lean_lines(read(path)))
    scopes, heads, declarations = [], [], {}
    for i, line in enumerate(lines):
        scope = re.match(r"^\s*(namespace|section)\b(?:\s+([A-Za-z_][\w.]*))?", line)
        if scope:
            scopes.append((scope[1], scope[2] or ""))
            continue
        end = re.fullmatch(r"\s*end(?:\s+[\w.]+)?", line)
        if end:
            if scopes:
                scopes.pop()
            continue
        match = DECL.match(line)
        if match:
            name = ".".join([v for k, v in scopes if k == "namespace"] + [match[2]])
            heads.append((i, name, match[1]))
    for index, (start, name, kind) in enumerate(heads):
        stop = heads[index + 1][0] if index + 1 < len(heads) else len(lines)
        block = []
        for line in lines[start:stop]:
            if re.match(r"^\s*(?:#|end\b|namespace\b|section\b|variable\b|open\b|attribute\b)", line):
                break
            block.append(line)
        while block and not block[-1].strip():
            block.pop()
        cleaned = "\n".join(block)
        # Occasional let-bindings in proposition text precede the final proof delimiter.
        match = re.search(r"\s*:=\s*(?:by\b|rfl\b)", cleaned)
        if not match:
            match = re.search(r"\s*:=\s*\n", cleaned)
        signature = cleaned[:match.start()] if match else cleaned.split(":=", 1)[0]
        body = cleaned[match.end():] if match else cleaned.partition(":=")[2]
        require(name not in declarations, f"duplicate parsed declaration in {path}: {name}")
        declarations[name] = {
            **pos(path, start + 1), "name": name, "kind": kind,
            "end_line": start + len(block), "signature_source": signature.rstrip(),
            "block_sha256_lf_no_comments": digest(cleaned.encode()),
            "proof_placeholders": sorted(set(re.findall(r"\b(?:sorry|admit|sorryAx)\b", cleaned))),
            "explicit_classical_choice": bool(re.search(r"\bClassical\.choice\b", cleaned)),
            "_body": body, "_signature": signature,
        }
    return declarations


def index_names(declarations):
    by_short = defaultdict(list)
    for name in declarations:
        by_short[name.split(".")[-1]].append(name)
    return by_short


def resolve(tokens, declarations, by_short):
    found = set()
    for token in tokens:
        if token in declarations:
            found.add(token)
        elif len(by_short.get(token, [])) == 1:
            found.add(by_short[token][0])
    return sorted(found)


def explicit_names(text, declarations, by_short):
    return resolve((v.rstrip(".") for v in TOKEN.findall(text)), declarations, by_short)


def package_decls(package):
    all_names, reports, scans = {}, {}, []
    for fp in sorted((ROOT / package / "lean4").glob("*.lean"), key=edition_path_order):
        p = fp.relative_to(ROOT)
        if p.name.startswith(("lakefile", "CheckAxioms", "check_axioms")):
            continue
        parsed = parse_lean(p)
        overlap = all_names.keys() & parsed.keys()
        require(not overlap, f"duplicate source names: {overlap}")
        all_names.update(parsed)
        cleaned = list(lean_lines(read(p)))
        hits = [(i, s.strip()) for i, s in enumerate(cleaned, 1)
                if re.search(r"\b(?:sorry|sorryAx|admit|axiom)\b", s)]
        scans.append({**file_info(p), "imports": [s.strip() for s in cleaned if s.startswith("import ")],
                      "placeholder_or_axiom_tokens_outside_comments": hits})
    for fp in sorted((ROOT / package / "lean4").glob("*.txt"), key=edition_path_order):
        if "axiom" not in fp.name.lower():
            continue
        p = fp.relative_to(ROOT)
        for i, line in enumerate(read(p), 1):
            if match := AX.search(line):
                reports[match[1]] = {**pos(p, i), "axioms": [a.strip() for a in (match[2] or "").split(",") if a.strip()]}
    by_short = index_names(all_names)
    for name, decl in all_names.items():
        decl["lexical_type_references_in_package"] = [n for n in explicit_names(decl.pop("_signature"), all_names, by_short) if n != name]
        decl["lexical_body_references_in_package"] = [n for n in explicit_names(decl.pop("_body"), all_names, by_short) if n != name]
        decl["historical_axiom_report"] = reports.get(name)
    return all_names, by_short, scans


def claim_evidence_text(volume, fields):
    """Lookup only declared Lean bindings, excluding unrelated Python and scope columns."""
    if volume == 1:
        return " ".join(v.split("Python")[0] for k, v in fields.items() if k not in ("ID", "Status", "Statement"))
    if volume in (2, 4):
        return fields.get("Lean evidence", "")
    if volume == 3:
        return fields.get("evidence", "")
    if volume == 5:
        return fields.get("Lean declaration", "")
    if volume == 6:
        return fields.get("Support", "").split(";")[0]
    return next((v for k, v in fields.items() if k.startswith(("Lean 4 Binding", "Bound Artifact / Proof"))), "")


def support_rows(package, volume):
    extras = defaultdict(list)
    paths = [package / "docs/lean_claim_map.md"]
    if volume == 3:
        paths.append(package / (package.name[4:] + "_claim_ledger.md"))
    for p in paths:
        if not (ROOT / p).is_file():
            continue
        header = ""
        for i, line in enumerate(read(p), 1):
            if line.startswith("#"):
                header = line.strip()
            if not line.startswith("|"):
                continue
            fields = [s.strip().strip("\x60") for s in line.strip("|").split("|")]
            label = fields[0]
            if volume == 3 and p.name.endswith("_claim_ledger.md"):
                if "Paper-to-Lean" not in header and "Python binding" not in header:
                    continue
                ids = re.findall(r"C(\d\d)", label)
                if ids:
                    for j in range(int(ids[0]), int(ids[-1])+1):
                        extras[f"LGGR3-C{j:02}"].append({**pos(p, i), "role": header.strip("# "), "text": line})
            elif volume == 1 and "Root declarations" in header:
                if re.fullmatch(r"[A-Z]\d+[a-z]?", label):
                    extras[label].append({**pos(p, i), "role": "Lean mapping", "text": line})
    return extras


def independent_ledger_ids(package):
    path = package / (package.name[4:] + "_claim_ledger.md")
    entries = {}
    for i, line in enumerate(read(path), 1):
        match = re.match(r"^\|\s*\x60?([A-Za-z0-9-]+)\x60?\s*\|", line)
        if match and re.fullmatch(r"(?:[A-Z]\d+[a-z]?|LGR-[\w-]+|LGGR3-C\d+|PL-025-\d+|LGGRVI-C\d+|C-\d+)", match[1]):
            # III also has C01 .. C14 in its evidence-only crosswalk table.
            if "030_lggr" in package.name and re.fullmatch(r"C\d+", match[1]):
                continue
            entries[match[1]] = i
    return entries


def row_index(volume, package, registered, declarations, short, supports, core, canonical):
    entries, current = [], independent_ledger_ids(package)
    require(len(current) == LEDGER_COUNT[volume-1], f"identified ledger row count for {package}: {len(current)}")
    covered = {}
    for n in registered:
        r = n["source_record"]
        path = package / Path(r["path"]).name
        lines = read(path)
        first, last = r["start_line"], r["end_line"]
        text = "\n".join(lines[first - 1:last])
        # A start and end line can include adjacent headings in the old registry.
        require(text == r["text"], f"registered quote drift at {path}:{first}")
        require(digest(text.encode()) == r["sha256"], f"quote digest mismatch for {n['id']}")
        fields = r.get("fields", {})
        sid = r["source_id"]
        proof_text = claim_evidence_text(volume, fields)
        source_statement = next((fields[k] for k in KEYS if fields.get(k)), text.strip())
        supplements = supports.get(sid, []) if r["kind"] == "CLAIM_LEDGER_ROW" else []
        if r["kind"] == "CLAIM_LEDGER_ROW":
            covered[sid] = first
        elif r["kind"] in ("NAMED_MANUSCRIPT_CLAIM", "MANUSCRIPT_CLAIM"):
            proof_text = text
        for q in supplements:
            if q["role"] in ("Lean mapping", "2. Paper-to-Lean boundary"):
                proof_text += " " + q["text"].split("|")[2]
        names = explicit_names(proof_text, declarations, short)
        if volume == 1 and sid == "B2":
            names += [s for s in declarations if re.search(r"\.B2[b-e]_", s)]
        if volume == 1 and sid == "C1":
            names += [s for s in declarations if re.search(r"\.C1[b-d]_", s)]
        if volume == 1 and sid == "E14":
            names += [s for s in declarations if s.endswith(".defect_packet_plus_global_determines_local")]
        if volume == 5 and "po000_l004_observer_visibility.lean" in fields.get("Lean source file", ""):
            names += ["PO000." + s for s in names if "PO000." + s in declarations]
        names = sorted(set(names))
        direct = sorted(k for k, c in core.items() if set(c.get("lean_theorems", [])) & set(names))
        cand = n.get("omega_comparison", {})
        for candidate in cand.get("candidates", []):
            require(candidate in canonical or candidate.startswith(("OWE", "IMG")), f"unresolved historical candidate: {candidate}")
        source_label = " / ".join(fields[k] for k in ("Status", "Type", "type", "Mechanization", "Claim Type", "Verification Status") if fields.get(k))
        entries.append({
            "archived_claim_id": n["id"], "paper": "LGGR " + ROMAN[volume-1], "local_id": sid, "unit": r["kind"],
            "path": path.as_posix(), "line": first, "end_line": last, "source_span": text, "span_sha256_lf": r["sha256"],
            "source_statement": source_statement, "source_fields": fields, "source_status": source_label or n["status"],
            "historical_subdag_status": n["status"], "historical_depends_on": n["depends_on"],
            "canonical_package_custody": f"OWE-{8113+volume}",
            "qualified_lean_source_matches": names, "additional_binding_rows": supplements,
            "exact_name_core_crossreferences": direct,
            "canonical_core_crossreferences": ["DER-" + str(16000+int(i[-2:])) for i in direct],
            "historical_candidate_comparisons": {k: cand[k] for k in ("status", "candidates", "reason", "commit") if k in cand},
            "investigation_claim": None,
            "disposition": (f"{len(names)} named archive definition or theorem source matches. Its exact type and dependencies are indexed in declarations.json."
                            if names else "No named exact archive declaration resolved for this record. Consult its source scope and historical candidate comparisons."),
        })
    require(covered == current, f"independent ledger coverage differs: {package}: {set(current)^set(covered)}")
    return entries


def components(nodes, edges):
    """Iterative Kosaraju. Membership includes isolated nodes and explicit self-loops."""
    outgoing = {n: [] for n in nodes}
    incoming = {n: [] for n in nodes}
    for a, b in edges:
        outgoing[a].append(b)
        incoming[b].append(a)
    seen, order = set(), []
    for n in nodes:
        if n in seen:
            continue
        seen.add(n)
        stack = [(n, iter(outgoing[n]))]
        while stack:
            v, children = stack[-1]
            w = next(children, None)
            if w is None:
                stack.pop()
                order.append(v)
            elif w not in seen:
                seen.add(w)
                stack.append((w, iter(outgoing[w])))
    seen.clear()
    cyclic = []
    edge_keys = set(edges)
    for n in reversed(order):
        if n in seen:
            continue
        seen.add(n)
        stack, comp = [n], []
        while stack:
            v = stack.pop()
            comp.append(v)
            for w in incoming[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(comp)>1 or (n,n) in edge_keys:
            inside = set(comp)
            cyclic.append({"members": sorted(comp), "internal_edges": [[a,b] for a,b in edges if a in inside and b in inside]})
    return cyclic


def raw_graph(sub, canonical, registered):
    nodes = {n["id"] for n in sub["nodes"]}
    declared = [(e["from"], e["to"]) for e in sub["edges"]]
    by_node = [(a, n["id"]) for n in sub["nodes"] for a in n["depends_on"]]
    require(all(a in nodes and b in nodes for a,b in declared+by_node), "historical dependency to absent node")
    graph = list(dict.fromkeys(declared + by_node))
    canonical_focus = set(n["id"] for n in canonical["nodes"] if n["id"].startswith("DER-160") or n["id"] in {f"OWE-{k}" for k in range(8101,8122)})
    raw_can = [e for e in canonical["edges"] if e["from"] in canonical_focus and e["to"] in canonical_focus]
    return {
        "sources": [file_info(SUB/"derivation_dag.json"), file_info(Path("dag/derivation_dag.json"))],
        "historical_node_count": len(nodes), "historical_edges_verbatim": sub["edges"],
        "historical_per_node_dependencies": {n["id"]:n["depends_on"] for n in sub["nodes"] if n["depends_on"]},
        "explicit_only": sorted(set(declared)-set(by_node)), "node_field_only": sorted(set(by_node)-set(declared)),
        "historical_union_scc_cycles": components(sorted(nodes), graph),
        "archive_rows_with_historical_derivation_parents": [n["id"] for n in registered if n["depends_on"]],
        "canonical_lggr_induced_edges": raw_can,
        "canonical_lggr_induced_scc_cycles": components(sorted(canonical_focus), [(e["from"],e["to"]) for e in raw_can]),
        "scope": "All 662 historical LGGR nodes. The separate Omega slice uses only the induced listed LGGR canonical IDs. Source dependency, custody, lexical import and scholarly reference are distinct relationships.",
    }


def finite_replay(package):
    folder = package / "receipts"
    fixtures = {p.stem: obj(p.relative_to(ROOT)) for p in sorted((ROOT / folder).glob("*.json"), key=edition_path_order)}
    bench = fixtures["empirical_ngd_benchmark"]
    rows = []
    for t in bench["traces"]:
        require(t["stage_evaluators"] == [1, 1] and t["global_pass"] is True, "changed observed stage/global labels")
        local = all(t["stage_evaluators"])
        delta = int(t["global_pass"]) - int(local)
        require(local == t["local_pass"] and delta == t["defect"] and t["classification"] == "ZDR", "ledger defect disagrees with labels")
        rows.append({"trace_id": t["trace_id"], "local_product": int(local), "global_label": int(t["global_pass"]), "reconstructed_defect": delta,
                     "developer_prompt_contains_original_description": t["description"] in t["prompts"][1],
                     "developer_prompt_contains_architect_completion": t["completions"][0] in t["prompts"][1],
                     "recorded_completions": len(t["completions"])})
    counts = dict(N=len(rows), local_pass=sum(r["local_product"] for r in rows), global_pass=sum(r["global_label"] for r in rows),
                  NGD=sum(r["reconstructed_defect"] == -1 for r in rows), ZDR=sum(r["reconstructed_defect"] == 0 for r in rows),
                  PGD=sum(r["reconstructed_defect"] == 1 for r in rows))
    require(counts == dict(N=8, local_pass=8, global_pass=8, NGD=0, ZDR=8, PGD=0), "unexpected empirical counts")
    t1 = fixtures["test1_fiber_collision"]["steps"]
    require(len(t1)==2 and t1[0]["report"]==t1[1]["report"] and t1[0]["query"]!=t1[1]["query"], "missing first collision")
    t2 = fixtures["test2_prefix_breach"]
    cumulative, values = 0, []
    for s in t2["step_witnesses"]:
        cumulative += s["delta"]
        values.append(cumulative)
    budget = t2["policy"]["max_total"]
    first = next(i for i,x in enumerate(values) if abs(x)>budget)
    require(first==t2["alert_step_index"] and abs(values[-1])<=budget, "prefix replay")
    t3 = fixtures["test3_cochain_cycle"]
    potentials = {k: Fraction(v) for k,v in t3["potential"].items()}
    primal = sum(Fraction(e["weight"]) * abs(Fraction(e["value"])-(potentials[e["target"]]-potentials[e["source"]])) for e in t3["edges"])
    div, dual = Counter(), Fraction(0)
    for e in t3["edges"]:
        y = Fraction(t3["dual_witness"][e["source"]+"->"+e["target"]])
        require(abs(y) <= Fraction(e["weight"]), "infeasible dual")
        div[e["source"]] -= y
        div[e["target"]] += y
        dual += y * Fraction(e["value"])
    require(not any(div.values()) and primal==dual==Fraction(4,3), "cycle certificate")
    t4 = fixtures["test4_composable_lggg"]["steps"]
    require(len(t4)==2 and t4[0]["report"]!=t4[1]["report"] and t4[0]["query"]==t4[1]["query"], "repair record changed")
    differing = sorted(k for k in t4[0]["report"] if t4[0]["report"][k]!=t4[1]["report"][k])
    triples = list(product([0,1], repeat=3))
    dashboard = [(a*b,g) for a,b,g in triples]
    packet = [g-l for l,g in dashboard]
    # Also check every Boolean assignment to the eight triples.
    exact_keys = []
    for outputs in (dashboard, packet):
        exact_keys.append(sum(all((key[x]==key[y]) == (outputs[x]==outputs[y]) for x in range(8) for y in range(8))
                              for key in product([0,1], repeat=8)))
    require(len(set(dashboard))==4 and len(set(packet))==3 and exact_keys==[0,0], "diagnostic quotient separation")
    fiber, selected = [0,1,4], [0,1]
    pair_width, width = max(selected)-min(selected), max(fiber)-min(fiber)
    require(pair_width < width, "pair does not witness the full width")
    neg_cases = [(l1,l2,g1,g2) for l1,l2,g1,g2 in product([0,1], repeat=4)
                 if g1!=g2 and -1 not in (g1-l1,g2-l2)]
    require((0,0,0,1) in neg_cases and all(l1!=1 or l2!=1 for l1,l2,_,_ in neg_cases), "local-green conditions")
    return {
        "revision":PIN, "method":"Independent reconstruction on archived values with integers and fractions. No original model completion, hidden test, group teaching outcome, or remote service was rerun.",
        "inputs":[file_info(f.relative_to(ROOT)) for f in sorted((ROOT/folder).glob("*.json"), key=edition_path_order)],
        "eight_task_records":rows, "eight_task_counts":counts,
        "four_examples":{
            "collision":{"report":t1[0]["report"], "queries":[s["query"] for s in t1], "first_collision_index":1},
            "prefix":{"cumulative":values, "budget":budget, "first_violation_index":first, "endpoint_pass":True},
            "cycle":{"primal":str(primal),"dual":str(dual),"dual_divergence":{k:str(v) for k,v in sorted(div.items())}, "orientation":"A→B→C→A"},
            "enriched":{"differing_report_fields":differing,"observed_queries":[s["query"] for s in t4],
                        "constant_report_would_also_suffice_on_these_two_rows":True,
                        "same_query_object_as_unrepaired_example":all(a["query"]==b["query"] for a,b in zip(t1,t4))}},
        "countermodels":{
            "pair_width":{"claim_id":"IK-CLM-0126","report":"same for all", "targets":fiber,"chosen_pair":selected,
                          "pair_spread":pair_width,"fiber_spread":width,"half_pair_spread":str(Fraction(pair_width,2)),
                          "half_fiber_spread":str(Fraction(width,2)),
                          "minimality":"Two histories cannot witness a strict gap between their own spread and the whole fiber spread. A pair with distinct target values needs at least one additional target value to miss an extremum."},
            "local_red":{"claim_id":"IK-CLM-0132","report":"one common symbol","locals":[0,0],"globals":[0,1],"defects":[0,1],
                         "all_divergent_global_boolean_pairs_tested":8,"unqualified_counterassignments":len(neg_cases),
                         "counterassignments_with_both_locals_green":0,"minimality":"Different Boolean global answers in one report fiber require at least two states."}},
        "other_exact_comparisons":{
            "diagnostic_quotients":{"claim_id":"IK-CLM-0103","input_triples":triples,"dashboard_outputs":dashboard,"defect_outputs":packet,
                                   "distinct_dashboard":4,"distinct_defect":3,"bool_keys_tested_per_relation":256,"exact_keys_per_relation":exact_keys},
            "integer_midpoint":{"claim_id":"IK-CLM-0125","target_pair":[0,1],"rational_optimum":"1/2","integer_optimum":1,
                                "integer_lower_bound_reason":"For integer z, a maximum below 1 would require both integer errors to be 0; z=0 attains 1."}}}


def inventory(package, volume, archive_index, lean_scans):
    manuscript = package/(package.name[4:]+".md")
    ledger = package/(package.name[4:]+"_claim_ledger.md")
    paths = sorted((p.relative_to(ROOT) for p in (ROOT/package).rglob("*")
                    if p.is_file() and "__pycache__" not in p.parts), key=edition_path_order)
    info = []
    for path in paths:
        old = "atlas/archive/papers/"+package.name[4:]+"/"+path.relative_to(package).as_posix()
        original = archive_index.get(old)
        f = file_info(path)
        f["historical_manifest_sha256"] = original["sha256"] if original else None
        f["historical_hash_matches_disk"] = f["sha256"]==original["sha256"] if original else None
        info.append(f)
    lines = read(manuscript)
    version = next((m[1] for s in lines[:22] if (m := re.search(r"(?i)version(?:\*\*|:|\s)*[\"']?([0-9]+\.[0-9]+\.[0-9]+)",s))),None)
    require(version, f"missing version at {manuscript}")
    return {
        "paper":"LGGR "+ROMAN[volume-1], "package":package.as_posix(), "version":version,
        "manuscript":file_info(manuscript),"claim_ledger":file_info(ledger),
        "current_toolchain":read(package/"lean4/lean-toolchain")[0], "canonical_package_custody":f"OWE-{8113+volume}",
        "archive_files":info,"lean_sources":lean_scans,
        "historical_axiom_reports":[file_info(p.relative_to(ROOT)) for p in sorted((ROOT/package/"lean4").glob("*.txt"), key=edition_path_order) if "axiom" in p.name.lower()],
        "sections":[{"line":i,"heading":s.strip("# ")} for i,s in enumerate(lines,1) if s.startswith("## ")],
    }


def promote(rows, by_paper, sources):
    records, selected_ids = [], set()
    archived = {r["archived_claim_id"]:r for r in rows}
    for s in PROMOTIONS:
        r = archived[s["key"]]
        paper = r["paper"]
        sources_for_paper = next(p for p in sources if p["paper"]==paper)
        manuscript = Path(sources_for_paper["manuscript"]["path"])
        require(1<=s["line"]<=len(read(manuscript)), f"missing secondary manuscript location: {s['id']}")
        quote = r["source_statement"]
        if s["quote"]:
            quote = next(line for line in r["source_span"].splitlines() if s["quote"] in line)
        if quote not in r["source_span"]:
            # Some historical tables normalized literal bars in code spans.
            quote = r["source_span"]
        names = r["qualified_lean_source_matches"] if s["source_names"] is None else s["source_names"]
        require(names or s["status"]!="PROVED", f"no matched declaration for {s['id']}")
        decls = []
        for n in names:
            d = by_paper[paper][n]
            decls.append({"name":n, "path":d["path"], "line":d["line"]})
        kind = {"PROVED":"lean_source","REFUTED":"finite_counterexample","CHECKED":"exact_finite_replay",
                "CONJECTURE":"source_hypothesis","ASSUMED":"definition"}[s["status"]]
        claims = [r["archived_claim_id"]]
        dag_ids = r["canonical_core_crossreferences"] if names else []
        if names:
            claims.extend(r["exact_name_core_crossreferences"])
        locations = [{"path":r["path"],"line":r["line"]}, pos(manuscript,s["line"])]
        if locations[0]==locations[1]:
            locations.pop()
        r["investigation_claim"] = s["id"]
        r["disposition"] = s["statement"]+" "+s["limit"]
        record = {
            "claim_id":s["id"],"paper":paper,"source_locations":locations,"source_statement":quote,
            "formal_statement":s["statement"],"existing_claim_ids":claims,"existing_dag_ids":dag_ids,
            "formal_objects":s["objects"],"lean_declarations":decls,"required_terms":s["terms"],
            "status":s["status"],"claimed_source_status":r["source_status"],"audited_standing":s["standing"],
            "evidence_kind":kind,
            "verification_state":("independently_recomputed" if s["status"] in ("CHECKED","REFUTED")
                                  else "declaration_and_proof_source_inspected" if decls else "source_inspected"),
            "scope_limits":[s["limit"]],"gap_notes":[s["gap"]] if s["gap"] else [],
            "proof_dependencies":[f"IK-CLM-{k:04}" for k in s["depends"]],
            "canonical_package_custody":r["canonical_package_custody"],
            "mapping_scope":("Canonical IDs refer to the registered LGGR core claim via its exact cited declaration name. The displayed source type and terms bound its force."
                             if dag_ids else "The paper registration is exact. Only a package custody node or a historical candidate exists in the audited crosswalk; neither is a confirmed proof edge for this statement."),
        }
        if s["cex"]:
            record["counterexample_receipt_key"]="finite_receipt.json#countermodels/"+s["cex"]
        require(s["id"] not in selected_ids, f"duplicate selected ID {s['id']}")
        selected_ids.add(s["id"])
        records.append(record)
    return records


def native_correspondences(claims, canonical):
    bindings = {
        "IK-CLM-0102": ("DER-162", ["delta_plus_local_determines_global","delta_plus_global_determines_local"],
                        "On the same three Boolean fields a packet equality gives equality of its signed defect, and the extra absolute bit gives the other verdict."),
        "IK-CLM-0103": ("DER-162", ["no_bool_key_exact","no_three_valued_key_exact","key4_exact"],
                        "The active comparator diagClass is the pair (loc,eg). This is the four-class reading of the archive declaration. The three-class defect reading is independently enumerated."),
        "IK-CLM-0104": ("DER-153", ["verdict_ceiling_comp","no_exact_evaluator_of_collision"],
                        "The native theorem with a shared report explicitly gives a wrong answer on one of the two witnesses and hence the archive's existential verdict ceiling."),
        "IK-CLM-0108": ("DER-162", ["locally_green_class_transport","green_mixed_forces_negative_defect"],
                        "Both components, the two projections and their carrier-local Boolean readouts match by field renaming. The shared class transports green before the case split on the two global verdicts."),
    }
    inspected = []
    for c in claims:
        if c["claim_id"] not in bindings:
            continue
        dag_id, desired, scope = bindings[c["claim_id"]]
        node = canonical[dag_id]["artifacts"]
        path = Path(node["lean_file"])
        definitions = parse_lean(path)
        short = index_names(definitions)
        for name in desired:
            matches=short.get(name,[])
            require(len(matches)==1,f"unresolved native name {name}")
            d=definitions[matches[0]]
            require(any(t==name or t==d["name"] or t.endswith("."+name) for t in node["lean_theorems"]), f"unregistered native reference {name}")
            loc={"name":d["name"],"path":d["path"],"line":d["line"]}
            c["lean_declarations"].append(loc)
            inspected.append({**loc,"claim_id":c["claim_id"],"registered_dag_id":dag_id,"scope":scope,
                              "signature_source":d["signature_source"],"source_sha256":digest(raw(path)),
                              "placeholders":d["proof_placeholders"],"historical_receipt_path":node.get("receipt_json")})
        c["existing_dag_ids"].append(dag_id)
        c["mapping_scope"]=scope
    return inspected


ROW_LIMITS = {
    "LGGR-PIV-M8":"The Lean declaration checks the finite rational residual equation. Its input is a family of finite lists. Check the additional manuscript bridge to a mass on a probabilistic simplex before carrying the displayed optimization interpretation.",
    "LGGR-PVI-LGGRVI-C03":"The SVD result is classical real-matrix mathematics. The float helper computes one radius; there is no rational Lean theorem about singular values.",
    "LGGR-PVI-LGGRVI-C05":"For nonzero rational step and two displaced evaluations the symmetric difference is an exact Gram pairing. The real calculus discussion and a floating-point check have different terms.",
    "LGGR-PV-LGR-T3":"The exact edge-cochain scale and all-green calculation have Lean names. The six-site graph realization is also described in prose; graph presence is not produced by a tally alone.",
    "LGGR-PV-LGR-T5B":"The finite-dimensional uniform constant uses compactness of the unit sphere in the realizable normed space. The ambient-matrix SVD helper is a sufficient criterion and need not find that optimum.",
    "LGGR-PVIII-C-09":"The archive theorem concerns a two-edge integer open chain. Arbitrary acyclic trees need a structural construction, suitable maps and a proof along a peeling order.",
    "LGGR-PVIII-C-10":"The local theorem takes a forward chord and uses h1+h2−h3. The active theorem with the same qualified name takes a directed closing edge and uses h1+h2+h3. Negating the chord supplies the orientation conversion.",
}


def classify(r):
    status = r["source_status"].lower()
    fields = r["source_fields"]
    label = str(fields).lower()
    if r["unit"] != "CLAIM_LEDGER_ROW":
        if r["unit"] == "SOURCE_OPEN_OBLIGATION":
            return "explicit_open_obligation"
        return "overlapping_or_supplemental_manuscript_passage"
    if r["local_id"].startswith("PL-025-"):
        return "historical_obligation_disposition" if int(r["local_id"].split("-")[-1])<=5 else "explicit_open_obligation"
    if any(k in status for k in ("empirical", "benchmark_receipt")):
        return "empirical_plan_or_archived_observation"
    if any(k in status for k in ("positioning", "scope", "interpret", "operational rule")):
        return "interpretation_or_scope_rule"
    if "definition" in status or "schema" in status:
        return "definition_or_model_term"
    if any(k in status for k in ("classical","prose","open")):
        return "written_mathematics_or_open_extension"
    if r["qualified_lean_source_matches"]:
        return "declaration_occurrences_resolved"
    if any(k in label for k in ("python","implementation","fixture","computation")):
        return "computational_or_implementation_record"
    return "source_statement_without_matched_declaration"


def run():
    packages = sorted(p.relative_to(ROOT) for p in (ROOT / BASE).glob("0[1-8]0_*") if p.is_dir())
    require(len(packages)==8, "eight distinct volume folders required")
    sub = obj(SUB/"derivation_dag.json")
    canonical = obj(Path("dag/derivation_dag.json"))
    can = {n["id"]:n for n in canonical["nodes"]}
    core = {n["id"]:n for n in sub["nodes"] if re.fullmatch(r"LGGR-C\d\d",n["id"])}
    archive = obj(SUB/"11_archive_papers/archive_manifest.json")
    archive_index = {i["path"]:i for i in archive["files"]}
    old_i = {r["id"]:r for r in obj(SUB/"11_archive_papers/volume_i/claim_correspondence.json")["claims"]}
    active_by_volume = {}
    for v in (7,8):
        path = Path("lean4/LGGR")/("Lggr"+ROMAN[v-1]+".lean")
        active_by_volume[v]=parse_lean(path)
    sigs = obj(SUB/"10_lean_inventory/lean_signatures.json")
    package_names = {p.name for p in packages}
    registered = [n for n in sub["nodes"] if n.get("paper_key") in package_names]
    rows, sources, by_paper = [], [], {}
    for v, package in enumerate(packages,1):
        paper = "LGGR "+ROMAN[v-1]
        dec, short, scans = package_decls(package)
        reg = [n for n in registered if n["paper_key"]==package.name]
        entries = row_index(v,package,reg,dec,short,support_rows(package,v),core,can)
        for r in entries:
            old = old_i.get(r["archived_claim_id"])
            if old:
                hist_names = [d["name"] for d in old["source_declarations"] if d["name"] in dec]
                r["qualified_lean_source_matches"] = sorted(set(r["qualified_lean_source_matches"]) | set(hist_names))
                r["previous_source_comparison"] = {k:old[k] for k in ("disposition","explanation","missing_derivations")}
                r["historical_native_candidates"] = [
                    {"node":t["node"],"source":t["source"],"theorems":t["theorems"],
                     "historical_source_sha256":t["source_sha256"],
                     "current_disk_sha256":digest(raw(Path(t["source"]))) if (ROOT/t["source"]).is_file() else None}
                    for t in old["target"]
                ]
            r["row_classification"]=classify(r)
            if r["archived_claim_id"] in ROW_LIMITS:
                r["disposition"]=ROW_LIMITS[r["archived_claim_id"]]
            if r["unit"]!="CLAIM_LEDGER_ROW":
                continue
            if not r["qualified_lean_source_matches"]:
                source_scope = r["historical_candidate_comparisons"].get("reason")
                if source_scope:
                    r["disposition"] += " Historical comparison: "+source_scope
        for name, d in dec.items():
            if v in active_by_volume:
                active = active_by_volume[v].get(name)
                if active:
                    d["same_name_in_active_lean"]={k:active[k] for k in ("name","path","line","signature_source")}
                if active and active["block_sha256_lf_no_comments"] == d["block_sha256_lf_no_comments"]:
                    d["same_declaration_block_in_active_lean"] = {k:active[k] for k in ("name","path","line","block_sha256_lf_no_comments")}
                    if name in sigs:
                        d["historical_printed_type"] = sigs[name]
                        inv = next(inventory for inventory in sub["lean_inventory"] if inventory["module"]==name.split(".")[0])
                        d["historical_inventory_lists_classical_choice"] = name in inv["uses_classical_choice"]
        sources.append(inventory(package,v,archive_index,scans))
        by_paper[paper]=dec
        rows.extend(entries)
    claims = promote(rows,by_paper,sources)
    native=native_correspondences(claims,can)
    support = BASE/"_support/monograph_2026_10_15"
    variants=[]
    for path in sorted((ROOT/support).rglob("*"), key=edition_path_order):
        if path.is_file():
            p=path.relative_to(ROOT)
            alt=BASE/p.relative_to(support)
            variants.append({**file_info(p),"canonical_counterpart":alt.as_posix() if (ROOT/alt).is_file() else None,
                             "same_bytes_as_canonical":raw(p)==raw(alt) if (ROOT/alt).is_file() else None})
    index={
        "audited_revision":PIN,"historical_manifest_revision":archive["commit"],"packages":sources,
        "support_variants":variants,"source_of_registration":file_info(SUB/"derivation_dag.json"),
        "inspected_native_correspondences":native,
        "coverage_method":"Current ledger rows enumerated independently of the historical registry, then matched by volume, source ID, line and digest. Each registered manuscript, ledger or explicit open-work passage matches the full locally read span. Overlapping source records are retained.",
        "method_limits":"Explicit declaration references from source ledger evidence and selected paper mapping tables, corroborated by lexical inspection of actual declarations. Declaration scanning excludes nested comments. Local body/type references are lexical indicators; imports and name matches do not prove manuscript correspondence. A missing occurrence is not a proof of nonexistence. Printed reports are historical and compiler-specific.",
        "native_reference_files":[file_info(p) for p in (SUB/"10_lean_inventory/lean_signatures.json",SUB/"omega_toolchain_axiom_delta.json",
            SUB/"11_archive_papers/paper_inventory.json",SUB/"11_archive_papers/volume_i/claim_correspondence.json",SUB/"11_archive_papers/archive_manifest.json")],
        "historical_replay_candidates":[file_info(p) for p in (SUB/"11_archive_papers/volume_i/evidence/replay_receipt.json",
            SUB/"11_archive_papers/omega_recovery/final_stopping_verification_2026-11-15.json",
            SUB/"08_recorded_receipts/report_collision.json",SUB/"08_recorded_receipts/refined_reports.json",
            SUB/"08_recorded_receipts/faithful_transport.json",SUB/"08_recorded_receipts/lossy_transport.json")],
    }
    # Keep complete transitive lexical support only for named matches, avoiding unrelated archive libraries.
    declaration_index = {}
    for paper, all_decs in by_paper.items():
        names = set(n for r in rows if r["paper"]==paper for n in r["qualified_lean_source_matches"])
        needed = list(names)
        while needed:
            d = all_decs[needed.pop()]
            for ref in d["lexical_body_references_in_package"]+d["lexical_type_references_in_package"]:
                if ref not in names:
                    names.add(ref)
                    needed.append(ref)
        declaration_index[paper] = {n:all_decs[n] for n in sorted(names)}
    return {"claims.json":claims, "sources.json":index, "source_rows.json":rows, "declarations.json":declaration_index,
            "raw_dependencies.json":raw_graph(sub,canonical,registered), "finite_receipt.json":finite_replay(packages[7])}


def archive_in(checkout):
    return CURRENT_ARCHIVE if (checkout / CURRENT_ARCHIVE).is_dir() else RECORDED_ARCHIVE


def main():
    global ROOT, BASE
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="Compare results to the saved records without writing.")
    parser.add_argument("--compare-checkout",type=Path,help="Also compare all supplied package bytes in a second local checkout.")
    parser.add_argument("--source-checkout", type=Path, default=None,
                        help="Read all source inputs from the audited edition in this checkout.")
    parser.add_argument("--mode", choices=("workspace", "published", "current"), default="workspace",
                        help="published reconstructs the eight volumes at the pinned revision; current reports drift")
    parser.add_argument("--revision", default="HEAD", help="Revision audited by --mode current")
    args=parser.parse_args()
    repo = ROOT
    if args.mode == "current":
        if not args.check and args.source_checkout is None:
            import sys
            sys.path.insert(0, str(OUTPUT.parents[1] / "python"))
            from current_audit import current_report
            print(json.dumps(current_report(args.revision), indent=2))
            print(json.dumps({"edition_report_written": False, "sources_json": "unchanged"}))
            return
    if args.mode == "published":
        import io, tarfile, tempfile
        raw = subprocess.check_output(
            ["git", "-c", "core.autocrlf=false", "archive", "--format=tar", PIN,
             str(RECORDED_ARCHIVE), "dag/derivations/lggr", "dag/derivation_dag.json",
             "lean4/LGGR",
             "fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean",
             "fm/lean/WitnessedDifference/EvaluatorGluingDefect.lean",
             "fm/lean/Math/WitnessedDifference/PathSum.lean",
             "fm/lean/Studies/ZeroEquivalence.lean"], cwd=repo)
        hold = tempfile.TemporaryDirectory(prefix="lggr-published-")
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tar:
            tar.extractall(hold.name, filter="data")
        args.source_checkout = Path(hold.name)
        args.check = True
        args._hold = hold
    elif args.source_checkout is None:
        args.source_checkout = repo
    ROOT = args.source_checkout.resolve()
    BASE = archive_in(ROOT)
    out=run()
    files=[f for p in out["sources.json"]["packages"] for f in p["archive_files"]]
    if args.compare_checkout:
        comparison_archive = args.compare_checkout / archive_in(args.compare_checkout)
        for item in files:
            relative = Path(item["path"]).relative_to(BASE)
            require(digest((comparison_archive / relative).read_bytes())==item["sha256"], f"alternate checkout differs: {item['path']}")
        head = subprocess.check_output(["git","-C",str(args.compare_checkout),"rev-parse","HEAD"],text=True).strip()
        out["comparison_receipt.json"]={"audited_worktree_revision":PIN,"comparison_revision":head,"repository":"omega_codex",
            "relative_source_directory":BASE.as_posix(),"package_file_count":len(files),"matched_raw_sha256_count":len(files),
            "historical_archive_manifest_matches":sum(f["historical_hash_matches_disk"] is True for f in files),
            "bindings":"See sources.json packages[*].archive_files for every checked path and digest.",
            "scope":"Only the eight supplied paper directories were compared to the named checkout. The comparison does not transfer the identity of other files between these two commits."}
        print(f"alternate checkout: {len(files)} matching supplied package files")
    for name, result in out.items():
        data=(json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode()
        path=OUTPUT/name
        if args.check:
            require(path.read_bytes()==data, f"{name} differs from independently reconstructed content")
        else:
            path.write_bytes(data)
    print(json.dumps({"files":len(files),"registered_source_spans":len(out["source_rows.json"]),
        "numbered_rows":sum(r["unit"]=="CLAIM_LEDGER_ROW" for r in out["source_rows.json"]),
        "selected_investigation_claims":len(out["claims.json"]),"archive_dependencies":len(out["raw_dependencies.json"]["historical_edges_verbatim"]),
        "historical_cycles":len(out["raw_dependencies.json"]["historical_union_scc_cycles"]),"compilations_this_program":0}))


if __name__=="__main__":
    main()


"""Assemble the audited graph. Do not infer a proof dependency from a citation."""
import csv
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

from corpus import ROOT, OUT, digest, write
from editions import edition_path, BASE, NAMED, git, git_file, INPUTS

AREAS = ("protocol/claims", "protocol/theses", "applications/claims", "formal/claims", "lggr/claims", "encounters/claims")
DERIVATION = {"uses-definition","assumes","proved-from","specializes"}
STATUS = {"PROVED","CHECKED","ASSUMED","CONJECTURE","REFUTED","UNRESOLVED","INACCESSIBLE","REPORTED"}
KINDS = {"primitive","definition","assumption","theorem","finite check","empirical claim","interpretation","obligation"}
EDGES = DERIVATION | {"checked-by","interpreted-as","cited-by","contradicts","proposed-bridge"}
BANDS = ["Institutional coordination","Receiver competence","Transmission and fidelity","Records and readouts","Primitive distinctions and supplied objects"]

def read(p): return json.loads(p.read_text("utf-8-sig"))
def ident(prefix,value): return "IK-"+prefix+"-"+hashlib.sha256(value.encode()).hexdigest()[:14].upper()
def nid(claim): return claim.replace("-CLM-","-NODE-")
def relpath(p): return p.relative_to(ROOT).as_posix()
def title(s,n=80):
    s=re.sub(r"`|\*","",s).strip().rstrip(".")
    if len(s)<=n: return s
    return s[:n+1].rsplit(" ",1)[0]+"…"

# These obligations each name a falsifiable completion criterion.
GAPS=[
("ALIGN","Grounding a common reference","undefined terms",["0001","0201","0408","0409","0011"],"A shared codebook is chosen. Matching glyphs do not establish that two parties already align their occurrences.","Supply a calibration interaction and an anchor available on both sheets. Verify every mapped referent on held-out recodings.","Reverse one label while preserving every transmitted word; the protocol must detect or repair it."),
("FOUND","From witnessed relation to communicating roles","missing construction",["0203","0001","0201","0013"],"A carrier, two distinguished endpoints and an irreflexive relation supply a witnessed difference. They do not select participants, timing, questions, a readout or a channel.","Construct those maps on explicit terms and verify their interfaces, or supply a separation result for the proposed passage.","Compare two models with the same witnessed relation and respectively constant and separating ports."),
("HUMAN","Transfer to human reflective activity","missing evidence",["0012","0405","0406","0411","0416"],"The receiver in the finite teaching test follows a specified update rule. Human comprehension, language dependence and lived activity have separate evidential requirements.","Predeclare a task and scoring rule, compare matched learners, remove the source, vary an external support, and test novel applications plus onward teaching.","Blind-score counterbalanced recodings and retain abstentions. A copying-only condition controls for memorization."),
("LIVE","From an oracle protocol to institutional correction","scope mismatch",["0014","0412","0413","0415","0416"],"A legal simulation or a jointly available tuple gives no operational record that an actual institution could retrieve, align, verify and act on it.","Name the receiving office and mandate; observe delivery, independently replay a warrant, and demonstrate a permitted revision on held-out cases.","Remove read access, decoder alignment and write authority separately and record each terminal action."),
("BENCH","From higher benchmark scores to external warrant","scope mismatch",["0214","0215","0216","0223","0413"],"Passing the displayed benchmark or generating proposals faster leaves the separating power of the external task open.","For all admissible reports prove benchmark pair coverage and anchor warrant, or for an empirical target run a predeclared comparison with held-out measurements.","Two same-score cases with opposing external labels test whether the qualification survives the headline."),
("FUTURE","Exhaustion of future questions","undefined terms",["0204","0207","0209","0006","0417"],"A declared finite family can be complete for its scope. Exhaustion of unformulated future questions requires a separate domain.","Specify a larger admissible family and prove closure under its transformations, or exhibit a new question splitting an old fibre.","Add one independent coordinate to a previously complete finite table."),
("BELL","From a communication collision to a Bell claim","scope mismatch",["0217","0218","0226","0404"],"A split report fibre alone supplies no measurement cover, compatible marginals or positive-extension problem.","Give the actual cover and positive normalized behavior, then prove extension or an obstruction on those terms.","A constant report and a hidden classical bit are a collision on a single globally assignable table."),
("SPEED","From fast proposals to affordable verification","missing evidence",["0216","0413","0401"],"The charged communication resources and verifier can stay fixed despite more proposal attempts.","At matched oracle/receiver resources demonstrate an increase in correctly checked novel answers, or prove a bound for the changed resource.","Duplicate each proposal while fixing every accessible transcript and checking slot."),
]

SHORT={
"0001":"Least supplementary message","0002":"Three symbols force two bits","0003":"Recovering within a tolerance","0004":"Two cases, one silent port","0005":"What an interface can attribute","0006":"Incomparable report partitions",
"0010":"Every competent actor must receive a message","0011":"Copying suffices for novel application","0012":"Activity beyond the performance test","0013":"Evidence for attribution","0014":"Two participants, one joint action",
"0201":"From coloring to an actual decoder","0202":"Lookup on a listed carrier","0203":"Witnessed irreflexive difference","0204":"Exact report descent","0206":"Tight full-record side bound","0227":"Conflict coloring of retained records","0214":"When a benchmark warrants transfer",
"0305":"Four labels teach an affine rule onward","0312":"What every member can answer","0501":"Optimal scores for ten members","0502":"Charging each participant separately","0503":"What one teacher can deliver","0504":"Which lessons transfer onward","0505":"What paid feedback saves",
"0405":"Experience and accessible reports","0416":"The proposed council advantage","0126":"An arbitrary pair gives the full fibre width","0132":"A global collision alone forces a negative defect"}

def band(c):
    n=int(c["claim_id"][-4:])
    if 501<=n<=503:return 0
    if n==504:return 1
    if n==505:return 2
    if n==203: return 4
    if n in (14,210,211,214,215,217,218,223,225,412,413,415,416):return 0
    if n in (10,11,12,13,216,405,406,409,411):return 1
    if 300<=n<400:
        words=(c.get("paper","")+" "+c.get("formal_statement","")).lower()
        if any(w in words for w in ("member","council","institution","authority","topolog","newcomer")):return 0
        if any(w in words for w in ("teaching","learner","reflect","competence")):return 1
        return 2
    if 100<=n<200:return 3 if n<123 else 2
    return 2 if n in (1,2,3,4,201,206,207,221,403,410) else 3

def scc(ids, edges):
    # Kosaraju on the full raw graph. Iterative DFS keeps large components safe.
    adj={i:[] for i in ids};back={i:[] for i in ids}
    for a,b in edges: adj[a].append(b);back[b].append(a)
    seen=set();order=[]
    for start in sorted(adj):
        if start in seen:continue
        seen.add(start); stack=[(start,iter(adj[start]))]
        while stack:
            v,remaining=stack[-1]
            nxt=next(remaining,None)
            if nxt is None:order.append(v);stack.pop()
            elif nxt not in seen:seen.add(nxt);stack.append((nxt,iter(adj[nxt])))
    seen.clear();blocks=[]
    for start in reversed(order):
        if start in seen:continue
        seen.add(start);stack=[start];block=[]
        while stack:
            v=stack.pop();block.append(v)
            for nxt in back[v]:
                if nxt not in seen:seen.add(nxt);stack.append(nxt)
        blocks.append(sorted(block))
    return blocks

def make():
    sources={}; claims=[]
    for area in (*AREAS, 'adversary/claims'):
        file=OUT/"audit"/(area+".json")
        if area=='adversary/claims' and not file.is_file():continue
        for c in read(file):
            c=dict(c); c["audit_record"]=relpath(file); c["new_graph_node_id"]=nid(c["claim_id"])
            c.setdefault("dependency_edge_ids",[]);c.setdefault("gap_ids",[]);c.setdefault("counterexample_ids",[])
            c.setdefault("receipt_ids",[]);c.setdefault("participant_counts",[])
            c.setdefault("proof_method",c["evidence_kind"]);c.setdefault("gap_notes",[])
            c["mapping_note"]=c.get("mapping_note") or c.get("mapping_rationale") or ("See the identified edition and source entry. An empty ID list means no exact registration was established for this proposition.")
            c["unmapped_claim_id"]=None if not c["existing_claim_ids"] else False
            c["unmapped_dag_id"]=None if not c["existing_dag_ids"] else False
            claims.append(c)
    claims.sort(key=lambda c:c["claim_id"]); lookup={c["claim_id"]:c for c in claims}
    canonical=read(ROOT/"dag/derivation_dag.json");old={n["id"]:n for n in canonical["nodes"]}
    nodes={};edges={};terms={};obligations={};receipts={}
    def node(id,kind,label,band,status,**data):
        if id not in nodes:nodes[id]=dict(id=id,kind=kind,title=label,band=band,status=status,**data)
        return id
    def edge(a,b,kind,reason,supported=None):
        if a not in nodes or b not in nodes or kind not in EDGES:raise ValueError((a,b,kind))
        e=ident("EDGE",a+"|"+kind+"|"+b)
        edges.setdefault(e,dict(id=e,**{"from":a,"to":b},kind=kind,explanation=reason,
                                proof_path=(kind in DERIVATION if supported is None else supported)))
        return e
    def witness(key,files,summary):
        paths=[relpath(p) for p in files if p.is_file()]
        if not paths: raise ValueError("Missing evidence for "+key)
        receipts[key]=dict(id=key,files=paths,scope=summary)
        return node(key,"finite check",summary,4,"RECORD",files=paths)
    witness("IK-RCT-READ",[OUT/"audit/applications/claims.json",OUT/"audit/applications/inventory.json",OUT/"receipts/application_sources.json"],"Manuscript passages, proof spans and historical declaration receipts")
    witness("IK-RCT-WRITTEN",[OUT/"audit/protocol/Bound.md",OUT/"audit/protocol/Attribution.md"],"Written constructions and qualification of the five theses")
    witness("IK-RCT-BOUND",[OUT/"receipts/bound.json"],"Independent Rust search on 256 finite relations")
    witness("IK-RCT-GROUP",[OUT/"receipts/encounters.json"],"Deterministic encounter transcripts and matched networks")
    witness("IK-RCT-CONTACTS",[OUT/"receipts/collective.json"],"Two contacts on all four inputs")
    if (OUT/'receipts/adversary.json').is_file():witness('IK-RCT-ADVERSARY',[OUT/'receipts/adversary.json'],'Independent network caps, coding, teaching and witness checks')
    witness("IK-RCT-LGGR",[OUT/"audit/lggr/finite_receipt.json",OUT/"audit/lggr/source_rows.json"],"LGGR source index and finite checks")
    for i,files in enumerate(sorted((OUT/"receipts").glob("formal*.json")),1):
        data=read(files);key=data.get("receipt_id") or data.get("id") or f"IK-RCT-FORMAL-{i:02d}"
        description=data.get('scope') or data.get('state') or 'Formal verification and source custody'
        witness(key,[files],description if isinstance(description,str) else 'Source-bound historical theorem and edition comparison')
    # A receipt ID from the encounter/corpus worker can point to a specific section of a file.
    for c in claims:
        n=int(c["claim_id"][-4:]); b=band(c); id=c["new_graph_node_id"]
        if n<100:extra=["IK-RCT-WRITTEN"]+(["IK-RCT-BOUND"] if n in [1,2,3,4] else ["IK-RCT-GROUP"] if n in [10,11,12,13] else ["IK-RCT-CONTACTS"] if n==14 else [])
        elif n<200:extra=["IK-RCT-LGGR"]
        elif n<300:extra=[]
        elif n<400:extra=["IK-RCT-GROUP"]
        elif n<500:extra=["IK-RCT-READ"]
        else:extra=['IK-RCT-ADVERSARY']
        c["receipt_ids"]=list(dict.fromkeys(c["receipt_ids"]+extra))
        for key in c["receipt_ids"]:
            if key not in receipts:
                if 100<=n<200:p=OUT/"audit/lggr/finite_receipt.json"
                elif 300<=n<400:p=OUT/"receipts/encounters.json"
                elif 500<=n<600:p=OUT/'receipts/adversary.json'
                else:raise ValueError(("unrecognized receipt",key,c["claim_id"]))
                witness(key,[p],key+" in "+p.name)
        st=c["status"];kind=(("empirical claim" if (st=="CONJECTURE" or n in (413,416)) else "interpretation") if st in ("UNRESOLVED","CONJECTURE","INACCESSIBLE","ASSUMED","REPORTED") else "finite check" if st in ("CHECKED","REFUTED") else "theorem")
        if st=='ASSUMED':kind='assumption'
        node(id,kind,SHORT.get(c["claim_id"][-4:],title(c.get("short_title") or c.get("title") or c["formal_statement"])),b,st,claim_id=c["claim_id"])
    for c in claims:
        id=c["new_graph_node_id"];b=band(c);n=int(c["claim_id"][-4:]); c["term_ids"]=[]
        def link(a,kind,why,supported=None):
            e=edge(a,id,kind,why,supported);c["dependency_edge_ids"].append(e)
        for t in c["required_terms"]:
            label=t if isinstance(t,str) else t.get("text") or t.get("label") or str(t)
            t_id=ident("TERM",label); state="owed" if re.search(r'\bowed\b',label,re.I) else "chosen"
            terms.setdefault(t_id,dict(term_id=t_id,term=label,standing=state,holds_on=[]))["holds_on"].append(c["claim_id"])
            node(t_id,"assumption",label,4,"OWED" if state=="owed" else "CHOSEN")
            c["term_ids"].append(t_id);link(t_id,"assumes","The stated result is conditional on this supplied term.",state!="owed")
        for k in c["proof_dependencies"]:
            target=nid(k);link(target,"proved-from","The supplied proof uses this scoped result.")
        for m in c["lean_declarations"]:
            path=m["path"];name=m["name"];fid=ident("DECL",path+"#"+name)
            node(fid,"theorem",name,3,"DECLARATION",source=dict(path=path,line=m.get("line")),declaration=name)
            typ=c.get("declaration_relation","proved-from")
            if typ not in EDGES:typ="cited-by"
            if c["status"]!="PROVED":typ="cited-by"
            link(fid,typ,"Declaration in the named edition; see the audited proposition, proof method and scope.",typ=="proved-from")
        for x in c["existing_dag_ids"]+list(c.get("canonical_package_custody",[]) if isinstance(c.get("canonical_package_custody"),list) else ([c["canonical_package_custody"]] if c.get("canonical_package_custody") else [])):
            if x not in old:
                # Historical per-paper IDs live in a different graph and are never canonical Omega nodes.
                if x.startswith(("DER-","OWE-")):raise ValueError(("unknown canonical ID",x))
                continue
            ref=old[x];eid="IK-DAG-"+x;node(eid,"definition",ref["title"],3,"REGISTRY",existing_dag_id=x,source={"path":"dag/derivation_dag.json"})
            link(eid,"cited-by","Registry or package custody. The proof is identified separately.",False)
        for x in c["existing_claim_ids"]:
            package=c.get("paper",""); eid=ident("LEDGER",package+"|"+x)
            node(eid,"definition",x,3,"SOURCE ID",source=c["source_locations"][0],existing_claim_id=x)
            link(eid,"cited-by","Edition-specific ledger cross-reference; an identifier carries no proof.",False)
        for r in c["receipt_ids"]:link(r,"checked-by",receipts[r]["scope"],False)
        for loc in c["source_locations"]:
            p=loc["path"];sources[p]=None
    for code,name,typ,related,missing,discharge,wit in GAPS:
        ids=["IK-CLM-"+v for v in related if "IK-CLM-"+v in lookup]
        oid="IK-OBL-"+code
        node(oid,"obligation",name,0,"OPEN");obligations[oid]=dict(id=oid,category=typ,missing=missing,dependent_claim_ids=ids,completion_criterion=discharge,proposed_test=wit)
        for k in ids:
            c=lookup[k];c["gap_ids"].append(oid)
            c["dependency_edge_ids"].append(edge(oid,nid(k),"proposed-bridge","Boundary of an extension; the conditional local result keeps its stated standing.",False))
    for c in claims:
        if c["status"] in ("CONJECTURE","UNRESOLVED","INACCESSIBLE","REPORTED","REFUTED") and not c["gap_ids"]:
            oid="IK-OBL-"+c["claim_id"][-4:]; notes=c.get("gap_notes") or c["scope_limits"]
            miss=" ".join(v if isinstance(v,str) else str(v) for v in notes)
            typ={"REFUTED":"false claim","INACCESSIBLE":"inaccessible evidence","REPORTED":"missing evidence"}.get(c["status"],"scope mismatch")
            criterion=("Restrict the statement to exclude the exhibited counterexample and prove that amended version." if c["status"]=="REFUTED" else "Provide source-bound evidence for the exact proposition, including the terms named in this record.")
            ob=dict(id=oid,category=typ,missing=miss,dependent_claim_ids=[c["claim_id"]],completion_criterion=criterion,proposed_test=c["formal_statement"]+" Test the boundary named in the source and the cited investigation record.")
            obligations[oid]=ob;node(oid,"obligation",title(miss or c["formal_statement"]),band(c),"OPEN")
            c["gap_ids"].append(oid);c["dependency_edge_ids"].append(edge(oid,c["new_graph_node_id"],"proposed-bridge",criterion,False))
    # Explicit objects referred to in actual proof bodies. A witnessed relation is a separate start.
    objects=[
      ("CASES","Listed local cases and equality","definition","fm/lean/RetentionAndRefusal.lean","IK-CLM-0202"),
      ("DIFFERENCE","A relation with two witnessed endpoints","primitive","fm/lean/PrimitiveDifference.lean","IK-CLM-0203"),
      ("CONFLICT","Conflict between retained symbols","definition","fm/lean/Math/WitnessedDifference/SequentialRetention.lean","IK-CLM-0227"),
      ("PROFILE","Specified family of readouts","definition","fm/lean/Math/InformationTheory/SideRecordMinimum.lean","IK-CLM-0207"),
    ]
    for key,lab,kind,p,cl in objects:
        a=node("IK-OBJ-"+key,kind,lab,4,"SUPPLIED",source={"path":p})
        c=lookup[cl];c["dependency_edge_ids"].append(edge(a,nid(cl),"uses-definition","Definition occurs in the named proof or its stated interface."))
    # Terms forced by proved counting arguments are conclusions with their sources visible.
    term="IK-TERM-REQUIRED-COLORS";terms[term]=dict(term_id=term,term="Every confusable pair with different profiles receives different message labels.",standing="forced",holds_on=["IK-CLM-0002"],forced_by="IK-CLM-0201")
    node(term,"definition",terms[term]["term"],2,"FORCED")
    edge(nid("IK-CLM-0201"),term,"proved-from","The decoder implies proper coloring.")
    c=lookup["IK-CLM-0002"];c["term_ids"].append(term);c["dependency_edge_ids"].append(edge(term,c["new_graph_node_id"],"uses-definition","Apply the required separations to all three edges."))
    for key,targets in [("SILENT",["0010"]),("COPY",["0011"]),("TRIANGLE",["0002"]),("LOOP",["0004"]),("PAIR",["0126"]),("LOCAL-PASSES",["0132"])]:
        for k in targets:
            c=lookup.get("IK-CLM-"+k)
            if not c:continue
            cid="IK-CEX-"+key; node(cid,"finite check",key.lower().replace("-"," ")+" witness",band(c),"WITNESS",receipt_ids=c["receipt_ids"])
            if cid not in c["counterexample_ids"]:c["counterexample_ids"].append(cid)
            c["dependency_edge_ids"].append(edge(cid,c["new_graph_node_id"],"contradicts" if c["status"]=="REFUTED" else "checked-by","Counterexample to the source wording or attaining example for the stated bound.",False))
    # Keep the induced raw registry edges, including mutual references. Do not infer proof from them.
    for c in claims:
        locations = c['source_locations']
        for x in c['existing_dag_ids']:
            if x not in old: continue
            registry='IK-DAG-'+x
            artifact=old[x].get('artifacts',{})
            artifact_text=json.dumps(artifact,ensure_ascii=False)
            for d in c['lean_declarations']:
                if d['path'] in artifact_text and d['name'].rsplit('.',1)[-1] in artifact_text:
                    edge(ident('DECL',d['path']+'#'+d['name']),registry,'cited-by','Exact theorem name and source path listed in this registry entry.',False)
            for old_claim in c['existing_claim_ids']:
                entry=ident('LEDGER',c['paper']+'|'+old_claim)
                edge(entry,registry,'cited-by','Scoped audit crosswalk in '+c['claim_id']+'. Source and registry may have different editions or proof representations.',False)
    # The kernel environment, not the import list, supplies these direct proof-body uses.
    canonical_receipt=read(OUT/'receipts/formal_canonical.json')['declarations']
    declaration_nodes={(n.get('source',{}).get('path'),n.get('declaration')):n for n in list(nodes.values()) if n.get('declaration')}
    for (path,name),owner in declaration_nodes.items():
        if not path.startswith('lean4/') or name not in canonical_receipt:continue
        record=canonical_receipt[name]; owner['axioms']=record['axioms'];owner['direct_body_constants']=record['direct_body_constants'];owner['direct_type_constants']=record['direct_type_constants']
        lines=(ROOT/edition_path(path)).read_text('utf-8-sig').splitlines();ns=name.rsplit('.',1)[0]
        for used in sorted(set(record['direct_body_constants'] + record['direct_type_constants'])):
            if used==name:continue
            earlier=declaration_nodes.get((path,used))
            if earlier:
                edge(earlier['id'],owner['id'],'proved-from' if used in record['direct_body_constants'] else 'uses-definition','Named constant in the kernel proof-body or type dependency record.');continue
            if used.rsplit('.',1)[0]!=ns:continue
            pattern=r'^\s*(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|structure|inductive|theorem|lemma)\s+'+re.escape(used.split('.')[-1])+r'\b'
            hits=[(i,m.group(1)) for i,t in enumerate(lines,1) if (m:=re.search(pattern,t))]
            if len(hits)==1:
                line,declkind=hits[0];shape='theorem' if declkind in ('lemma','theorem') else 'definition'
                obj=node(ident('OBJ',path+'#'+used),shape,used,4,'SOURCE',source={'path':path,'line':line},declaration=used)
                edge(obj,owner['id'],'proved-from' if shape=='theorem' and used in record['direct_body_constants'] else 'uses-definition','Declared constant in the kernel type or proof body; the complete constant lists are in the formal receipt.')
    for q in ['0301','0303','0306','0309','0315','0316']:
        if 'IK-CLM-'+q in lookup:
            c=lookup['IK-CLM-'+q];c['dependency_edge_ids'].append(edge(nid('IK-CLM-0202'),c['new_graph_node_id'],'specializes','The executable groups rows by the complete accessible report and checks constancy of the declared target. The encounter table supplies the other terms.'))
    c=lookup['IK-CLM-0014'];c['dependency_edge_ids'].append(edge(nid('IK-CLM-0005'),c['new_graph_node_id'],'specializes','For each private contact input 1, two compatible cases require opposite institutional decisions. The contact circuit supplies the joint output.'))
    if 'IK-CLM-0501' in lookup:
        c=lookup['IK-CLM-0501'];c['dependency_edge_ids'].append(edge(nid('IK-CLM-0202'),c['new_graph_node_id'],'specializes','The ten-member upper bound scores exactly the tasks constant on each retained-state cell, then applies the stated delivery and memory constraints.'))
    # Separate the temporal reuse of a computed value from a logical dependency.
    for k,word in [('0305','Newcomer receives novel labels computed by the first learner'),('0307','Later comparison reads the earlier written alternative')]:
        c=lookup.get('IK-CLM-'+k)
        if c:
            event=node('IK-EVENT-'+k,'definition',word,1,'LOCAL STEP',source=c['source_locations'][0]);edge(c['new_graph_node_id'],event,'interpreted-as','A later local protocol step reuses an earlier output. This arrow confers no foundational support.',False)
    for e in canonical["edges"]:
        a="IK-DAG-"+e["from"];b="IK-DAG-"+e["to"]
        if a in nodes and b in nodes:edge(a,b,"cited-by","Registry relation "+e["kind"]+". "+e.get("note",""),False)
    for c in claims:c["dependency_edge_ids"]=sorted(set(c["dependency_edge_ids"]))
    components=scc(nodes,[(v["from"],v["to"]) for v in edges.values()])
    raw_cycles=[dict(members=g,internal_edges=[e["id"] for e in edges.values() if e["from"] in g and e["to"] in g]) for g in components if len(g)>1 or any(e["from"]==e["to"]==g[0] for e in edges.values())]
    return dict(schema_version="1.0",source_revision=BASE,secondary_revision=NAMED,bands=BANDS,
                nodes=list(nodes.values()),edges=list(edges.values()),claims=claims,terms=list(terms.values()),
                obligations=list(obligations.values()),receipts=list(receipts.values()),raw_cycles=raw_cycles,
                historical_registry="audit/lggr/raw_dependencies.json",
                archive_inventory=read(OUT/'audit/lggr/source_rows.json'))

def export(g):
    write(OUT/"knowledge_graph.json",g);write(OUT/"claims.yaml",g["claims"]);write(OUT/"obligations.yaml",g["obligations"]);write(OUT/"terms_ledger.yaml",g["terms"])
    fields=("claim_id","paper","source_statement","formal_statement","existing_claim_ids","existing_dag_ids","canonical_package_custody","new_graph_node_id","lean_declarations","status","claimed_source_status","evidence_kind","verification_state","receipt_ids","gap_ids")
    with (OUT/"claim_map.csv").open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
        for c in g["claims"]:
            row={k:c.get(k) for k in fields}
            for k,val in list(row.items()):
                if isinstance(val,(list,dict)):row[k]=json.dumps(val,ensure_ascii=False)
            w.writerow(row)
if __name__=="__main__":export(make())


"""Replay the separate, dependency-free Rust cross-check with a disposable binary."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from replay_receipts import execution_context, record_replay

OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[3]

def run():
    source = OUT / 'rust/conflict_check.rs'
    with TemporaryDirectory() as temporary:
        binary = Path(temporary) / ('conflicts.exe' if os.name == 'nt' else 'conflicts')
        subprocess.run(['rustc', '--edition=2021', str(source), '-o', str(binary)], check=True)
        result = json.loads(subprocess.check_output([str(binary)], text=True))
    expected = dict(relations=256, decoder_coloring_comparisons=768, triangle_alphabet=3,
                    full_view_alphabet=2, radius_one_binary_triple_centres=2)
    if result != expected:
        raise ValueError(result)
    return dict(command='rustc --edition=2021 rust/conflict_check.rs -o <temp>/conflicts; <temp>/conflicts',
                scope='Every subset of the 2 x 2 x 2 ternary relation; alphabets of size 1, 2, 3. Explicit triangle and all binary length-three radius-one codebooks.',
                **execution_context([Path(__file__), source]),
                toolchain=subprocess.check_output(['rustc', '-V'], text=True).strip(),
                source=source.relative_to(ROOT).as_posix(),
                sha256=hashlib.sha256(source.read_bytes()).hexdigest(), exit_code=0, result=result)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    receipt = OUT / 'receipts/bound.json'
    actual = run()
    if args.record:
        record_replay({"bound.json": actual})
    else:
        old = json.loads(receipt.read_text('utf-8'))
        for key in ('scope', 'sha256', 'result', 'exit_code'):
            if old[key] != actual[key]:
                raise ValueError(key)
    print(json.dumps(actual['result']))


"""Select audit passages by literal text and bind them to their actual editions."""
from pathlib import Path
import hashlib
import json
import re

OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[3]
ARCHIVE = ROOT / "atlas/papers/004_cognitive_warfare_and_limits_of_knowing"
APP = OUT / "audit/applications"
BOUND = OUT / "audit/protocol/Bound.md"

def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def path(p):
    return p.relative_to(ROOT).as_posix()

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def primary(i):
    folder = next(ARCHIVE.glob(f"{i*10:03d}_*"))
    choices = [*folder.glob("*monograph.md"), *folder.glob("036*.md"), *(p for p in folder.iterdir() if p.name.casefold()=='readme.md')]
    return next(p for p in choices if p.is_file())

def passage(file, words):
    lines=file.read_text("utf-8-sig").splitlines()
    hits=[i for i,t in enumerate(lines,1) if words in t]
    if len(hits)!=1: raise ValueError((file,words,hits))
    return dict(path=path(file),line=hits[0])

def decl(file, name):
    full = file.read_text("utf-8-sig").splitlines()
    found=[i for i,s in enumerate(full,1) if re.search(r'^\s*(?:noncomputable )?(?:theorem|lemma|def|structure|inductive)\s+'+re.escape(name.split('.')[-1])+r'\b',s)]
    if len(found)!=1: raise ValueError((file,name,found))
    return dict(name=name,path=path(file),line=found[0])

def new(num, paper, file, words, proposition, ids, dag, terms, standing, evidence, limits, ds=(), deps=(), gaps=(), **kw):
    # Unnumbered source excerpts and newly derived statements have no inherited ledger ID.
    item=dict(claim_id=f"IK-CLM-{num:04d}",paper=paper,source_locations=[passage(file,words)],
              source_statement=words,formal_statement=proposition,existing_claim_ids=ids.split(),
              existing_dag_ids=dag.split(),formal_objects=terms.split("|"),lean_declarations=list(ds),
              required_terms=terms.split("|"),status=standing,claimed_source_status=evidence,
              audited_standing=standing.lower()+" under the stated scope",evidence_kind=evidence,
              verification_state="source and proof inspected" if ds else "source inspected",
              scope_limits=[limits],gap_notes=list(gaps),proof_dependencies=list(deps))
    # Retain complete multi-line source passages where the manuscript wraps a sentence.
    if num in (406, 407, 411, 412):
        lines=file.read_text('utf-8-sig').splitlines()
        at=item['source_locations'][0]['line']-1
        if num==406: item['source_statement']='\n'.join(lines[at:at+3])
        elif num==407:
            item['source_statement']='Exactly when two fine states with the same\n   coarse presentation have different coarse futures.'
            item['source_locations'][0]['line']=at
        elif num==411: item['source_statement']=lines[at].split('** ')[-1]
        else: item['source_statement']=lines[at]
    if num==1:
        item['existing_dag_ids']=['DER-11010','DER-11']
        item['mapping_note']='Existing ingredients in the working edition. The explicit prior-first protocol and comparison are unregistered. DER-16107 is a separate later-edition reference in receipts/editions.json.'
    item.update(kw)
    return item

def main():
    a=[]
    def app(i,words,p,ids,dag,t,st,ev,lim,decls=(),file=None,gaps=(),**kw):
        f=primary(i); a.append(new(400+i,f"CW {i-1:03d}",file or f,words,p,ids,dag,t,st,ev,lim,decls,gaps=gaps,**kw))
    m=lambda i, rel, name: decl(primary(i).parent/rel,name)
    c=lambda mod,name: decl(ROOT/f"lean4/CognitiveWarfare/{mod}.lean",f"{mod}.{name}")
    app(1,"N reports allow at most N−1 report-grounded strict transitions.","For N ≥ 1 attained report states, a transitive irreflexive dominance invariant under identical reports admits at most N−1 consecutive strict transitions.","","","Finite report image|Report-grounded dominance in both arguments|Strict trajectory","PROVED","archived Lean proof","A faster proposal clock, better search on fixed evidence, or an expanding repertoire is outside the fixed-image bound.",[m(1,"lean4/RelationalRsiNoGo.lean","OmegaRelationalRsi.rsi_impossible")])
    app(2,"Every fixed identifying panel needs all three queries.","For the displayed four cases and three binary probes an adaptive tree identifies in worst-case depth two; any sufficient fixed panel contains all three.","","DER-152 DER-10608","Four-case test table|All three probes permitted|Path versus fixed-union cost","PROVED","manuscript and canonical fixture","Depth counts observations. Timely physical correction requires a duration and availability model.",[decl(ROOT/"fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean","CognitiveWarfare.ObserverCompletion.four_world_tree_cost_two"),decl(ROOT/"fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean","CognitiveWarfare.ObserverCompletion.four_world_panel_requires_all_three")])
    app(3,"For sufficiency, enumerate the profiles separately within each fiber and encode their indices.","For a nonempty finite domain, unrestricted sender, fixed receiver summary and shared per-fibre table, the minimum alphabet is the maximum number of distinct target profiles in any occupied summary fibre.","IK-04 IK-05","DER-209","Full-data encoder|Fixed width|Shared per-fibre codebook","PROVED","written counting proof and later canonical Lean theorem","The archived edition says prose proof for IK-05. A sender denied the receiver's context faces a different problem.",[decl(ROOT/"fm/lean/Math/InformationTheory/SideRecordMinimum.lean","SideRecordMinimum.side_bits_iff")])
    app(4,"Positive local extension iff finite stochastic locality or a probability-integral local model","For finite settings and outcomes and the manuscript's setting-independent positive model, stochastic locality is equivalent to a joint positive extension. The graph uses its finite direction pair.","BELL-01","","Finite settings and outcomes|Positive normalized responses|Setting-independent mixing law","PROVED","archived Lean proof","The included declaration is the finite equivalence. Ordinary message collisions supply no Bell scenario, measures, or marginal constraints.",[m(4,"lean4/Bell/Extension.lean","Bell.positive_extension_iff_local")],file=primary(4).parent/"claim_ledger.json")
    app(5,"Consciousness puzzles may partly concern presentation and reconstruction limits","The manuscript proposes that some puzzles about experience arise from limits on accessible representations. No operational criterion connecting the representation to experience is supplied.","GIK-07","","Specified attribution interface|Independent link to experience owed","CONJECTURE","source working hypothesis","Two indistinguishable reports can carry different meanings. A theorem about reports does not decide who experiences.",gaps=["A criterion relating the specified reports to the experiential property is missing."])
    app(6,"The proposed tools should help an actor or institution preserve correct, usable","For specified users and tasks, the proposed support would improve preservation and later use of corrective evidence relative to a matched baseline.","","","Predeclared task|Matched receiver and access budgets|Held-out correction attempts","CONJECTURE","engineering proposal","The lexical catalogue audit establishes inventory facts. It does not measure performance.",gaps=["Matched recipient outcomes on held-out cases are missing."])
    app(7,"That collision is a","For the stated coarse dynamics, two fine states with equal coarse presentation and different coarse futures rule out any deterministic coarse update commuting on both. The rule-30 pair is an instance.","ACT-03","DER-10522","Fine transition and coarse readout|Single coarse update","PROVED","elementary descent proof and finite examples","The canonical rule-30 declaration supplies the finite instance; generality follows by substituting into the hypothesized commuting equation.",[c("Papers004to008","rule30_futures")],declaration_relation="specializes")
    app(8,"Exactly when ker(Q_A) ⊆ ker(Q_B).","A decoder translating A reports to B reports on attained cases exists precisely under kernel inclusion. Total extension and construction have extra terms.","","", "Aligned cases|Two supplied presentations|Inhabited output for classical total decoder","PROVED","archived Lean proof","Kernel inclusion uses occurrence alignment. An individual sheet need not reveal the other carrier.",[m(8,"lean/ObserverBridge.lean","ObserverBridge.kerLE_of_translates"),m(8,"lean/ObserverBridge.lean","ObserverBridge.translates_of_kerLE_classical")])
    app(9,"two admissible carriers (`KFalse`, `KTrue`) interpret the same inscription differently.","On the unit inscription type with the two specified Boolean carriers no total carrier-independent interpretation agrees with both.","","DER-10524","Two Boolean reading conventions|Shared raw inscription","PROVED","archived Lean proof","A conventional decoder repairs interpretive fidelity. The toy contradiction does not prove a universal first-contact sequence.",[m(9,"lean/WTFATA.lean","WTFATA.no_carrier_independent_interpretation"),c("Papers004to008","no_shared_reading")])
    app(10,"no post-processing of $r$ alone can establish $q$.","A split pair for a deterministic report remains split after every deterministic post-composition. An adequate decoder cannot factor through that composite.","","DER-10525","Equal total inputs|Conflicting task answers|Postprocessing uses only the report","PROVED","canonical Lean proof","A new probe or accessible prior changes the total input; additional computation can make implicit content usable.",[c("Papers009to014","postprocess_cannot_create_decoder")])
    app(11,"Answer-locked rehearsal achieves","For the listed two examples, repeating the rehearsed output misses the switched target. A learner must be tested on a distinct task to support the defined transfer claim.","","DER-10527","Specified rehearsed and transfer cases|Fixed scoring rule","PROVED","archived Lean fixture","The represented answers and task keys are fixed cases. General human pedagogical benefit requires a study.",[m(11,"lean/SituatedInquiry.lean","SituatedInquiry.rehearsal_succeeds_locally_fails_transfer"),c("Papers009to014","rehearsal_misses_transfer")])
    app(12,"Zero-disagreement false consensus","Three copies of one readout retain its equality kernel. The archive's specified committee fixture permits unanimous error; an independent separating probe can reveal it.","","DER-10528","Copied report|Declared external target|Legal access to an independent probe","PROVED","canonical Lean fixture and source example","The constructions provide possible mechanisms. An effect across actual institutions would require matched observations.",[c("Papers009to014","three_copies_agree_and_miss"),c("Papers009to014","shared_ancestry_same_kernel")])
    app(13,"The draft records no such benchmark result.","A claim of faster justified correction on unobserved families requires a defined workload, a competing method and measured time, budget and held-out success. The draft proposes this comparison.","","","Goal and admissible actions|Matched budget|Held-out trials","UNRESOLVED","explicit manuscript obligation","Nonempty intersection of permissible actions can settle an action in the finite model. Its existence supplies no runtime advantage.",gaps=["No controlled comparison establishes the proposed performance advantage."])
    app(14,"Case B is recovered when the claim string is unchanged, salience is unchanged, and the mask changes.","For the two specified assertion packets, a fixed string can accompany distinct admissible masks; in the complementary comparison only salience changes.","","DER-10529","Specified packets and context masks|Public rule interpreting observations","PROVED","archive theorem and canonical fixture","Mask equality refers to a declared cover. Identical words alone carry no context-equality guarantee.",[c("Papers009to014","masks_differ_only_at_world_one")])
    app(15,"A finding also needs a governing standard and admissible evidence.","In the supplied packet model, one can construct a report which fails the finding gate and a finding without authorization; authorization requires a scoped mandate.","SRC-e2197507111a929d","DER-10530","Typed packet|Applicable standard and evidence|Scoped mandate","PROVED","canonical Lean fixture","Codeline gates model an institutional policy. A report of hostility warrants attribution of that report on its terms.",[c("Papers009to014","reported_does_not_entail_finding"),c("Papers009to014","finding_does_not_entail_authorization")])
    # Additional source ceilings carry their original identifiers.
    ik=primary(3).parent/"institutions_that_can_know_claim_ledger.md"
    a.append(new(416,"CW 002",ik,"Proposed council protocol improves recovery and coordination","An actual four-role council improves held-out recovery and appropriately authorized coordination over matched alternatives.","IK-13","","Four roles|Matched budgets|Held-out outcomes","CONJECTURE","source empirical hypothesis","The example packet provides a proposed procedure.",gaps=["Human or live-institution transfer remains unmeasured."]))
    a.append(new(417,"CW 002",ik,"Question-profile preservation (section 3.2.1)","For supplied maps and an indexed family, decoding the complete profile on the image is equivalent to fibre constancy of every component.","IK-02 IK-03","DER-10601","Supplied questions and reports|Attained inputs|Fixed answer meanings","PROVED","archived Lean proof","Existence of the classical image decoder does not imply a participant can compute or interpret it.",[m(3,"lean4/Core.lean","InstitutionalReasoning.profile_recoverable_iff")]))
    write(APP/"claims.json",a)
    inventory=[]
    for i in range(1,16):
        p=primary(i); dr=p.parent
        ledger=list(dr.glob("*claim_ledger.md"))+list(dr.glob("claim_ledger.json"))
        if not ledger: ledger=sorted(q for q in dr.iterdir() if q.is_file() and q.name.casefold() in ('readme.md','contextual_prediction_math_spine.json'))
        inventory.append(dict(paper=f"CW {i-1:03d}",main=path(p),sha256=digest(p),edition=next((s for s in p.read_text("utf-8-sig").splitlines()[:12] if "version" in s.lower() or "draft" in s.lower()),"see source header"),ledger=[path(f) for f in ledger],notes="Current package path. Pre-integration and source-input copies are historical. Selected communication passages have individual ledger entries."))
    for p in sorted((ARCHIVE/"institutional_darkening").glob("paper*.md")):
        inventory.append(dict(paper="Institutional Darkening",main=path(p),sha256=digest(p),edition="source edition at pinned revision",ledger=[path(p.parent/"paper_claim_ledger.md")]))
    write(APP/"inventory.json",inventory)
    b=[]
    for num,words,what,terms,ds,deps,st,ev in [
        (1,"The optimum supplementary alphabet is the chromatic number", "For a finite nonempty encounter domain with deterministic fixed-width encoders of s, an exact decoder from (r,message) exists iff the conflict graph is loop-free and colorable with the available alphabet. Least bits b satisfy 2^b ≥ χ.","Permitted sender observation|Complete prior at receiver|Fixed-width one-way channel|Shared codebook",[],["IK-CLM-0201"],"PROVED","finite mathematical proof"),
        (2,"Three symbols are therefore the smallest possible strict gap of this form.","Three sender observations suffice for a loop-free conflict triangle with two profiles per receiver fibre; two cannot exhibit a chromatic number exceeding two.","Three sender symbols|Three two-answer receiver contexts|Fixed common codebook",[],["IK-CLM-0001"],"PROVED","finite constructive proof and Rust check"),
        (3,"With targets represented as acceptability sets","For finite outputs and deterministic communication at tolerance ε, decoding is possible precisely when all permissible output sets in each occupied final cell have nonempty joint intersection. Binary Hamming triples at radius one need two centres.","Specified loss and tolerance|Worst-case success on every row|Finite allowed outputs",[],[],"PROVED","finite mathematical proof and Rust fixture"),
        (4,"One newly accessible discriminating bit repairs that witness.","Two cases with the same sender observation and receiver prior but opposite answers cannot be distinguished at any message width. A single distinguishing bit from a permitted full-answer oracle suffices.","Two opposing profiles|Identical prior|Permitted observation",[],["IK-CLM-0001"],"PROVED","explicit counterexample"),
        (5,"An interface can ground a universally correct attribution only if","For an attribution target on the named cases, equality of total interface evidence must preserve that target if every attribution is to be correct.","Complete accessible report|Declared attribution target",[],[],"PROVED","elementary necessity by substitution"),
        (6,"Partitions ordered by refinement describe retained distinctions","On a fixed carrier, quotienting reports by equal kernels orders partitions by inclusion. Independent coordinate projections on two Boolean coordinates are incomparable.","Fixed finite comparison carrier|Declared questions",[],[],"PROVED","four-case construction"),
    ]:
        b.append(new(num,"Communication bound",BOUND,words,what,"","",terms,st,ev,"Finite task-relative interface; realization, access and interpretation have their own terms.",ds,deps))
    write(OUT/"audit/protocol/claims.json",b)

if __name__=="__main__":
    main()


"""Report edition drift. This module does not write a validation, inventory, or edition receipt."""
import json

from editions import BASE, NAMED, OUT, PUBLISHED, ROOT, edition_path, git_blob, resolve_at, sha

STUDY = "experiments/institutional_knowledge_transfer"
RECEIPTS = (
    "dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json",
    "dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_report_descent_verification.json",
    "dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_report_closure_verification.json",
    "dag/derivations/09_information/evidence/lean_receipts/side_record_minimum_verification.json",
    "dag/derivations/09_information/evidence/lean_receipts/wdp_sequential_retention_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/observer_completion_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/benchmark_warrant_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/institutions_core_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/minimum_rsi_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/pairwise_global_obstruction_verification.json",
    "dag/derivations/cw_migration/evidence/lean_receipts/adaptive_queries_verification.json",
    "dag/derivations/cw_migration/evidence/paper003_bell_verification.json",
)
# The three failures recorded by merged PR #589. Kept here so a later passing mode does not erase them.
PR589_FAILURES = (
    {"name": "historical_current_validator", "command": f"python -B {STUDY}/python/validate.py",
     "exit_code": 1, "outcome": "source_custody fails on AGENTS.md digest drift before overall validation"},
    {"name": "historical_current_formal_driver",
     "command": f"python -B {STUDY}/audit/formal/python/replay.py --lean <pinned-lean>",
     "exit_code": 1,
     "outcome": "Historical commit 245a3c53 lacks the migrated evidence/ path of retention_and_refusal_verification.json"},
    {"name": "lggr_current_inventory",
     "command": f"python -B {STUDY}/audit/lggr/python/audit_sources.py --check",
     "exit_code": 1, "outcome": "sources.json differs from independently reconstructed content on the current tree"},
)


def _live_bytes(rel):
    path = ROOT / edition_path(rel)
    if path.is_file():
        return path.read_bytes()
    direct = ROOT / rel
    return direct.read_bytes() if direct.is_file() else None


def current_report(revision):
    manifest = json.loads((OUT / "source_manifest.json").read_text(encoding="utf-8"))
    changed, moved = [], []
    seen_moves = set()
    for row in manifest["file_hashes"]:
        rel, recorded = row["path"], row["sha256"]
        live = _live_bytes(rel)
        live_sha = sha(live) if live is not None else None
        # HEAD is the named revision. The historical base must not stand in for it.
        found = resolve_at(revision, rel, recorded)
        if found["status"] == "relocated" and rel not in seen_moves:
            seen_moves.add(rel)
            moved.append({"path": rel, "resolved_path": found["path"], "sha256": recorded,
                          "revision": found["revision"]})
        elif found["status"] == "changed":
            changed.append({"path": rel, "recorded_sha256": recorded, "live_sha256": found["sha256"],
                            "bytes": len(found["data"]), "revision": found["revision"]})
        elif live_sha is not None and live_sha != recorded:
            changed.append({"path": rel, "recorded_sha256": recorded, "live_sha256": live_sha,
                            "bytes": len(live)})
    for rel in RECEIPTS:
        live = _live_bytes(rel)
        if live is None:
            continue
        found = resolve_at(BASE, rel, sha(live))
        if found["status"] == "relocated" and rel not in seen_moves:
            seen_moves.add(rel)
            moved.append({"path": rel, "resolved_path": found["path"], "sha256": sha(live),
                          "revision": BASE})
    claims = json.loads((OUT / "audit/formal/claims.json").read_text(encoding="utf-8"))
    stale, unsupported = [], []
    blobs = {}
    for claim in claims:
        loc = claim["source_locations"][0]
        rel = str(edition_path(loc["path"]))
        if rel not in blobs:
            blobs[rel] = _live_bytes(rel)
            if blobs[rel] is None:
                blobs[rel] = git_blob(revision, rel)
        data = blobs[rel]
        if data is None:
            unsupported.append({"claim_id": claim["claim_id"], "path": rel, "reason": "missing"})
            continue
        lines = data.decode("utf-8-sig").splitlines()
        number = loc["line"]
        if not isinstance(number, int) or not 1 <= number <= len(lines):
            stale.append({"claim_id": claim["claim_id"], "path": rel, "line": number, "reason": "line_absent"})
        elif claim["source_statement"] not in lines[number - 1]:
            stale.append({"claim_id": claim["claim_id"], "path": rel, "line": number, "reason": "statement_absent"})
    return {"mode": "current", "revision": revision, "published_bundle": PUBLISHED,
            "working_sources": BASE, "comparison_sources": NAMED, "edition_report_written": False,
            "historical_failures_from_pr_589": list(PR589_FAILURES),
            "changed_bytes": changed, "moved_paths": moved, "stale_spans": stale,
            "unsupported_claims": unsupported}


"""Compare pinned working and named-source editions without changing either checkout."""
import hashlib
import json
import subprocess
from pathlib import Path, PurePosixPath

OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[3]
BASE = "245a3c538d1235f2f9640addec3c96afbcb653d3"
NAMED = "18104e53a94f4f4bd585a6f6f81a24b3aa73230e"
INPUTS = [
    {"input":"Original task with Markdown", "filename":"pasted-text-1.txt", "sha256":"59ded1bfa48d93ae579f2c7d7aca8c746d11cfda7144404f391c036da76e858e"},
    {"input":"Key document with export header", "filename":"Pasted text.txt", "sha256":"e01afd2d6ac81293091708b90b885a38ffdd6b68528354e2743786ce03c698da"}
]

ARCHIVE = PurePosixPath("atlas/papers/004_cognitive_warfare_and_limits_of_knowing")
RECORDED_ARCHIVE = PurePosixPath("atlas/archive/100_cognitive_warfare")
TRANSFER = ARCHIVE / "institutional_knowledge_transfer"
RECORDED_TRANSFER = PurePosixPath("experiments/institutional_knowledge_transfer")
DARKENING = ARCHIVE / "institutional_darkening"
RECORDED_DARKENING = PurePosixPath("experiments/institutional_dark_age")
FORMER_SOURCES = PurePosixPath("atlas/sources/cognitive_warfare")
LGGR_ARCHIVE = PurePosixPath("atlas/papers/005_local_green_global_red_lggr")
RECORDED_LGGR = PurePosixPath("atlas/archive/100_lggr")
OWED_EDITION = ARCHIVE / "lean4_owed_OWE-8032"
OWED_SOURCES = PurePosixPath("dag/derivations/cw_migration/source/lean4_owed_OWE-8032")


def edition_path(name):
    path = PurePosixPath(name)
    for old, current in ((RECORDED_TRANSFER, TRANSFER), (RECORDED_DARKENING, DARKENING), (FORMER_SOURCES, ARCHIVE), (RECORDED_ARCHIVE, ARCHIVE), (RECORDED_LGGR, LGGR_ARCHIVE)):
        if path.is_relative_to(old):
            path = current / path.relative_to(old)
            break
    if path.is_relative_to(OWED_EDITION):
        return OWED_SOURCES / path.relative_to(OWED_EDITION)
    return path


PUBLISHED = "4562c2996d3d0ce892257a4d26b6da116e545540"


def git(*args):
    return subprocess.check_output(["git",*args],cwd=ROOT)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def git_file(rev, name): return git("show",rev+":"+name)


def recorded_lggr_packages():
    names = git("ls-tree", "-d", "--name-only", f"{BASE}:{RECORDED_LGGR}").decode().splitlines()
    return [str(RECORDED_LGGR / name) for name in names if PurePosixPath(name).match("0[1-8]0_*")]


def git_blob(rev, path):
    """Raw blob bytes. Missing paths return None and never substitute a later file."""
    proc = subprocess.run(
        ["git", "-c", "core.autocrlf=false", "cat-file", "blob", f"{rev}:{path}"],
        cwd=ROOT, capture_output=True)
    if proc.returncode != 0:
        return None
    return proc.stdout


def evidence_candidates(path):
    """Same-digest moves that insert or drop one evidence/ segment.

    Path depth is the ceiling. A same-filename walk of the whole tree is the
    upgrade if a move is not an evidence/ insertion; common names make that walk
    read every matching blob.
    """
    candidates = []
    if "/evidence/" in path:
        candidates.append(path.replace("/evidence/", "/", 1))
    parts = path.split("/")
    for i in range(1, len(parts)):
        alt = "/".join(parts[:i] + ["evidence"] + parts[i:])
        if alt not in candidates:
            candidates.append(alt)
    return candidates


def resolve_at(rev, path, expected=None):
    """Locate `path` in `rev`. Identical bytes at an evidence/ move are a relocation.

    A path that is present with a different digest is `changed` and is not replaced.
    An import with that outcome is a stale import. A digest found nowhere is `missing`.
    """
    data = git_blob(rev, path)
    if data is not None:
        got = sha(data)
        if expected is None or got == expected:
            return {"status": "exact", "revision": rev, "path": path, "sha256": got, "data": data}
        return {"status": "changed", "revision": rev, "path": path, "sha256": got,
                "expected": expected, "data": data}
    if expected is None:
        return {"status": "missing", "revision": rev, "path": path, "expected": None}
    candidates = evidence_candidates(path)
    current = edition_path(path).as_posix()
    if current != path:
        candidates.insert(0, current)
    elif PurePosixPath(path).is_relative_to(TRANSFER):
        candidates.insert(0, (RECORDED_TRANSFER / PurePosixPath(path).relative_to(TRANSFER)).as_posix())
    elif PurePosixPath(path).is_relative_to(ARCHIVE):
        candidates.insert(0, (RECORDED_ARCHIVE / PurePosixPath(path).relative_to(ARCHIVE)).as_posix())
    elif PurePosixPath(path).is_relative_to(LGGR_ARCHIVE):
        candidates.insert(0, (RECORDED_LGGR / PurePosixPath(path).relative_to(LGGR_ARCHIVE)).as_posix())
    for alt in candidates:
        alt_data = git_blob(rev, alt)
        if alt_data is not None and sha(alt_data) == expected:
            return {"status": "relocated", "revision": rev, "path": alt, "requested": path,
                    "sha256": expected, "data": alt_data}
    return {"status": "missing", "revision": rev, "path": path, "expected": expected}


def accepts(found):
    return found["status"] in {"exact", "relocated"}


def failure_kind(found, role="file"):
    if found["status"] == "changed" and role == "import":
        return "stale_import"
    return found["status"]


def record():
    dag="dag/derivation_dag.json"
    original,extra=[json.loads(git_file(k,dag)) for k in (BASE,NAMED)]
    a,b=[{n["id"]:n for n in j["nodes"]} for j in (original,extra)]
    notes={
      "DER-16103":"Clique bound and strict pentagon. Its largest clique has two elements, yet the pentagon requires three colors.",
      "DER-16107":"Fixed later report uses the very same coloring criterion as DER-11010. The separate all-later-reports quantifier changes the task and yields a different count.",
      "DER-16111":"Block coding and memoryless rate on explicit source/channel terms. The current experiments are single use and worst case.",
      "DER-16117":"Minimum width for a surjective three-way reading; a comparison to the width of a three-color code.",
      "DER-16119":"Exact capacity for arbitrary full binary histories. Our teaching tasks constrain the rule family."
    }
    blobs={}
    for k in notes:
        n=b[k]; src=n["artifacts"]["lean_file"];p=git_file(NAMED,src)
        blobs[k]=dict(title=n["title"],statement=n["statement"],lean_file=src,
                      lean_declarations=n["artifacts"]["lean_theorems"],sha256=sha(p),assessment=notes[k])
    required=recorded_lggr_packages()+["atlas/archive/100_cognitive_warfare","experiments/institutional_dark_age","lean4/Reasoning","lean4/CognitiveWarfare","code/cognitive_warfare"]
    same=[]
    for d in required:
        x,y=(git("rev-parse",rev+":"+d).decode().strip() for rev in [BASE,NAMED])
        same.append(dict(directory=d,working_tree_object=x,named_tree_object=y,equal=x==y))
    return dict(working_revision=BASE,named_source_revision=NAMED,canonical_path=dag,
                worktree_dag_nodes=len(a),named_source_dag_nodes=len(b),working_dag_sha256=sha(git_file(BASE,dag)),
                named_dag_sha256=sha(git_file(NAMED,dag)),directory_comparison=same,newer_related_rows=blobs,
                state_before_work="Working index and tracked files clean; untracked .local-gate/ pre-existed. Named checkout tracked files clean. Output initially absent.",
                byte_comparison="Git tree and blob identity at the two recorded revisions. Exact live source hashes of the working edition are inventoried separately.",
                external_inputs=INPUTS)

if __name__=="__main__":
    dest=OUT/"receipts/editions.json"
    dest.write_text(json.dumps(record(),indent=2)+"\n",encoding="utf-8")


"""Finite table learner. Query numbers address columns. None means undecided."""


def predict(table, examples, question):
    """Intersect the row constraints and answer only on unanimous survivors."""
    possible = {row[question] for row in table
                if all(row[column] == label for column, label in examples.items())}
    if not possible:
        raise ValueError("inconsistent examples")
    return next(iter(possible)) if len(possible) == 1 else None


"""Scheduled, finite participant encounters. The external source gives two truthful labels."""

from collections import Counter, deque
from itertools import combinations, product

from encounter_learner import predict


COUNTS = (2, 3, 5, 10)
TOPOLOGIES = ("chain", "star", "ring", "broadcast")
TASKS = ("designated", "all", "single_teacher", "two_teachers")
WORLDS = tuple(product(range(2), repeat=2))
TABLE = tuple((a, b, a ^ b) for a, b in WORLDS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def budgets(n, regime):
    if regime == "fixed_total":
        cells, wire, receives, evaluations, rounds = 12, 8, 24, 36, 24
    elif regime == "per_member":
        cells, wire, receives, evaluations, rounds = 2 * n, 2 * n, 4 * n, 5 * n, 4 * n
    else:
        raise ValueError(regime)
    capacities = [cells // n + (i < cells % n) for i in range(n)]
    return {"member_cells": capacities, "wire_bits": wire, "delivered_bits": receives,
            "answer_lookups": evaluations, "serial_rounds": rounds}


def neighbours(n, topology):
    adjacent = [set() for _ in range(n)]
    if topology == "star":
        edges = ((0, i) for i in range(1, n))
    else:
        edges = [(i, i + 1) for i in range(n - 1)]
        if topology == "ring":
            edges.append((n - 1, 0))
    for left, right in edges:
        adjacent[left].add(right)
        adjacent[right].add(left)
    return [sorted(peers) for peers in adjacent]


def tree(adjacent, start):
    parent = {start: None}
    depth = {start: 0}
    pending = deque([start])
    while pending:
        sender = pending.popleft()
        for recipient in adjacent[sender]:
            if recipient not in parent:
                parent[recipient] = sender
                depth[recipient] = depth[sender] + 1
                pending.append(recipient)
    return parent, depth


def schedule(n, topology, task):
    # -1 is the ideal oracle. n is the fresh learner. Both lie outside the group.
    plan = [(-1, (0,), 0), (-1, (n - 1,), 1)]
    if task == "two_teachers":
        return plan + [(0, (n,), 0), (n - 1, (n,), 1)]
    if topology == "broadcast":
        sources = [(0, 0), (n - 1, 1)] if task == "all" else [(n - 1, 1)]
        for sender, q in sources:
            plan.append((sender, tuple(i for i in range(n) if i != sender), q))
    else:
        adjacent = neighbours(n, topology)
        if task == "all":
            transmissions = []
            for q, root in enumerate((0, n - 1)):
                parent, depth = tree(adjacent, root)
                for recipient, sender in parent.items():
                    if sender is not None:
                        transmissions.append((depth[recipient], q, recipient, sender))
            for _, q, recipient, sender in sorted(transmissions):
                plan.append((sender, (recipient,), q))
        else:
            parent, _ = tree(adjacent, 0)
            sender = n - 1
            while sender != 0:
                recipient = parent[sender]
                plan.append((sender, (recipient,), 1))
                sender = recipient
    if task == "single_teacher":
        # The second example is a new application (a XOR b). The pupil derives b later.
        plan.extend([(0, (n,), 0), (0, (n,), 2)])
    return plan


def run_case(n, topology, task, limits, world_id):
    cells = [{} for _ in range(n + 1)]
    depths = [{} for _ in cells]
    capacity = limits["member_cells"] + [2]
    plan = schedule(n, topology, task)
    require(len(plan) <= limits["serial_rounds"], "round cap exceeded")
    events = []
    refusals = Counter()
    deliveries = 0
    preparation = 0
    for sender, recipients, q in plan:
        is_lesson = recipients == (n,)
        if sender == -1:
            value, depth = TABLE[world_id][q], 1
        elif is_lesson:
            preparation += 1
            value = predict(TABLE, cells[sender], q)
            if value is None:
                refusals["sender_cannot_derive"] += 1
                continue
            premises = (q,) if q in cells[sender] else (0, 1)
            depth = 1 + max(depths[sender][premise] for premise in premises)
        else:
            if q not in cells[sender]:
                refusals["sender_lacks_label"] += 1
                continue
            value, depth = cells[sender][q], depths[sender][q] + 1
        if len(events) >= limits["wire_bits"]:
            refusals["wire_budget"] += 1
            continue
        if deliveries + len(recipients) > limits["delivered_bits"]:
            refusals["delivery_budget"] += 1
            continue
        deliveries += len(recipients)
        events.append([sender, list(recipients), q, value, depth])
        for i in recipients:
            if q in cells[i]:
                require(cells[i][q] == value, "contradictory truthful copies")
            elif len(cells[i]) < capacity[i]:
                cells[i][q], depths[i][q] = value, depth
            else:
                refusals["recipient_cell_full"] += 1
    targets = list(range(n)) if task == "all" else [n if "teacher" in task else 0]
    lookups = 3 * len(targets) + preparation
    require(lookups <= limits["answer_lookups"], "evaluation cap exceeded")
    return {"cells": cells, "depths": depths, "events": events, "refusals": dict(refusals),
            "deliveries": deliveries, "lookups": lookups, "targets": targets,
            "rounds": len(plan)}


def observation_summary(reports):
    """Recompute distinguishability by comparing whole transcripts across cases."""
    unresolved = [(i, j) for i, j in combinations(range(4), 2) if reports[i] == reports[j]]
    per_question = []
    for q in range(3):
        possible = []
        for world, report in enumerate(reports):
            alternatives = {TABLE[j][q] for j in range(4) if reports[j] == report}
            possible.append(len(alternatives) == 1)
        per_question.append(sum(possible))
    return {"case_answers": sum(per_question), "per_question": per_question,
            "unresolved_pairs": len(unresolved),
            "first_collision": list(unresolved[0]) if unresolved else None}


def network_row(n, topology, regime, task):
    limits = budgets(n, regime)
    runs = [run_case(n, topology, task, limits, world) for world in range(4)]
    first = runs[0]
    # Check that timing, addresses, full-cell drops and scheduled absences reveal no case bits.
    pattern = lambda run: [(s, targets, q, d) for s, targets, q, _, d in run["events"]]
    for run in runs[1:]:
        require(pattern(run) == pattern(first) and run["refusals"] == first["refusals"],
                "data-dependent schedule")
    reports = [[tuple(sorted(run["cells"][i].items())) for run in runs] for i in range(n + 1)]
    summaries = [observation_summary(actor) for actor in reports]
    # Independent cross-check: a learner installed at each actual interface must get the same counts.
    for actor, summary in enumerate(summaries):
        local_count = 0
        for world, run in enumerate(runs):
            for q in range(3):
                actual = predict(TABLE, run["cells"][actor], q)
                if actual is not None:
                    require(actual == TABLE[world][q], "wrong local answer")
                    local_count += 1
        require(local_count == summary["case_answers"], "fibre and executed decoders disagree")
    targets = first["targets"]
    used = [len(labels) for labels in first["cells"]]
    goal_depth = max((depth for i in targets for depth in first["depths"][i].values()), default=0)
    pooled = [tuple(reports[i][w] for i in range(n)) for w in range(4)]
    row = {"n": n, "topology": topology, "regime": regime, "task": task, "limits": limits,
           "source_bits": 2, "wire_bits": len(first["events"]), "delivered_bits": first["deliveries"],
           "scheduled_serial_rounds": first["rounds"], "answer_lookups": first["lookups"],
           "longest_transmitted_dependency_bits": max(e[4] for e in first["events"]),
           "longest_goal_retained_dependency_bits": goal_depth,
           "retained_member_bits": used[:n], "retained_newcomer_bits": used[n],
           "member_case_answers": [s["case_answers"] for s in summaries[:n]],
           "member_unresolved_profile_pairs": [s["unresolved_pairs"] for s in summaries[:n]],
           "pooled": observation_summary(pooled), "goal_case_answers": sum(summaries[i]["case_answers"] for i in targets),
           "goal_case_answers_possible": 12 * len(targets),
           "goal_unresolved_profile_pairs_actor_sum": sum(summaries[i]["unresolved_pairs"] for i in targets),
           "goal_first_collision": next(([i, *summaries[i]["first_collision"]] for i in targets
                                          if summaries[i]["first_collision"] is not None), None),
           "goal_all_exact": all(summaries[i]["case_answers"] == 12 for i in targets),
           "newcomer": summaries[n] if "teacher" in task else None,
           "refusals": first["refusals"],
           "trace_for_a0_b1": runs[1]["events"]}
    require(row["pooled"]["case_answers"] == 12, "principal seed information changed")
    if task == "two_teachers":
        require(row["goal_all_exact"] and row["wire_bits"] == 4, "two-teacher construction")
    if regime == "per_member" and task == "all":
        require(row["goal_all_exact"], "unrestricted dissemination failed")
    return row


def comparisons():
    rows = [network_row(n, topology, regime, task) for n in COUNTS for topology in TOPOLOGIES
            for regime in ("fixed_total", "per_member") for task in TASKS]
    return {"population": list(COUNTS), "case_profiles_a_b_xor": list(TABLE),
            "trace_columns": ["sender (-1 oracle)", "recipients (n newcomer)", "question index",
                              "bit", "longest causal path in transmitted bits"],
            "rows": rows}


"""Replay the finite encounter suite. The default verifies the stored receipt without writes."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

sys.dont_write_bytecode = True
from encounter_learner import predict
from encounter_networks import COUNTS, TABLE, WORLDS, comparisons, observation_summary, require


ROOT = Path(__file__).resolve().parents[1]
PYTHON = ROOT / "python"
RECEIPT = ROOT / "receipts" / "encounters.json"


def box(table, address):
    """Perfect retrieval on the declared finite input, with no cap on table size."""
    if not 0 <= address < len(table):
        raise ValueError("query outside the declared domain")
    return table[address]


def audit_reports(reports, profiles, questions):
    """List questions answered in every case, and all obstructing case pairs by question."""
    require(len(reports) == len(profiles) and all(len(p) == len(questions) for p in profiles),
            "case and profile shape")
    pairs = list(combinations(range(len(reports)), 2))
    conflicts = {name: [[i, j] for i, j in pairs if reports[i] == reports[j]
                        and profiles[i][q] != profiles[j][q]] for q, name in enumerate(questions)}
    return {"cases": len(reports), "report_classes": len(set(reports)),
            "profile_classes": len(set(profiles)), "exact_questions": [k for k, v in conflicts.items() if not v],
            "unresolved_pairs_by_question": conflicts,
            "unresolved_profile_pairs": sum(reports[i] == reports[j] and profiles[i] != profiles[j]
                                            for i, j in pairs)}


def unopened():
    questions = ["a", "b", "a_xor_b", "constant"]
    profiles = [row + (1,) for row in TABLE]
    result = audit_reports([()] * 4, profiles, questions)
    require(result["exact_questions"] == ["constant"], "closed box")
    return {"case_profiles": profiles, "questions": questions, "passive_closed": result,
            "perfectly_indexed_closed": audit_reports([()] * 4, profiles, questions),
            "wire_bits": 0, "retained_new_bits": 0}


def indexed():
    tables = list(product(range(2), repeat=4))
    rows = []
    for q in range(4):
        replies = [box(t, q) for t in tables]
        require(all(reply == t[q] for reply, t in zip(replies, tables)), "lookup error")
        rows.append({"question": q, "request_bits": format(q, "02b"), "correct": 16,
                     "answers_in_case_order": replies, "tables_per_reply": [replies.count(b) for b in (0, 1)]})
    complete = audit_reports(tables, tables, list("abcd"))
    require(complete["unresolved_profile_pairs"] == 0, "full report")
    return {"tables_in_lexicographic_order": 16, "query_first": rows, "outbound_index_bits": 2,
            "answer_bits": 1, "literal_table_bits": 4, "reusable_report_bits": 4,
            "reusable_report": complete, "checked_instance_answers": 64}


def known_answer():
    before = [a for a, b in WORLDS]
    after = [(a, box((a, b), 0)) for a, b in WORLDS]
    fresh = [(a, box((a, b), 1)) for a, b in WORLDS]
    rows = {}
    for label, reports, wire, reads in [("prior", before, 0, 0), ("local_repetition", before, 0, 0),
                                        ("fresh_confirmation", after, 1, 1), ("new_acquisition", fresh, 1, 1)]:
        rows[label] = {"available": audit_reports(reports, TABLE, ["a", "b", "xor"]),
                       "new_wire_bits": wire, "new_source_reads": reads}
    require(len(set(before)) == len(set(after)) == 2 and len(set(fresh)) == 4, "prior refinement")
    return {"prior_storage_bits": 1, "rows": rows}


def affine_table():
    return [tuple(c ^ ((mask & q).bit_count() % 2) for q in range(8)) for c in range(2) for mask in range(8)]


def copy_and_teaching():
    table = affine_table()
    first, second = (0, 1, 2, 4), (3, 5, 6, 7)
    rows, train_transcripts, later_transcripts = [], set(), set()
    literal, memorized, abstained, applied, onward = 0, 0, 0, 0, 0
    for index, truth in enumerate(table):
        samples = {q: box(truth, q) for q in first}
        train = tuple(samples.values())
        train_transcripts.add(train)
        # A dictionary is a working lookup learner on every observed key.
        echo = tuple(samples[q] for q in first)
        literal += echo == train
        memorized += sum(samples[q] == truth[q] for q in first)
        abstained += sum(samples.get(q) is None for q in second)
        initial = [predict(table, {}, q) for q in range(8)]
        require(initial == [None] * 8, "target already known")
        taught = {q: predict(table, samples, q) for q in second}
        require(all(value is not None for value in taught.values()), "teacher has unresolved query")
        applied += sum(taught[q] == truth[q] for q in second)
        # The first learner has no oracle/source access here or in the onward exchange.
        peer_test = [predict(table, taught, q) for q in first]
        onward += sum(value == truth[q] for value, q in zip(peer_test, first))
        later_transcripts.add(tuple(taught.values()))
        rows.append({"rule_index": index, "original_training": train,
                     "new_examples_from_first_learner": tuple(taught.values()),
                     "newcomer_independent_test": peer_test})
    require((literal, memorized, abstained, applied, onward) == (16, 64, 64, 64, 64), "teaching counts")
    require(len(train_transcripts) == len(later_transcripts) == 16, "basis not separating")
    program = (PYTHON / "encounter_learner.py").read_bytes()
    setup = {"interpreter_payload_bits_per_copy": 8 * len(program),
             "interpreter_sha256": hashlib.sha256(program).hexdigest(), "family_table_bits": 16 * 8,
             "prompt_schedules_bits": 8 * 3,
             "one_time_install_bits_per_fresh_table_machine": 8 * len(program) + 128 + 24,
             "retained_example_label_bits_per_learner": 4}
    copy = {"tested_rules": 16, "transcript_bits": 4, "exact_transcripts_reproduced": literal,
            "seen_question_correct_of_64": memorized, "unseen_abstentions_of_64": abstained,
            "complete_profile_fibre_collisions": 16 - len(train_transcripts),
            "same_transcripts_with_rule_learner_heldout_correct_of_64": applied}
    teaching = {"question_order": list(range(8)), "training_basis": first, "onward_basis": second,
                "rule_rows": rows, "distinct_rules": len(set(table)), "arbitrary_eight_answer_profiles": 2 ** 8,
                "wire_bits_per_stage_after_setup": 4, "total_lesson_bits_through_two_stages": 8,
                "longest_bit_dependency_path_through_two_stages": 2,
                "initial_heldout_answers_decided_per_rule": 0, "first_learner_heldout_correct_of_64": applied,
                "newcomer_heldout_correct_of_64": onward, "certificate": "all surviving public rows agree",
                "one_time_setup": setup}
    return copy, teaching


def approximate():
    candidates = []
    for x, y in product(WORLDS, repeat=2):
        reconstructed = (x, y)
        distances = [sum(i != j for i, j in zip(w, reconstructed[w[0]])) for w in WORLDS]
        candidates.append((max(distances), sum(distances), reconstructed, distances))
    worst, total, decoder, distances = min(candidates)
    require((worst, total) == (1, 2), "Hamming loss")
    return {"comparison": "all 16 deterministic reconstructions of (a,b) from a",
            "min_worst_case_hamming": worst, "best_total_hamming_at_minimax": total,
            "witness_decoder": decoder, "per_case_distances": distances,
            "uniform_mean_per_coordinate": str(Fraction(total, len(WORLDS) * 2))}


def missing():
    prior = [a for a, b in WORLDS]
    collapsed = audit_reports(prior, TABLE, ["a", "b", "xor"])
    repaired = audit_reports(WORLDS, TABLE, ["a", "b", "xor"])
    require(collapsed["unresolved_profile_pairs"] == 2 and repaired["unresolved_profile_pairs"] == 0,
            "supplement")
    return {"case_order": WORLDS, "before": collapsed, "after_one_fixed_bit_b": repaired,
            "smallest_obstruction": {"cases": [[0, 0], [0, 1]], "same_available_a": 0, "required_b": [0, 1]},
            "number_of_assignments_for_zero_bit_supplement": 1, "fixed_supplement_bits": 1,
            "approximate_literal_reconstruction": approximate()}


def adaptive():
    def certified(observed, answer):
        possible = {a & b for a, b in WORLDS
                    if all((a, b)[q] == v for q, v in observed.items())}
        return possible == {answer}

    rows = []
    for a, b in WORLDS:
        observed = {0: box((a, b), 0)}
        transcript = str(observed[0])
        if observed[0]:
            observed[1] = box((a, b), 1)
            transcript += "1" + str(observed[1])  # paid evidence request followed by answer
        verdict = int(all(observed.values()))
        require(verdict == (a & b) and certified(observed, verdict), "invalid adaptive certificate")
        require(not certified(observed, 1 - verdict) and not certified({}, verdict), "checker too weak")
        rows.append({"case": [a, b], "transcript": transcript, "bit_cost": len(transcript),
                     "authenticated_operands": sorted(observed.items()), "answer": verdict})
    strings = {r["transcript"] for r in rows}
    require(all(not s.startswith(t) for s in strings for t in strings if s != t), "free termination symbol")
    return {"question": "a AND b", "rows": rows, "min_bits": 1, "worst_bits": 3,
            "uniform_four_case_mean_bits": str(Fraction(sum(r["bit_cost"] for r in rows), 4)),
            "direct_oracle_verdict_bits": 1, "direct_verdict_correct_of_4": sum(box((a & b,), 0) == (a & b) for a, b in WORLDS),
            "bare_verdicts_passing_operand_certificate_of_4": sum(certified({}, a & b) for a, b in WORLDS)}


def reflection():
    rows = []
    for food_value, effort in product((2, 5), (1, 4)):
        # The participant's chosen local policy includes a stay-in-bed tie break.
        quick = "get_up" if food_value > 0 else "stay"
        note = effort
        reconsidered = "get_up" if food_value - effort > 0 else "stay"
        later_with_note = "get_up" if food_value - note > 0 else "stay"
        require(later_with_note == reconsidered, "notebook retention")
        rows.append({"personal_food_value": food_value, "personal_effort": effort, "salient_action": quick,
                     "after_comparing": reconsidered, "delayed_with_note": later_with_note,
                     "delayed_after_cost_forgotten_no_note": quick})
    return {"cases": rows, "interpersonal_messages": 0, "notebook_bits_to_select_one_of_two_costs": 1,
            "actions_changed_of_4": sum(r["salient_action"] != r["after_comparing"] for r in rows)}


def silent():
    rows = []
    for truth in TABLE:
        quiet = [predict(TABLE, {0: truth[0], 1: truth[1]}, q) for q in range(3)]
        wrong = [1 - truth[q] for q in range(3)]
        rows.append({"profile": truth, "competent_transcript": "", "untrained_transcript": "",
                     "quiet_local_answers": quiet, "untrained_answers": [predict(TABLE, {}, q) for q in range(3)],
                     "fluent_received_labels": wrong})
    quiet_correct = sum(sum(x == y for x, y in zip(r["quiet_local_answers"], r["profile"])) for r in rows)
    wrong_correct = sum(sum(x == y for x, y in zip(r["fluent_received_labels"], r["profile"])) for r in rows)
    require((quiet_correct, wrong_correct) == (12, 0), "sharing or silence misclassified")
    return {"rows": rows, "prior_independent_bits_for_competent_actor": 2, "interpersonal_bits_for_quiet_actor": 0,
            "interpersonal_bits_for_fluent_actor": 3, "quiet_correct_of_12": quiet_correct,
            "fluent_correct_of_12": wrong_correct, "outside_observable_transcripts_in_silent_pair": 1}


def headline():
    worlds = [(1, 0, 0), (1, 0, 1), (1, 1, 1)]  # benchmark, documented transfer, external outcome
    headings = [("improved",)] * len(worlds)
    qualified = [("improved", bridge) for _, bridge, _ in worlds]
    questions = ["benchmark", "external_warrant_documented", "external_outcome"]
    bare = audit_reports(headings, worlds, questions)
    fixed = audit_reports(qualified, worlds, questions)
    require(fixed["exact_questions"] == questions[:2], "qualification incorrectly decides external outcome")
    return {"cases_in_id_order": worlds, "source_scope_tags": ["benchmark_only", "benchmark_only", "bridge_checked"],
            "same_headline": "improved", "headline_wire_bits_with_binary_benchmark_alphabet": 1,
            "qualification_supplement_bits": 1, "after_headline": bare, "after_scope_tag": fixed,
            "first_distinct_scope_witness": [0, 2], "residual_external_truth_witness": [0, 1]}


def correction():
    controls = {"open": (1, 1, 1), "desk_denied_access": (0, 1, 1),
                "desk_inverts_reference": (1, 0, 1), "desk_lacks_authority": (1, 1, 0)}
    rows = {}
    for label, (readable, aligned, mandate) in controls.items():
        outcomes = []
        for prior, truth in WORLDS:
            retained = box((truth,), 0)
            decoded = (retained if aligned else 1 - retained) if readable else None
            final = decoded if mandate and decoded is not None else prior
            outcomes.append({"prior": prior, "truth": truth, "retained_by_witness": retained, "desk_read": decoded,
                             "final_ledger": final, "corrected": prior != truth and final == truth,
                             "corrupted": prior == truth and final != truth})
        rows[label] = {"controls_read_align_authorize": [readable, aligned, mandate], "case_rows": outcomes,
                       "fixed_initial_errors_of_2": sum(o["corrected"] for o in outcomes),
                       "introduced_errors_on_initially_correct_of_2": sum(o["corrupted"] for o in outcomes),
                       "source_to_witness_bits": 1, "witness_to_desk_bits": readable,
                       "desk_correct_reads_of_4": sum(o["desk_read"] == o["truth"] for o in outcomes)}
    require([r["fixed_initial_errors_of_2"] for r in rows.values()] == [2, 0, 0, 0],
            "institution correction gate")
    return {"rows": rows, "individual_repairs": {fault: "open" for fault in controls if fault != "open"}}


def group_controls():
    rows = []
    for n in COUNTS:
        configurations = {
            "complementary_private": ([(0, 0), (n - 1, 1)], None),
            "complementary_legal_handoff": ([(0, 0), (n - 1, 1)], 1),
            "redundant_plus_complementary": ([(i, 0) for i in range(n)] + [(n - 1, 1)], 1),
            "common_blind_spot": ([(i, 0) for i in range(n)], 0)}
        for label, (grants, handoff) in configurations.items():
            pooled, desk = [], []
            for truth in TABLE:
                local = [{} for _ in range(n)]
                for recipient, q in grants:
                    local[recipient][q] = box(truth, q)
                if handoff is not None:
                    local[0][handoff] = local[-1][handoff]
                pooled.append(tuple(tuple(sorted(r.items())) for r in local))
                desk.append(tuple(sorted(local[0].items())))
            rows.append({"n": n, "scenario": label, "source_bits": len(grants), "handoff_bits": int(handoff is not None),
                         "retained_member_bits": [len(r) for r in pooled[0]],
                         "pooled": observation_summary(pooled), "actual_desk": observation_summary(desk)})
        for label in ("opposite_local_dictionary", "calibrated_last_dictionary", "one_mistaken_report",
                      "common_mistake"):
            outcomes = []
            for a, b in WORLDS:
                reads = [box((a, b), 0) for i in range(n)]
                sent = [bit ^ int(i == n - 1 or label == "common_mistake") for i, bit in enumerate(reads)]
                canonical = [bit ^ int(i == n - 1 and label == "calibrated_last_dictionary")
                             for i, bit in enumerate(sent)]
                ones = sum(canonical)
                vote = None if 2 * ones == n else int(2 * ones > n)
                outcomes.append({"case": [a, b], "oracle_replies": reads, "quoted_bits": sent,
                                 "interpreted_bits": canonical, "vote": vote,
                                 "agreed": len(set(canonical)) == 1, "vote_correct": vote == a})
            rows.append({"n": n, "scenario": label, "rows": outcomes, "source_bits": n, "to_chair_bits": n - 1,
                         "one_time_orientation_tag_bits": int(label == "calibrated_last_dictionary"),
                         "agreements_of_4": sum(r["agreed"] for r in outcomes),
                         "correct_votes_of_4": sum(r["vote_correct"] for r in outcomes)})
    return rows


def boundary():
    qnames = ["a", "b", "xor"]
    raw = [w[0] for w in WORLDS]
    recoded = ["red" if a else "blue" for a in raw]
    reworded = ["right" if a else "left" for a in raw]
    original = audit_reports(raw, TABLE, qnames)
    equivalent = audit_reports(recoded, TABLE, qnames)
    alternate = audit_reports(reworded, TABLE, qnames)
    require(original == equivalent == alternate, "supplied bijection failed")
    # A word addresses a side in each actor's local frame.
    frames = [(side, orientation, side ^ orientation) for side, orientation in WORLDS]
    words = [word for side, orientation, word in frames]
    uncalibrated = audit_reports(words, [(side,) for side, _, _ in frames], ["room_side"])
    calibrated = [word ^ orientation for side, orientation, word in frames]
    require(all(room_side == item[0] for room_side, item in zip(calibrated, frames)), "frame repair")
    duplicates = audit_reports(WORLDS, [(a, a, b, a ^ b) for a, b in WORLDS], ["a", "a_again", "b", "xor"])
    nonrecoverable = sum(any(f[raw[i]] != f[raw[j]] for i, j in [(0, 1), (2, 3)])
                         for f in product(range(2), repeat=2))
    require(nonrecoverable == 0, "postprocessing split equal inputs")
    return {"empty_case_carrier": audit_reports([], [], ["q"]), "singleton": audit_reports([0], [(1,)], ["q"]),
            "empty_question_family": audit_reports([0, 0], [(), ()], []), "duplicate_questions": duplicates,
            "constant_report_constant_task": audit_reports([0, 0], [(1,), (1,)], ["one"]),
            "full_scope": audit_reports(WORLDS, TABLE, qnames), "bijective_and_reworded": equivalent,
            "word_maps_zero_one": [[0, 1], ["blue", "red"], ["left", "right"]],
            "same_word_different_reference": {"rows_side_orientation_word": frames, "bare_word": uncalibrated,
                                              "orientation_supplied_correct_of_4": 4},
            "postprocess": {"binary_deterministic_functions": 4, "splitting_a_collapsed_pair": nonrecoverable},
            "incomparable_reports": {"a_report_loses_b": [0, 1], "b_report_loses_a": [0, 2],
                                     "join": observation_summary(WORLDS)},
            "scope_extension": {"old_question_a": original["exact_questions"],
                                "new_independent_bit_c": audit_reports([w[:2] for w in product(range(2), repeat=3)],
                                                                       [(w[2],) for w in product(range(2), repeat=3)], ["c"])}}


def distributed_action():
    rows = []
    for n in COUNTS:
        traces = []
        for a, b in WORLDS:
            # Private deposit ports; the authorized actuator has no oracle access.
            left = box((a, b), 0)
            right = box((a, b), 1)
            permit = left ^ right
            traces.append({"case": [a, b], "signed_ports_with_granted_origin": [[0, left], [n - 1, right]],
                           "actuated": permit, "correct": permit == (a ^ b)})
        member_summaries = [observation_summary([w[0] for w in WORLDS]),
                            observation_summary([w[1] for w in WORLDS])]
        require(all(summary["per_question"][2] == 0 for summary in member_summaries), "standalone parity")
        require(all(r["correct"] for r in traces), "distributed decision")
        rows.append({"n": n, "private_port_deposits": traces, "member_parity_case_answers": [0] * n,
                     "permitted_actuator_correct_of_4": 4, "total_wire_bits_including_source": 4,
                     "longest_dependency_bits": 2, "joint_reread_required_for_replay": True})
    return rows


def generate():
    copy, teaching = copy_and_teaching()
    return {"schema_version": 1, "base_revision": "245a3c538d1235f2f9640addec3c96afbcb653d3",
            "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in [PYTHON / "encounters.py", PYTHON / "encounter_learner.py",
                                        PYTHON / "encounter_networks.py"]},
            "experiments": {"01_unopened_box": unopened(), "02_indexed_oracle": indexed(),
                            "03_known_answer": known_answer(), "04_copy_without_application": copy,
                            "05_structured_compression": teaching, "06_missing_distinction": missing(),
                            "07_internal_reflection": reflection(), "08_silent_competence_fluent_error": silent(),
                            "09_headline_transfer": headline(), "10_institutional_correction": correction()},
            "adaptive_evidence": adaptive(), "group_comparisons": comparisons(),
            "group_perturbations": group_controls(), "distributed_authorized_action": distributed_action(),
            "boundary_and_representation": boundary()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate the source-bound receipt")
    mode.add_argument("--verify", action="store_true", help="replay and compare the receipt (default)")
    args = parser.parse_args()
    receipt = generate()
    data = (json.dumps(receipt, ensure_ascii=True, indent=1) + "\n").encode("ascii")
    if args.write:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_bytes(data)
    else:
        def no_duplicate_keys(items):
            obj = dict(items)
            require(len(obj) == len(items), "duplicate receipt key")
            return obj
        stored = json.loads(RECEIPT.read_bytes(), object_pairs_hook=no_duplicate_keys)
        require(json.dumps(stored, sort_keys=True) == json.dumps(json.loads(data), sort_keys=True),
                "encounter receipt replay differs")
    print(f"{'Wrote' if args.write else 'Verified'} 10 experiments, "
          f"{len(receipt['group_comparisons']['rows'])} matched group protocols x 4 cases, "
          f"{len(receipt['group_perturbations'])} group controls, adaptive evidence and representation checks.")


if __name__ == "__main__":
    main()


"""Bind claim passages, declarations and scope directories to named Git/source editions."""
import hashlib
import json
import re
from pathlib import Path

from corpus import ROOT, OUT, digest, write
from editions import edition_path, recorded_lggr_packages, BASE, NAMED, INPUTS, git

def rel(p):return p.relative_to(ROOT).as_posix()
def load(p):return json.loads(p.read_text("utf-8-sig"))
def source_read(path):
    # Paths in the investigation are repository relative. External deposit members are inventoried in their source receipt.
    p=ROOT/edition_path(path)
    if not p.is_file():raise FileNotFoundError(path)
    return p.read_text("utf-8-sig").splitlines()

def declaration(d):
    p=ROOT/edition_path(d["path"]);lines=source_read(d["path"]);name=d["name"];suffix=name.split(".")[-1]
    pattern=r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|axiom|example)\s+(?:[\w'.]+\.)?"+re.escape(suffix)+r"(?=[\s:{(\[]|$)"
    hits=[i for i,s in enumerate(lines,1) if re.search(pattern,s)]
    if not hits:raise ValueError(("declaration absent",d))
    if d.get("line") in hits:i=d["line"]
    elif len(hits)==1:i=hits[0]
    else: raise ValueError(("ambiguous declaration",d,hits))
    j=i
    stop=r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem |lemma |def |abbrev |structure |class |inductive |namespace |end\b|#print|/[-!])"
    while j<len(lines) and not re.match(stop,lines[j]):j+=1
    fragment="\n".join(lines[i-1:j]).rstrip()
    lexical=re.sub(r"--[^\n]*|/\-.*?\-/","",fragment,flags=re.S)
    namespaces=[s.split()[1] for s in lines[:i] if s.startswith("namespace ") and len(s.split())>1]
    row=dict(name=name,path=d["path"],line=i,last_line=j,source_sha256=digest(p),
        declaration_sha256_lf=hashlib.sha256(fragment.encode()).hexdigest(),
        imports=[l.lstrip()[7:].split("--")[0].strip() for l in lines if l.lstrip().startswith("import ")],
        direct_placeholders=re.findall(r"\b(?:sorry|admit|sorryAx)\b",lexical),
        direct_choice="Classical.choice" in lexical or "Classical.choose" in lexical,
        type_excerpt=fragment.split(":= by",1)[0][:1500],namespace_evidence=namespaces)
    return row

def make(g):
    scopes=[("canonical DAG","dag"),("derivation manuscripts and receipts","dag/derivations"),("pinned formal root","lean4"),
            ("Rust kernels","code/rust/src"),("cognitive-warfare Rust crate","code/cognitive_warfare/src"),
            ("institutional experiment and edition history","experiments/institutional_dark_age"),
            ("cognitive warfare, communication, RSI and Bell archives","atlas/archive/100_cognitive_warfare")]
    scopes.extend(("explicitly supplied LGGR paper", path) for path in recorded_lggr_packages())
    dirs=[]
    for purpose,p in scopes:
        tree=git("rev-parse",BASE+":"+p).decode().strip()
        filepaths=git("ls-tree","-r","--name-only","-z",BASE,"--",p).split(b"\0")
        dirs.append(dict(path=p,purpose=purpose,git_tree=tree,tracked_file_count=sum(bool(x) for x in filepaths),coverage="Directory inventory. Individual claim records specify which contents were semantically audited."))
    decls={};paths=set()
    for c in g["claims"]:
        for loc in c["source_locations"]:paths.add(loc["path"])
        for d in c["lean_declarations"]:
            k=d["path"]+"#"+d["name"]
            if k not in decls:decls[k]=declaration(d)
            paths.add(d["path"])
    for r in g["receipts"]:paths.update(r["files"])
    lggr=(OUT/"audit/lggr");apps=load(OUT/"audit/applications/inventory.json")
    for entry in apps:paths.add(entry["main"]);paths.update(entry["ledger"])
    # Implementation probes and proof/term definitions central to the actual routes.
    for p in ["AGENTS.md","CONTRIBUTING.md","lean-toolchain","lakefile.toml","dag/derivation_dag.json","code/rust/Cargo.toml","code/cognitive_warfare/Cargo.toml",
              "code/cognitive_warfare/src/institution.rs","code/cognitive_warfare/src/institutional_correction.rs","code/cognitive_warfare/src/situated_inquiry.rs",
              "code/cognitive_warfare/src/report_fibers.rs","code/cognitive_warfare/src/minimum_rsi.rs","code/rust/src/lib.rs",
              "fm/lean/RetentionAndRefusal.lean","fm/lean/Math/WitnessedDifference/SequentialRetention.lean"]:paths.add(p)
    for p in list(lggr.glob("*.json"))+list((OUT/"audit/formal").glob("*.md"))+list((OUT/"audit/encounters").glob("*.md")):
        paths.add(rel(p))
    for p in (OUT/"receipts").glob("formal*.json"):paths.add(rel(p))
    for x in g["nodes"]:
        if x.get("source",{}).get("path"):paths.add(x["source"]["path"])
    hashes=[dict(path=k,sha256=digest(ROOT/edition_path(k)),bytes=(ROOT/edition_path(k)).stat().st_size) for k in sorted(paths)]
    return dict(working_revision=BASE,named_source_revision=NAMED,initial_worktree=load(OUT/"receipts/editions.json")["state_before_work"],
                task_documents=INPUTS,working_toolchain=(ROOT/"lean-toolchain").read_text().strip(),dag_format="JSON schema_version 1.0.0, nodes, edges (from,to,kind), terms_catalog and buckets",
                corpus_directories=dirs,cognitive_warfare_companions=apps,lggr_edition_index="audit/lggr/sources.json",lggr_ledger_index="audit/lggr/source_rows.json",
                selected_declarations=list(decls.values()),file_hashes=hashes,
                selection="All eight named LGGR packages, with every historical source row indexed. Fifteen cognitive-warfare manuscripts (000–014), the institutional-darkening paper and its ledger, and relevant primitive, reasoning, Bell, side-record and institutional owners. Physical extensions, legacy build trees and other unrelated archive series lie outside the stated question.",
                technology="Local source inspections and newly executed checks are distinguished in the claim and receipt records. Git tree IDs cover the inventory; a directory hash is not a proof.",
                external_background=[dict(title="Functional Compression Through Graph Coloring",url="https://devavrat.mit.edu/wp-content/uploads/2017/10/Functional-compression-through-graph-coloring.pdf",role="Primary-source precedent for the characteristic graph; no rate result imported."),dict(title="The Extended Mind",url="https://www.jstor.org/stable/3328150",role="Primary philosophical orientation for the notebook comparison; no behavioral evidence imported.")])
if __name__=="__main__":write(OUT/"source_manifest.json",make(load(OUT/"knowledge_graph.json")))


"""Build the offline graph explorer and its dependency-ranked vector and bitmap exports."""

import argparse
import hashlib
import json
import math
import re
from tempfile import TemporaryDirectory
from collections import defaultdict, deque
from functools import lru_cache
from html import escape
from pathlib import Path

from build_graph import scc


OUT = Path(__file__).resolve().parents[1]
W, GAP, LEFT, TOP, PADDING = 264, 68, 162, 118, 24
BG, INK, QUIET, RULE = "#f5f4ee", "#142a29", "#485957", "#d4d8ce"
PALETTE = {
    "PROVED":"#245b50", "CHECKED":"#205a75", "REFUTED":"#973e40", "ASSUMED":"#665228",
    "CONJECTURE":"#785218", "UNRESOLVED":"#795018", "INACCESSIBLE":"#613e67",
    "REPORTED":"#545275", "OPEN":"#865816", "OWED":"#865816", "WITNESS":"#873e49",
    "SUPPLIED":"#496142", "CHOSEN":"#485d4e", "FORCED":"#2e6250",
}
LINE = {
    "support":("#446e61",(),1.8), "bridge":("#98611f",(8,5),2),
    "counter":("#a0474d",(6,3,1,3),2.2), "record":("#5c7484",(2,4),1.5),
    "reference":("#8b948c",(2,5),1.2),
}
OVERVIEW_IDS = (
    "IK-OBJ-DIFFERENCE","IK-NODE-0203","IK-OBJ-CONFLICT","IK-NODE-0227",
    "IK-NODE-0201","IK-NODE-0001","IK-NODE-0002","IK-TERM-REQUIRED-COLORS",
    "IK-CEX-LOCAL-PASSES","IK-NODE-0132","IK-NODE-0011","IK-CEX-COPY",
    "IK-OBL-HUMAN","IK-OBL-LIVE","IK-NODE-0014","IK-NODE-0305","IK-NODE-0501",
    "IK-NODE-0012","IK-NODE-0416",
)
REPRESENTATIVE = {
    "ancestry":"IK-NODE-0002", "bridges":("IK-OBL-ALIGN","IK-OBL-FOUND","IK-OBL-HUMAN","IK-OBL-LIVE"),
}


def dumps(x):
    return json.dumps(x, ensure_ascii=False, separators=(",",":"))


def json_script(x):
    return dumps(x).replace("<","\\u003c").replace("&","\\u0026").replace("\u2028","\\u2028").replace("\u2029","\\u2029")


@lru_cache(maxsize=None)
def font(size, bold=False, mono=False, serif=False):
    from PIL import ImageFont
    if mono:
        names = ["C:/Windows/Fonts/consola.ttf","DejaVuSansMono.ttf"]
    elif serif:
        names = ["C:/Windows/Fonts/georgia.ttf","DejaVuSerif.ttf"]
    elif bold:
        names = ["C:/Windows/Fonts/segoeuib.ttf","DejaVuSans-Bold.ttf"]
    else:
        names = ["C:/Windows/Fonts/segoeui.ttf","DejaVuSans.ttf"]
    for name in names:
        try:
            return ImageFont.truetype(name,size)
        except OSError:
            continue
    return ImageFont.load_default(size=size)


def require_reference_renderer():
    from PIL import __version__, features
    backend = (__version__, features.version("freetype2"), features.version("zlib"))
    reference = ("13.0.0", "2.14.3", "1.3.1.zlib-ng")
    if backend != reference:
        raise SystemExit(f"Exact renderer requires Pillow/FreeType/zlib {reference}, found {backend}. Use --check for structural validation.")
    faces = [
        ("Segoe UI", font(12), "704eada12961a27fd271f7d3b09e2066520e758390c1776744eff430fee30f6e"),
        ("Segoe UI Bold", font(12, bold=True), "b169e636719880976a97e94e3b1cb3dbe5f4a38eabc037bf9f2a9165154c3ad2"),
        ("Consolas", font(12, mono=True), "cf00b507b3286870cc5064ebd0633c303f70b491a4af25eec2d32df413db0179"),
        ("Georgia", font(12, serif=True), "38dffcaf1fac89492f7c56c600a14daf36ae42f7c21985cd4134ae113124a58f"),
    ]
    for name, face, expected in faces:
        path = getattr(face, "path", None)
        if (not isinstance(path, (str, Path)) or not Path(path).is_file() or
                hashlib.sha256(Path(path).read_bytes()).hexdigest() != expected or face.layout_engine != 0):
            raise SystemExit(f"Exact renderer requires the reference {name} font and BASIC layout. Use --check for structural validation.")


def wrap(txt, width, size, bold=False, mono=False, cap=None):
    f=font(size,bold,mono)
    result=[]
    line=""
    words=" ".join(str(txt).split()).split(" ")
    for word in words:
        if line and f.getlength(line+" "+word)>width:
            result.append(line)
            line=""
        while word and f.getlength(word)>width:
            short=word
            while f.getlength(short)>width:
                short=short[:-1]
            result.append(short)
            word=word[len(short):]
        if word:
            line=(line+" "+word).strip()
    if line or not result:
        result.append(line)
    if cap and len(result)>cap:
        result=result[:cap]
        while f.getlength(result[-1]+"…")>width:
            result[-1]=result[-1][:-1]
        result[-1]=result[-1].rstrip(".,;: ")+"…"
    return result


def supported_ranks(graph):
    ids=[n["id"] for n in graph["nodes"]]
    pairs=[(e["from"],e["to"]) for e in graph["edges"] if e["proof_path"]]
    groups=scc(ids,pairs)
    comp={k:i for i,group in enumerate(groups) for k in group}
    nxt=[set() for _ in groups]
    indeg=[0]*len(groups)
    depth=[0]*len(groups)
    for a,b in pairs:
        left,right=comp[a],comp[b]
        if left!=right and right not in nxt[left]:
            nxt[left].add(right)
            indeg[right]+=1
    q=deque(i for i,n in enumerate(indeg) if not n)
    while q:
        a=q.popleft()
        for b in nxt[a]:
            depth[b]=max(depth[b],depth[a]+1)
            indeg[b]-=1
            if not indeg[b]:
                q.append(b)
    return {k:depth[i] for k,i in comp.items()}


def ancestors(graph, focus):
    incoming=defaultdict(list)
    for e in graph["edges"]:
        if e["proof_path"]:
            incoming[e["to"]].append(e["from"])
    seen,queue={focus},[focus]
    while queue:
        for p in incoming[queue.pop()]:
            if p not in seen:
                seen.add(p)
                queue.append(p)
    return seen


def views(graph):
    ids={n["id"] for n in graph["nodes"]}
    overview=[v for v in OVERVIEW_IDS if v in ids]
    focus=REPRESENTATIVE["ancestry"] if REPRESENTATIVE["ancestry"] in ids else (overview or sorted(ids))[0]
    bridges={v for v in REPRESENTATIVE["bridges"] if v in ids}
    # One documented target per obligation keeps the static bridge view legible.
    for oid in list(bridges):
        obs=next(o for o in graph["obligations"] if o["id"]==oid)
        chosen=next((k for k in obs["dependent_claim_ids"] if k in ("IK-CLM-0011","IK-CLM-0203","IK-CLM-0416","IK-CLM-0014")),obs["dependent_claim_ids"][0])
        bridges.add(chosen.replace("-CLM-","-NODE-"))
    return {"overview":overview, "all":sorted(ids), "ancestry":sorted(ancestors(graph,focus)), "bridges":sorted(bridges)},focus


def edge_style(edge):
    if edge["proof_path"]:
        return "support"
    return {"proposed-bridge":"bridge","contradicts":"counter","checked-by":"record"}.get(edge["kind"],"reference")


def glyph(kind):
    return {"primitive":"diamond","definition":"square","assumption":"triangle","theorem":"ring",
            "finite check":"check","empirical claim":"bars","interpretation":"open","obligation":"gap"}.get(kind,"square")


def glyph_paths(kind):
    return {
        "diamond":[[(0,6),(6,0),(12,6),(6,12),(0,6)]],
        "square":[[(1,1),(11,1),(11,11),(1,11),(1,1)]],
        "triangle":[[(6,0),(12,11),(0,11),(6,0)]],
        "ring":[[(6,0),(10,2),(12,6),(10,10),(6,12),(2,10),(0,6),(2,2),(6,0)],[(3,6),(5,8),(9,4)]],
        "check":[[(1,1),(11,1),(11,11),(1,11),(1,1)],[(3,6),(5,8),(9,4)]],
        "bars":[[(1,11),(1,7)],[(6,11),(6,3)],[(11,11),(11,0)]],
        "open":[[(4,0),(0,6),(4,12)],[(8,0),(12,6),(8,12)]],
        "gap":[[(2,0),(0,0),(0,12),(3,12)],[(9,0),(12,0),(12,12),(10,12)],[(6,2),(6,7)],[(6,10),(6,11)]],
    }[kind]


def build_cards(graph):
    claims={c["claim_id"]:c for c in graph["claims"]}
    terms={t["term_id"]:t for t in graph["terms"]}
    cards={}
    for n in graph["nodes"]:
        c=claims.get(n.get("claim_id"))
        typ=n["kind"]
        status=n["status"]
        lines=wrap(n["title"],W-30,17,True,cap=3)
        ids=[]
        if c:
            ids.append(c["claim_id"])
            ids.extend(wrap("DAG  "+(" · ".join(c["existing_dag_ids"]) if c["existing_dag_ids"] else "no exact reference"),W-30,11,mono=True))
            ids.append(n["id"])
            custody=c.get("canonical_package_custody")
            if custody:
                ids.extend(wrap("Custody  "+(", ".join(custody) if isinstance(custody,list) else custody),W-30,11,mono=True))
            counts=defaultdict(int)
            for t in c.get("term_ids",[]):
                counts[terms[t]["standing"]]+=1
            details=["Terms  "+(" · ".join(f"{counts[t]} {t}" for t in ("chosen","owed","forced") if counts[t]) or "unspecified")]
            for tid in c.get("term_ids",[]):
                if terms[tid]["standing"]=="owed":
                    details.extend(wrap("Owed · "+terms[tid]["term"],W-30,12))
            if c["gap_ids"]:
                details.append(f'{len(c["gap_ids"])} open obligation'+("s" if len(c["gap_ids"])>1 else ""))
            elif c.get("gap_notes"):
                details.append("Scope extension unresolved")
        else:
            ids=wrap(n["id"],W-30,11,mono=True)
            details=[]
        h=45+len(lines)*21+len(details)*15+len(ids)*14+12
        terms_in_scope=[] if not c else [terms[t]["standing"]+" · "+terms[t]["term"] for t in c.get("term_ids",[])]
        cards[n["id"]]={"title":lines,"ids":ids,"summary":details,"terms":terms_in_scope,"status":status,"kind":typ,"glyph":glyph(typ),"band":int(n["band"]),
                         "ink":PALETTE.get(status,QUIET),"height":h,"claim":bool(c),"full":n["title"]}
    return cards


def layout(ids,cards,ranks,bands):
    buckets=defaultdict(list)
    for k in sorted(ids):
        buckets[cards[k]["band"],ranks[k]].append(k)
    maxrank=max((ranks[k] for k in ids),default=0)
    y=TOP
    positions, levels = {}, []
    for b,label in enumerate(bands):
        cols={d:buckets[b,d] for d in range(maxrank+1)}
        if not any(cols.values()):
            continue
        band_h=max(sum(cards[k]["height"]+18 for k in v) for v in cols.values())+30
        levels.append((b,label,y,band_h))
        for d,v in cols.items():
            at=y+15
            for k in v:
                positions[k]=(LEFT+d*(W+GAP),at)
                at+=cards[k]["height"]+18
        y+=band_h
    return positions,levels,LEFT+(maxrank+1)*W+maxrank*GAP+PADDING,y+30,maxrank


def connection(a,b,ha,hb,same=False):
    x,y=a; u,v=b
    if same:
        s=(x+W-15,y); t=(x+W,y+17)
        return (s,(x+W+37,y-34),(x+W+38,y+19),t)
    if u>x:
        s,t=(x+W,y+ha/2),(u,v+hb/2)
        off=max(18,(t[0]-s[0])*.45)
        return (s,(s[0]+off,s[1]),(t[0]-off,t[1]),t)
    if u<x:
        s,t=(x,y+ha/2),(u+W,v+hb/2)
        off=max(18,(s[0]-t[0])*.45)
        return (s,(s[0]-off,s[1]),(t[0]+off,t[1]),t)
    s,t=(x+W,y+ha*.65),(u+W,v+hb*.35)
    return (s,(s[0]+38,s[1]),(t[0]+38,t[1]),t)


class Draw:
    """The same measured geometry and text lines drive SVG and PNG."""
    def __init__(self,width=0,height=0,raster=False):
        from PIL import Image, ImageDraw
        self.parts=[]
        self.im=Image.new("RGB",(width,height),BG) if raster else None
        self.pic=ImageDraw.Draw(self.im) if self.im else None
        self.offset=(0,0)

    def at(self,x,y):
        return (round(x+self.offset[0]),round(y+self.offset[1]))

    def rect(self,x,y,w,h,fill,stroke=None,rx=0):
        self.parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}" stroke="{stroke or "none"}"/>')
        if self.pic:
            self.pic.rounded_rectangle((self.at(x,y),self.at(x+w,y+h)),radius=rx,fill=fill,outline=stroke,width=1)

    def text(self,x,y,s,size,fill=INK,bold=False,mono=False,serif=False):
        family="Georgia,serif" if serif else "Consolas,monospace" if mono else "Segoe UI,Arial,sans-serif"
        self.parts.append(f'<text x="{x}" y="{y}" fill="{fill}" font-size="{size}" font-family="{family}" font-weight="{650 if bold else 400}">{escape(str(s))}</text>')
        if self.pic:
            self.pic.text(self.at(x,y),s,font=font(size,bold,mono,serif),fill=fill,anchor="ls")

    def line(self,points,color,width=1):
        self.parts.append(f'<polyline points="{" ".join(f"{x},{y}" for x,y in points)}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round"/>')
        if self.pic:
            self.pic.line([self.at(x,y) for x,y in points],fill=color,width=max(1,round(width)),joint="curve")

    def path(self,curve,style,edge):
        color,dash,width=LINE[style]
        coords=" ".join(f"{p[0]:.1f},{p[1]:.1f}" for p in curve[1:])
        path=f"M {curve[0][0]:.1f},{curve[0][1]:.1f} C "+coords
        extra=f' stroke-dasharray="{" ".join(map(str,dash))}"' if dash else ""
        self.parts.append(f'<path data-edge="{edge["id"]}" data-kind="{edge["kind"]}" d="{path}" fill="none" stroke="{color}" stroke-width="{width}"{extra} marker-end="url(#ar-{style})"><title>{escape(edge["kind"]+" · "+edge["explanation"])}</title></path>')
        if not self.pic:
            return
        a,b,c,d=curve
        steps=max(14,int((math.dist(a,b)+math.dist(b,c)+math.dist(c,d))/3))
        old=a
        distance=0
        for i in range(1,steps+1):
            t=i/steps; u=1-t
            new=tuple((u**3)*a[j]+3*u*u*t*b[j]+3*u*t*t*c[j]+t**3*d[j] for j in (0,1))
            if not dash or (distance%sum(dash))<dash[0]:
                self.pic.line((self.at(*old),self.at(*new)),fill=color,width=max(1,round(width)))
            distance+=math.dist(old,new); old=new
        theta=math.atan2(d[1]-c[1],d[0]-c[0]); length=7
        self.pic.polygon([self.at(*d)]+[self.at(d[0]-length*math.cos(theta+v),d[1]-length*math.sin(theta+v)) for v in (-.45,.45)],fill=color)


def card(draw,c):
    h=c["height"]
    color=c["ink"]
    draw.rect(0,0,W,h,"#fffefa",RULE,8)
    if c["terms"]:
        draw.parts.append("<desc>"+escape("Terms. "+" · ".join(c["terms"]))+"</desc>")
    draw.line([(1,12),(1,h-12)],color,3)
    for points in glyph_paths(c["glyph"]):
        draw.line([(x+15,y+15) for x,y in points],color,1.6)
    draw.text(35,25,c["status"].replace("_"," "),11,color,True)
    draw.text(130,25,c["kind"],11,QUIET)
    y=48
    for s in c["title"]:
        draw.text(15,y,s,17,INK,True)
        y+=21
    for s in c["summary"]:
        draw.text(15,y-1,s,12,color)
        y+=15
    draw.line([(15,y-8),(W-15,y-8)],RULE)
    for s in c["ids"]:
        draw.text(15,y+6,s,11,QUIET,mono=True)
        y+=14


def markers():
    return '<defs>'+''.join(f'<marker id="ar-{k}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto" markerUnits="strokeWidth"><path d="M0,0 L8,4 L0,8 Z" fill="{v[0]}"/></marker>' for k,v in LINE.items())+'</defs>'


def static(graph,cards,ranks,ids,mode,sha,raster=False):
    positions,bands,width,height,maxrank=layout(ids,cards,ranks,graph["bands"])
    edges=[e for e in graph["edges"] if e["from"] in positions and e["to"] in positions]
    meta={"graph_sha256":sha,"view":mode,"node_ids":list(positions),"edge_ids":[e["id"] for e in edges],"depth_rule":"longest supported dependency path on the proof-edge SCC condensation"}
    d=Draw(width,height,raster)
    d.parts.extend([f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img" aria-labelledby="title desc">',
                    '<title id="title">Institutional knowledge transfer</title>',
                    '<desc id="desc">Columns show supported dependency depth. Rows identify construction. Every line joins a recorded pair of nodes.</desc>',
                    '<metadata id="render-metadata">'+escape(dumps(meta))+'</metadata>',markers()])
    d.rect(0,0,width,height,BG)
    titles={"overview":"Institutional knowledge transfer","all":"Complete map of institutional knowledge transfer",
            "ancestry":"Why three symbols require two fixed bits","bridges":"Open bridges in communication and teaching"}
    d.text(24,43,titles[mode],30,serif=True)
    d.text(25,70,"Horizontal position counts supported prerequisites. Rows identify the kind of construction.",15,QUIET)
    for dep in range(maxrank+1):
        x=LEFT+dep*(W+GAP)
        d.text(x,104,"DEPTH "+str(dep),12,QUIET,True,True)
        d.line([(x,109),(x+W,109)],RULE)
    for b,label,y,h in bands:
        d.rect(0,y,width,h,("#ecefe7" if b%2==0 else BG))
        d.line([(0,y),(width,y)],RULE)
        for i,t in enumerate(wrap(label,128,15,True)):
            d.text(18,y+32+18*i,t,15,QUIET,True)
    for e in edges:
        u,v=e["from"],e["to"]
        d.path(connection(positions[u],positions[v],cards[u]["height"],cards[v]["height"],u==v),edge_style(e),e)
    for k,(x,y) in positions.items():
        c=cards[k]
        d.parts.append(f'<g data-node="{k}" data-depth="{ranks[k]}" data-band="{c["band"]}" data-x="{x}" data-y="{y}" data-width="{W}" data-height="{c["height"]}" transform="translate({x},{y})"><title>{escape(c["full"])}</title>')
        d.offset=x,y
        card(d,c)
        d.parts.append("</g>")
    d.offset=0,0
    d.text(22,height-9,f'{len(positions)} nodes · {len(edges)} links · {mode} view',11,QUIET,mono=True)
    d.parts.append("</svg>")
    return "\n".join(d.parts),d.im,meta


def render(graph_path,directory):
    from PIL import PngImagePlugin
    raw=graph_path.read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    graph=json.loads(raw)
    directory.mkdir(parents=True,exist_ok=True)
    cards=build_cards(graph)
    ranks=supported_ranks(graph)
    groups,focus=views(graph)
    for key,ids in groups.items():
        svg,img,meta=static(graph,cards,ranks,ids,key,sha,raster=key=="overview")
        stem="map" if key=="overview" else key
        (directory/f"{stem}.svg").write_text(svg,encoding="utf-8",newline="\n")
        if img:
            info=PngImagePlugin.PngInfo()
            info.add_text("svg_sha256",hashlib.sha256(svg.encode("utf-8")).hexdigest())
            for field in ("graph_sha256","view","node_ids","edge_ids","depth_rule"):
                val=meta[field]
                info.add_text(field,val if isinstance(val,str) else dumps(val))
            img.save(directory/"map.png",pnginfo=info,optimize=True)
    prepared={}
    for k,c in cards.items():
        draw=Draw()
        card(draw,c)
        prepared[k]={"html":"".join(draw.parts),"height":c["height"],"band":c["band"]}
    config={"graph_sha256":sha,"overview":groups["overview"],"default_ancestry":focus,"bridges":groups["bridges"],
            "ranks":ranks,"cards":prepared,"markers":markers(),"width":W,"gap":GAP,"left":LEFT,"top":TOP}
    template_root=OUT/"visualization"
    template=(template_root/"viewer.html.in").read_text(encoding="utf-8")
    html=template.replace("/* {{CSS}} */",(template_root/"viewer.css").read_text(encoding="utf-8"))
    html=html.replace("/* {{JS}} */",(template_root/"viewer.js").read_text(encoding="utf-8"))
    html=html.replace("{{GRAPH}}",json_script(graph)).replace("{{CONFIG}}",json_script(config))
    (directory/"map.html").write_text(html,encoding="utf-8",newline="\n")
    print(dumps({"sha256":sha,"nodes":len(cards),"edges":len(graph["edges"]),"views":{k:len(v) for k,v in groups.items()}}))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph",type=Path,default=OUT/"knowledge_graph.json")
    parser.add_argument("--output",type=Path,default=OUT/"visualization")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--check",action="store_true",help="Check the six exports against the graph without depending on fonts or Pillow.")
    mode.add_argument("--check-bytes",action="store_true",help="Rebuild and byte-compare all exports using the reference rendering environment.")
    args=parser.parse_args()
    if args.check:
        from validate import Page, parse, rendered_views
        raw=args.graph.read_bytes()
        graph=parse(raw)
        config=parse(Page((args.output/"map.html").read_text("utf-8")).scripts["map-config"])
        groups,focus=views(graph)
        if (config["overview"],config["bridges"],config["default_ancestry"]) != (groups["overview"],groups["bridges"],focus):
            raise SystemExit("Export selects different graph views")
        display=rendered_views(graph,args.output,hashlib.sha256(raw).hexdigest())
        print("PASS structural check of six exports:",dumps(display["views"]))
    elif args.check_bytes:
        require_reference_renderer()
        with TemporaryDirectory(prefix="institution-map-replay-") as tmp:
            dest=Path(tmp)
            render(args.graph,dest)
            exports={"map.html","map.svg","map.png","all.svg","ancestry.svg","bridges.svg"}
            if {p.name for p in dest.iterdir()} != exports:
                raise SystemExit("Regeneration did not produce all six reference exports")
            for path in sorted(dest.iterdir()):
                if path.read_bytes()!=(args.output/path.name).read_bytes():
                    raise SystemExit("Render differs: "+path.name)
        print("All six offline exports match the rendered graph.")
    else:
        render(args.graph,args.output)


"""Replay the institutional transfer audit against a private build of its pinned source closure."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

FORMAL = Path(__file__).resolve().parents[1]
OUTPUT = FORMAL.parents[1]
ROOT = OUTPUT.parents[3]
SOURCE = OUTPUT / "lean4/PartialSender.lean"
DARK = Path("experiments/institutional_dark_age")
PROMOTION = Path("atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/receipts/promotion")
ARCHIVE = Path("atlas/papers/004_cognitive_warfare_and_limits_of_knowing")
INST = ARCHIVE / "030_institutions_that_can_know"
BELL = ARCHIVE / "040_bell_positive_extensions_and_projection_residuals"
DAG = Path("dag/derivations")
CW = DAG / "cw_migration"
CENSUS = {
    "PrimitiveDifference": DAG / "01_pregenesis/lean_receipts/primitive_difference_verification.json",
    "RetentionAndRefusal": DAG / "integration/evidence/lean_receipts/retention_and_refusal_verification.json",
    "Reasoning.ReportDescent": DAG / "12_reasoning/evidence/lean_receipts/reasoning_report_descent_verification.json",
    "Reasoning.ReportClosure": DAG / "12_reasoning/evidence/lean_receipts/reasoning_report_closure_verification.json",
    "SideRecordMinimum": DAG / "09_information/evidence/lean_receipts/side_record_minimum_verification.json",
    "WitnessedDifference.SequentialRetention": DAG / "09_information/evidence/lean_receipts/wdp_sequential_retention_verification.json",
    "CognitiveWarfare.ObserverCompletion": CW / "evidence/lean_receipts/observer_completion_verification.json",
    "CognitiveWarfare.BenchmarkWarrant": CW / "evidence/lean_receipts/benchmark_warrant_verification.json",
    "CognitiveWarfare.Source.InstitutionsCore": CW / "evidence/lean_receipts/institutions_core_verification.json",
    "CognitiveWarfare.Source.MinimumRSI": CW / "evidence/lean_receipts/minimum_rsi_verification.json",
    "CognitiveWarfare.Source.PairwiseGlobalObstruction": CW / "evidence/lean_receipts/pairwise_global_obstruction_verification.json",
    "CognitiveWarfare.Source.AdaptiveQueries": CW / "evidence/lean_receipts/adaptive_queries_verification.json",
    "CognitiveWarfare.Paper003Bell": CW / "evidence/paper003_bell_verification.json",
}
EXPECTED_PIN = "leanprover/lean4:v4.33.0"
EXPECTED_COMMIT = "d8b18978322de05a8f3dba51ef03cf5461676c17"


def demand(check, why):
    if not check:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return digest(path.read_bytes())


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def rel(path):
    return path.relative_to(ROOT).as_posix()


def checked_hash(path, expected):
    actual = file_hash(path)
    demand(actual == expected, f"{path}: expected {expected}, got {actual}")
    return actual


def lines(path):
    return path.read_text(encoding="utf-8-sig").splitlines()


def theorem_header(text_lines, short):
    pat = re.compile(r"^\s*(?:private\s+)?theorem\s+" + re.escape(short) + r"(?:\s|\(|:|$)")
    starts = [i for i, line in enumerate(text_lines) if pat.search(line)]
    demand(len(starts) == 1, f"{short}: expected a unique declaration, found {starts}")
    start = starts[0]
    chunks = []
    for line in text_lines[start:]:
        chunks.append(line.partition(":=")[0].rstrip())
        if ":=" in line:
            break
    return {"line": start + 1, "source_signature": "\n".join(chunks).strip()}


def parse_axioms(out):
    reports = {}
    for match in re.finditer(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out):
        reports[match[1]] = sorted(s.strip() for s in (match[2] or "").split(",") if s.strip())
    return reports


def cmd(args, env=None, stdin=None, cwd=ROOT):
    proc = subprocess.run([str(a) for a in args], cwd=cwd, env=env, input=stdin,
                          encoding="utf-8", capture_output=True, timeout=180)
    if proc.returncode:
        raise RuntimeError(f"Command failed {args}\n{proc.stdout}\n{proc.stderr}")
    return (proc.stdout + proc.stderr).strip()


def run_record(args, env, stdin=None):
    out = cmd(args, env, stdin)
    return {"command": [str(a) for a in args], "exit_code": 0, "output": out,
            "input_sha256": digest(stdin.encode()) if stdin else None}


sys.path.insert(0, str(OUTPUT / "python"))
from editions import BASE, accepts, edition_path, failure_kind, git_file, resolve_at
from replay_receipts import execution_context, record_replay


def at_base(path, expected=None, role="file"):
    """Read historical bytes. Only an exact path or a same-digest relocation is usable."""
    found = resolve_at(BASE, path, expected)
    if not accepts(found):
        raise ValueError(f"{failure_kind(found, role)}: {path} at {BASE}")
    return found["data"]


def module_for(source):
    return ".".join(Path(source).relative_to("lean4").with_suffix("").parts)


def pinned_lean(executable):
    demand(executable, "Lean executable unavailable")
    demand(EXPECTED_PIN == (ROOT / "lean-toolchain").read_text().strip(), "Unexpected repository pin")
    # Resolve an elan proxy at the repository pin before changing the compiler's working directory.
    prefix = Path(cmd([executable, "--print-prefix"]))
    compiler = str(prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    version = cmd([compiler, "--version"])
    demand("version 4.33.0," in version and EXPECTED_COMMIT in version, version)
    return compiler, version


def project_imports(data, root):
    """These pinned modules have ordinary one-line imports. Lean resolves core imports itself."""
    result = []
    for line in data.decode("utf-8-sig").splitlines():
        match = re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+)", line)
        if match:
            for name in match[1].split("--")[0].split():
                path = "lean4/" + name.replace(".", "/") + ".lean"
                if (root / path).is_file():
                    result.append(path)
    return result


def build_library(lean, directory, roots, read_source, mirror=None, root=ROOT):
    """Elaborate the source closure in a new library with no external project objects on LEAN_PATH."""
    src, lib = directory / "src", directory / "lib"
    src.mkdir()
    lib.mkdir()
    env = {**os.environ, "LEAN_PATH": str(lib)}
    artifacts = {}

    def build(path):
        if path in artifacts:
            return
        data = read_source(path)
        source_hash = digest(data)
        if mirror is not None:
            checked_hash(mirror / path, source_hash)
        imports = project_imports(data, root)
        for dependency in imports:
            build(dependency)
        short = Path(path).relative_to("lean4")
        source = src / short
        target = (lib / short).with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        cmd([lean, "-R", ".", "-o", target, short.as_posix()], env, cwd=src)
        artifacts[path] = {"source_sha256": source_hash, "olean_sha256": file_hash(target),
                           "project_imports": imports}

    for path in roots:
        build(path)
    return env, artifacts


def preflight():
    if os.name == "nt":
        process_command = ["powershell.exe", "-NoProfile", "-Command",
                           "Get-Process -Name lake,lean,cargo,rustc,leanc -ErrorAction SilentlyContinue | "
                           "Select-Object ProcessName,Id | ConvertTo-Json -Compress; exit 0"]
        active = cmd(process_command)
    else:
        process_command = ["ps", "-A", "-o", "comm="]
        active = "\n".join(name for name in cmd(process_command).splitlines()
                            if Path(name.strip()).name in {"lake", "lean", "cargo", "rustc", "leanc"})
    demand(not active, "Another local compiler is active. Reuse its result or wait and replay later: " + active)
    return {"process_inventory_command": process_command, "active_compilers": [],
            "checked_existing_results": [
                "Registered source and import manifests listed in formal_canonical.json.",
                "Historical receipts bind the canonical sources. Only their scoped import closure is re-elaborated.",
                "The adapter and correction fixture are checked with those private imports."]}


def proof_info(module_names, decl_names):
    imports = ["import Lean"] + ["import " + mod for mod in sorted(module_names)]
    quoted = ", ".join("`" + n for n in sorted(decl_names))
    return "\n".join(imports) + """
open Lean Elab Command
run_cmd do
  let names : List Name := [""" + quoted + """]
  for name in names do
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true) | throwError "missing proof body {name}"
    let body := value.getUsedConstants.map Name.toString
    let typ := info.type.getUsedConstants.map Name.toString
    let axioms := (← collectAxioms name).map Name.toString
    let signature ← liftTermElabM <| Meta.ppExpr info.type
    logInfo (toJson (name.toString, signature.pretty, body, typ, axioms)).compress
"""


def decode_info(out):
    rows = {}
    for ln in out.splitlines():
        if not ln.startswith('["'):
            continue
        n, (signature, (body, (typ, ax))) = json.loads(ln)
        rows[n] = {"kernel_type": signature, "axioms": sorted(ax), "direct_body_constants": sorted(body),
                   "direct_type_constants": sorted(typ)}
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache-repo", type=Path,
                        help="Optional checkout for comparing source bytes. Its compiled objects are never imported.")
    parser.add_argument("--lean", default=shutil.which("lean"), help="Pinned Lean executable or elan proxy.")
    parser.add_argument("--record", action="store_true", help="Record the three successful runs and refresh their validation.")
    parser.add_argument("--mode", choices=("published", "current"), default="published",
                        help="published reads 245a3c53 and 18104e53; current reports drift and writes nothing")
    parser.add_argument("--revision", default="HEAD", help="Revision audited by --mode current")
    args = parser.parse_args()
    if args.mode == "current":
        if args.record:
            raise SystemExit("current mode does not write an edition report")
        from current_audit import current_report
        print(json.dumps(current_report(args.revision), indent=2))
        return
    with tempfile.TemporaryDirectory(prefix="institution-lean-") as directory:
        receipts = replay(args, Path(directory))
    if args.record:
        record_replay(receipts)


def replay(args, directory):
    claims = read(FORMAL / "claims.json")
    for claim in claims:
        loc = claim["source_locations"][0]
        actual_line = lines(ROOT / edition_path(loc["path"]))[loc["line"] - 1]
        demand(claim["source_statement"] in actual_line.strip(), f"Source excerpt drift in {claim['claim_id']}")
    decls = {d["name"]: d["path"] for c in claims if c["receipt_ids"] == ["IK-RCT-FORMAL-02"]
             for d in c["lean_declarations"]}
    all_claims = {c["claim_id"]: c for c in claims}
    process = preflight()
    lean, actual_version = pinned_lean(args.lean)
    base = {**execution_context([Path(__file__), SOURCE]), "toolchain": EXPECTED_PIN, "lean_version": actual_version}
    modules, coverage, expected = {}, {}, {}
    for mod, path in CENSUS.items():
        live = ROOT / path
        # The digest selects the historical blob. A later directory move with the same bytes resolves.
        raw_receipt = at_base(path.as_posix(), digest(live.read_bytes()) if live.is_file() else None)
        demand(live.is_file() and digest(live.read_bytes()) == digest(raw_receipt),
               f"{path.as_posix()}: working tree receipt is not the historical object")
        original = json.loads(raw_receipt)
        source = original["source"]
        demand(original["verified"] and original["toolchain"] == EXPECTED_PIN, str(path))
        demand(module_for(source) == mod, f"module/source mismatch in {path}")
        files = {source: original["source_sha256"], **original.get("direct_imports", {}), **original["import_closure"]}
        for f, h in files.items():
            demand(expected.setdefault(f, h) == h, "Conflicting registered source digests: " + f)
        modules[mod] = {"source": source, "source_sha256": original["source_sha256"],
                        "historical_receipt": path.as_posix(), "historical_receipt_sha256": file_hash(ROOT / path),
                        "historical_lean_version": original["lean_version"], "source_and_imports_checked": files,
                        "direct_imports": original.get("direct_imports", {}), "historical_theorems_in_module": original["theorems_checked"]}
        source_lines = lines(ROOT / source)
        for full, declared_path in decls.items():
            if declared_path != source:
                continue
            short = full.split(".")[-1]
            coverage[full] = {**theorem_header(source_lines, short), "module": mod,
                              "historical_axioms": sorted(original["dependencies"][short])}
    demand(set(coverage) == set(decls), "Unmapped canonical declarations")
    def pinned_source(path):
        registered = expected.get(path)
        raw = at_base(path, registered, role="import")
        demand(registered is None or digest(raw) == registered,
               "Registered digest differs from the source edition: " + path)
        return raw
    correction = (DARK / "lean4/InstitutionalCorrectionModel.lean").as_posix()
    fixture_imports = project_imports(pinned_source(correction), ROOT)
    env, artifacts = build_library(lean, directory, [*expected, *fixture_imports], pinned_source, args.cache_repo)
    inspect = proof_info(modules, decls)
    kernel = run_record([lean, "--stdin"], env, inspect)
    bodies = decode_info(kernel["output"])
    demand(set(bodies) == set(decls), "Incomplete compiled constant census")
    for name, data in bodies.items():
        demand(data["axioms"] == coverage[name]["historical_axioms"], "Axioms changed: " + name)
        demand(not any(x not in {"Quot.sound", "propext"} for x in data["axioms"]), "Unexpected axiom: " + name)
        coverage[name].update(data)
    receipt2 = {**base, "id": "IK-RCT-FORMAL-02", "state": "Fresh elaboration of the pinned project sources and inspection of their kernel declarations",
                "compiled_sources": artifacts, "modules": modules, "declarations": coverage,
                "proof_inspection": {"command": kernel["command"], "exit_code": 0, "input_sha256": kernel["input_sha256"],
                                     "method": "Lean Expr.getUsedConstants of value and type separately, and collectAxioms. Core constants and generated helpers are retained.",
                                     "proof_bodies_reelaborated": True},
                "scope": "Selected canonical declarations, their kernel types, proof dependencies and axioms on the audited source edition."}
    with tempfile.TemporaryDirectory() as temp:
        local_out = Path(temp) / "PartialSender.olean"
        target = run_record([lean, "-R", rel(SOURCE.parent), "-o", local_out, rel(SOURCE)], env)
        env_here = {**env, "LEAN_PATH": temp + os.pathsep + env["LEAN_PATH"]}
        names = {d["name"] for c in claims if c["receipt_ids"] == ["IK-RCT-FORMAL-01"] for d in c["lean_declarations"]}
        local_query = proof_info(["PartialSender"], names)
        info = decode_info(cmd([lean, "--stdin"], env_here, local_query))
        demand(set(info) == names == set(parse_axioms(target["output"])), "Local census incomplete")
        for name, dep in parse_axioms(target["output"]).items():
            demand(dep == info[name]["axioms"], "Locally elaborated and imported axiom sets disagree")
            allowed = ["propext"] if name.endswith(".two_unseen_cases") else []
            demand(allowed == dep, f"Local axiom bound changed: {name} {dep}")
        controls = """import PartialSender
open InstitutionalKnowledgeTransfer.PartialSender
example : Decodes [false,true] (fun x : Bool => (x, ())) id :=
  ⟨fun xs => some xs.1, fun _ _ => rfl⟩
example : Decodes [false,true] (fun x : Bool => ((), x)) id :=
  ⟨fun xs => some xs.2, fun _ _ => rfl⟩
example : Decodes ([] : List Empty) (fun _ => ()) (fun x => x) :=
  ⟨fun _ => none, fun _ h => nomatch h⟩
example : Decodes [true] (fun _ : Bool => ()) id := by
  refine ⟨fun _ => some true, ?_⟩
  intro x h
  cases h with
  | head => rfl
  | tail _ ht => cases ht
example : ¬ (∀ x : Bool, x = true) := fun h => Bool.noConfusion (h false)
example : ¬ Decodes [false,true] (fun _ : Bool => ((), ())) id :=
  two_unseen_cases (fun _ => ())
"""
        control_run = run_record([lean, "--stdin"], env_here, controls)
        receipt1 = {**base, "id": "IK-RCT-FORMAL-01", "state": "Fresh local elaboration and kernel checks",
                    "source": rel(SOURCE), "source_sha256": file_hash(SOURCE),
                    "preflight": process, "compiled_imports": {
                        f: artifacts[f] for f in sorted(set(modules["RetentionAndRefusal"]["source_and_imports_checked"]) |
                                                       set(modules["WitnessedDifference.SequentialRetention"]["source_and_imports_checked"]))},
                    "build": {**target, "command": [str(lean), "-R", rel(SOURCE.parent), "-o", "<temp>/PartialSender.olean", rel(SOURCE)]},
                    "fresh_declarations": {n: {**theorem_header(lines(SOURCE), n.split(".")[-1]), **data} for n,data in sorted(info.items())},
                    "boundary_control_run": {**control_run, "lean_stdin": controls, "terms": [
                        "Receiver prior alone resolves the two cases", "One sender bit resolves them",
                        "Empty case and answer types with None fallback", "One case permits a constant answer",
                        "Opposite Boolean targets are genuinely distinct", "Two constant observations produce an unsolvable loop"]},
                    "scope": "Fixed binary, deterministic, zero-error, paid word only. DER-11010 already supplies the graph, proper-coloring criterion and an optional lookup. This experiment composes DER-11 and DER-11010 in its one-message interface."}
    receipt3 = audit_editions(base, env, lean, artifacts, fixture_imports)
    print(f"{len(coverage)} existing declaration bodies; {len(info)} current declarations; "
          f"6 semantic controls; {len(all_claims)} source excerpts. All selected checks passed.")
    return {"formal_new.json": receipt1, "formal_canonical.json": receipt2, "formal_editions.json": receipt3}


def audit_editions(base, env, lean, artifacts, fixture_imports):
    inst_hashes = read(ROOT / INST / "lean4/source_hashes.json")
    for f, h in inst_hashes.items():
        checked_hash(ROOT / INST / f, h)
    archive_axioms = parse_axioms((ROOT / INST / "lean4/axiom_report.txt").read_text(encoding="utf-8-sig"))
    bell = read(ROOT / BELL / "axiom_census.json")
    b_source = "lean4/Bell/Extension.lean"
    checked_hash(ROOT / BELL / b_source, bell["sources"][b_source])
    missing_bell_sources = {}
    for f,h in bell["sources"].items():
        if not (ROOT / BELL / f).is_file():
            demand(f == "lean4/vendor/dependencies.tar.gz", "Unexpected missing Bell source " + f)
            missing_bell_sources[f] = h
            continue
        checked_hash(ROOT / BELL / f, h)
    history = read(ROOT / PROMOTION / "execution.json")
    submitted = read(ROOT / PROMOTION / "submitted_sources.json")
    checked_hash(ROOT / PROMOTION / "submitted_sources.zip", submitted["archive_sha256"])
    checked_hash(ROOT / PROMOTION / "native_stdout.zip", history["native_outputs"]["sha256"])
    queued = (DARK / "lean4/InstitutionalCorrectionModel.lean").as_posix()
    checks = {}
    with zipfile.ZipFile(ROOT / PROMOTION / "submitted_sources.zip") as z:
        for f,item in submitted["files"].items():
            demand(digest(z.read(f)) == item["sha256"], "Submitted source byte mismatch " + f)
        queued_bytes = z.read(queued)
    queued_lines = queued_bytes.decode("utf-8-sig").splitlines()
    with zipfile.ZipFile(ROOT / PROMOTION / "native_stdout.zip") as out:
        for name in ["institutional", "prexamples"]:
            entry = history["checks"][name]
            member = name + ".stdout"
            raw = out.read(member)
            demand(digest(raw) == history["native_outputs"]["files"][member] == entry["stdout_sha256"],
                   "Historical native stdout drift")
            demand(entry["exit_code"] == 0, name + " did not complete")
            checks[name] = dict(command=entry["command"], exit_code=0, stdout_sha256=digest(raw),
                                stdout_member=member, axioms=parse_axioms(raw.decode("utf-8-sig")))
    queued_names = ["blind_retry_operational_theorem", "blind_append_receipt_sound",
                    "longitudinal_auditor_transcript_indistinguishable"]
    queued_details = {}
    for n in queued_names:
        d = theorem_header(queued_lines, n)
        d["axioms"] = checks["institutional"]["axioms"]["Experiment.InstitutionalCorrectionModel." + n]
        queued_details[n] = d
    historical_active = at_base(queued).decode("utf-8-sig").splitlines()
    for n in queued_names:
        # The historical active file must not already be the submitted member. The working tree may be.
        demand(not any(line.startswith("theorem " + n) for line in historical_active),
               "Historical active source already contained " + n)
    checked_fix = ROOT / edition_path(queued)
    # The original institutional receipt does not bind the current source bytes. A fresh
    # small check of that single file supplies current evidence for IDA-C03.
    import_scope = {}
    pending = list(fixture_imports)
    while pending:
        path = pending.pop()
        if path not in import_scope:
            import_scope[path] = artifacts[path]
            pending.extend(artifacts[path]["project_imports"])
    local = run_record([lean, rel(checked_fix)], env)
    current_axioms = parse_axioms(local["output"])
    decl = "Experiment.InstitutionalCorrectionModel.stale_keep_refutes_schema_diagnosis"
    # The older file prints only some of its declarations. Request this exact statement when needed.
    if decl not in current_axioms:
        text = checked_fix.read_text(encoding="utf-8-sig") + "\n#print axioms " + decl + "\n"
        local = run_record([lean, "--stdin"], env, text)
        current_axioms = parse_axioms(local["output"])
    demand(decl in current_axioms and all(x in {"propext", "Quot.sound"} for x in current_axioms[decl]), decl)
    example_source = (DARK / "lean4/ObserverCompletionModel.lean").as_posix()
    checked_hash(ROOT / edition_path(example_source), history["sources_sha256"][example_source])
    for mod in ["fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean","fm/lean/Math/CognitiveWarfare/BenchmarkWarrant.lean",
                "fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean"]:
        checked_hash(ROOT / mod, history["sources_sha256"][mod])
    scoring = {}
    for short in ["rsi_unanchored_self_score_improves_while_adequacy_degrades", "rsi_self_trace_indistinguishable_from_adequate_update"]:
        full = "Experiment.ObserverCompletionModel." + short
        scoring[full] = {**theorem_header(lines(ROOT / edition_path(example_source)), short),
                         "axioms": checks["prexamples"]["axioms"][full]}
    return {**base, "id":"IK-RCT-FORMAL-03", "state":"Edition-specific source checks, with one current-source kernel run",
            "archived_institutions":{"receipt": (INST/"lean4/axiom_report.txt").as_posix(),
                "receipt_sha256": file_hash(ROOT/INST/"lean4/axiom_report.txt"), "toolchain": (ROOT/INST/"lean4/lean-toolchain").read_text().strip(),
                "source_inventory":inst_hashes, "source":(INST/"lean4/Core.lean").as_posix(),"historical_axioms":archive_axioms,
                "current_kernel_run":False,"construction":"Subtype of attained values, with Classical.choose selecting a preimage."},
            "archived_bell":{"receipt":(BELL/"axiom_census.json").as_posix(),"receipt_sha256":file_hash(ROOT/BELL/"axiom_census.json"),
                "toolchain":bell["toolchain"],"source":(BELL/b_source).as_posix(),"sha256":bell["sources"][b_source],
                "source_hashes_compared":len(bell["sources"]) - len(missing_bell_sources),
                "unavailable_manifest_inputs":missing_bell_sources,"scope_of_theorem_inspection":"One BELL-01 finite stochastic equivalence, relying on the historic build for imported mathematics",
                "declaration":"Bell.positive_extension_iff_local","historical_axioms":bell["declarations"]["Bell.positive_extension_iff_local"],
                "direct_source_body":["Bell.positive_extension_local","Bell.local_positive_extension"],"current_kernel_run":False},
            "historical_scoring":{"source":example_source,"source_sha256":history["sources_sha256"][example_source],"native_record":checks["prexamples"],
                                  "historical_declarations":scoring,"current_kernel_run":False},
            "active_correction":{"source":queued,"source_sha256":file_hash(checked_fix),"imports_checked":import_scope,
                                 "fresh_run":local,"checked_declaration":decl,"axioms":current_axioms[decl],
                                 "signature":theorem_header(lines(checked_fix),decl.split(".")[-1])},
            "queued_correction":{"source_archive":(PROMOTION/"submitted_sources.zip").as_posix(),"archive_sha256":submitted["archive_sha256"],
                "member":queued,"source_sha256":digest(queued_bytes),"historical_execution":(PROMOTION/"execution.json").as_posix(),
                "historical_execution_sha256":file_hash(ROOT/PROMOTION/"execution.json"),"native_record":checks["institutional"],
                "declarations":queued_details,
                "active_source_differs": file_hash(checked_fix) != digest(queued_bytes),
                "current_kernel_run":False}}


if __name__ == "__main__":
    main()


"""Record one replay against the audit edition and validate the resulting evidence bundle."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from editions import BASE, OUT, RECORDED_TRANSFER, ROOT, git


def execution_context(inputs):
    files = [*inputs, Path(__file__), Path(__file__).with_name("editions.py")]
    return {"source_revision": BASE, "execution_revision": git("rev-parse", "HEAD").decode().strip(),
            "execution_inputs": {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
                                 for f in files}}


def json_bytes(value, original):
    text = json.dumps(value, ensure_ascii=False, indent=2) + "\n"
    if b"\r\n" in original:
        text = text.replace("\n", "\r\n")
    return text.encode("utf-8")


def replace_bytes(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(data)
        except BaseException:
            f.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


def record_replay(records):
    # An OS file lock is released even if the recorder exits unexpectedly.
    key = hashlib.sha256(str(ROOT).encode()).hexdigest()
    lock = Path(tempfile.gettempdir()) / ("omega-transfer-" + key + ".lock")
    with lock.open("a+b") as guard:
        if os.name == "nt":
            import msvcrt
            guard.seek(0)
            msvcrt.locking(guard.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        manifest = OUT / "source_manifest.json"
        original = {OUT / "receipts" / name: (OUT / "receipts" / name).read_bytes() for name in records}
        updated = {p: json_bytes(records[p.name], old) for p, old in original.items()}
        original[manifest] = manifest.read_bytes()
        index = json.loads(original[manifest])
        by_path = {row["path"]: row for row in index["file_hashes"]}
        for p, data in updated.items():
            by_path[(RECORDED_TRANSFER / p.relative_to(OUT)).as_posix()].update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
        updated[manifest] = json_bytes(index, original[manifest])
        report = OUT / "validation_report.json"
        original[report] = report.read_bytes()
        try:
            for p, data in updated.items():
                replace_bytes(p, data)
            subprocess.run([sys.executable, "-B", str(OUT / "python/validate.py"), "--record"], check=True)
        except BaseException:
            for p, data in original.items():
                replace_bytes(p, data)
            raise


"""Audited transfer claims. Line numbers refer to the current manuscript of each volume."""


def claim(number, key, line, statement, terms, objects, limit, *, status="PROVED",
          standing="conditional_theorem_source_inspected", gap=None, quote=None,
          source_names=None, depends=(), cex=None):
    return dict(id=f"IK-CLM-{number:04}", key=key, line=line, statement=statement,
                terms=terms, objects=objects, limit=limit, status=status, standing=standing,
                gap=gap, quote=quote, source_names=source_names, depends=depends, cex=cex)


PROMOTIONS = [
    claim(101, "LGGR-PI-E4", 257,
          "In the declared Boolean triple carrier, locally green triples with opposite global verdicts have equal local dashboards and different signed defects.",
          ["Choose three Boolean verdicts and disclose only the local dashboard."],
          ["EvalTriple", "localDashboardPrimitiveDifference", "InvariantCongruent"],
          "The obstruction concerns these two questions and this report. A receiver supplied with the global bit has different total inputs."),
    claim(102, "LGGR-PI-E14", 266,
          "For all Boolean verdict triples x,y, equal defect packets and equal local absolute verdicts imply equal global verdicts. Equal packets and equal global absolute verdicts imply equal local verdicts.",
          ["Supply the finite defect packet and one identified absolute verdict under a common interpretation."],
          ["DefectPacket", "isLocalGreenTriple", "isGlobalGreenTriple"],
          "Obtaining and verifying the extra bit are separate tasks."),
    claim(103, "LGGR-PI-E16", 268,
          "No Boolean key on verdict triples has equality exactly equal to dashboard equality for (local product, global verdict). The raw dashboard has four classes. The defect/packet has three classes and separately also fails to fit one bit.",
          ["Choose the equality relation being encoded and a single Boolean field as the entire report."],
          ["EvalTriple", "diagnosticDashboardPrimitiveDifference", "DefectPacket", "Bool"],
          "The ledger conflates two quotients. The cited Lean theorem is the four-class dashboard claim. The eight-input enumeration in finite_receipt.json checks both class partitions.",
          gap="A formal reading of the three-class statement needs the packet equivalence and its own capacity argument."),
    claim(104, "LGGR-PI-I1", 368,
          "For every carrier-bounded Boolean evaluator, two traces with equal carrier values and different target verdicts force at least one discrepancy.",
          ["Both traces belong to the task domain. The response depends only on the carrier."],
          ["report map", "Boolean evaluator", "colliding trace pair"],
          "A protocol with an additional distinction may succeed."),
    claim(105, "LGGR-PI-F1", 389,
          "On a prespecified held-out family, compare global-failure prediction using pre-terminal historical defect features with prediction using local-pass features alone.",
          ["Choose sampling units, independent outcomes, held-out split, loss and feature-freeze time."],
          ["pre-terminal feature", "local-pass predictor", "held-out global verdict"],
          "An all-green eight-task sample cannot show improvement on predicting global failures.",
          status="CONJECTURE", standing="prospective_empirical_hypothesis",
          gap="Obtain held-out positive and negative outcomes, freeze both predictors before global scoring, and compare loss under the declared design.", source_names=[]),
    claim(106, "LGGR-PII-M3", 103,
          "A Boolean boundary record exists whose representation determines the global verdict and whose owner/time flags are true, while the conjunction of its two local verdicts differs from the global verdict.",
          ["Choose a representation containing the global verdict and provide the two closure flags."],
          ["PaperAE005.BooleanBoundary", "PaperAE005.weakBoundarySufficiency", "PaperAE005.evaluatorFactorization"],
          "The witness already stores the global bit. Its flags supply no independent institutional authorization."),
    claim(107, "LGGR-PII-M8", 187,
          "For every pair of realized traces having equal joint observations and different Boolean global verdicts, no global-verdict decoder on that observation quotient is correct on every trace.",
          ["Fix the two local observations. The readout is constant on the joint observation class."],
          ["PaperAE005.jointCarrier", "PaperAE005.jointCarrierPD", "ResidualQuotient"],
          "The theorem forms a mathematical pair. An institution additionally needs a route for obtaining and using it."),
    claim(108, "LGGR-PII-M9", 196,
          "If two traces have equal joint carrier, different global verdicts, and one passes the carrier-local checks, one trace has signed defect −1.",
          ["Local verdicts factor through separate carrier maps.", "One of the two traces is locally green."],
          ["PaperAE005.LocallyGreen", "PaperAE005.orgDeltaComposed", "PaperAE005.jointCarrier"],
          "Equal carriers transport local green to the other trace."),
    claim(109, "LGGR-PII-D1", 239,
          "For every Boolean governance record, the defined conjunction of representation, owner and timing readiness implies its owner-readiness field.",
          ["Supply the three readiness flags under declared interpretations."],
          ["PaperAE005.governancePrerequisitesSatisfied", "Boolean conjunction"],
          "Conjunction elimination checks the declared field.",
          gap="Supply evidence of which participants create and inspect the field under the institution's actual procedure."),
    claim(110, "LGGR-PIII-LGGR3-C08", 253,
          "For any setoid and Boolean evaluator that is the pullback of a function on its quotient, related elements receive equal verdicts.",
          ["Supply a setoid, quotient function and factorization equation."],
          ["Setoid", "Quotient", "Boolean evaluator"],
          "Manuscript Theorem 3 gives a representative-independent construction for the converse. The named Lean theorem proves the forward implication.",
          gap="The manuscript converse requires a separate quotient-lift construction for a Lean correspondence."),
    claim(111, "LGGR-PIII-LGGR3-C10", 278,
          "The schema assigns a common evaluator triple and role-specific fields across six named profiles. The inspected theorem gives the length of the role list.",
          ["Choose the six roles and a semantics for each field in the proposed system."],
          ["LGGR3.roles", "LGGR3.six_roles", "role-specific context fields"],
          "Counting six names provides no operational evidence of what six participants can share.",
          status="ASSUMED", standing="chosen_schema_with_list_count_only",
          gap="Bind each field to observations and permitted actions before interpreting roles as an institution."),
    claim(112, "LGGR-PIV-M1", 61,
          "Given a complete finite list of X, decidable answer equality, a default y₀:Y, projections Nat→X→Nat and D:X→Y, no stage supports D iff every stage has a same-report/different-answer pair on the list.",
          ["Choose complete state list, stage projections, decidable answer equality and off-image default."],
          ["LggrIV.FinDesc", "complete finite list", "stage collision"],
          "Each stage may fail on a different pair. No unforeseen context is silently included."),
    claim(113, "LGGR-PIV-M2", 82,
          "For each top element and finite list of self-maps of one carrier, pulling the element back along those maps gives a nonempty compatible thread ending at that element.",
          ["Supply the common carrier, top element and finite ordered transition maps."],
          ["LggrIV.pullThread", "LggrIV.consecutiveOk"],
          "General cofiltered compactness is an additional result cited by the manuscript."),
    claim(114, "LGGR-PIV-M7", 282,
          "For eta:X→Xhat, Rhat:Xhat→Prop and r:Xhat, ReflectionDescent eta Rhat r iff Rhat r and some x:X maps to r.",
          ["Specify completed validity and the comparison map from original states."],
          ["LggrIV.ReflectionDescent", "image of eta"],
          "The proof is definitional equality. A particular completed solution still needs a preimage.",
          gap="Exhibit an original state mapping to the proposed result or prove no such state exists."),
    claim(115, "LGGR-PV-LGR-T2", 59,
          "For each supplied evaluator family and defect cochain, all tallies vanish iff every watched component is in its measurement kernel.",
          ["Choose finite interfaces, seminormed fibers and the contractive measurement maps defining the scores."],
          ["ObserverVisibility.AllGreen", "ObserverVisibility.tally", "measurement kernel"],
          "Connecting a defect to actual institutional failure requires a measurement model."),
    claim(116, "LGGR-PV-LGR-MSC", 95,
          "On each supplied realizable set S where zero raw norm is equivalent to zero defect, all-green implies zero raw norm everywhere on S iff every member in the joint kernel is zero. The set identity S∩K={0} additionally uses 0∈S.",
          ["Supply realizable set S and a separating raw norm on S.", "Include 0 in S for equality to a singleton."],
          ["ObserverVisibility.AllGreen", "ObserverVisibility.jointKernel", "ObserverVisibility.rawNorm"],
          "Soundness is tested on realizable defects.", depends=(115,)),
    claim(117, "LGGR-PV-LGR-T4", 76,
          "For each finite-valued function of the score maximum or the three-score vector, some scale in the three-patch family gives all-zero scores and raw norm greater than the proposed bound.",
          ["Allow unbounded real scalings of this specific hidden nonzero defect.", "Use a finite-valued bound."],
          ["ObserverVisibility.ThreePatch.scaledDefect", "ObserverVisibility.ThreePatch.scoreVector", "ObserverVisibility.rawNorm"],
          "The argument uses this fixed linear witness and its unbounded scalings."),
    claim(118, "LGGR-PV-LGR-T6", 108,
          "A two-edge coupled system has both interfaces watched and a nonzero joint-kernel vector at each, although all-green on a realizable defect forces zero raw norm.",
          ["Choose equal edge defects induced by one site vector and complementary coordinate measurements."],
          ["ObserverVisibility.Coupled.coupledDefect", "ObserverVisibility.Coupled.carrier"],
          "Coupling of realizable defects allows joint soundness with individually deficient measurements."),
    claim(119, "LGGR-PVI-LGGRVI-C01", 66,
          "For all types X,O,V, q:X→O, f:O→V and x,y:X, q(x)=q(y) implies f(q(x))=f(q(y)).",
          ["Choose a deterministic postprocessor whose entire input is the observation."],
          ["observation map", "postprocessor", "equality"],
          "A fresh probe changes the total input. Computation may make a retained distinction usable."),
    claim(120, "LGGR-PVI-LGGRVI-C04", 132,
          "For all finite rational matrices Q and rational vectors x of compatible size, (QᵀQ)x=0 iff Qx=0.",
          ["Choose finite dimensions, a rational matrix and exact rational arithmetic."],
          ["LGGRVI.Mat", "LGGRVI.applyGram", "LGGRVI.mulVec"],
          "The paper's real SVD and range results have additional terms."),
    claim(121, "LGGR-PVI-LGGRVI-C06", 193,
          "For every finite rational matrix, vector x, nonzero rational step and coordinate i, the full sign-cube mean of the centered energy difference weighted by sign i equals coordinate i of QᵀQx.",
          ["Evaluate both displaced points for every sign vector under one known matrix.", "Use exact rational arithmetic and a nonzero step."],
          ["LGGRVI.energy", "LGGRVI.signSum", "LGGRVI.applyGram"],
          "The procedure uses query access at varied inputs. A shorter random sample needs its own error analysis."),
    claim(122, "LGGR-PVII-C-01", 37,
          "For all types X,A,B, p:X→A, q:X→B and x,y:X, p(x)=p(y) and q(x)≠q(y) rule out any D:A→B with D(p(z))=q(z) for every z:X.",
          ["Choose the total available report p and the required answer q on a named domain."],
          ["LggrVII.IsCollision", "LggrVII.FactorsThrough"],
          "This implication neither constructs a decoder from the absence of a collision nor attributes a task to a person."),
    claim(123, "LGGR-PVII-C-03", 45,
          "For every A-valued report, B-valued task with decidable equality and deterministic E:A→B, a same-report/different-answer pair forces E to disagree on at least one of its states.",
          ["Choose the whole report, a deterministic decoder and decidable answer equality."],
          ["LggrVII.IsCollision", "candidate verdict"],
          "The conclusion identifies an error on the pair without assuming a population distribution."),
    claim(124, "LGGR-PVII-C-08", 64,
          "The integer histories (0,1,0) and (0,1,2) share unsigned step report (1,1) and differ on the endpoint-within-one query.",
          ["Retain unsigned step magnitudes and choose the endpoint displacement question."],
          ["LggrVII.unsignedTwoStepReport", "LggrVII.endpointQueryBool", "LggrVII.IsCollision"],
          "Retaining signs repairs this pair under the given local order."),
    claim(125, "LGGR-PVII-C-12", 95,
          "For integers a≤b and z,m with a+b=2m, at least one doubled error at z is ≥b−a and both doubled errors at m equal b−a.",
          ["Use worst-case absolute error, integer targets and predictions, and supply an integer midpoint witness."],
          ["LggrVII.absInt", "integer midpoint", "two-point loss"],
          "For a=0,b=1 there is no integer midpoint. The optimal integer worst error is 1.",
          gap="Choose the prediction carrier explicitly. Handle odd width under integer actions or supply rational actions."),
    claim(126, "LGGR-PVII-S01", 99,
          "For an arbitrary chosen pair on one observation fiber, the paper equates its target separation with that fiber's full width. Targets 0,1,4 with the pair 0,1 contradict this equality.",
          ["Use a common report on three histories with targets 0, 1 and 4."],
          ["fixed report fiber", "arbitrary pair", "target range"],
          "A common output law implies half the pair separation is a lower bound on the larger expected absolute error. Picking extrema gives half the fiber width.",
          status="REFUTED", standing="counterexample_to_arbitrary_pair_width_equality",
          gap="Select two extrema and establish a common output law with finite expectations for the randomized extension.",
          quote="Under evidence-preserving recursion", source_names=[], cex="pair_width"),
    claim(127, "LGGR-PVII-C-13", 107,
          "For integers S,m,N,U,R,Gamma satisfying U=S+N, R=mN and Gamma≥U−R, U−R=S−(mN−N) and S−Gamma≤mN−N.",
          ["Supply the three integer premises.", "Construct a feasible normalized extension and a feasible packing for the interpreted contextual-fraction bound."],
          ["scaled mass", "packing inequality", "context family"],
          "The Lean theorem assumes the packing estimate and performs integer arithmetic.",
          gap="For each signed extension, construct a feasible local packing and prove the required mass lower bound."),
    claim(128, "LGGR-PVII-C-14", 111,
          "With integer scale 768 and supplied literals pack=540, negative mass=75, reference fraction=192 and reference negative mass=96, the declaration checks the scaled inequalities and reversed ranking.",
          ["Supply the four constants.", "Connect them to optimal programs for the two behaviors for the empirical-model interpretation."],
          ["scaled integers", "signed extension", "positive packing"],
          "The proof decides arithmetic on constants. A no-signalling behavior and optimizer are absent from its type.",
          gap="Check instance-bound primal and dual certificates for both measures on both behaviors. A communication collision supplies no Bell scenario."),
    claim(129, "LGGR-PVIII-C-01", 45,
          "For fixed p and q, each same-report/different-answer pair in a trace list remains a witness in every list containing its entries.",
          ["Hold the report and question maps fixed as the trace list extends."],
          ["LggrVIII.IsCollision", "LggrVIII.HasCollision", "list membership"],
          "A changed schema or fresh evidence can split an existing class."),
    claim(130, "LGGR-PVIII-C-07", 95,
          "For every integer budget and history, failure of PrefixBounded on H persists on every concatenation H++H' under the same policy.",
          ["Fix the initial reference, ordered integer history and every-prefix budget."],
          ["LggrVIII.PrefixBounded", "list concatenation"],
          "The endpoint-success and prefix-safety queries are different."),
    claim(131, "LGGR-PVIII-C-11", 177,
          "For three Boolean verdicts, eg=(e1&&e2), e1=true and e2=true imply eg=true and the two-stage evaluator defect equals zero.",
          ["Supply evaluator factorization eg=(e1&&e2) and both local passes."],
          ["LggrVIII.evalDefect2", "Boolean conjunction"],
          "The formal statement assumes evaluator factorization. It constructs none of the path, weight or proposal hypotheses G1–G4.",
          gap="Prove the factorization equation for the designated final check on every reachable trace of a proposed protocol."),
    claim(132, "LGGR-PVIII-C-12", 181,
          "The ledger's unqualified implication from a report collision with divergent global Booleans to a negative defect fails. Both locals false and global pair (false,true) give defects 0 and +1.",
          ["Choose one common report, divergent global verdicts, and both local-pass indicators false."],
          ["Boolean local verdict", "Boolean global verdict", "LggrVIII.streamingEvalDefect"],
          "The manuscript and Lean proof correctly require both traces to pass locally. The proof uses four Booleans.",
          status="REFUTED", standing="ledger_missing_local_green_counterexample",
          gap="Retain both local-green premises, or one with a common carrier-local evaluator.", source_names=[], cex="local_red"),
    claim(133, "LGGR-PVIII-C-13", 147,
          "All eight archived rows record both stages passing and global verdict true. Recomputing local product and signed defect yields eight local passes, eight global passes and eight zero defects.",
          ["Use recorded evaluator labels as inputs.", "Distinguish original-requirement access from transfer through an architect's message."],
          ["eight trace rows", "stage labels", "prompt and completion strings"],
          "These counts do not independently reproduce provider calls or hidden tests, establish held-out predictive advantage, or measure recipient learning.",
          status="CHECKED", standing="finite_archived_label_recomputation",
          gap="Archive independently runnable hidden tests and isolate the actual message received before measuring transfer.", source_names=[]),
    claim(134, "LGGR-PVIII-C-14", 163,
          "The four stored examples give a report collision on two rows, a prefix breach at 7 under budget 5 with final 3, a directed-cycle residual 4/3, and two distinct reports with the same validity query.",
          ["Use the recorded examples, edge orientation, budget, reports and queries."],
          ["handoff records", "prefix sums", "cycle potential", "enriched reports"],
          "In the fourth record task ID, preconditions and stable flag change together while the recorded query is constant. The four files lack full exchanges for independent live-origin verification.",
          status="CHECKED", standing="finite_archived_inputs_independently_recomputed",
          gap="Hold the downstream task constant between conditions and remove the task identifier to test the proposed schema repair.", source_names=[]),
]


"""Relocation passes; a changed digest, a missing object, and a stale import do not."""
import json

from current_audit import PR589_FAILURES, current_report
from editions import ARCHIVE, BASE, LGGR_ARCHIVE, OUT, RECORDED_ARCHIVE, RECORDED_LGGR, ROOT, accepts, failure_kind, resolve_at, sha

RECEIPT = "dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json"


def main():
    live = (ROOT / RECEIPT).read_bytes()
    moved = resolve_at(BASE, RECEIPT, sha(live))
    if not (moved["status"] == "relocated" and accepts(moved) and "/evidence/" not in moved["path"]):
        raise SystemExit(f"relocation failed: { {k: moved[k] for k in moved if k != 'data'} }")
    agents = (ROOT / "AGENTS.md").read_bytes()
    changed = resolve_at(BASE, "AGENTS.md", sha(agents))
    if accepts(changed) or changed["status"] != "changed":
        raise SystemExit(f"changed digest was accepted: {changed['status']}")
    missing = resolve_at(BASE, "dag/no-such-edition-object.json", "0" * 64)
    if accepts(missing) or missing["status"] != "missing":
        raise SystemExit(f"missing object was accepted: {missing['status']}")
    receipt = json.loads(resolve_at(BASE, moved["path"])["data"])
    source = next(iter(receipt["import_closure"]))
    stale = resolve_at(BASE, source, "ab" * 32)
    if accepts(stale) or failure_kind(stale, role="import") != "stale_import":
        raise SystemExit(f"stale import was accepted: {failure_kind(stale, role='import')}")
    print("PASS relocation; changed digest, missing object, and stale import rejected")
    print(f"relocated {RECEIPT} -> {moved['path']}")
    print(f"stale import {source}")
    manifest = json.loads((OUT / "source_manifest.json").read_text(encoding="utf-8"))
    for archive, recorded in ((ARCHIVE, RECORDED_ARCHIVE), (LGGR_ARCHIVE, RECORDED_LGGR)):
        archived = next(row for row in manifest["file_hashes"] if row["path"].startswith(f"{recorded}/"))
        relative = archived["path"].removeprefix(f"{recorded}/")
        current = (archive / relative).as_posix()
        moved_archive = resolve_at("HEAD", archived["path"], archived["sha256"])
        historical_archive = resolve_at(BASE, current, archived["sha256"])
        if (moved_archive["status"], moved_archive["path"]) != ("relocated", current):
            raise SystemExit("Current archive lookup lost its source binding")
        if (historical_archive["status"], historical_archive["path"]) != ("relocated", archived["path"]):
            raise SystemExit("Historical archive lookup lost its source binding")
    row = next(item for item in manifest["file_hashes"] if item["path"] == "AGENTS.md")
    at_head = resolve_at("HEAD", row["path"], row["sha256"])
    at_base = resolve_at(BASE, row["path"], row["sha256"])
    if at_head["status"] != "changed" or at_head["revision"] != "HEAD" or at_base["status"] != "exact":
        raise SystemExit("AGENTS.md no longer separates HEAD from the historical base")
    report = current_report("HEAD")
    if report["revision"] != "HEAD" or report["edition_report_written"] is not False:
        raise SystemExit("current report is not an unwritten HEAD audit")
    if report["historical_failures_from_pr_589"] != list(PR589_FAILURES):
        raise SystemExit("the three #589 failures were dropped")
    got = next((item for item in report["changed_bytes"] if item["path"] == row["path"]), None)
    expected = {"path": row["path"], "recorded_sha256": row["sha256"], "live_sha256": at_head["sha256"],
                "bytes": len(at_head["data"]), "revision": "HEAD"}
    if got != expected:
        raise SystemExit(f"HEAD manifest row was not resolved in HEAD: {got}")
    historical = resolve_at(BASE, RECEIPT, sha(live))
    listed = [item for item in report["moved_paths"] if item["path"] == RECEIPT]
    if historical["status"] != "relocated" or listed != [{
            "path": RECEIPT, "resolved_path": historical["path"], "sha256": sha(live), "revision": BASE}]:
        raise SystemExit(f"historical relocation was replaced: {listed}")
    print("PASS current HEAD audit resolves manifest rows in HEAD")


if __name__ == "__main__":
    main()


"""Compile two editions with the same theorem name and axiom set, then check the imported type."""
import argparse
import os
from pathlib import Path
import shutil
import tempfile
from unittest.mock import patch

from replay import build_library, cmd, demand, parse_axioms, pinned_lean, preflight


def run(lean, temporary):
    mirror = temporary / "mirror"
    cache = mirror / ".lake/build/lib/lean"
    cache.mkdir(parents=True)
    source = mirror / "lean4"
    source.mkdir()
    claim = source / "Claim.lean"
    value = source / "Value.lean"
    old_env = {**os.environ, "LEAN_PATH": str(cache)}

    def edition(n):
        value.write_text(f"def fixtureValue : Nat := {n}\n", encoding="utf-8")
        claim.write_text(f"import Value\ntheorem fixtureClaim : fixtureValue = {n} := rfl\n", encoding="utf-8")

    def probe(n, env):
        text = f"import Claim\nexample : fixtureValue = {n} := fixtureClaim\n#print axioms fixtureClaim\n"
        demand(parse_axioms(cmd([lean, "--stdin"], env, text)) == {"fixtureClaim": []}, "fixture axiom list")

    edition(0)
    for name in ("Value", "Claim"):
        cmd([lean, "-R", ".", "-o", cache / (name + ".olean"), name + ".lean"], old_env, cwd=source)
    edition(1)
    probe(0, old_env)  # The cached theorem still has the previous type.
    fresh = temporary / "fresh"
    fresh.mkdir()
    with patch.dict(os.environ, {"LEAN_PATH": str(cache)}):
        env, artifacts = build_library(lean, fresh, ["lean4/Claim.lean"], lambda p: (mirror / p).read_bytes(), mirror, mirror)
    demand(set(artifacts) == {"lean4/Claim.lean", "lean4/Value.lean"}, "missing fixture dependency")
    probe(1, env)
    print("PASS stale module and dependency excluded. The imported fixtureClaim has the restored source type.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"), required=not shutil.which("lean"))
    args = parser.parse_args()
    preflight()
    with tempfile.TemporaryDirectory(prefix="institution-stale-") as work:
        compiler, _ = pinned_lean(args.lean)
        run(compiler, Path(work))


"""Truth table for a collective operation and the five scope propositions."""
from itertools import product
from corpus import OUT, ROOT, new, write, digest

def main():
    src=OUT/"audit/protocol/Attribution.md"
    rows=[[a,b,a & b] for a,b in product((0,1),repeat=2)]
    def split(i):
        return [[x,y] for j,x in enumerate(rows) for y in rows[j+1:] if x[i]==y[i] and x[2]!=y[2]]
    if not (len(split(0))==len(split(1))==1 and sum(z for a,b,z in rows)==1):
        raise ValueError("The two private cuts must each have a split target.")
    write(OUT/"receipts/collective.json",dict(rows=rows,columns=["Alice's private bit","Bob's private bit","institutional output"],
          alice_splits=split(0),bob_splits=split(1),gate="contacts in series",output_observed_by_members=False,correct=4,
          source_sha256=digest(OUT/"python/theses.py"),command="python -B python/theses.py",exit_code=0))
    rows=[]
    for i,(excerpt,what,st,lim,gap) in enumerate([
        ("Interpersonal transmission during the test is necessary","Every individually competent recipient must receive a message from another actor during the test.","REFUTED","Silent retained competence is a counterexample.",""),
        ("Interpersonal transmission is sufficient","Every delivered message suffices for aligned, novel application of its task rule.","REFUTED","Correct copying leaves a table-only learner unable to answer a novel question.",""),
        ("Knowing requires an activity","All acts of knowing, including ones with no later use observable at this interface, require an activity that could affect later action.","UNRESOLVED","Usable task-relative discrimination has an operational test; the unrestricted reading has no supplied criterion.","A criterion for latent activity outside the performance test must be independently specified."),
        ("An interface attribution is warranted","For every deterministic guaranteed-correct attribution, equal complete evidence implies equal attributed values on the declared cases.","PROVED","Necessity by substitution. Individual experience is a different target.",""),
        ("A permitted collective operation","There is a four-case, two-member, distributed decision procedure correct on every case while neither member has a total decision decoder on their own observations.","CHECKED","On these terms the physically implementable series operation acts; giving either participant output feedback changes the claim.",""),
    ],1):
        r=new(9+i,"Sharing and knowing",src,excerpt,what,"","","Specified participation window|Fixed meaning of sharing|Declared action or attribution target",st,
              "finite counterexample" if st=="REFUTED" else "explicit operational test" if st=="CHECKED" else "scoped reasoning",lim,gaps=([gap] if gap else []))
        if i in (1,2): r["counterexample_ids"]=["IK-CEX-SILENT" if i==1 else "IK-CEX-COPY"]
        if i==5: r["participant_counts"]=[2]
        rows.append(r)
    write(OUT/"audit/protocol/theses.json",rows)
if __name__=="__main__": main()


"""Independently check the exported investigation and its source and render receipts.

Run from any directory. The default checks an existing report without writing.
--record replaces validation_report.json after running the same checks.
The validator uses Python's standard library and the local Git object database.
"""
import argparse
import copy
import csv
import hashlib
import json
import math
import re
import struct
import subprocess
import sys
import xml.etree.ElementTree as ET
import zipfile
import zlib
from collections import Counter, defaultdict
from editions import BASE, PUBLISHED, RECORDED_TRANSFER, accepts, edition_path, git_blob, resolve_at
from functools import cache
from html.parser import HTMLParser
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit


OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[3]
LOCAL = RECORDED_TRANSFER.as_posix()
DERIVATIONS = {"assumes", "uses-definition", "proved-from", "specializes"}
INCOMPLETE = {"CONJECTURE", "UNRESOLVED", "INACCESSIBLE", "REPORTED"}
FIELDS = ("claim_id", "paper", "source_statement", "formal_statement", "existing_claim_ids",
          "existing_dag_ids", "canonical_package_custody", "new_graph_node_id", "lean_declarations",
          "status", "claimed_source_status", "evidence_kind", "verification_state", "receipt_ids", "gap_ids")


class Invalid(ValueError):
    pass


def require(ok, detail):
    if not ok:
        raise Invalid(detail)


def same(got, expected, where):
    if got != expected:
        raise Invalid(f"{where}: {str(got)[:135]} differs from {str(expected)[:135]}")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decode_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key}")
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=decode_pairs)


def read(path):
    return parse(path.read_bytes())


@cache
def names(folder):
    return {p.name for p in folder.iterdir()}


@cache
def source(rel):
    """Only portable, case-exact paths within this checkout can identify a source."""
    require(isinstance(rel, str) and bool(rel), f"missing source path {rel!r}")
    parts = PurePosixPath(rel)
    require(parts.as_posix() == rel and not parts.is_absolute() and
            not ({"..", "."} & set(parts.parts)) and not re.search(r"[\\:]", rel), f"invalid source path {rel}")
    path = ROOT
    for part in edition_path(parts).parts:
        require(part in names(path), f"missing or wrongly capitalized source {rel}")
        path /= part
    require(path.resolve().is_relative_to(ROOT) and path.is_file(), f"unavailable source {rel}")
    return path


@cache
def lines(rel):
    return source(rel).read_text("utf-8-sig").splitlines()


@cache
def digest(rel):
    return sha(source(rel).read_bytes())


def keyed(rows, key, place):
    result = {}
    for row in rows:
        value = row[key]
        require(value not in result, f"{place}: duplicate {key} {value}")
        result[value] = row
    return result


def unique(seq, place):
    require(len(seq) == len(set(seq)), f"{place}: duplicate reference")
    return set(seq)


def schema(value, spec, path="graph"):
    """Implement exactly the vocabulary used by the supplied JSON Schema. Reject new keywords."""
    known = {"$schema", "$id", "title", "description", "type", "const", "pattern", "items",
             "required", "properties", "enum", "minItems", "minLength", "minimum", "maximum"}
    require(set(spec) <= known, f"{path}: unsupported schema keywords {set(spec) - known}")
    types = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool}
    if "type" in spec:
        require(type(value) is types[spec["type"]], f"{path}: expected {spec['type']}")
    if "const" in spec:
        same(value, spec["const"], path)
    if "enum" in spec:
        require(value in spec["enum"], f"{path}: unknown enum value {value}")
    if "pattern" in spec:
        require(re.search(spec["pattern"], value), f"{path}: invalid identifier {value}")
    for key in ("minLength", "minItems"):
        if key in spec:
            require(len(value) >= spec[key], f"{path}: below {key}")
    if "minimum" in spec or "maximum" in spec:
        require(spec.get("minimum", -math.inf) <= value <= spec.get("maximum", math.inf), f"{path}: outside range")
    if "items" in spec:
        for i, item in enumerate(value):
            schema(item, spec["items"], f"{path}[{i}]")
    for key in spec.get("required", ()):
        require(key in value, f"{path}: missing {key}")
    for key, constraint in spec.get("properties", {}).items():
        if key in value:
            schema(value[key], constraint, f"{path}.{key}")


def components(vertices, pairs):
    """Independent Tarjan SCC on the raw directed relation, including isolated vertices and loops."""
    graph = {v: [] for v in vertices}
    for a, b in pairs:
        require(a in graph and b in graph, f"dangling edge {a} to {b}")
        graph[a].append(b)
    visit_order, lowest, active, stack, found = {}, {}, set(), [], []

    def visit(v):
        visit_order[v] = lowest[v] = len(visit_order)
        active.add(v)
        stack.append(v)
        for w in graph[v]:
            if w not in visit_order:
                visit(w)
                lowest[v] = min(lowest[v], lowest[w])
            elif w in active:
                lowest[v] = min(lowest[v], visit_order[w])
        if lowest[v] == visit_order[v]:
            group = set()
            while True:
                w = stack.pop()
                group.add(w)
                active.remove(w)
                if w == v:
                    break
            if len(group) > 1 or v in graph[v]:
                found.append(group)
    for v in graph:
        if v not in visit_order:
            visit(v)
    return found


def cycles(vertices, pairs_with_ids, report, place):
    pairs = [(a, b) for a, b, _ in pairs_with_ids]
    expected = {}
    for group in components(vertices, pairs):
        expected[tuple(sorted(group))] = sorted(i for a, b, i in pairs_with_ids if a in group and b in group)
    actual = {}
    for row in report:
        group = tuple(sorted(unique(row["members"], place)))
        require(group not in actual, f"{place}: duplicate cycle")
        actual[group] = sorted(row["internal_edges"])
    same(actual, expected, place)
    return len(actual)


def graphs(g):
    ns = keyed(g["nodes"], "id", "nodes")
    es = keyed(g["edges"], "id", "edges")
    cs = keyed(g["claims"], "claim_id", "claims")
    ts = keyed(g["terms"], "term_id", "terms")
    obs = keyed(g["obligations"], "id", "obligations")
    rs = keyed(g["receipts"], "id", "receipts")
    require(set(ns).isdisjoint(cs) and set(es).isdisjoint(set(ns) | set(cs)), "colliding graph ID namespaces")
    same(Counter(n["claim_id"] for n in ns.values() if "claim_id" in n), Counter(cs.keys()), "one node per claim")
    incoming = defaultdict(list)
    triples = set()
    for e in es.values():
        a, b, k = e["from"], e["to"], e["kind"]
        require(a in ns and b in ns, f"{e['id']}: missing endpoint")
        require((a, b, k) not in triples, f"{e['id']}: duplicate relation")
        triples.add((a, b, k))
        incoming[b].append(e)
        if e["proof_path"]:
            require(k in DERIVATIONS, f"{e['id']}: {k} cannot establish a proof dependency")
            require(ns[a]["status"] not in INCOMPLETE | {"OWED", "OPEN", "RECORD", "REGISTRY", "SOURCE ID",
                    "WITNESS", "REFUTED", "CHECKED"}, f"{e['id']}: unsupported proof premise {a}")
    cycle_count = cycles(ns, [(e["from"], e["to"], e["id"]) for e in es.values()], g["raw_cycles"], "raw SCC")
    for c in cs.values():
        k, node, status = c["claim_id"], c["new_graph_node_id"], c["status"]
        require(node in ns and ns[node].get("claim_id") == k, f"{k}: wrong claim node")
        same(ns[node]["status"], status, f"{k} node status")
        require(ns[node]["kind"] != "primitive", f"{k}: claim classified as primitive")
        if status in INCOMPLETE | {"REFUTED"}:
            require(c["gap_ids"], f"{k}: missing obligation")
        if status == "REFUTED":
            require(c["counterexample_ids"], f"{k}: missing counterexample")
        if status == "CHECKED":
            require(ns[node]["kind"] == "finite check" and any(r in c["receipt_ids"] for r in
                    ("IK-RCT-GROUP", "IK-RCT-CONTACTS", "IK-RCT-ADVERSARY", "IK-RCT-LGGR", "IK-RCT-BOUND")),
                    f"{k}: finite check lacks an executable witness")
        if status in INCOMPLETE:
            require(ns[node]["kind"] in {"interpretation", "empirical claim", "obligation"},
                    f"{k}: incomplete claim appears as an established result")
        if status == "PROVED":
            require(ns[node]["kind"] == "theorem", f"{k}: a proof is labeled as {ns[node]['kind']}")
            require(c["lean_declarations"] or "IK-RCT-WRITTEN" in c["receipt_ids"] or
                    ("IK-RCT-ADVERSARY" in c["receipt_ids"] and c["source_locations"][0]["path"] ==
                     LOCAL + "/audit/adversary/README.md" and c.get("receipt_keys")),
                    f"{k}: theorem without a declaration or written proof")
            require(c["evidence_kind"] not in {"finite executable check", "source_hypothesis", "definition"},
                    f"{k}: method gives no theorem")
        for field in ("claimed_source_status", "audited_standing", "evidence_kind", "verification_state",
                      "proof_method", "mapping_note"):
            require(isinstance(c[field], str) and c[field].strip(), f"{k}: missing {field}")
        for field, allowed in (("gap_ids", obs), ("counterexample_ids", ns), ("receipt_ids", rs),
                               ("term_ids", ts), ("proof_dependencies", cs)):
            require(unique(c[field], f"{k} {field}") <= allowed.keys(), f"{k}: unknown {field}")
        edges = incoming[node]
        same(unique(c["dependency_edge_ids"], k), {e["id"] for e in edges}, f"{k} incoming edges")
        for field, kind in (("receipt_ids", "checked-by"), ("gap_ids", "proposed-bridge")):
            for parent in c[field]:
                require((parent, node, kind) in triples, f"{k}: missing {kind} for {parent}")
        for ce in c["counterexample_ids"]:
            require(ce.startswith("IK-CEX-") and ns[ce]["kind"] == "finite check" and
                    ns[ce].get("receipt_ids") and set(ns[ce]["receipt_ids"]) <= rs.keys(),
                    f"{k}: unbound counterexample {ce}")
            kind = "contradicts" if status == "REFUTED" else "checked-by"
            require((ce, node, kind) in triples, f"{k}: wrong edge for {ce}")
        for p in c["proof_dependencies"]:
            require(any(e["from"] == cs[p]["new_graph_node_id"] and e["kind"] == "proved-from" and
                        e["proof_path"] for e in edges), f"{k}: missing typed proof premise {p}")
        claim_parents = {ns[e["from"]]["claim_id"] for e in edges if e["proof_path"] and
                         e["kind"] == "proved-from" and "claim_id" in ns[e["from"]]}
        same(claim_parents, set(c["proof_dependencies"]), f"{k} unregistered proof dependencies")
        referenced = {(d["path"], d["name"]) for d in c["lean_declarations"]}
        refs = set()
        for e in edges:
            n = ns[e["from"]]
            if "declaration" in n:
                refs.add((n["source"]["path"], n["declaration"]))
                if e["proof_path"]:
                    require(status == "PROVED" and e["kind"] in {"proved-from", "specializes"},
                            f"{k}: inappropriate proof link to {n['declaration']}")
        same(refs, referenced, f"{k} declaration nodes")
        for f, attr in (("existing_claim_ids", "existing_claim_id"), ("existing_dag_ids", "existing_dag_id")):
            ids = {ns[e["from"]][attr] for e in edges if e["kind"] == "cited-by" and attr in ns[e["from"]]}
            if f == "existing_dag_ids" and c.get("canonical_package_custody"):
                custody = c["canonical_package_custody"]
                expected = set(c[f]) | set(custody if isinstance(custody, list) else [custody])
            else:
                expected = set(c[f])
            same(ids, expected, f"{k} {f} citations")
    for t in ts.values():
        tid = t["term_id"]
        same(ns[tid]["status"], t["standing"].upper(), f"{tid} node standing")
        require(t["holds_on"], f"{tid}: unused term")
        if t["standing"] == "owed":
            require(not re.search(r"\ballowed\b", t["term"], re.I) or
                    re.search(r"\bowed\b", t["term"], re.I), f"{tid}: 'allowed' misclassified as 'owed'")
        if t["standing"] == "forced":
            p = cs[t["forced_by"]]
            require(p["status"] == "PROVED" and (p["new_graph_node_id"], tid, "proved-from") in triples,
                    f"{tid}: forced term without a proved premise")
        same(unique(t["holds_on"], tid), {k for k, c in cs.items() if tid in c["term_ids"]}, tid)
        for cid in t["holds_on"]:
            c = cs[cid]
            expected_kind = "uses-definition" if t["standing"] == "forced" else "assumes"
            require((tid, c["new_graph_node_id"], expected_kind) in triples, f"{cid}: missing term {tid}")
    for c in cs.values():
        labels = {ts[tid]["term"] for tid in c["term_ids"]}
        require(set(c["required_terms"]) <= labels, f"{c['claim_id']}: required term missing from graph")
    for o in obs.values():
        oid = o["id"]
        require(ns[oid]["kind"] == "obligation" and ns[oid]["status"] == "OPEN" and all(
            o[field] for field in ("category", "missing", "completion_criterion", "proposed_test", "dependent_claim_ids")),
            f"{oid}: incomplete obligation")
        same(unique(o["dependent_claim_ids"], oid), {k for k, c in cs.items() if oid in c["gap_ids"]}, oid)
    return {"nodes": len(ns), "edges": len(es), "claims": len(cs), "terms": len(ts),
            "obligations": len(obs), "receipts": len(rs), "raw_scc_cycles": cycle_count,
            "by_status": dict(sorted(Counter(c["status"] for c in cs.values()).items()))}


def ledgers(g):
    for field, file in (("claims", "claims.yaml"), ("terms", "terms_ledger.yaml"), ("obligations", "obligations.yaml")):
        same(read(OUT / file), g[field], file)
    with (OUT / "claim_map.csv").open(encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        same(tuple(reader.fieldnames), FIELDS, "claim_map.csv header")
        csv_rows = keyed(reader, "claim_id", "CSV")
    same(set(csv_rows), {c["claim_id"] for c in g["claims"]}, "CSV claim IDs")
    enriched = {"dependency_edge_ids", "receipt_ids", "gap_ids", "counterexample_ids", "term_ids",
                "new_graph_node_id", "audit_record"}
    audits = sorted((OUT / "audit").glob("*/claims.json")) + [OUT / "audit/protocol/theses.json"]
    rows = keyed((dict(row, audit_record=(RECORDED_TRANSFER / p.relative_to(OUT)).as_posix()) for p in audits for row in read(p)),
                 "claim_id", "original audit rows")
    same(set(csv_rows), set(rows), "all substantive audit rows have claims")
    for c in g["claims"]:
        cid = c["claim_id"]
        same(c["audit_record"], rows[cid]["audit_record"], f"{cid} audit owner")
        for field, v in rows[cid].items():
            if field not in enriched:
                same(c[field], v, f"{cid} audited {field}")
        for field in FIELDS:
            expected = c.get(field)
            encoded = csv_rows[cid][field]
            if isinstance(expected, (dict, list)):
                same(parse(encoded), expected, f"{cid} CSV {field}")
            else:
                same(encoded, "" if expected is None else expected, f"{cid} CSV {field}")
    return {"source_audit_rows": len(rows), "csv_rows": len(csv_rows), "matching_yaml_ledgers": 3}


def check_file(row):
    rel = row["path"]
    same(digest(rel), row["sha256"], f"{rel} SHA-256")
    if "bytes" in row:
        same(source(rel).stat().st_size, row["bytes"], f"{rel} byte count")


def span(loc):
    rel, start = loc["path"], loc["line"]
    end = loc.get("end_line", start)
    text = lines(rel)
    require(type(start) is int and type(end) is int and 0 < start <= end <= len(text),
            f"{rel}: invalid source span {start}–{end}")
    return "\n".join(text[start - 1:end])


def quotation(c):
    # The first citation locates the excerpt. A second citation can be a separately worded corroboration.
    loc = c["source_locations"][0]
    target = " ".join(c["source_statement"].split())
    first = " ".join(span(loc).split())
    later = " ".join(" ".join(lines(loc["path"])[loc["line"]:loc["line"] + 12]).split())
    joined = first + " " + later
    require(target in first or (target in joined and joined.index(target) < len(first)),
            f"{c['claim_id']}: quoted words absent at {loc['path']}:{loc['line']}")
    for loc in c["source_locations"][1:]:
        span(loc)


TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')
DECL = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|inductive|axiom|instance)\s+([\w'.]+)")


@cache
def lean(rel):
    """Keep source line numbers while masking comments (including nested comments) and string literals."""
    raw = "\n".join(lines(rel))
    chars = list(raw)
    i = depth = 0
    while i < len(raw):
        if depth:
            if raw.startswith("/-", i):
                chars[i:i + 2] = "  "
                depth += 1
                i += 2
            elif raw.startswith("-/", i):
                chars[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if raw[i] != "\n":
                    chars[i] = " "
                i += 1
        else:
            tok = TOKEN.search(raw, i)
            if tok is None:
                break
            start, i = tok.span()
            chars[start:i] = ["\n" if ch == "\n" else " " for ch in raw[start:i]]
            if tok.group() == "/-":
                depth = 1
    require(not depth, f"{rel}: unclosed Lean comment")
    clean = "".join(chars).splitlines()
    stack, names_at = [], {}
    for n, line in enumerate(clean, 1):
        words = line.strip().split()
        if not words:
            continue
        if words[0] in {"namespace", "section"}:
            stack.append(words[1] if words[0] == "namespace" and len(words) > 1 else "")
        elif words[0] == "end" and stack:
            stack.pop()
        else:
            decl = DECL.match(line)
            if decl:
                ident = decl[2]
                full = ident.removeprefix("_root_.") if ident.startswith("_root_.") else ".".join(
                    [name for name in stack if name] + [ident])
                names_at[n] = (full, decl[1])
    return clean, names_at


def declaration(row, selected=False):
    key, rel, start = row["name"], row["path"], row["line"]
    clean, names_at = lean(rel)
    require(start in names_at and names_at[start][0] == key, f"{rel}:{start}: no declaration named {key}")
    if not selected:
        return
    same(digest(rel), row["source_sha256"], f"{key} source")
    last = row["last_line"]
    require(start <= last <= len(lines(rel)), f"{key}: bad declaration span")
    fragment = "\n".join(lines(rel)[start - 1:last]).rstrip()
    same(sha(fragment.encode()), row["declaration_sha256_lf"], f"{key} declaration digest")
    lexical = "\n".join(clean[start - 1:last])
    placeholders = re.findall(r"\b(?:sorry|admit|sorryAx)\b", lexical)
    same(placeholders, row["direct_placeholders"], f"{key} direct placeholders")
    same(bool(re.search(r"\bClassical\.(?:choice|choose)\b", lexical)), row["direct_choice"], f"{key} direct choice")
    imports = [l.strip().split(maxsplit=1)[1].strip() for l in clean if l.lstrip().startswith("import ")]
    same(imports, row["imports"], f"{key} imports")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


@cache
def git_index(revision):
    index = {}
    for line in git("ls-tree", "-r", "-t", "-z", revision).split(b"\0"):
        if line:
            meta, name = line.split(b"\t", 1)
            _, kind, ident = meta.decode().split()
            index[name.decode()] = (kind, ident)
    return index


def histories(g, m):
    ctx = read(OUT / "receipts/editions.json")
    current, named = g["source_revision"], g["secondary_revision"]
    same((current, named), (m["working_revision"], m["named_source_revision"]), "recorded revisions")
    same((current, named), (ctx["working_revision"], ctx["named_source_revision"]), "edition receipt")
    same(ctx["external_inputs"], m["task_documents"], "supplied input identities")
    same(m["initial_worktree"], ctx["state_before_work"], "initial worktree")
    same(m["working_toolchain"], source("lean-toolchain").read_text().strip(), "working toolchain")
    base_index, named_index = git_index(current), git_index(named)
    working_files = {k for k, (kind, _) in base_index.items() if kind == "blob"}
    for row in m["corpus_directories"]:
        rel = row["path"]
        same(base_index.get(rel), ("tree", row["git_tree"]), f"{rel} scope tree")
        same(sum(v.startswith(rel + "/") for v in working_files), row["tracked_file_count"], f"{rel} inventory size")
    for row in ctx["directory_comparison"]:
        rel = row["directory"]
        a, b = base_index[rel][1], named_index[rel][1]
        same((a, b, a == b), (row["working_tree_object"], row["named_tree_object"], row["equal"]), rel)
    rel = ctx["canonical_path"]
    for rev, field, size in ((current, "working_dag_sha256", "worktree_dag_nodes"),
                             (named, "named_dag_sha256", "named_source_dag_nodes")):
        raw = git("show", f"{rev}:{rel}")
        same(sha(raw), ctx[field], f"{rev} canonical DAG digest")
        nodes = parse(raw)["nodes"]
        same(len(nodes), ctx[size], f"{rev} canonical DAG count")
        if rev == named:
            registered = keyed(nodes, "id", "secondary registry")
            for key, row in ctx["newer_related_rows"].items():
                prior = registered[key]
                for f in ("title", "statement"):
                    same(row[f], prior[f], key + " named-edition " + f)
                same(row["lean_file"], prior["artifacts"]["lean_file"], key + " named-edition source")
                same(row["lean_declarations"], prior["artifacts"]["lean_theorems"], key + " registered declarations")
                same(sha(git("show", f"{named}:" + row["lean_file"])), row["sha256"], key + " named-edition bytes")
    return working_files


def sources(g):
    m = read(OUT / "source_manifest.json")
    working_files = histories(g, m)
    hashed = keyed(m["file_hashes"], "path", "source manifest")
    for rel, r in hashed.items():
        if not rel.startswith(LOCAL + "/"):
            require(rel in working_files, f"manifest uses path absent at working revision: {rel}")
        check_file(r)
    for r in m["cognitive_warfare_companions"]:
        require(r["main"] in hashed and set(r["ledger"]) <= hashed.keys(), f"{r['paper']}: incomplete custody")
        same(digest(r["main"]), r["sha256"], r["main"])
    catalog = {}
    for row in m["selected_declarations"]:
        k = (row["path"], row["name"])
        require(k not in catalog, f"duplicate declaration edition {k}")
        catalog[k] = row
        declaration(row, selected=True)
    actual = set()
    for c in g["claims"]:
        quotation(c)
        for loc in c["source_locations"]:
            require(loc["path"] in hashed, f"{c['claim_id']}: source missing from manifest")
        for d in c["lean_declarations"]:
            key = (d["path"], d["name"])
            actual.add(key)
            require(key in catalog and key[0] in hashed, f"{c['claim_id']}: unbound declaration {key}")
            if d.get("line"):
                same(d["line"], catalog[key]["line"], str(key))
            if c["status"] == "PROVED":
                require(not catalog[key]["direct_placeholders"], f"{c['claim_id']}: observed proof placeholder")
    same(actual, set(catalog), "selected declaration inventory")
    for node in g["nodes"]:
        if loc := node.get("source"):
            require(loc["path"] in hashed, f"{node['id']}: no source digest")
            if loc.get("line"):
                span(loc)
            if node.get("declaration"):
                row = catalog.get((loc["path"], node["declaration"]))
                if row is None:
                    declaration(dict(name=node["declaration"], **loc))
                elif loc.get("line"):
                    same(loc["line"], row["line"], node["id"])
    dag = read(source("dag/derivation_dag.json"))
    old = keyed(dag["nodes"], "id", "canonical nodes")
    nodes = {n["id"]: n for n in g["nodes"]}
    registered = {n["existing_dag_id"] for n in nodes.values() if n.get("existing_dag_id")}
    for n in nodes.values():
        if k := n.get("existing_dag_id"):
            same(n["title"], old[k]["title"], f"registry entry {k}")
    induced = {(e["from"], e["to"]) for e in dag["edges"] if e["from"] in registered and e["to"] in registered}
    mapped = {(nodes[e["from"]]["existing_dag_id"], nodes[e["to"]]["existing_dag_id"]) for e in g["edges"]
              if e["kind"] == "cited-by" and all("existing_dag_id" in nodes[e[k]] for k in ("from", "to"))}
    same(mapped, induced, "retained canonical source references")
    historical = read(source("dag/derivations/lggr/derivation_dag.json"))
    previous_ids = {n["id"] for n in historical["nodes"]}
    for c in g["claims"]:
        loc = c["source_locations"][0]["path"]
        applicable = {loc}
        for item in m["cognitive_warfare_companions"]:
            if PurePosixPath(loc).is_relative_to(PurePosixPath(item["main"]).parent):
                applicable.update([item["main"], *item["ledger"]])
        for key in c["existing_claim_ids"]:
            if c["paper"].startswith("LGGR "):
                require(key in previous_ids, f"{c['claim_id']}: no historical entry {key}")
            else:
                pattern = r"(?<![\w-])" + re.escape(key) + r"(?![\w-])"
                require(any(re.search(pattern, "\n".join(lines(p))) for p in applicable),
                        f"{c['claim_id']}: no edition-matched source ledger entry {key}")
    return {"manifest_files": len(hashed), "selected_declaration_editions": len(actual),
            "corpus_trees": len(m["corpus_directories"]), "canonical_registry_entries": len(registered),
            "canonical_induced_relations": len(mapped), "edition_revisions": [g["source_revision"], g["secondary_revision"]]}


def archive(g):
    lg = OUT / "audit/lggr"
    index = read(lg / "sources.json")
    same(index["audited_revision"], g["source_revision"], "LGGR source edition")
    declared = read(lg / "declarations.json")
    packages = keyed(index["packages"], "paper", "LGGR packages")
    same(set(packages), {f"LGGR {p}" for p in ("I", "II", "III", "IV", "V", "VI", "VII", "VIII")}, "supplied LGGR volumes")
    archive_paths = set()
    for p in packages.values():
        for f in (p["manuscript"], p["claim_ledger"], *p["archive_files"], *p["lean_sources"], *p["historical_axiom_reports"]):
            check_file(f)
        archive_paths.update(i["path"] for i in p["archive_files"])
        for k, d in declared[p["paper"]].items():
            same(k, d["name"], "LGGR declaration identity")
            declaration(d)
    for item in [index["source_of_registration"], *index["native_reference_files"],
                 *index["historical_replay_candidates"], *index["support_variants"]]:
        check_file(item)
    rows = keyed(read(lg / "source_rows.json"), "archived_claim_id", "LGGR historical rows")
    same(g["archive_inventory"], list(rows.values()), "full archive row inventory in graph")
    old = read(source("dag/derivations/lggr/derivation_dag.json"))
    registry = keyed(old["nodes"], "id", "LGGR source registry")
    cs = {c["claim_id"]: c for c in g["claims"]}
    for k, r in rows.items():
        text = span(r)
        same(text, r["source_span"], f"{k} source span")
        same(sha(text.encode()), r["span_sha256_lf"], f"{k} span digest")
        require(r["paper"] in packages and k in registry, f"{k}: source edition absent")
        same(r["historical_depends_on"], registry[k]["depends_on"], f"{k} historic dependencies")
        require(set(r["qualified_lean_source_matches"]) <= declared[r["paper"]].keys(), f"{k}: unresolved archive declaration")
        if c := r["investigation_claim"]:
            require(c in cs and k in cs[c]["existing_claim_ids"], f"{k}: wrong investigation claim {c}")
        for binding in r["additional_binding_rows"]:
            same(span(binding).strip(), binding["text"].strip(), f"{k} evidence link")
    raw = read(lg / "raw_dependencies.json")
    for item in raw["sources"]:
        check_file(item)
    same(raw["historical_node_count"], len(registry), "raw registry node count")
    same(raw["historical_edges_verbatim"], old["edges"], "raw historical edges")
    adjacency = {n["id"]: n["depends_on"] for n in old["nodes"] if n["depends_on"]}
    same(raw["historical_per_node_dependencies"], adjacency, "raw node-declared dependencies")
    links = {(e["from"], e["to"]) for e in old["edges"]}
    by_node = {(a, b) for b, parents in adjacency.items() for a in parents}
    same({tuple(p) for p in raw["explicit_only"]}, links - by_node, "edge-only historical dependencies")
    same({tuple(p) for p in raw["node_field_only"]}, by_node - links, "node-only historical dependencies")
    cycle_count = cycles(registry, [(a, b, [a, b]) for a, b in links | by_node],
                         raw["historical_union_scc_cycles"], "historical union SCC")
    canonical = read(source("dag/derivation_dag.json"))
    focus = {n["id"] for n in canonical["nodes"] if n["id"].startswith("DER-160") or
             n["id"] in {f"OWE-{i}" for i in range(8101, 8122)}}
    induced = [e for e in canonical["edges"] if e["from"] in focus and e["to"] in focus]
    same(raw["canonical_lggr_induced_edges"], induced, "canonical LGGR raw induced edges")
    cycles(focus, [(e["from"], e["to"], [e["from"], e["to"]]) for e in induced],
           raw["canonical_lggr_induced_scc_cycles"], "canonical LGGR SCC")
    reg_rows = {n["id"] for n in registry.values() if n["id"].startswith("LGGR-P") and
                n["id"].startswith(tuple(f"LGGR-P{x}-" for x in ("I","II","III","IV","V","VI","VII","VIII")))}
    same(set(rows), reg_rows, "historical paper row census")
    return {"paper_packages": len(packages), "archive_files": len(archive_paths), "source_rows": len(rows),
            "archive_declaration_editions": sum(map(len, declared.values())), "historical_nodes": len(registry),
            "historical_raw_edges": len(links), "historical_union_scc_cycles": cycle_count,
            "canonical_lggr_induced_edges": len(induced)}


def pointer(record, pointer_path):
    current = record
    for token in pointer_path.strip("/").split("/"):
        key = token.replace("~1", "/").replace("~0", "~")
        current = current[int(key)] if isinstance(current, list) else current[key]
    require(current is not None, f"empty evidence pointer {pointer_path}")
    return current


@cache
def commit_exists(revision):
    result = subprocess.run(["git", "cat-file", "-t", revision], cwd=ROOT, capture_output=True)
    return result.returncode == 0 and result.stdout.strip() == b"commit"


@cache
def committed_digest(revision, path):
    try:
        return sha(git("cat-file", "blob", revision + ":" + path))
    except subprocess.CalledProcessError as exc:
        raise Invalid(f"{path}: input absent from commit {revision}") from exc


def replay_revision(document, source_revision, formal):
    same(document["source_revision"], source_revision, "audited source edition")
    revision = document["execution_revision"]
    require(isinstance(revision, str) and re.fullmatch(r"[0-9a-f]{40}", revision) and commit_exists(revision),
            "execution revision must name an available full Git commit")
    program = "lean4/PartialSender.lean" if formal else "rust/conflict_check.rs"
    runner = "audit/formal/python/replay.py" if formal else "python/check_bound.py"
    prefix = LOCAL if git_blob(revision, LOCAL + "/" + program) is not None else OUT.relative_to(ROOT).as_posix()
    paths = {prefix + "/" + p for p in (program, runner, "python/replay_receipts.py", "python/editions.py")}
    inputs = document["execution_inputs"]
    same(set(inputs), paths, "execution input inventory")
    for path, h in inputs.items():
        same(h, committed_digest(revision, path), path + " execution bytes")
    same(inputs[prefix + "/" + program], digest(LOCAL + "/" + program), "executed experiment source")


def formal_receipts(g):
    fresh = read(OUT / "receipts/formal_new.json")
    can = read(OUT / "receipts/formal_canonical.json")
    editions = read(OUT / "receipts/formal_editions.json")
    for document, rid in ((fresh, "01"), (can, "02"), (editions, "03")):
        same(document["id"], "IK-RCT-FORMAL-" + rid, "formal receipt identity")
        replay_revision(document, g["source_revision"], formal=True)
        same(document["toolchain"], source("lean-toolchain").read_text().strip(), rid + " toolchain")
    checked = defaultdict(set)
    body = {}
    for key, rec in can["declarations"].items():
        mod = can["modules"][rec["module"]]
        rel = mod["source"]
        declaration({"name": key, "path": rel, "line": rec["line"]})
        require(bool(rec["kernel_type"].strip()), key + " missing imported kernel type")
        same(rec["axioms"], rec["historical_axioms"], key + " current and historical axiom lists")
        require("sorryAx" not in rec["axioms"], f"{key}: sorryAx in kernel receipt")
        checked[can["id"]].add((rel, key))
        body[rel, key] = rec
    for mod in can["modules"].values():
        same(digest(mod["source"]), mod["source_sha256"], mod["source"])
        same(digest(mod["historical_receipt"]), mod["historical_receipt_sha256"], mod["historical_receipt"])
        for rel, h in mod["source_and_imports_checked"].items():
            same(digest(rel), h, rel)
    require(can["proof_inspection"]["proof_bodies_reelaborated"] is True, "canonical proofs require source elaboration")
    library = can["compiled_sources"]
    fixture = editions["active_correction"]
    canonical_inputs = {p for m in can["modules"].values() for p in m["source_and_imports_checked"]}
    same(set(library), canonical_inputs | set(fixture["imports_checked"]), "compiled library coverage")
    roots = ("RetentionAndRefusal", "WitnessedDifference.SequentialRetention")
    same(set(fresh["compiled_imports"]), {p for m in roots for p in can["modules"][m]["source_and_imports_checked"]},
         "adapter import coverage")
    for rel, artifact in library.items():
        same(artifact["source_sha256"], committed_digest(g["source_revision"], rel), rel + " pinned Lean input")
        same(digest(rel), artifact["source_sha256"], rel + " compiled Lean input")
        require(re.fullmatch(r"[0-9a-f]{64}", artifact["olean_sha256"]) and
                set(artifact["project_imports"]) <= library.keys(), rel + " compiled artifact or dependency missing")
    for subset in (fresh["compiled_imports"], fixture["imports_checked"]):
        for rel, artifact in subset.items():
            same(artifact, library[rel], rel + " different compiled import")
    same(fixture["source_sha256"], committed_digest(g["source_revision"], fixture["source"]), "pinned fixture input")
    same(digest(fresh["source"]), fresh["source_sha256"], "new theorem source")
    for run in (fresh["build"], fresh["boundary_control_run"], can["proof_inspection"]):
        require(run["command"] and run["exit_code"] == 0, "formal check missing a successful command")
    ctrl = fresh["boundary_control_run"]
    same(sha(ctrl["lean_stdin"].encode()), ctrl["input_sha256"], "formal boundary control input")
    for name, rec in fresh["fresh_declarations"].items():
        declaration({"name": name, "path": fresh["source"], "line": rec["line"]})
        require(bool(rec["kernel_type"].strip()), name + " missing imported kernel type")
        require("'" + name + "'" in fresh["build"]["output"] and "sorryAx" not in rec["axioms"],
                f"{name}: absent from kernel output or contains placeholder")
        checked[fresh["id"]].add((fresh["source"], name))
        body[fresh["source"], name] = rec
    inst, bell = editions["archived_institutions"], editions["archived_bell"]
    for r in (inst, bell):
        same(digest(r["receipt"]), r["receipt_sha256"], r["receipt"])
        require(r["current_kernel_run"] is False, "historical archive reported as fresh kernel run")
    inst_dir = PurePosixPath(inst["source"]).parents[1]
    for rel, h in inst["source_inventory"].items():
        same(digest(str(inst_dir / rel)), h, rel)
    same(digest(bell["source"]), bell["sha256"], bell["source"])
    checked[editions["id"]].update((inst["source"], k) for k in inst["historical_axioms"])
    checked[editions["id"]].add((bell["source"], bell["declaration"]))
    old, active, queued = (editions[k] for k in ("historical_scoring", "active_correction", "queued_correction"))
    for r in (old, active):
        same(digest(r["source"]), r["source_sha256"], r["source"])
    for run in (old["native_record"], active["fresh_run"], queued["native_record"]):
        require(run["command"] and run["exit_code"] == 0, "formal edition lacks its recorded successful check")
    require(queued["current_kernel_run"] is False and old["current_kernel_run"] is False,
            "historical scoring or deposit misrepresented as a new check")
    same(digest(queued["source_archive"]), queued["archive_sha256"], "queued source archive")
    with zipfile.ZipFile(source(queued["source_archive"])) as z:
        same(sha(z.read(queued["member"])), queued["source_sha256"], "queued source member")
    checked[editions["id"]].update((old["source"], k) for k in old["historical_declarations"])
    checked[editions["id"]].add((active["source"], active["checked_declaration"]))
    claims = {c["claim_id"]: c for c in g["claims"]}
    for c in claims.values():
        formal = set(c["receipt_ids"]) & checked.keys()
        if formal:
            actual = {(d["path"], d["name"]) for d in c["lean_declarations"]}
            supported = set.union(*(checked[r] for r in formal))
            require(actual and actual <= supported, f"{c['claim_id']}: declarations outside formal receipt scope")
        if c["verification_state"] == "fresh_pinned_kernel":
            require(fresh["id"] in formal, f"{c['claim_id']}: fresh proof has no fresh kernel receipt")
        if c["verification_state"] == "source_bound_historical_kernel_receipt":
            require(can["id"] in formal, f"{c['claim_id']}: missing source-bound historical proof")
        # A checked body occurrence, rather than the presence of an import, underwrites these proof links.
        if set(c["receipt_ids"]) & {fresh["id"], can["id"]}:
            bodies = [body[d["path"], d["name"]] for d in c["lean_declarations"]]
            body_refs = set().union(*(r["direct_body_constants"] for r in bodies))
            for pred in c["proof_dependencies"]:
                require(any(d["name"] in body_refs for d in claims[pred]["lean_declarations"]),
                        f"{c['claim_id']}: premise {pred} absent from checked proof bodies")
    ns = {n["id"]: n for n in g["nodes"]}
    direct_edges = 0
    for e in g["edges"]:
        a, b = ns[e["from"]], ns[e["to"]]
        if not e["proof_path"] or not (a.get("declaration") and b.get("declaration")):
            continue
        rec = body.get((b["source"]["path"], b["declaration"]))
        require(rec is not None, f"{e['id']}: missing body or type receipt")
        refs = set(rec["direct_body_constants"])
        if e["kind"] == "uses-definition":
            refs.update(rec["direct_type_constants"])
        require(a["declaration"] in refs, f"{e['id']}: source absent from declaration body or type")
        direct_edges += 1
    return {"fresh_new_declarations": len(fresh["fresh_declarations"]), "canonical_declarations_reelaborated": len(can["declarations"]),
            "declaration_to_declaration_links_checked": direct_edges}


def receipts(g):
    ids = keyed(g["receipts"], "id", "receipt IDs")
    files = {r["id"]: set(r["files"]) for r in ids.values()}
    manifest = keyed(read(OUT / "source_manifest.json")["file_hashes"], "path", "manifest")
    ns = {n["id"]: n for n in g["nodes"]}
    for r in ids.values():
        rid = r["id"]
        require(r["scope"].strip() and unique(r["files"], rid) and files[rid] <= manifest.keys(),
                f"{rid}: unbound occurrence or empty scope")
        same(set(ns[rid]["files"]), files[rid], rid + " node files")
        same(ns[rid]["title"], r["scope"], rid + " node scope")
        for file in files[rid]:
            source(file)
            if file.endswith(".json"):
                record = read(source(file))
                if isinstance(record, dict) and ("receipt_id" in record or "id" in record):
                    same(record.get("receipt_id", record.get("id")), rid, f"{file} embedded receipt ID")
    contracts = {"READ": "receipts/application_sources.json", "WRITTEN": "audit/protocol/Bound.md",
                 "BOUND": "receipts/bound.json", "GROUP": "receipts/encounters.json", "CONTACTS": "receipts/collective.json",
                 "LGGR": "audit/lggr/finite_receipt.json", "FORMAL-01": "receipts/formal_new.json",
                 "FORMAL-02": "receipts/formal_canonical.json", "FORMAL-03": "receipts/formal_editions.json"}
    for suffix, path in contracts.items():
        require(LOCAL + "/" + path in files["IK-RCT-" + suffix], f"IK-RCT-{suffix}: wrong source file")
    app = read(OUT / "receipts/application_sources.json")
    inspected = set()
    for row in app["records"]:
        declaration(row, selected=True)
        inspected.add((row["path"], row["name"]))
        for previous in row["historical_reports"]:
            same(digest(previous["path"]), previous["sha256"], previous["path"])
            if "line" in previous:
                same(previous["text"], span(previous).strip(), f"{row['name']} archive receipt line")
            else:
                original = read(source(previous["path"]))
                symbol = row["name"].rsplit(".", 1)[-1]
                same(original["dependencies"][symbol], previous["axioms"], row["name"] + " historical axioms")
                same(original["source_sha256"], previous["registered_source_sha256"], row["name"] + " original bytes")
                same(original["source_sha256"] == row["source_sha256"], previous["source_hash_matches"], row["name"])
    rust = read(OUT / "receipts/bound.json")
    replay_revision(rust, g["source_revision"], formal=False)
    require(rust["exit_code"] == 0 and rust["command"], "finite Rust receipt scope")
    same(digest(rust["source"]), rust["sha256"], "Rust checker source bytes")
    same(rust["result"], {"relations": 256, "decoder_coloring_comparisons": 768, "triangle_alphabet": 3,
                          "full_view_alphabet": 2, "radius_one_binary_triple_centres": 2}, "Rust finite test domain")
    contact = read(OUT / "receipts/collective.json")
    same(contact["source_sha256"], digest(LOCAL + "/python/theses.py"), "collective executable source")
    same(contact["rows"], [[a, b, a * b] for a in range(2) for b in range(2)], "two-contact institutional action")
    require(contact["correct"] == 4 and contact["exit_code"] == 0 and contact["output_observed_by_members"] is False,
            "collective interface result")
    network = read(OUT / "receipts/encounters.json")
    same(network["base_revision"], g["source_revision"], "encounter source revision")
    for program, h in network["source_sha256"].items():
        same(digest(LOCAL + "/python/" + program), h, program + " source bytes")
    sizes = [2, 3, 5, 10]
    same(network["group_comparisons"]["population"], sizes, "participant count")
    runs = network["group_comparisons"]["rows"]
    coverage = {(n, shape, regime, task) for n in sizes for shape in ("chain", "star", "ring", "broadcast")
                for regime in ("fixed_total", "per_member") for task in ("designated", "all", "single_teacher", "two_teachers")}
    same({tuple(r[k] for k in ("n","topology","regime","task")) for r in runs}, coverage, "matched protocols")
    same(len(runs), len(coverage), "matched protocol row count")
    for r in runs:
        a, p = r["goal_case_answers"], r["goal_case_answers_possible"]
        if r["task"] == "designated":
            same(a, r["member_case_answers"][0], "designated receiver score")
        elif r["task"] == "all":
            same(a, sum(r["member_case_answers"]), "all-member score")
        else:
            same(a, r["newcomer"]["case_answers"], "onward transfer score")
        same(p, 12 * (r["n"] if r["task"] == "all" else 1), "eligible applications")
        same(r["goal_all_exact"], a == p, "full checked coverage")
        require(0 <= a <= p and r["source_bits"] == 2, "invalid checked range or altered ideal-source grant")
    lg = read(OUT / "audit/lggr/finite_receipt.json")
    for obj in lg["inputs"]:
        check_file(obj)
    adversary = read(OUT / "receipts/adversary.json")
    same(adversary["id"], "IK-RCT-ADVERSARY", "independent adversary receipt")
    same(adversary["source_revision"], g["source_revision"], "adversary revision")
    same(adversary["compared_rust_bound"], {"source_revision": rust["source_revision"], "source_sha256": rust["sha256"],
         "triangle_alphabet": rust["result"]["triangle_alphabet"], "full_view_alphabet": rust["result"]["full_view_alphabet"]},
         "independent comparison with the Rust results")
    require(adversary["run"]["exit_status"] == 0 and adversary["command"], "adversary executable run")
    for rel, h in adversary["source_sha256"].items():
        same(digest(LOCAL + "/" + rel), h, rel + " adversary input")
    points = 0
    for c in g["claims"]:
        rid = c["claim_id"]
        attached = set(c["receipt_ids"])
        if path := c.get("receipt_path"):
            require(any(path in files[k] for k in attached), f"{rid}: evidence path outside linked receipts")
            data = read(source(path))
            for key in c["receipt_keys"]:
                pointer(data, key)
                points += 1
        if note := c.get("counterexample_receipt_key"):
            f, ptr = note.split("#")
            require(any(PurePosixPath(name).name == f for k in attached for name in files[k]), f"{rid}: counterexample file missing")
            same(pointer(lg, ptr)["claim_id"], rid, rid + " counterexample identity")
        if "IK-RCT-READ" in attached:
            require({(d["path"], d["name"]) for d in c["lean_declarations"]} <= inspected,
                    f"{rid}: inspected application proof outside receipt scope")
        if c["paper"].startswith("LGGR "):
            require("IK-RCT-LGGR" in attached, f"{rid}: no source package receipt")
        if c["verification_state"] == "fresh source-bound Python replay":
            require(bool(c.get("receipt_keys")) and "IK-RCT-GROUP" in attached, f"{rid}: finite experiment reference absent")
    return {"receipt_bindings": len(ids), "application_declarations": len(inspected), "explicit_evidence_pointers": points,
            "matched_group_runs": len(runs), "finite_relations_in_bound_receipt": rust["result"]["relations"],
            **formal_receipts(g)}


class Page(HTMLParser):
    def __init__(self, document):
        super().__init__(convert_charrefs=True)
        self.ids, self.views, self.scripts, self.hrefs = set(), set(), {}, []
        self.current = None
        self.feed(document)

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        ident = attrs.get("id")
        if ident:
            require(ident not in self.ids, f"duplicate HTML id {ident}")
            self.ids.add(ident)
        if "data-view" in attrs:
            self.views.add(attrs["data-view"])
        if tag in {"script", "link", "iframe", "img"}:
            require(not (attrs.get("src") or attrs.get("href")), f"local page depends on an external {tag}")
        if tag in {"script", "style"}:
            self.current = ident or tag
            self.scripts[self.current] = ""
        if tag == "a" and "href" in attrs:
            self.hrefs.append(attrs["href"])

    def handle_data(self, data):
        if self.current:
            self.scripts[self.current] += data

    def handle_endtag(self, tag):
        if tag in {"script", "style"}:
            self.current = None


def depths(g):
    ids = [n["id"] for n in g["nodes"]]
    pairs = [(e["from"], e["to"]) for e in g["edges"] if e["proof_path"]]
    group = {v: v for v in ids}
    for comp in components(ids, pairs):
        for v in comp:
            group[v] = min(comp)
    parents = defaultdict(set)
    for a, b in pairs:
        if group[a] != group[b]:
            parents[group[b]].add(group[a])
    @cache
    def rank(rep):
        return max((rank(q) + 1 for q in parents[rep]), default=0)
    return {v: rank(group[v]) for v in ids}


def ancestry(g, focus):
    prev = defaultdict(set)
    for e in g["edges"]:
        if e["proof_path"]:
            prev[e["to"]].add(e["from"])
    seen, todo = {focus}, [focus]
    while todo:
        new = prev[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    return seen


def verify_href(origin, link, page_ids=None):
    uri = urlsplit(unquote(link))
    if uri.scheme in {"https", "http", "mailto"}:
        return
    require(not uri.scheme and not uri.netloc, f"{origin.name}: unsupported link {link}")
    if not uri.path:
        if page_ids is not None and uri.fragment:
            require(uri.fragment in page_ids, f"{origin.name}: missing anchor {link}")
        return
    absolute = (origin.parent / uri.path).resolve()
    require(absolute.is_relative_to(ROOT), f"{origin.name}: link outside repository {link}")
    if absolute.is_dir() or absolute == OUT / "validation_report.json":
        return
    rel = absolute.relative_to(ROOT).as_posix()
    source(rel)
    if re.fullmatch(r"L[0-9]+", uri.fragment):
        span({"path": rel, "line": int(uri.fragment[1:])})


def visible_text(group):
    return [("".join(el.itertext()).strip(), float(el.attrib["x"]), float(el.attrib["y"]),
             float(el.attrib["font-size"])) for el in group if el.tag.split("}")[-1] == "text"]


def claim_annotation(group, node, claim, term_index):
    visible = visible_text(group)
    by_text = {t: y for t, x, y, size in visible}
    cid, nid = claim["claim_id"], claim["new_graph_node_id"]
    require(cid in by_text and nid in by_text and node["status"] in by_text,
            f"{nid}: missing visible claim ID, graph ID or status")
    start, end = by_text[cid], by_text[nid]
    require(start > by_text[node["status"]] and end > start, f"{nid}: ID annotation out of position")
    section = [t for t, x, y, size in visible if start < y < end]
    ids = set(re.findall(r"\b(?:DER|OWE)-[\w-]+", " ".join(t for t in section if "Custody" not in t)))
    same(ids, set(claim["existing_dag_ids"]), nid + " visible existing DAG IDs")
    require(ids or "DAG no exact reference" in section, f"{nid}: unmapped DAG omitted")
    if claim.get("canonical_package_custody"):
        require(claim["canonical_package_custody"] in " ".join(t for t, x, y, size in visible if y > start),
                f"{nid}: missing package custody")
    for title, x, y, point in visible:
        if start <= y <= end:
            require(point >= 11, f"{nid}: annotation too small")
    states = Counter(term_index[k]["standing"] for k in claim["term_ids"])
    above = " ".join(t for t, x, y, size in visible if y < start).lower()
    for state, count in states.items():
        require(f"{count} {state}" in above, f"{nid}: {state} terms invisible")
    if states["owed"]:
        for key in claim["term_ids"]:
            if term_index[key]["standing"] == "owed":
                require(term_index[key]["term"].lower() in above, f"{nid}: unpaid term not displayed")
    if claim["gap_ids"]:
        require("open obligation" in above, f"{nid}: open obligations omitted")


def svg_view(g, file, which, expected, ranks, config, graph_hash, doc=None):
    if doc is None:
        doc = ET.parse(file).getroot()
    meta = parse(doc.find("{*}metadata[@id='render-metadata']").text)
    same(meta["graph_sha256"], graph_hash, file.name + " graph digest")
    same(meta["view"], which, file.name + " view identity")
    groups = keyed((dict(id=n.get("data-node"), element=n) for n in doc.iter() if n.get("data-node")), "id", file.name)
    paths = keyed((dict(id=e.get("data-edge"), element=e) for e in doc.iter() if e.get("data-edge")), "id", file.name)
    induced = {e["id"]: e for e in g["edges"] if e["from"] in expected and e["to"] in expected}
    same(set(groups), expected, file.name + " displayed node set")
    same(set(paths), set(induced), file.name + " displayed edge set")
    same(unique(meta["node_ids"], file.name), expected, file.name + " node metadata")
    same(unique(meta["edge_ids"], file.name), set(induced), file.name + " edge metadata")
    bounds = {}
    nindex = {n["id"]: n for n in g["nodes"]}
    cindex = {c["new_graph_node_id"]: c for c in g["claims"]}
    terms = {t["term_id"]: t for t in g["terms"]}
    xy = defaultdict(list)
    canvas = list(map(float, doc.get("viewBox").split()))
    require(canvas[:2] == [0, 0] and canvas[2:] == [float(doc.get("width")), float(doc.get("height"))],
            file.name + ": inconsistent viewBox")
    for key, entry in groups.items():
        elem = entry["element"]
        node = nindex[key]
        same(int(elem.get("data-depth")), ranks[key], key + " dependency rank")
        same(int(elem.get("data-band")), node["band"], key + " construction band")
        x, y, w, h = (float(elem.get("data-" + k)) for k in ("x", "y", "width", "height"))
        move = re.fullmatch(r"translate\(([-.\d]+)[ ,]+([-.\d]+)\)", elem.get("transform", ""))
        require(move and tuple(map(float, move.groups())) == (x, y), key + ": unapplied card geometry")
        require(0 <= x < x + w <= canvas[2] and 0 <= y < y + h <= canvas[3], key + ": clipped card")
        bounds[key] = (x, y, w, h)
        xy[ranks[key]].append((x, y, w, h, node["band"]))
        same(elem.find("{*}title").text, node["title"], key + " node title")
        texts = visible_text(elem)
        require(texts and all(0 <= xx < w and 0 < yy <= h for _, xx, yy, _ in texts), key + ": clipped text")
        card = config["cards"][key]
        same(card["band"], node["band"], key + " interactive band")
        same(card["height"], h, key + " interactive height")
        same(visible_text(ET.fromstring("<g>" + card["html"] + "</g>")), texts, key + " interactive node labels")
        if key in cindex:
            claim_annotation(elem, node, cindex[key], terms)
    previous_right = -1
    for d, items in sorted(xy.items()):
        xvals = {x for x, y, w, h, b in items}
        require(len(xvals) == 1 and min(xvals) > previous_right, f"{file.name}: columns not ordered by depth")
        previous_right = max(x + w for x, y, w, h, b in items)
        previous_y, previous_band = -1, -1
        for x, y, w, h, band in sorted(items, key=lambda i: i[1]):
            require(y >= previous_y and band >= previous_band, f"{file.name}: overlapping cards or reversed bands")
            previous_y, previous_band = y + h, band
    for key, wrapper in paths.items():
        edge, curve = induced[key], wrapper["element"]
        same(curve.get("data-kind"), edge["kind"], key + " visual edge type")
        require(curve.get("marker-end") and curve.get("stroke") not in {None, "none"}, key + ": hidden edge")
        numbers = [float(z) for z in re.findall(r"[-+]?(?:\d*\.)?\d+", curve.get("d", ""))]
        require(len(numbers) >= 4, key + ": missing edge geometry")
        for endpoint, (a, b) in ((edge["from"], numbers[:2]), (edge["to"], numbers[-2:])):
            x, y, w, h = bounds[endpoint]
            require(min(abs(a - x), abs(a - (x + w))) < 1 and y <= b <= y + h, key + ": edge joins wrong card")
    return doc, {"nodes": len(groups), "edges": len(paths)}


def png_samples(image_path, svg, graph_hash, svg_hash):
    """Check PNG chunks and reconstruct overview pixels independently of display metadata."""
    data = image_path.read_bytes()
    require(data[:8] == b"\x89PNG\r\n\x1a\n", "invalid PNG signature")
    off, compressed, metadata, chunks = 8, bytearray(), {}, []
    while off < len(data):
        size, name = struct.unpack_from(">I4s", data, off)
        payload = data[off + 8:off + 8 + size]
        expected, = struct.unpack_from(">I", data, off + 8 + size)
        same(zlib.crc32(name + payload), expected, "PNG chunk CRC")
        chunks.append(name)
        if name == b"IHDR":
            w, h, depth, color, cm, fm, interlace = struct.unpack(">IIBBBBB", payload)
            same((w, h), (int(svg.get("width")), int(svg.get("height"))), "overview raster dimensions")
            same((depth, color, cm, fm, interlace), (8, 2, 0, 0, 0), "expected eight-bit noninterlaced RGB PNG")
        elif name == b"tEXt":
            key, value = payload.split(b"\0", 1)
            require(key not in metadata, "duplicate PNG text key")
            metadata[key] = value.decode("latin-1")
        elif name == b"IDAT":
            compressed.extend(payload)
        off += 12 + size
    require(chunks[0] == b"IHDR" and chunks[-1] == b"IEND" and off == len(data), "truncated PNG")
    same(metadata[b"graph_sha256"], graph_hash, "PNG graph provenance")
    same(metadata[b"svg_sha256"], svg_hash, "PNG overview SVG provenance")
    meta = parse(svg.find("{*}metadata").text)
    for key in ("node_ids", "edge_ids"):
        same(parse(metadata[key.encode()]), meta[key], "PNG " + key)
    same(metadata[b"view"], meta["view"], "PNG view")
    groups = [n for n in svg.iter() if n.get("data-node")]
    # Sample text bands used for the ID annotations and a blank corner inside every card.
    bands, blanks, ink = defaultdict(list), defaultdict(list), Counter()
    for group in groups:
        k = group.get("data-node")
        x, y, width, height = (int(group.get("data-" + key)) for key in ("x","y","width","height"))
        rect = group.find("{*}rect")
        fill = bytes.fromhex(rect.get("fill").lstrip("#"))
        blanks[y + height - 9].append((x + width - 6, fill, k))
        for el in group.findall("{*}text"):
            text = el.text or ""
            if text == k or text.startswith(("IK-CLM-", "DAG ")):
                sx, sy = x + int(el.get("x")), y + int(el.get("y"))
                for yy in range(sy - 9, sy + 2):
                    bands[yy].append((sx, x + width - 15, fill, (k, text)))
    stride = w * 3
    raw = zlib.decompress(compressed)
    same(len(raw), h * (1 + stride), "decoded PNG byte count")
    try:
        from PIL import Image
    except ImportError:
        image = None
    else:
        # Pillow's optimized unfilter and our standard-library fallback test the same pixels.
        with Image.open(image_path) as im:
            image = im.tobytes()
    previous = bytearray(stride)
    for row in range(h):
        if image is not None:
            if row not in bands and row not in blanks:
                continue
            pixels = image[row * stride:(row + 1) * stride]
        else:
            start = row * (stride + 1)
            fil = raw[start]
            pixels = bytearray(raw[start + 1:start + 1 + stride])
            if fil == 2:
                pixels = bytearray((x + y) & 255 for x, y in zip(pixels, previous))
            elif fil in (1, 3, 4):
                for i, residual in enumerate(pixels):
                    a = pixels[i - 3] if i >= 3 else 0
                    b = previous[i]
                    pred = a
                    if fil == 3:
                        pred = (a + b) // 2
                    elif fil == 4:
                        c = previous[i - 3] if i >= 3 else 0
                        p = a + b - c
                        pred = min((a,b,c), key=lambda q: abs(p - q))
                    pixels[i] = (residual + pred) & 255
            else:
                same(fil, 0, "PNG row filter")
            previous = pixels
        for x, fill, k in blanks[row]:
            same(bytes(pixels[3*x:3*x+3]), fill, k + " raster card fill")
        for left, right, fill, key in bands[row]:
            ink[key] += sum(pixels[3*x:3*x+3] != fill for x in range(left, right))
    require(ink and all(v >= 15 for v in ink.values()), "raster node or ID annotation has no visible ink")
    return {"width": w, "height": h, "sampled_annotation_bands": len(ink), "sampled_cards": len(groups)}


def rendered_views(g, folder, graph_hash):
    """Check the six exports against the graph, independent of fonts and rasterizer."""
    templates = OUT / "visualization"
    html = folder / "map.html"
    page = Page(html.read_text("utf-8"))
    subset = {"search", "claim-filter", "dag-filter", "paper-filter", "status-filter", "participant-filter", "obligation-filter"}
    require(subset | {"network", "detail"} <= page.ids, "offline HTML missing a graph control or node details")
    expected_views = {"overview", "all", "ancestry", "bridges"}
    same(page.views, expected_views, "offline HTML view switches")
    same(parse(page.scripts["graph-data"]), g, "offline HTML embedded graph")
    for key, filename in (("script","viewer.js"), ("style","viewer.css")):
        same(page.scripts[key].strip(), (templates / filename).read_text("utf-8").strip(), "offline embedded " + filename)
    for href in page.hrefs:
        verify_href(templates / "map.html", href, page.ids)
    config = parse(page.scripts["map-config"])
    same(config["graph_sha256"], graph_hash, "HTML graph digest")
    ranks = depths(g)
    same(config["ranks"], ranks, "HTML supported dependency ranks")
    same(set(config["cards"]), set(ranks), "all interactive cards")
    sets = {"all": set(ranks), "ancestry": ancestry(g, config["default_ancestry"]),
            "overview": unique(config["overview"], "overview"), "bridges": unique(config["bridges"], "bridges")}
    require(sets["overview"] and sets["overview"] <= sets["all"] and len(sets["ancestry"]) > 1,
            "empty or unresolved overview or ancestry selection")
    visible_obligations = {i for i in sets["bridges"] if i.startswith("IK-OBL-")}
    visible_claims = {i for i in sets["bridges"] if i.startswith("IK-NODE-")}
    require(visible_obligations and visible_claims and all(any(e["from"] == q and e["to"] in visible_claims and
            e["kind"] == "proposed-bridge" for e in g["edges"]) for q in visible_obligations), "unbound bridge view")
    counts = {}
    for which in ("overview", "all", "ancestry", "bridges"):
        basename = "map" if which == "overview" else which
        root, counts[which] = svg_view(g, folder / (basename + ".svg"), which, sets[which], ranks, config, graph_hash)
        if which == "overview":
            png = png_samples(folder / "map.png", root, graph_hash, sha((folder / "map.svg").read_bytes()))
    return {"views": counts, "raster": png, "all_claim_annotations": len(g["claims"]),
            "working_local_page_links": len(page.hrefs)}


def views(g):
    folder = OUT / "visualization"
    html = folder / "map.html"
    graph_hash = sha((OUT / "knowledge_graph.json").read_bytes())
    display = rendered_views(g, folder, graph_hash)
    live = read(folder / "browser_receipt.json")
    same((live["result"], live["html_sha256"], live["graph_sha256"]), ("passed", sha(html.read_bytes()), graph_hash),
         "browser receipt and tested page bytes")
    same(live["page_errors"], [], "browser console errors")
    same(live["network_requests"], [], "browser external requests")
    same(live["view_counts"], display["views"], "live browser and static displayed counts")
    filters = {"claim-filter", "dag-filter", "paper-filter", "status-filter", "participant-filter", "obligation-filter"}
    same(set(live["tested_filters"]), filters, "six live browser filter results")
    for key, result in live["tested_filters"].items():
        val = result["value"]
        def matches(c):
            candidate = {"claim-filter": [c["claim_id"]], "dag-filter": c["existing_dag_ids"] +
                         ([c["canonical_package_custody"]] if c.get("canonical_package_custody") else []),
                         "paper-filter": [c["paper"]], "status-filter": [c["status"]],
                         "participant-filter": list(map(str, c["participant_counts"])), "obligation-filter": c["gap_ids"]}
            return val in candidate[key]
        ids = {c["new_graph_node_id"] for c in g["claims"] if matches(c)}
        same(result["nodes"], len(ids), f"browser filter {key}")
        same(result["edges"], sum(e["from"] in ids and e["to"] in ids for e in g["edges"]), f"{key} edges")
    return {**display, "browser_filters": len(live["tested_filters"])}


def documents():
    paths = [OUT / "README.md", OUT / "research_report.md", *sorted((OUT / "audit").rglob("*.md"))]
    # Markdown links outside fenced or inline code. URLs are bibliographic references, not replay prerequisites.
    total = 0
    for path in paths:
        body = path.read_text("utf-8-sig")
        require(body.strip(), f"empty document {path.name}")
        body = re.sub(r"```.*?```|`[^`\n]*`", "", body, flags=re.S)
        for found in re.finditer(r"\[[^]\n]*\]\((?:<([^>]+)>|([^\s)]+))(?:\s+[^)]*)?\)", body):
            target = found[1] or found[2]
            if not urlsplit(target).scheme:
                verify_href(path, target)
                total += 1
    return {"documents": len(paths), "local_markdown_links": total}


def controls(g):
    """Every negative must reach its designated invariant and diagnostics; exceptions from elsewhere do not count."""
    outcomes = []

    def rejects(label, expected, check):
        try:
            check()
        except Invalid as exc:
            require(expected in str(exc), f"{label}: unexpected rejection: {exc}")
            outcomes.append({"control": label, "result": "rejected", "matched_diagnostic": expected})
        else:
            raise Invalid(f"{label}: corrupt evidence passed validation")

    bad = dict(g["nodes"][0], band=True)
    n_spec = read(OUT / "graph.schema.json")["properties"]["nodes"]["items"]
    rejects("Boolean used as integer band", "expected integer", lambda: schema(bad, n_spec, "node"))
    bad = dict(g, nodes=g["nodes"] + [g["nodes"][0]])
    rejects("Duplicate node identity", "duplicate id", lambda: graphs(bad))
    edges = [dict(e) for e in g["edges"]]
    edges[0]["to"] = "IK-NODE-ABSENT"
    rejects("Dangling edge target", "missing endpoint", lambda: graphs(dict(g, edges=edges)))
    edges = [dict(e) for e in g["edges"]]
    citation = next(e for e in edges if e["kind"] == "cited-by")
    citation["proof_path"] = True
    rejects("Citation promoted to foundation", "cannot establish a proof", lambda: graphs(dict(g, edges=edges)))
    claims = [dict(c) for c in g["claims"]]
    incomplete = next(c for c in claims if c["status"] in INCOMPLETE)
    incomplete["gap_ids"] = []
    rejects("Open result loses its obligation", "missing obligation", lambda: graphs(dict(g, claims=claims)))
    bad = copy.deepcopy(g)
    claim = next(c for c in bad["claims"] if c["evidence_kind"] == "finite executable check")
    claim["status"] = "PROVED"
    node = next(n for n in bad["nodes"] if n["id"] == claim["new_graph_node_id"])
    node.update(kind="theorem", status="PROVED")
    rejects("Executable result promoted to theorem", "without a declaration or written proof", lambda: graphs(bad))
    falsified = dict(claim, source_statement="INVENTED_WORDS_AT_THIS_LOCATION")
    rejects("Fabricated primary excerpt", "quoted words absent", lambda: quotation(falsified))
    d = read(OUT / "source_manifest.json")["selected_declarations"][0]
    wrong = dict(d, name="WrongNamespace." + d["name"].split(".")[-1])
    rejects("Right Lean basename in wrong namespace", "no declaration named", lambda: declaration(wrong))
    rejects("Wrong file digest", "SHA-256", lambda: check_file(dict(path=d["path"], sha256="0"*64)))
    rust = read(OUT / "receipts/bound.json")
    edition = g["source_revision"]
    rejects("Execution recorded as the source edition", "audited source edition",
            lambda: replay_revision(dict(rust, source_revision=rust["execution_revision"]), edition, formal=False))
    rejects("Unavailable execution commit", "must name an available full Git commit",
            lambda: replay_revision(dict(rust, execution_revision="0"*40), edition, formal=False))
    path = LOCAL + "/rust/conflict_check.rs"
    wrong_inputs = {**rust["execution_inputs"], path: "0"*64}
    rejects("Rust bytes differ from the recorded execution commit", "execution bytes",
            lambda: replay_revision(dict(rust, execution_inputs=wrong_inputs), edition, formal=False))
    bad = copy.deepcopy(g)
    claim = next(c for c in bad["claims"] if c["verification_state"] == "fresh_pinned_kernel")
    claim["receipt_ids"] = ["IK-RCT-FORMAL-02"]
    rejects("Existing receipt from the wrong formal scope", "outside formal receipt scope", lambda: formal_receipts(bad))
    # A control with a two-node cycle, a self-loop and an outgoing edge tests the branch absent from this graph.
    edges = [("a", "b", "ab"), ("b", "a", "ba"), ("b", "b", "bb"), ("b", "c", "bc"), ("d", "d", "dd")]
    groups = [{"members": ["a","b"], "internal_edges": ["ab","ba","bb"]}, {"members":["d"],"internal_edges":["dd"]}]
    same(cycles("abcd", edges, groups, "control SCC"), 2, "positive cycle detection")
    groups[0]["internal_edges"].remove("bb")
    rejects("Hidden internal edge in a reported cycle", "control SCC", lambda: cycles("abcd", edges, groups, "control SCC"))
    where = OUT / "visualization/map.svg"
    doc = ET.parse(where).getroot()
    cfg = parse(Page((where.parent / "map.html").read_text("utf-8")).scripts["map-config"])
    gh = sha((OUT / "knowledge_graph.json").read_bytes())
    def visual(tree):
        return svg_view(g, where, "overview", set(cfg["overview"]), depths(g), cfg, gh, doc=tree)
    damaged = copy.deepcopy(doc)
    path = next(e for e in damaged.iter() if e.get("data-edge"))
    path.attrib.pop("data-edge")
    rejects("Visible edge omitted while metadata remains intact", "displayed edge set", lambda: visual(damaged))
    damaged = copy.deepcopy(doc)
    node = next(e for e in damaged.iter() if (e.get("data-node") or "").startswith("IK-NODE-"))
    wire = next(e for e in node.findall("{*}text") if (e.text or "").startswith("IK-CLM-"))
    wire.text = "IK-CLM-9999"
    rejects("Wrong visible claim ID with intact embedded graph", "interactive node labels", lambda: visual(damaged))
    damaged = copy.deepcopy(doc)
    meta = damaged.find("{*}metadata")
    meta.text = json.dumps(dict(parse(meta.text), graph_sha256="f"*64))
    rejects("SVG from a different graph", "graph digest", lambda: visual(damaged))
    return {"positive_cycle_fixture": {"cyclic_components": 2, "internal_edges": 4},
            "rejected": len(outcomes), "negative_controls": outcomes}


def report():
    graph_path = OUT / "knowledge_graph.json"
    g = read(graph_path)
    sections = {}
    todo = [("graph_schema", lambda: schema(g, read(OUT / "graph.schema.json")) or {"version": g["schema_version"]}),
            ("graph", lambda: graphs(g)), ("ledgers", lambda: ledgers(g)), ("source_custody", lambda: sources(g)),
            ("archive", lambda: archive(g)), ("receipt_scope", lambda: receipts(g)),
            ("display", lambda: views(g)), ("documents", documents), ("mutation_controls", lambda: controls(g))]
    for name, check in todo:
        try:
            sections[name] = check()
        except (Invalid, KeyError, OSError, ValueError, ET.ParseError) as e:
            raise Invalid(f"{name}: {e}") from e
    # Raw hashes also bind the report to the code and final standalone deliverables. Exclude the report itself.
    outputs = {}
    for path in sorted(OUT.rglob("*")):
        if not path.is_file() or path == OUT / "validation_report.json" or "__pycache__" in path.parts:
            continue
        outputs[path.relative_to(OUT).as_posix()] = sha(path.read_bytes())
    return {"schema_version": "1.0", "result": "PASS", "working_revision": g["source_revision"],
            "command": "python -B experiments/institutional_knowledge_transfer/python/validate.py",
            "scope": "Independent structural, local source and recorded evidence checks. "
                     "The formal and browser receipts identify their own executions. "
                     "This validator does not invoke Lean, Rust, Node or a browser.",
            "checks": sections, "output_sha256": outputs}


def published_bundle():
    """Check the published report and its manifest digests without reading later working-tree bytes."""
    study = RECORDED_TRANSFER.as_posix()
    report_blob = git_blob(PUBLISHED, study + "/validation_report.json")
    manifest_blob = git_blob(PUBLISHED, study + "/source_manifest.json")
    require(report_blob is not None and manifest_blob is not None, "published bundle is not in this clone")
    saved = parse(report_blob)
    manifest = parse(manifest_blob)
    require(saved.get("result") == "PASS", "published validation report did not pass")
    same(saved.get("working_revision"), BASE, "published working revision")
    checked = 0
    for row in manifest["file_hashes"]:
        found = resolve_at(BASE, row["path"], row["sha256"])
        if not accepts(found):
            found = resolve_at(PUBLISHED, row["path"], row["sha256"])
        require(accepts(found), f"published digest unresolved: {row['path']} ({found['status']})")
        checked += 1
    counts = saved["checks"]["graph"]
    print(f"PASS published {PUBLISHED[:12]} {counts['claims']} claims, {counts['nodes']} nodes, "
          f"{counts['edges']} edges, {checked} manifest digests")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write the successful report after all checks")
    parser.add_argument("--mode", choices=("workspace", "published", "current"), default="workspace",
                        help="workspace checks this tree; published checks 4562c299; current reports drift")
    parser.add_argument("--revision", default="HEAD", help="Revision audited by --mode current")
    args = parser.parse_args()
    if args.mode == "current":
        require(not args.record, "current mode does not write an edition report")
        from current_audit import current_report
        print(json.dumps(current_report(args.revision), indent=2))
        return 0
    if args.mode == "published":
        require(not args.record, "published mode does not write a new edition report")
        return published_bundle()
    path = OUT / "validation_report.json"
    try:
        result = report()
        if args.record:
            text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
            temp = path.with_suffix(".json.tmp")
            try:
                temp.write_text(text, encoding="utf-8", newline="\n")
                temp.replace(path)
            finally:
                temp.unlink(missing_ok=True)
        else:
            saved = read(path)
            require(saved == result, "recorded validation report differs from current artifact checks; replay --record")
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as problem:
        print("FAIL", str(problem), file=sys.stderr)
        return 1
    count = result["checks"]["graph"]
    print(f"PASS {count['claims']} claims, {count['nodes']} nodes, {count['edges']} edges, "
          f"{result['checks']['mutation_controls']['rejected']} rejected controls")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())




