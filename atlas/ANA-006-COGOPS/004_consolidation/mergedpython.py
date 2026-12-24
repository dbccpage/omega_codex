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


