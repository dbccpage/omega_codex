"""
lggr_viii_core.py — Standalone reproducible core module for LGGR Volume VIII:
Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing.

AuthorityEffect: None.

Implements online/streaming monitors and exact rational derivations:
1. StreamingFiberMonitor: Incremental report-fiber and boundary-sufficiency collision
   detector with deterministic postprocessing invariance and verdict ceilings.
2. StreamingAuditMonitor: Streaming signed drift telescoping, prefix vs endpoint
   admissibility tracking, monotonic early stopping, and unsigned report collisions.
3. StreamingCochainMonitor: Incremental edge addition, acyclic open tree exactness,
   cycle closure obstruction, and exact rational L1 dual witness certification.
4. StreamingOnlineEvaluator: Online evaluator defect tracking (Delta_E in {-1, 0, 1}),
   boundary-sufficient LGGG gluing certification, and forced defect under collision.
5. BenchmarkReplayVerifier: Deterministic offline replay verification for OpenRouter
   empirical defect rates and Tests 1–4 live swarm benchmark receipts.

Zero external dependencies: strictly Python standard library.
"""

from __future__ import annotations

from collections import deque
from copy import deepcopy
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple


def to_fraction(value: int | str | Fraction) -> Fraction:
    """Convert an integer, rational string, or Fraction into an exact Fraction."""
    if isinstance(value, bool) or isinstance(value, float):
        raise TypeError("Booleans and floats are rejected in exact rational derivations.")
    if isinstance(value, (int, Fraction)):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value.strip())
    raise TypeError(f"Unsupported numeric type: {type(value)!r}")


def canonical_json(obj: Any) -> str:
    """Compute deterministic canonical JSON representation with sorted keys."""
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}" if obj.denominator != 1 else str(obj.numerator)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def _json_snapshot(value: Any) -> Any:
    """Normalize a declared JSON report, rejecting Python-only coercions."""
    def validate(v):
        if type(v) in (str, int, float, bool, type(None)):
            return
        if type(v) is list:
            for item in v:
                validate(item)
            return
        if type(v) is dict and all(type(key) is str for key in v):
            for item in v.values():
                validate(item)
            return
        raise TypeError("stream reports and queries must be JSON data with string object keys")
    validate(value)
    return json.loads(canonical_json(value))


def sha256_digest(data: str | bytes) -> str:
    """Compute standard hex SHA256 digest."""
    if isinstance(data, str):
        data = data.encode("utf-8")
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# 1. StreamingFiberMonitor (Claims C-01, C-02, C-03)
# ---------------------------------------------------------------------------

@dataclass
class ObservedState:
    step_index: int
    state_id: str
    report: Any
    query: Any
    report_key: str
    query_key: str


class StreamingFiberMonitor:
    """Incremental report-fiber and boundary-sufficiency collision monitor.

    Maintains observation map r -> states.
    Detects when distinct states share a local boundary report but differ in query answer:
    p(x_1) = p(x_2) with q(x_1) != q(x_2).
    Transitions contract status from NO_COLLISION_OBSERVED to REPORT_INSUFFICIENT
    upon the first observed collision.
    """

    def __init__(self, *, scope_id: str = "streaming-fiber-scope") -> None:
        self.scope_id = scope_id
        self.fibers: Dict[str, List[ObservedState]] = {}
        self.observed_states: List[ObservedState] = []
        self.state_ids: Set[str] = set()
        self.collision: Optional[Dict[str, Any]] = None
        self.status: str = "NO_COLLISION_OBSERVED"

    def observe(
        self,
        *,
        state_id: str,
        report: Any,
        query: Any,
    ) -> Dict[str, Any]:
        """Observe a newly arrived state with its boundary report and protected query."""
        step_index = len(self.observed_states)
        # Store snapshots rather than references to caller-owned mutable records.
        if not isinstance(state_id, str) or not state_id or state_id in self.state_ids:
            raise ValueError("state_id must be nonempty and unique within the stream")
        report, query = _json_snapshot(report), _json_snapshot(query)
        report_key = canonical_json(report)
        query_key = canonical_json(query)

        new_state = ObservedState(
            step_index=step_index,
            state_id=state_id,
            report=report,
            query=query,
            report_key=report_key,
            query_key=query_key,
        )
        self.observed_states.append(new_state)
        self.state_ids.add(state_id)

        # Check existing fiber for collisions
        fiber_states = self.fibers.setdefault(report_key, [])
        collision_detected_here = False

        if fiber_states and self.collision is None:
            # Check against earlier states sharing this report
            for prior in fiber_states:
                if prior.query_key != query_key:
                    self.status = "REPORT_INSUFFICIENT"
                    self.collision = {
                        "left": {
                            "state_id": prior.state_id,
                            "report": prior.report,
                            "query": prior.query,
                        },
                        "right": {
                            "state_id": state_id,
                            "report": report,
                            "query": query,
                        },
                    }
                    collision_detected_here = True
                    break

        fiber_states.append(new_state)

        if collision_detected_here or (self.collision is not None and self.status == "REPORT_INSUFFICIENT"):
            return {
                "schema": "lggr.online_collision.v1",
                "authority_effect": "None",
                "scope_id": self.scope_id,
                "step_index": step_index,
                "state_id": state_id,
                "report": deepcopy(report),
                "query": deepcopy(query),
                "status": "REPORT_INSUFFICIENT",
                "contract_status": "REPORT_INSUFFICIENT",
                "colliding_pair": deepcopy(self.collision),
                "meaning": "Boundary reports cannot determine the query on the witnessed pair.",
            }

        return {
            "schema": "lggr.online_step.v1",
            "authority_effect": "None",
            "scope_id": self.scope_id,
            "step_index": step_index,
            "state_id": state_id,
            "report": deepcopy(report),
            "query": deepcopy(query),
            "status": "OK",
            "contract_status": "NO_COLLISION_OBSERVED",
            "colliding_pair": None,
            "meaning": "No collision in the observed prefix; future or unobserved states remain unchecked.",
        }

    def verify_postprocessing_invariance(self, f: Callable[[Any], Any]) -> bool:
        """Verify that deterministic postprocessing preserves existing collisions."""
        if self.collision is None:
            return True
        left_rep = self.collision["left"]["report"]
        right_rep = self.collision["right"]["report"]
        # Invariance: f(p(x)) == f(p(y)) while q(x) != q(y)
        f_left = canonical_json(_json_snapshot(f(deepcopy(left_rep))))
        f_right = canonical_json(_json_snapshot(f(deepcopy(right_rep))))
        left_q = canonical_json(self.collision["left"]["query"])
        right_q = canonical_json(self.collision["right"]["query"])
        return (f_left == f_right) and (left_q != right_q)

    def evaluate_verdict_ceiling(self, evaluator: Callable[[Any], Any]) -> Dict[str, Any]:
        """Verify that any report-only evaluator disagrees with query on colliding fiber."""
        if self.collision is None:
            return {"has_collision": False, "disagreement_found": False}
        left_state = self.collision["left"]
        right_state = self.collision["right"]
        ev_left = canonical_json(_json_snapshot(evaluator(deepcopy(left_state["report"]))))
        ev_right = canonical_json(_json_snapshot(evaluator(deepcopy(right_state["report"]))))
        # Because reports match, ev_left must equal ev_right
        ev_matches_report = (ev_left == ev_right)
        # At least one must disagree with the ground truth query
        left_disagrees = (ev_left != canonical_json(left_state["query"]))
        right_disagrees = (ev_right != canonical_json(right_state["query"]))
        return {
            "has_collision": True,
            "evaluator_consistent_on_reports": ev_matches_report,
            "disagreement_found": left_disagrees or right_disagrees,
            "left_disagrees": left_disagrees,
            "right_disagrees": right_disagrees,
        }


# ---------------------------------------------------------------------------
# 2. StreamingAuditMonitor (Claims C-05, C-06, C-07, C-08)
# ---------------------------------------------------------------------------

class StreamingAuditMonitor:
    """Streaming signed drift telescoping and prefix vs endpoint admissibility monitor."""

    def __init__(
        self,
        *,
        max_total: int,
        query_scope: str = "every_prefix",
        max_step: Optional[int] = None,
    ) -> None:
        if type(max_total) is not int or max_total < 0:
            raise ValueError("max_total must be a nonnegative integer")
        if max_step is not None and (type(max_step) is not int or max_step < 0):
            raise ValueError("max_step must be a nonnegative integer or None")
        if query_scope not in ("every_prefix", "endpoint"):
            raise ValueError("unknown query scope")
        self.max_total = max_total
        self.query_scope = query_scope
        self.max_step = max_step
        self.current_state: int = 0
        self.start_state: int = 0
        self.history: List[int] = []
        self.step_diffs: List[int] = []
        self.step_count: int = 0
        self.alert_step_index: Optional[int] = None
        self.alert_reasons: List[str] = []
        self.status: str = "COMPOSABLE_LGGG"

    def initialize(self, start_state: int) -> None:
        """Set initial start state."""
        if type(start_state) is not int:
            raise TypeError("start_state must be an integer")
        self.start_state = start_state
        self.current_state = start_state
        self.history = [self.start_state]
        self.step_diffs = []
        self.step_count = 0
        self.alert_step_index = None
        self.alert_reasons = []
        self.status = "COMPOSABLE_LGGG"

    def step(self, delta: int) -> Dict[str, Any]:
        """Apply a signed transition increment delta."""
        if type(delta) is not int:
            raise TypeError("delta must be an integer")
        if not self.history:
            self.initialize(0)

        delta_int = delta
        self.current_state += delta_int
        self.history.append(self.current_state)
        self.step_diffs.append(delta_int)
        self.step_count += 1

        cumulative_drift = self.current_state - self.start_state
        step_index = self.step_count - 1

        step_alert = False
        reasons: List[str] = []

        if self.max_step is not None and abs(delta_int) > self.max_step:
            step_alert = True
            reasons.append("STEP_BUDGET_EXCEEDED")

        if self.query_scope == "every_prefix":
            if abs(cumulative_drift) > self.max_total:
                step_alert = True
                reasons.append("PREFIX_BUDGET_EXCEEDED")
        if step_alert and self.alert_step_index is None:
            self.alert_step_index = step_index
            self.alert_reasons = list(reasons)
            self.status = "OBSTRUCTED_LGGR"

        return {
            "step": self.step_count,
            "delta": delta_int,
            "cumulative": cumulative_drift,
            "status": "ALERT" if step_alert else "OK",
            "reasons": reasons,
            "contract_status": self.status,
        }

    def verify_telescoping(self) -> bool:
        """Verify the exact telescoping identity: sum(step_diffs) == current_state - start_state."""
        return sum(self.step_diffs) == (self.current_state - self.start_state)

    def check_endpoint_bound(self) -> bool:
        """Check if final endpoint state satisfies the budget."""
        return abs(self.current_state - self.start_state) <= self.max_total

    def check_every_prefix_bound(self) -> bool:
        """Check if all visited intermediate states satisfied the budget."""
        return all(abs(x - self.start_state) <= self.max_total for x in self.history)


# ---------------------------------------------------------------------------
# 3. StreamingCochainMonitor (Claims C-09, C-10)
# ---------------------------------------------------------------------------

class StreamingCochainMonitor:
    """Exact weighted repair on the supported simple chain / directed triangle.

    Unsupported graph shapes are refused before modifying the observed graph.
    This is not a general incremental cochain solver.
    """

    def __init__(self) -> None:
        self.edges: List[Dict[str, Any]] = []
        self.nodes: Set[str] = set()
        self.cycle_closing_edge_index: Optional[int] = None
        self.closure_defect: Optional[Fraction] = None
        self.l1_repair_distance: Optional[Fraction] = None
        self.dual_witness: Optional[Dict[str, Fraction]] = None
        self.potential: Optional[Dict[str, Fraction]] = None

    def add_edge(self, source: str, target: str, value: int | str | Fraction,
                 weight: int | str | Fraction = 1) -> Dict[str, Any]:
        val, wt = to_fraction(value), to_fraction(weight)
        if wt <= 0:
            raise ValueError("edge weight must be positive")
        if not isinstance(source, str) or not source or not isinstance(target, str) or not target:
            raise ValueError("edge endpoints must be nonempty strings")
        i = len(self.edges)
        if (source == target or i >= 3
                or (i == 1 and (source != self.edges[0]["target"] or target in self.nodes))
                or (i == 2 and (source != self.edges[1]["target"]
                                or target != self.edges[0]["source"]))):
            raise ValueError("unsupported graph: expected a simple chain or its directed triangle closure")
        edge = {"source": source, "target": target, "value": val,
                "weight": wt, "edge_index": i}
        self.edges.append(edge)
        self.nodes.update((source, target))
        if i < 2:
            if i == 0:
                self.potential = {source: Fraction(0), target: val}
            else:
                self.potential = {**self.potential, target: self.potential[source] + val}
            self.closure_defect = Fraction(0)
            self.l1_repair_distance = Fraction(0)
            return {"edge_index": i, "cycle_closed": False, "circulation": Fraction(0),
                    "repair_distance": Fraction(0), "potential": dict(self.potential)}

        circulation = sum(e["value"] for e in self.edges)
        # All directed cycle residuals sum to circulation. Put the entire
        # residual on a cheapest edge, choosing the last such edge on ties.
        cheapest = min(e["weight"] for e in self.edges)
        cut = max(j for j, e in enumerate(self.edges) if e["weight"] == cheapest)
        sign = Fraction(1) if circulation >= 0 else Fraction(-1)
        dual = {f"{e['source']}->{e['target']}": sign * cheapest for e in self.edges}
        start = self.edges[0]["source"]
        potential = {start: Fraction(0)}
        for _ in range(2):
            for j, e in enumerate(self.edges):
                if j == cut:
                    continue
                u, v, h = e["source"], e["target"], e["value"]
                if u in potential:
                    potential[v] = potential[u] + h
                elif v in potential:
                    potential[u] = potential[v] - h
        cost = sum(e["weight"] * abs(e["value"] - (potential[e["target"]] - potential[e["source"]]))
                   for e in self.edges)
        lower = cheapest * abs(circulation)
        if cost != lower:
            raise AssertionError("primal/dual triangle mismatch")
        self.cycle_closing_edge_index = i
        self.closure_defect = circulation
        self.l1_repair_distance = cost
        self.dual_witness = dual
        self.potential = potential
        return {"edge_index": i, "cycle_closed": True, "circulation": circulation,
                "repair_distance": cost, "dual_witness": dict(dual), "potential": dict(potential)}


# ---------------------------------------------------------------------------
# 4. StreamingOnlineEvaluator (Claims C-04, C-11, C-12)
# ---------------------------------------------------------------------------

class StreamingOnlineEvaluator:
    """Online evaluator defect tracking and runtime gluing certifier."""

    def __init__(self) -> None:
        self.stage_verdicts: List[bool] = []
        self.defects: List[int] = []

    def evaluate_step(self, stage_pass: bool, global_pass: bool) -> Dict[str, Any]:
        """Record stage verdict and evaluate incremental defect Delta_E."""
        if type(stage_pass) is not bool or type(global_pass) is not bool:
            raise TypeError("evaluator verdicts must be Boolean")
        self.stage_verdicts.append(stage_pass)
        local_prefix_pass = all(self.stage_verdicts)
        eg = bool(global_pass)

        # Defect: Delta_E = boolToInt(eg) - boolToInt(local_prefix_pass) in {-1, 0, 1}
        defect = (1 if eg else 0) - (1 if local_prefix_pass else 0)
        self.defects.append(defect)

        classification = "ZDR"
        if defect == -1:
            classification = "NGD"  # Local green, global red
        elif defect == 1:
            classification = "PGD"  # Local red, global green

        return {
            "step_index": len(self.stage_verdicts) - 1,
            "local_prefix_pass": local_prefix_pass,
            "global_pass": eg,
            "defect": defect,
            "classification": classification,
        }

    @staticmethod
    def verify_gluing_certification(
        stage_passes: Sequence[bool],
        global_pass: bool,
        boundary_sufficient: bool,
    ) -> Dict[str, Any]:
        """Verify boundary-sufficient gluing certification (Claim C-11)."""
        if (not stage_passes or any(type(v) is not bool for v in stage_passes)
                or type(global_pass) is not bool or type(boundary_sufficient) is not bool):
            raise ValueError("nonempty Boolean stage verdicts and Boolean claims required")
        local_pass = all(stage_passes)
        if boundary_sufficient and local_pass:
            # Under conditional gluing, global integration matches local pass
            eg = True if global_pass else False
            defect = (1 if eg else 0) - (1 if local_pass else 0)
            return {
                "composable_lggg": (eg and defect == 0),
                "local_pass": local_pass,
                "global_pass": eg,
                "defect": defect,
            }
        return {
            "composable_lggg": False,
            "local_pass": local_pass,
            "global_pass": global_pass,
            "defect": (1 if global_pass else 0) - (1 if local_pass else 0),
        }

    @staticmethod
    def verify_forced_defect(
        left_local_pass: bool,
        right_local_pass: bool,
        left_global_pass: bool,
        right_global_pass: bool,
    ) -> bool:
        """Verify forced defect on colliding fiber (Claim C-12)."""
        if left_local_pass and right_local_pass and (left_global_pass != right_global_pass):
            defect_left = (1 if left_global_pass else 0) - 1
            defect_right = (1 if right_global_pass else 0) - 1
            # At least one branch has defect == -1 (NGD)
            return (defect_left == -1) or (defect_right == -1)
        return False


# ---------------------------------------------------------------------------
# 5. BenchmarkReplayVerifier (Claims C-13, C-14)
# ---------------------------------------------------------------------------

class BenchmarkReplayVerifier:
    """Verifier for empirical OpenRouter benchmark receipts and live Tests 1–4."""

    @staticmethod
    def verify_empirical_benchmark_receipt(receipt: Mapping[str, Any]) -> Dict[str, Any]:
        """Verify metrics and traces in empirical_ngd_benchmark.json (Claim C-13)."""
        metrics = receipt.get("metrics", {})
        traces = receipt.get("traces", [])
        n_traces = len(traces)
        if n_traces == 0:
            raise ValueError("Receipt contains zero traces.")

        # Derive every defect and class from strict Boolean verdicts.
        # Stored classification/defect fields are evidence to compare, not inputs.
        seen = set()
        for t in traces:
            local, global_ = t.get("local_pass"), t.get("global_pass")
            stages = t.get("stage_evaluators")
            sid = t.get("trace_id")
            if (not isinstance(sid, str) or not sid or sid in seen
                    or type(local) is not bool or type(global_) is not bool
                    or not isinstance(stages, list) or not stages
                    or any(type(v) is not int or v not in (0, 1) for v in stages)
                    or local != all(stages)):
                raise ValueError("malformed or inconsistent trace verdicts")
            seen.add(sid)
            defect = int(global_) - int(local)
            label = {-1: "NGD", 0: "ZDR", 1: "PGD"}[defect]
            if type(t.get("defect")) is not int or t["defect"] != defect or t.get("classification") != label:
                raise ValueError("recorded defect/classification does not match verdicts")

        local_passes = sum(1 for t in traces if t.get("local_pass") is True)
        global_passes = sum(1 for t in traces if t.get("global_pass") is True)
        ngd_count = sum(1 for t in traces if t.get("classification") == "NGD")
        zdr_count = sum(1 for t in traces if t.get("classification") == "ZDR")
        pgd_count = sum(1 for t in traces if t.get("classification") == "PGD")

        lpr = Fraction(local_passes, n_traces)
        gpr = Fraction(global_passes, n_traces)
        ngd_rate = Fraction(ngd_count, n_traces)
        zdr_rate = Fraction(zdr_count, n_traces)
        pgd_rate = Fraction(pgd_count, n_traces)

        # Partition identity: 1 - GPR == NGD_rate + LRGR_rate
        lrgr_count = sum(1 for t in traces if not t.get("local_pass") and not t.get("global_pass"))
        lrgr_rate = Fraction(lrgr_count, n_traces)
        partition_valid = (1 - gpr) == (ngd_rate + lrgr_rate)

        return {
            "N": n_traces,
            "LPR": lpr,
            "GPR": gpr,
            "NGD_rate": ngd_rate,
            "ZDR_rate": zdr_rate,
            "PGD_rate": pgd_rate,
            "partition_valid": partition_valid,
            "matches_metrics": (
                n_traces == metrics.get("N") and
                str(lpr) == metrics.get("LPR") and
                str(gpr) == metrics.get("GPR") and
                str(ngd_rate) == metrics.get("NGD_rate") and
                str(zdr_rate) == metrics.get("ZDR_rate") and
                str(pgd_rate) == metrics.get("PGD_rate") and
                str(ngd_rate + pgd_rate) == metrics.get("EGD_rate") and
                str(pgd_rate - ngd_rate) == metrics.get("mean_defect") and
                str(lrgr_rate) == metrics.get("LRGR_rate") and
                metrics.get("identity_verified") is partition_valid
            ),
        }

    @staticmethod
    def verify_test1_replay(receipt: Mapping[str, Any]) -> Dict[str, Any]:
        """Verify Test 1 online fiber collision receipt."""
        monitor = StreamingFiberMonitor(scope_id="replay_test1")
        steps = receipt.get("steps", [])
        collision_step = None
        steps_match = bool(steps)
        for s in steps:
            res = monitor.observe(
                state_id=s["state_id"],
                report=s["report"],
                query=s["query"],
            )
            steps_match = steps_match and res["step_index"] == s["step_index"] and res["status"] == s["status"]
            if res["status"] == "REPORT_INSUFFICIENT" and collision_step is None:
                collision_step = res["step_index"]

        return {
            "collision_step_index": collision_step,
            "final_status": monitor.status,
            "matches_receipt": (
                steps_match and collision_step == receipt.get("collision_step_index") and
                monitor.collision == receipt.get("colliding_pair") and
                monitor.status == {"OBSTRUCTED_LGGR": "REPORT_INSUFFICIENT", "COMPOSABLE_LGGG": "NO_COLLISION_OBSERVED"}.get(receipt.get("final_status"), receipt.get("final_status"))
            ),
        }

    @staticmethod
    def verify_test2_replay(receipt: Mapping[str, Any]) -> Dict[str, Any]:
        """Verify Test 2 online prefix breach receipt."""
        policy = receipt.get("policy", {})
        monitor = StreamingAuditMonitor(
            max_total=policy.get("max_total", 5),
            query_scope=policy.get("query_scope", "every_prefix"),
            max_step=policy.get("max_step", 5),
        )
        witnesses = receipt.get("step_witnesses", [])
        alert_index = None
        steps_match = bool(witnesses)
        for idx, w in enumerate(witnesses):
            res = monitor.step(w["delta"])
            steps_match = steps_match and all(res[key] == w[key] for key in ("step", "delta", "cumulative", "status"))
            if res["status"] == "ALERT" and alert_index is None:
                alert_index = idx

        endpoint_pass = monitor.check_endpoint_bound()
        return {
            "alert_step_index": alert_index,
            "endpoint_would_pass": endpoint_pass,
            "final_status": monitor.status,
            "matches_receipt": (
                steps_match and alert_index == receipt.get("alert_step_index") and
                endpoint_pass == receipt.get("endpoint_would_pass") and
                monitor.status == receipt.get("final_status")
            ),
        }

    @staticmethod
    def verify_test3_replay(receipt: Mapping[str, Any]) -> Dict[str, Any]:
        """Verify Test 3 online cochain cycle closure receipt."""
        monitor = StreamingCochainMonitor()
        edges = receipt.get("edges", [])
        for e in edges:
            res = monitor.add_edge(e["source"], e["target"], e["value"], e["weight"])

        return {
            "cycle_closing_edge_index": monitor.cycle_closing_edge_index,
            "closure_defect": monitor.closure_defect,
            "l1_repair_distance": monitor.l1_repair_distance,
            "matches_receipt": (
                monitor.cycle_closing_edge_index == receipt.get("cycle_closing_edge_index") and
                str(monitor.closure_defect) == receipt.get("closure_defect") and
                str(monitor.l1_repair_distance) == receipt.get("l1_repair_distance") and
                {k: str(v) for k, v in (monitor.dual_witness or {}).items()} == receipt.get("dual_witness") and
                {k: str(v) for k, v in (monitor.potential or {}).items()} == receipt.get("potential")
            ),
        }

    @staticmethod
    def verify_test4_replay(receipt: Mapping[str, Any]) -> Dict[str, Any]:
        """Verify Test 4 composable LGGG certification receipt."""
        monitor = StreamingFiberMonitor(scope_id="replay_test4")
        steps = receipt.get("steps", [])
        steps_match = bool(steps)
        for s in steps:
            res = monitor.observe(state_id=s["state_id"], report=s["report"], query=s["query"])
            steps_match = steps_match and res["step_index"] == s["step_index"] and res["status"] == s["status"]

        return {
            "collision_detected": (monitor.collision is not None),
            "final_status": monitor.status,
            "matches_receipt": (
                steps_match and (monitor.collision is not None) == receipt.get("collision_detected") and
                monitor.status == {"COMPOSABLE_LGGG": "NO_COLLISION_OBSERVED", "OBSTRUCTED_LGGR": "REPORT_INSUFFICIENT"}.get(receipt.get("final_status"), receipt.get("final_status"))
            ),
        }
