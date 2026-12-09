"""Witness-tower checks and four-move transition machine (consolidated from experiments/myasi)."""

from __future__ import annotations

from dataclasses import dataclass

from .types import AUTHORITY_EFFECT, Refusal, require_int

LEGAL_CHANGES = frozenset(
    {"identify", "remove_assertion", "add_term", "add_assertion"}
)


@dataclass(frozen=True)
class DemandAccount:
    """Demand register invariant: s_next = s - d + b with discharged <= prev and born disjoint."""

    previous: frozenset[str]
    discharged: frozenset[str]
    born: frozenset[str]
    remaining: frozenset[str]
    nxt: frozenset[str]
    s: int
    d: int
    b: int
    s_next: int


def demand_account(
    previous: set[str] | frozenset[str],
    discharged: set[str] | frozenset[str],
    born: set[str] | frozenset[str],
) -> DemandAccount:
    """Compute next demand register on exact disjoint subsets."""
    prev = frozenset(previous)
    gone = frozenset(discharged)
    births = frozenset(born)
    if not gone <= prev:
        raise Refusal("discharged_not_subset")
    remaining = prev - gone
    if births & remaining:
        raise Refusal("birth_meets_remaining")
    nxt = remaining | births
    account = DemandAccount(
        previous=prev,
        discharged=gone,
        born=births,
        remaining=remaining,
        nxt=nxt,
        s=len(prev),
        d=len(gone),
        b=len(births),
        s_next=len(nxt),
    )
    if account.s_next != account.s - account.d + account.b:
        raise Refusal("count_mismatch")
    return account


def identity_obstruction_after(obstruction_before: bool) -> bool:
    """Identity lift preserves any active obstruction."""
    return obstruction_before


def edge_boundary(src: int, tgt: int, vertices: int) -> tuple[int, ...]:
    require_int(src, "src")
    require_int(tgt, "tgt")
    require_int(vertices, "vertices")
    boundary = [0] * vertices
    boundary[src] -= 1
    boundary[tgt] += 1
    return tuple(boundary)


def two_point_obstruction() -> dict[str, object]:
    boundary = edge_boundary(0, 1, 2)
    required = tuple(0 for _ in boundary)
    return {
        "boundary": boundary,
        "required": required,
        "admits_retraction": boundary == required,
    }


def triangle_boundary(coeffs: tuple[int, int, int]) -> tuple[int, int, int]:
    x_ab, y_bc, w_ca = coeffs
    return (-x_ab + w_ca, x_ab - y_bc, y_bc - w_ca)


def triangle_obstruction() -> dict[str, object]:
    cycle = (1, 1, 1)
    cycle_boundary = triangle_boundary(cycle)
    return {
        "cycle": cycle,
        "cycle_boundary": cycle_boundary,
        "zero_sum_is_empty_fiber": False,
        "admits_retraction": cycle == (0, 0, 0),
    }


def component_count(
    vertices: tuple[str, ...], edges: tuple[tuple[str, str], ...]
) -> int:
    """Undirected component count; self-loops never merge distinct vertices."""
    parent = {vertex: vertex for vertex in vertices}

    def find(vertex: str) -> str:
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    def unite(left: str, right: str) -> None:
        lr, rr = find(left), find(right)
        if lr != rr:
            parent[rr] = lr

    for src, tgt in edges:
        if src != tgt:
            unite(src, tgt)
    return len({find(vertex) for vertex in vertices})


def graph_component_report() -> dict[str, int | bool]:
    vertices = ("a", "b")
    empty = component_count(vertices, ())
    loop = component_count(vertices, (("a", "a"),))
    edge = component_count(vertices, (("a", "b"),))
    return {
        "empty": empty,
        "loop": loop,
        "edge": edge,
        "loop_preserves_count": loop == empty,
        "edge_lowers_count": edge == empty - 1,
    }


def fiber_descent(
    report: dict[str, str], answer: dict[str, str]
) -> dict[str, object]:
    """Descent holds on the realized image iff answers are constant on report fibers."""
    if report.keys() != answer.keys():
        raise Refusal("report_answer_domain_mismatch")
    constant = all(
        answer[left] == answer[right]
        for left in report
        for right in report
        if report[left] == report[right]
    )
    descended: dict[str, str] = {}
    if constant:
        for point, image in report.items():
            descended[image] = answer[point]
    return {
        "constant_on_fibers": constant,
        "descended": descended if constant else None,
        "image": tuple(sorted(set(report.values()))),
    }


def report_grounded_steps(report_count: int) -> int:
    require_int(report_count, "report_count")
    if report_count <= 0:
        return 0
    return report_count - 1


def extra_strict_step_refused(report_count: int, steps_already: int) -> bool:
    require_int(steps_already, "steps_already")
    return steps_already >= report_grounded_steps(report_count)


def budget_covers(budget: int, costs: tuple[int, ...]) -> bool:
    require_int(budget, "budget")
    for cost in costs:
        require_int(cost, "cost")
    if budget < 0 or any(cost < 0 for cost in costs):
        raise Refusal("negative_budget")
    return budget >= sum(costs)


def enlarge_inventory(
    glyphs: set[str] | frozenset[str],
    fresh: set[str] | frozenset[str],
    k: int,
    working_spelling: bool,
    cheaper_all_fail: bool,
) -> frozenset[str]:
    require_int(k, "k")
    held = frozenset(glyphs)
    added = frozenset(fresh)
    if k < 1:
        raise Refusal("zero_k")
    if added & held:
        raise Refusal("fresh_not_fresh")
    if len(added) != k:
        raise Refusal("k_mismatch")
    if not working_spelling:
        raise Refusal("spelling_missing")
    if not cheaper_all_fail:
        raise Refusal("cheaper_works")
    return held | added


def legal_change(kind: str) -> bool:
    return kind in LEGAL_CHANGES


@dataclass(frozen=True)
class StepRequest:
    move: str
    stage_n: int = 0
    previous: frozenset[str] = frozenset()
    discharged: frozenset[str] = frozenset()
    born: frozenset[str] = frozenset()
    obstruction_before: bool = True
    repair: str = "identity"
    report: tuple[tuple[str, str], ...] = ()
    answer: tuple[tuple[str, str], ...] = ()
    judge_reads_same_report: bool = False
    external_judge: bool = False
    joint_witness: bool = False
    glyphs: frozenset[str] = frozenset()
    fresh: frozenset[str] = frozenset()
    k: int = 0
    working_spelling: bool = False
    cheaper_all_fail: bool = False
    change: str = ""
    execute: bool = False


def _maps(req: StepRequest) -> tuple[dict[str, str], dict[str, str]]:
    report, answer = dict(req.report), dict(req.answer)
    if len(report) != len(req.report) or len(answer) != len(req.answer):
        raise Refusal("duplicate_candidate")
    return report, answer


def _base(req: StepRequest) -> dict[str, object]:
    return {
        "authority_effect": AUTHORITY_EFFECT,
        "authorized": False,
        "proposal_is_execution": False,
        "actually_ran": False,
        "passed_locally": False,
        "holds_jointly": False,
        "stage_n": req.stage_n,
        "glyphs": req.glyphs,
        "obstruction_before": req.obstruction_before,
        "obstruction_after": req.obstruction_before,
        "accepted": False,
    }


def _evaluate_move(req: StepRequest) -> dict[str, object]:
    if req.change in {"xrx", "add_xrx"}:
        raise Refusal("xrx")
    if req.change and not legal_change(req.change):
        raise Refusal("unknown_change")
    if req.move == "refuse":
        out = _base(req)
        out["move"] = "refuse"
        out["reason"] = "refused"
        return out
    if req.move not in {"discharge", "build", "enlarge"}:
        raise Refusal("unknown_move")
    if not req.external_judge:
        raise Refusal("self_authorization")
    report, answer = _maps(req)
    if report or answer:
        descent = fiber_descent(report, answer)
        if req.judge_reads_same_report and not descent["constant_on_fibers"]:
            raise Refusal("split_fiber")
    out = _base(req)
    out["move"] = req.move
    out["reason"] = "accepted"
    out["accepted"] = True
    if req.move == "discharge":
        if not req.obstruction_before:
            raise Refusal("nothing_to_discharge")
        account = demand_account(req.previous, req.discharged, req.born)
        if req.repair == "identity":
            if identity_obstruction_after(req.obstruction_before):
                raise Refusal("identity_keeps_obstruction")
        elif req.repair != "witnessed_clear":
            raise Refusal("unknown_repair")
        out["obstruction_after"] = False
        out["passed_locally"] = True
        out["holds_jointly"] = req.joint_witness
        out["demands"] = account.nxt
        out["s_next"] = account.s_next
        return out
    if req.move == "build":
        account = demand_account(req.previous, req.discharged, req.born)
        if not account.born:
            raise Refusal("build_needs_term")
        out["obstruction_after"] = req.obstruction_before
        out["passed_locally"] = True
        out["holds_jointly"] = req.joint_witness
        out["demands"] = account.nxt
        out["s_next"] = account.s_next
        return out
    inventory = enlarge_inventory(
        req.glyphs,
        req.fresh,
        req.k,
        req.working_spelling,
        req.cheaper_all_fail,
    )
    out["stage_n"] = req.stage_n + 1
    out["glyphs"] = inventory
    out["passed_locally"] = True
    out["holds_jointly"] = req.joint_witness
    return out


def one_step(req: StepRequest) -> dict[str, object]:
    """Execute one fail-closed witness-tower step; authority stays None."""
    try:
        result = _evaluate_move(req)
    except Refusal as refusal:
        result = _base(req)
        result["move"] = "refuse"
        result["reason"] = refusal.code
    result["actually_ran"] = bool(req.execute) and result["move"] != "refuse"
    result["authorized"] = False
    result["proposal_is_execution"] = False
    result["authority_effect"] = AUTHORITY_EFFECT
    return result


def run_demo() -> list[str]:
    """Replay the canonical finite refusals preserved by the witness tower."""
    return [
        str(one_step(StepRequest(
            move="discharge",
            previous=frozenset({"a"}),
            discharged=frozenset({"a"}),
            repair="identity",
            external_judge=True,
        ))["reason"]),
        str(one_step(StepRequest(
            move="discharge",
            previous=frozenset({"need"}),
            discharged=frozenset({"need"}),
            repair="witnessed_clear",
            report=(("x", "r"), ("y", "r")),
            answer=(("x", "0"), ("y", "1")),
            judge_reads_same_report=True,
            external_judge=True,
        ))["reason"]),
        str(one_step(StepRequest(
            move="enlarge",
            glyphs=frozenset({"a"}),
            fresh=frozenset({"b"}),
            k=1,
            working_spelling=True,
            cheaper_all_fail=True,
            external_judge=False,
        ))["reason"]),
        str(one_step(StepRequest(
            move="enlarge",
            glyphs=frozenset({"a"}),
            k=0,
            external_judge=True,
            working_spelling=True,
            cheaper_all_fail=True,
        ))["reason"]),
        str(one_step(StepRequest(
            move="build",
            change="add_xrx",
            born=frozenset({"t"}),
            external_judge=True,
        ))["reason"]),
    ]
