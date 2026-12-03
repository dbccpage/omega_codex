#!/usr/bin/env python3
"""Exact finite multiway rewriting and causal-invariance verifier.

Zero floats, zero true division, Python 3.12 standard library only.
Bridges Computation.Rewriting, Computation.WordRewriting,
Computation.R7DisjointInterchange, and MultiwayCausalInvariance.lean.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import itertools
import json
from pathlib import Path
import sys
from typing import Any

PACKAGE_DIR = Path(__file__).resolve().parents[1].joinpath("from_u0_to_computation")
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.parent.joinpath("docs", "evidence", "multiway_receipt.json")


@dataclass(frozen=True)
class Rule:
    rule_id: str
    lhs: tuple[str, ...]
    rhs: tuple[str, ...]


@dataclass(frozen=True)
class Token:
    symbol: str
    creator_event: int
    creator_slot: int


@dataclass(frozen=True)
class RedexMatch:
    rule: Rule
    pos: int


@dataclass(frozen=True)
class CausalEvent:
    event_id: int
    rule_id: str
    lhs: str
    rhs: str


@dataclass(frozen=True)
class CausalDAG:
    events: tuple[CausalEvent, ...]
    edges: tuple[tuple[tuple[int, int], tuple[int, int]], ...]


def word_from_str(s: str) -> tuple[str, ...]:
    return tuple(s)


def str_from_tokens(tokens: tuple[Token, ...]) -> str:
    return "".join(t.symbol for t in tokens)


def initial_tokens(word: str) -> tuple[Token, ...]:
    return tuple(Token(symbol=ch, creator_event=0, creator_slot=idx) for idx, ch in enumerate(word))


def find_redexes(tokens: tuple[Token, ...], rules: tuple[Rule, ...]) -> list[RedexMatch]:
    matches: list[RedexMatch] = []
    n = len(tokens)
    for pos in range(n):
        for rule in sorted(rules, key=lambda r: r.rule_id):
            m = len(rule.lhs)
            if pos + m <= n and tuple(t.symbol for t in tokens[pos : pos + m]) == rule.lhs:
                matches.append(RedexMatch(rule=rule, pos=pos))
    matches.sort(key=lambda rm: (rm.pos, rm.rule.rule_id))
    return matches


def apply_redex(
    tokens: tuple[Token, ...],
    match: RedexMatch,
    event_id: int,
) -> tuple[tuple[Token, ...], tuple[tuple[tuple[int, int], tuple[int, int]], ...]]:
    pos = match.pos
    lhs_len = len(match.rule.lhs)
    consumed = tokens[pos : pos + lhs_len]
    if tuple(t.symbol for t in consumed) != match.rule.lhs:
        raise AssertionError
    new_edges = tuple(
        ((tok.creator_event, tok.creator_slot), (event_id, in_slot))
        for in_slot, tok in enumerate(consumed)
    )
    produced = tuple(
        Token(symbol=sym, creator_event=event_id, creator_slot=out_slot)
        for out_slot, sym in enumerate(match.rule.rhs)
    )
    next_tokens = tokens[:pos] + produced + tokens[pos + lhs_len :]
    return next_tokens, new_edges


def are_disjoint(m1: RedexMatch, m2: RedexMatch) -> bool:
    end1 = m1.pos + len(m1.rule.lhs)
    end2 = m2.pos + len(m2.rule.lhs)
    return end1 <= m2.pos or end2 <= m1.pos


def shift_disjoint_redex(first: RedexMatch, second: RedexMatch) -> RedexMatch:
    if not (are_disjoint(first, second)):
        raise AssertionError
    if second.pos < first.pos:
        return second
    delta = len(first.rule.rhs) - len(first.rule.lhs)
    return RedexMatch(rule=second.rule, pos=second.pos + delta)


def find_causal_isomorphism(dag_a: CausalDAG, dag_b: CausalDAG) -> dict[str, int] | None:
    if len(dag_a.events) != len(dag_b.events) or len(dag_a.edges) != len(dag_b.edges):
        return None

    def compute_signatures(dag: CausalDAG) -> tuple[dict[int, tuple[int, str, int, int]], set[tuple[tuple[int, int], tuple[int, int]]]]:
        preds: dict[int, set[int]] = {ev.event_id: set() for ev in dag.events}
        in_deg: dict[int, int] = {ev.event_id: 0 for ev in dag.events}
        out_deg: dict[int, int] = {ev.event_id: 0 for ev in dag.events}
        for (u, _), (v, _) in dag.edges:
            preds[v].add(u)
            out_deg[u] = out_deg.get(u, 0) + 1
            in_deg[v] = in_deg.get(v, 0) + 1
        depth: dict[int, int] = {0: 0}
        for ev in sorted(dag.events, key=lambda e: e.event_id):
            if ev.event_id == 0:
                continue
            ps = preds.get(ev.event_id, set())
            depth[ev.event_id] = 1 + max((depth[p] for p in ps), default=0)
        sigs: dict[int, tuple[int, str, int, int]] = {}
        for ev in dag.events:
            label = f"{ev.rule_id}:{ev.lhs}->{ev.rhs}"
            sigs[ev.event_id] = (depth[ev.event_id], label, in_deg[ev.event_id], out_deg[ev.event_id])
        return sigs, set(dag.edges)

    sigs_a, edge_set_a = compute_signatures(dag_a)
    sigs_b, edge_set_b = compute_signatures(dag_b)

    buckets_a: dict[tuple[int, str, int, int], list[int]] = {}
    buckets_b: dict[tuple[int, str, int, int], list[int]] = {}
    for eid, sig in sigs_a.items():
        if eid != 0:
            buckets_a.setdefault(sig, []).append(eid)
    for eid, sig in sigs_b.items():
        if eid != 0:
            buckets_b.setdefault(sig, []).append(eid)

    if sorted(buckets_a.keys()) != sorted(buckets_b.keys()):
        return None
    for sig in buckets_a:
        if len(buckets_a[sig]) != len(buckets_b[sig]):
            return None
        buckets_a[sig].sort()
        buckets_b[sig].sort()

    ordered_sigs = sorted(buckets_a.keys())
    perm_choices = [list(itertools.permutations(buckets_b[sig])) for sig in ordered_sigs]

    for combo in itertools.product(*perm_choices):
        phi: dict[int, int] = {0: 0}
        for sig, b_perm in zip(ordered_sigs, combo):
            for a_id, b_id in zip(buckets_a[sig], b_perm):
                phi[a_id] = b_id
        mapped = {((phi[u], s_slot), (phi[v], d_slot)) for (u, s_slot), (v, d_slot) in edge_set_a}
        if mapped == edge_set_b:
            return {str(k): phi[k] for k in sorted(phi)}
    return None


def explore_multiway(
    start_word: str,
    rules: tuple[Rule, ...],
    max_depth: int = 10,
    max_paths: int = 128,
) -> dict[str, Any]:
    start_tokens = initial_tokens(start_word)
    visited_states: set[str] = {start_word}
    graph_edges: set[tuple[str, int, str, str]] = set()
    diamonds_checked = 0
    diamonds_passed = 0
    colliding_witness: dict[str, Any] | None = None
    foliations: list[dict[str, Any]] = []
    truncated = False

    def check_state_pairs(tokens: tuple[Token, ...], redexes: list[RedexMatch]) -> None:
        nonlocal diamonds_checked, diamonds_passed, colliding_witness
        word_str = str_from_tokens(tokens)
        for i, m1 in enumerate(redexes):
            for j, m2 in enumerate(redexes):
                if i == j:
                    continue
                if are_disjoint(m1, m2):
                    diamonds_checked += 1
                    w1, e1 = apply_redex(tokens, m1, 1)
                    m2_shifted = shift_disjoint_redex(m1, m2)
                    w12, e12 = apply_redex(w1, m2_shifted, 2)

                    w2, e2 = apply_redex(tokens, m2, 2)
                    m1_shifted = shift_disjoint_redex(m2, m1)
                    w21, e21 = apply_redex(w2, m1_shifted, 1)

                    if str_from_tokens(w12) != str_from_tokens(w21):
                        raise AssertionError
                    if set(e1) | set(e12) != set(e2) | set(e21):
                        raise AssertionError
                    diamonds_passed += 1
                elif colliding_witness is None and i < j:
                    colliding_witness = {
                        "redex_a": {"lhs": "".join(m1.rule.lhs), "pos": m1.pos, "rule_id": m1.rule.rule_id},
                        "redex_b": {"lhs": "".join(m2.rule.lhs), "pos": m2.pos, "rule_id": m2.rule.rule_id},
                        "shared_word": word_str,
                    }

    checked_pair_words: set[str] = set()

    def dfs(
        tokens: tuple[Token, ...],
        steps: list[dict[str, Any]],
        events: list[CausalEvent],
        edges: list[tuple[tuple[int, int], tuple[int, int]]],
        depth: int,
    ) -> None:
        nonlocal truncated
        cur_word = str_from_tokens(tokens)
        visited_states.add(cur_word)
        redexes = find_redexes(tokens, rules)
        if cur_word not in checked_pair_words:
            checked_pair_words.add(cur_word)
            check_state_pairs(tokens, redexes)

        if not redexes:
            if len(foliations) < max_paths:
                dag = CausalDAG(
                    events=tuple(events),
                    edges=tuple(sorted(edges)),
                )
                foliations.append(
                    {
                        "causal_dag": dag,
                        "normal_form": cur_word,
                        "steps": list(steps),
                    }
                )
            else:
                truncated = True
            return

        if depth >= max_depth:
            truncated = True
            return

        for rm in redexes:
            eid = depth + 1
            next_tokens, step_edges = apply_redex(tokens, rm, eid)
            next_word = str_from_tokens(next_tokens)
            visited_states.add(next_word)
            graph_edges.add((cur_word, rm.pos, rm.rule.rule_id, next_word))
            ev = CausalEvent(
                event_id=eid,
                rule_id=rm.rule.rule_id,
                lhs="".join(rm.rule.lhs),
                rhs="".join(rm.rule.rhs),
            )
            step_rec = {
                "after": next_word,
                "before": cur_word,
                "event_id": eid,
                "pos": rm.pos,
                "rule_id": rm.rule.rule_id,
            }
            dfs(
                next_tokens,
                steps + [step_rec],
                events + [ev],
                edges + list(step_edges),
                depth + 1,
            )

    root_event = CausalEvent(event_id=0, rule_id="INIT", lhs="", rhs=start_word)
    dfs(start_tokens, [], [root_event], [], 0)

    normal_forms = sorted({str(f["normal_form"]) for f in foliations})
    return {
        "colliding_redex_witness": colliding_witness,
        "diamond_commutations_checked": diamonds_checked,
        "diamond_commutations_passed": diamonds_passed,
        "edge_count": len(graph_edges),
        "foliations": foliations,
        "normal_forms": normal_forms,
        "path_count": len(foliations),
        "state_count": len(visited_states),
        "truncated": truncated,
    }


def serialize_dag(dag: CausalDAG) -> dict[str, Any]:
    return {
        "edges": [[[u, s], [v, d]] for (u, s), (v, d) in dag.edges],
        "events": [
            {"event_id": ev.event_id, "lhs": ev.lhs, "rhs": ev.rhs, "rule_id": ev.rule_id}
            for ev in dag.events
        ],
    }


def run_confluent_case(name: str, start_word: str, rules: tuple[Rule, ...]) -> dict[str, Any]:
    res = explore_multiway(start_word, rules, max_depth=12, max_paths=64)
    if res["truncated"] is not False:
        raise AssertionError(f"{name} truncated unexpectedly")
    if len(res["normal_forms"]) != 1:
        raise AssertionError(f"{name} expected unique normal form, got {res['normal_forms']}")
    if res["diamond_commutations_checked"] != res["diamond_commutations_passed"]:
        raise AssertionError

    foliations = res["foliations"]
    canonical_dag: CausalDAG = foliations[0]["causal_dag"]
    foliation_witnesses: list[dict[str, Any]] = []
    all_iso = True
    for fol in foliations:
        iso = find_causal_isomorphism(fol["causal_dag"], canonical_dag)
        if iso is None:
            all_iso = False
        foliation_witnesses.append(
            {
                "isomorphism_to_canonical": iso,
                "normal_form": fol["normal_form"],
                "steps": fol["steps"],
            }
        )
    if not (all_iso):
        raise AssertionError(f"{name} failed causal DAG isomorphism across foliations")

    return {
        "all_paths_converge_to_unique_nf": True,
        "canonical_causal_dag": serialize_dag(canonical_dag),
        "causal_dag_isomorphism_all_paths": all_iso,
        "diamond_commutations_checked": res["diamond_commutations_checked"],
        "diamond_commutations_passed": res["diamond_commutations_passed"],
        "edge_count": res["edge_count"],
        "foliation_witnesses": foliation_witnesses,
        "normal_forms": res["normal_forms"],
        "path_count": res["path_count"],
        "rules": [
            {"id": r.rule_id, "lhs": "".join(r.lhs), "rhs": "".join(r.rhs)} for r in rules
        ],
        "start_word": start_word,
        "state_count": res["state_count"],
        "truncated": False,
    }


def run_non_confluent_case(name: str, start_word: str, rules: tuple[Rule, ...]) -> dict[str, Any]:
    res = explore_multiway(start_word, rules, max_depth=10, max_paths=32)
    if res["truncated"] is not False:
        raise AssertionError
    if not (len(res["normal_forms"]) >= 2):
        raise AssertionError(f"{name} expected non-confluent split")
    if res["colliding_redex_witness"] is None:
        raise AssertionError
    return {
        "colliding_redex_witness": res["colliding_redex_witness"],
        "is_confluent": False,
        "normal_forms": res["normal_forms"],
        "rules": [
            {"id": r.rule_id, "lhs": "".join(r.lhs), "rhs": "".join(r.rhs)} for r in rules
        ],
        "start_word": start_word,
    }


def build_receipt() -> dict[str, Any]:
    swap_rules = (Rule("R_swap", word_from_str("12"), word_from_str("21")),)
    chain_rules = (
        Rule("R_ab", word_from_str("ab"), word_from_str("c")),
        Rule("R_cd", word_from_str("cd"), word_from_str("e")),
        Rule("R_ee", word_from_str("ee"), word_from_str("f")),
    )

    confluent_cases = {
        "adjacent_1212": run_confluent_case("adjacent_1212", "1212", swap_rules),
        "causal_chain_abdabd": run_confluent_case("causal_chain_abdabd", "abdabd", chain_rules),
        "disjoint_gap_12012": run_confluent_case("disjoint_gap_12012", "12012", swap_rules),
        "disjoint_three_12012012": run_confluent_case("disjoint_three_12012012", "12012012", swap_rules),
    }

    if confluent_cases["disjoint_gap_12012"]["normal_forms"] != ["21021"]:
        raise AssertionError
    if confluent_cases["disjoint_gap_12012"]["path_count"] != 2:
        raise AssertionError
    if confluent_cases["disjoint_three_12012012"]["normal_forms"] != ["21021021"]:
        raise AssertionError
    if confluent_cases["disjoint_three_12012012"]["path_count"] != 6:
        raise AssertionError
    if confluent_cases["adjacent_1212"]["normal_forms"] != ["2211"]:
        raise AssertionError
    if confluent_cases["adjacent_1212"]["state_count"] != 5:
        raise AssertionError
    if confluent_cases["causal_chain_abdabd"]["normal_forms"] != ["f"]:
        raise AssertionError
    if confluent_cases["causal_chain_abdabd"]["path_count"] != 6:
        raise AssertionError

    non_confluent_countermodels = {
        "colliding_two_rules_abc": run_non_confluent_case(
            "colliding_two_rules_abc",
            "abc",
            (
                Rule("R_ab", word_from_str("ab"), word_from_str("x")),
                Rule("R_bc", word_from_str("bc"), word_from_str("y")),
            ),
        ),
        "self_overlap_single_rule_aaa": run_non_confluent_case(
            "self_overlap_single_rule_aaa",
            "aaa",
            (Rule("R_aa", word_from_str("aa"), word_from_str("b")),),
        ),
    }

    guard_rule = Rule("R_grow", word_from_str("a"), word_from_str("ab"))
    guard_res = explore_multiway("a", (guard_rule,), max_depth=4, max_paths=32)
    if guard_res["truncated"] is not True:
        raise AssertionError
    if guard_res["normal_forms"] != []:
        raise AssertionError
    if guard_res["state_count"] != 5:
        raise AssertionError

    # Unified finite boundary projection (q_* w)(b) = sum_{q(e)=b} w(e)
    # aligned with BoundaryProjectionBridge.lean (DER-44992 & §4.8).
    # Total carrier E = {0, 1, 2, 3}, projection q = (0, 0, 1, 1) onto B = {0, 1}.
    q_map = (0, 0, 1, 1)
    retained_fibres = {b: [e for e in range(4) if q_map[e] == b] for b in (0, 1)}
    if retained_fibres != {0: [0, 1], 1: [2, 3]}:
        raise ValueError("unexpected retained fibres")

    nat_weights = (1, 2, 2, 1)
    nat_push = {b: sum(nat_weights[e] for e in retained_fibres[b]) for b in (0, 1)}
    bool_from_nat = {b: (nat_push[b] > 0) for b in (0, 1)}
    bool_push = {b: any(nat_weights[e] > 0 for e in retained_fibres[b]) for b in (0, 1)}
    if nat_push != {0: 3, 1: 3} or bool_from_nat != bool_push or bool_push != {0: True, 1: True}:
        raise ValueError("Boolean shadow commutation check failed")

    signed_weights = (1, -1, 1, 1)
    signed_push = {b: sum(signed_weights[e] for e in retained_fibres[b]) for b in (0, 1)}
    signed_supp_nonempty_at_0 = any(signed_weights[e] != 0 for e in retained_fibres[0])
    if signed_push != {0: 0, 1: 2} or not signed_supp_nonempty_at_0:
        raise ValueError("signed cancellation witness check failed")

    gi_weights = ((1, 0), (-1, 0), (0, 1), (0, 1))
    gi_push = {
        b: [
            sum(gi_weights[e][0] for e in retained_fibres[b]),
            sum(gi_weights[e][1] for e in retained_fibres[b]),
        ]
        for b in (0, 1)
    }
    if gi_push != {0: [0, 0], 1: [0, 2]}:
        raise ValueError("Gaussian-integer cancellation witness check failed")

    diamond_12012_schedules = confluent_cases["disjoint_gap_12012"]["path_count"]
    diamond_12012_classes = 1 if confluent_cases["disjoint_gap_12012"]["causal_dag_isomorphism_all_paths"] else 0
    three_12012012_schedules = confluent_cases["disjoint_three_12012012"]["path_count"]
    three_12012012_classes = 1 if confluent_cases["disjoint_three_12012012"]["causal_dag_isomorphism_all_paths"] else 0
    if diamond_12012_schedules != 2 or diamond_12012_classes != 1:
        raise ValueError("diamond schedule vs causal-class separation check failed")
    if three_12012012_schedules != 6 or three_12012012_classes != 1:
        raise ValueError("3-redex schedule vs causal-class separation check failed")

    # Ordered-list grouping counterexample (ordered_list_pushforward_noncomm_counterexample):
    list_carrier = [0, 1, 2]
    list_q = {0: 0, 1: 1, 2: 0}
    list_direct = [e for e in list_carrier if True]
    list_grouped = [e for b in (0, 1) for e in list_carrier if list_q[e] == b]
    if list_direct != [0, 1, 2] or list_grouped != [0, 2, 1] or list_direct == list_grouped:
        raise ValueError("ordered list non-commutative grouping check failed")

    boundary_projection_bridge = {
        "bool_shadow_commutes_with_nat": bool_from_nat == bool_push,
        "diamond_12012": {
            "causal_class_count": diamond_12012_classes,
            "schedule_count": diamond_12012_schedules,
        },
        "disjoint_three_12012012": {
            "causal_class_count": three_12012012_classes,
            "schedule_count": three_12012012_schedules,
        },
        "gi_pushforward": {"0": gi_push[0], "1": gi_push[1]},
        "nat_pushforward": {"0": nat_push[0], "1": nat_push[1]},
        "ordered_list_grouping_counterexample": {
            "common_nat_count": len(list_direct),
            "direct_filter": list_direct,
            "grouped_concat": list_grouped,
        },
        "retained_fibres": {"0": retained_fibres[0], "1": retained_fibres[1]},
        "signed_cancels_at_0": signed_push[0] == 0 and signed_supp_nonempty_at_0,
        "signed_pushforward": {"0": signed_push[0], "1": signed_push[1]},
    }

    return {
        "all_checks_passed": True,
        "boundary_projection_bridge": boundary_projection_bridge,
        "confluent_cases": confluent_cases,
        "module": "multiway_causal_check",
        "non_confluent_countermodels": non_confluent_countermodels,
        "non_terminating_guard": {
            "max_depth": 4,
            "normal_forms": guard_res["normal_forms"],
            "rule": {"id": guard_rule.rule_id, "lhs": "a", "rhs": "ab"},
            "start_word": "a",
            "states_visited": guard_res["state_count"],
            "truncated": guard_res["truncated"],
        },
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": "Unbounded infinite string-rewriting termination or full physical spacetime continuum claims.",
            "narrowest_claim": "Checks exact finite multiway state graphs, disjoint-redex diamonds, labeled causal DAG isomorphism, finite boundary pushforwards across semiring weights, and overlapping-redex non-confluence countermodels.",
            "supports": "Finite multiway causal invariance witnesses, boundary-pushforward schedule-vs-class separations, and non-confluence countermodels aligned with Computation.R7DisjointInterchange and BoundaryProjectionBridge.",
        },
        "terms": [
            "Bounded depth and path budget exploration over finite string-rewrite systems.",
            "Token-provenance causal dependency tracking across length-changing rewrites.",
            "Zero floats and zero true division; exact deterministic UTF-8 JSON.",
        ],
        "zero_float_mode": True,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run finite multiway causal-invariance verification.")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH, help="Output JSON receipt path.")
    parser.add_argument("--stdout", action="store_true", help="Print JSON to stdout without writing disk.")
    parser.add_argument("--check", action="store_true", help="Verify --output matches regenerated JSON byte-for-byte.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    rendered = render_json(build_receipt())
    if args.stdout:
        sys.stdout.buffer.write(rendered.encode("utf-8"))
        sys.stdout.buffer.flush()
        return 0
    out_path: Path = args.output
    if args.check:
        if not out_path.is_file():
            sys.stderr.write(f"Missing receipt for --check: {out_path}\n")
            return 1
        if out_path.read_bytes() != rendered.encode("utf-8"):
            sys.stderr.write(f"Receipt byte mismatch at {out_path}\n")
            return 1
        return 0
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
