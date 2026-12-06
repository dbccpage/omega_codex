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
