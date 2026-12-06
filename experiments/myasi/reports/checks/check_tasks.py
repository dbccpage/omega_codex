"""Independent task-system checker. Stdlib only.

Conflict edges come from a single task giving two vertices different answers.
A decoder rho is feasible when, inside every task, equal rho-values carry one answer.
Chromatic number is a recursive assignment search, not a DP.
"""

from __future__ import annotations

import itertools
from collections import defaultdict
from pathlib import Path


def conflict_edges(tasks):
    edges = set()
    for task in tasks:
        verts = [v for v, _a in task]
        if len(verts) != len(set(verts)):
            raise ValueError("task repeats a vertex; not encoded: %r" % (task,))
        for (u, au), (v, av) in itertools.combinations(task, 2):
            if au != av:
                edges.add((u, v) if u < v else (v, u))
    return edges


def adj_from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def chromatic_number(n, edges):
    """Exact chi by recursive color assignment. Empty vertex set has chi 0.
    A nonempty edgeless graph has chi 1.
    """
    if n == 0:
        return 0
    adj = adj_from_edges(n, edges)
    color = [-1] * n

    def place(v, k):
        if v == n:
            return True
        for c in range(k):
            if all(color[u] != c for u in adj[v]):
                color[v] = c
                if place(v + 1, k):
                    return True
                color[v] = -1
        return False

    for k in range(1, n + 1):
        for i in range(n):
            color[i] = -1
        if place(0, k):
            return k
    raise RuntimeError("chi exceeded n")


def count_proper(n, edges, k):
    adj = adj_from_edges(n, edges)
    color = [-1] * n
    total = [0]

    def place(v):
        if v == n:
            total[0] += 1
            return
        for c in range(k):
            if all(color[u] != c for u in adj[v]):
                color[v] = c
                place(v + 1)
                color[v] = -1

    place(0)
    return total[0]


def feasible(tasks, rho):
    for task in tasks:
        seen = {}
        for v, ans in task:
            r = rho[v]
            if r in seen and seen[r] != ans:
                return False
            seen[r] = ans
    return True


def min_reports(n, tasks, k_limit=None):
    """Least k with a feasible rho in {0..k-1}^n. Returns (k, rho) or (None, None)."""
    if k_limit is None:
        k_limit = n
    for k in range(1, k_limit + 1):
        for rho in itertools.product(range(k), repeat=n):
            if feasible(tasks, rho):
                return k, rho
    return None, None


def edge_tasks(edges, answer=1):
    """One task per undirected edge, answers 0 and `answer` (default a 2-answer edge)."""
    return [[(u, 0), (v, answer)] for u, v in edges]


def all_undirected(n):
    pairs = list(itertools.combinations(range(n), 2))
    graphs = []
    for mask in range(1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask & (1 << i)]
        graphs.append(edges)
    return graphs


def all_oriented_systems(n):
    """Each unordered pair is absent, oriented 0->1, or oriented 1->0 as answers."""
    pairs = list(itertools.combinations(range(n), 2))
    systems = []
    for choice in itertools.product((0, 1, 2), repeat=len(pairs)):
        tasks = []
        for (u, v), bit in zip(pairs, choice):
            if bit == 1:
                tasks.append([(u, 0), (v, 1)])
            elif bit == 2:
                tasks.append([(u, 1), (v, 0)])
        systems.append(tasks)
    return systems


def induced_chi(n_ignored, edges, verts):
    del n_ignored
    if not verts:
        return 0
    index = {v: i for i, v in enumerate(verts)}
    ind = []
    for u, v in edges:
        if u in index and v in index:
            ind.append((index[u], index[v]))
    return chromatic_number(len(verts), ind)


def fibre_data(n, edges, r):
    buckets = defaultdict(list)
    for v in range(n):
        buckets[r[v]].append(v)
    chis = []
    for b in sorted(buckets):
        chis.append(induced_chi(n, edges, buckets[b]))
    return chis


def min_refining_image(n, edges, r, palette=4):
    """Min |im rho| for rho in {0..palette-1}^n proper on edges and refining r.
    Refining: rho(x)=rho(y) implies r(x)=r(y).
    """
    best = None
    witness = None
    for rho in itertools.product(range(palette), repeat=n):
        ok = True
        for u, v in edges:
            if rho[u] == rho[v]:
                ok = False
                break
        if not ok:
            continue
        bound = {}
        for v in range(n):
            c = rho[v]
            if c in bound and bound[c] != r[v]:
                ok = False
                break
            bound[c] = r[v]
        if not ok:
            continue
        size = len(bound)
        if best is None or size < best:
            best = size
            witness = rho
            if best == 0:
                break
    return best, witness


def min_tag(n, edges, r):
    """Least t with tau in {0..t-1}^n so (r(v), tau(v)) separates every edge."""
    for t in range(1, n + 1):
        for tau in itertools.product(range(t), repeat=n):
            if all(r[u] != r[v] or tau[u] != tau[v] for u, v in edges):
                return t, tau
    return None, None


def main():
    lines = []
    mismatches = []
    systems_equality = 0
    oriented_count = 0
    graph_r_pairs = 0
    graphs_n4_chi = 0

    lines.append("=== oriented edge-task systems, n<=3, min_reports vs chi ===")
    for n in (1, 2, 3):
        systems = all_oriented_systems(n)
        oriented_count += len(systems)
        for tasks in systems:
            edges = conflict_edges(tasks)
            chi = chromatic_number(n, edges)
            k, rho = min_reports(n, tasks)
            systems_equality += 1
            if k != chi:
                mismatches.append(
                    ("oriented", n, tasks, sorted(edges), chi, k, rho)
                )
        lines.append("n=%d oriented systems %d" % (n, len(systems)))

    lines.append("=== triple task, three distinct answers, n=3 ===")
    triple = [[(0, 0), (1, 1), (2, 2)]]
    edges = conflict_edges(triple)
    chi = chromatic_number(3, edges)
    k, rho = min_reports(3, triple)
    systems_equality += 1
    lines.append(
        "tasks=%s edges=%s chi=%s min_reports=%s rho=%s"
        % (triple, sorted(edges), chi, k, rho)
    )
    if k != 3 or chi != 3 or k != chi:
        mismatches.append(("triple", triple, sorted(edges), chi, k, rho))

    lines.append("=== partial domains, answers differ across tasks ===")
    partial = [[(0, 0)], [(1, 1)]]
    # n=2: vertices 0 and 1 each appear in their own task.
    edges = conflict_edges(partial)
    chi = chromatic_number(2, edges)
    k, rho = min_reports(2, partial)
    systems_equality += 1
    lines.append(
        "tasks=%s edges=%s chi=%s min_reports=%s rho=%s" % (partial, sorted(edges), chi, k, rho)
    )
    if k != 1 or chi != 1:
        mismatches.append(("partial", partial, sorted(edges), chi, k, rho))

    lines.append("=== C5 ===")
    c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    for e in c5:
        tasks = edge_tasks([e])
        k, rho = min_reports(5, tasks)
        systems_equality += 1
        chi = chromatic_number(5, conflict_edges(tasks))
        lines.append("singleton edge %s min_reports=%s chi=%s rho=%s" % (e, k, chi, rho))
        if k != 2 or chi != 2:
            mismatches.append(("c5-edge", e, k, chi, rho))
    tasks = edge_tasks(c5)
    k, rho = min_reports(5, tasks)
    systems_equality += 1
    chi = chromatic_number(5, c5)
    proper2 = count_proper(5, c5, 2)
    lines.append(
        "C5 family min_reports=%s chi=%s feasible_rho=%s proper_2_colorings=%s"
        % (k, chi, rho, proper2)
    )
    if k != 3 or chi != 3 or proper2 != 0:
        mismatches.append(("c5", k, chi, rho, proper2))
    # one explicit infeasible argument: constant-on-a-try is unnecessary;
    # the brute count 0 is the argument. Also record a failed rho.
    failed = None
    for guess in itertools.product(range(2), repeat=5):
        if not feasible(tasks, guess):
            failed = guess
            break
    lines.append("one infeasible rho in {0,1}^5: %s (proper 2-colorings counted %d of 32)" % (failed, proper2))

    lines.append("=== inherited reports, every graph n<=4, every r in {0,1}^n ===")
    inh_fail = 0
    tag_fail = 0
    for n in (1, 2, 3, 4):
        graphs = all_undirected(n)
        local_pairs = 0
        for edges in graphs:
            graphs_n4_chi += 1
            tasks = edge_tasks(edges)
            mk, _mrho = min_reports(n, tasks)
            chi = chromatic_number(n, edges)
            if mk != chi:
                mismatches.append(("graph-chi", n, edges, mk, chi))
            for r in itertools.product((0, 1), repeat=n):
                local_pairs += 1
                graph_r_pairs += 1
                chis = fibre_data(n, edges, r)
                total = sum(chis)
                mx = max(chis) if chis else 0
                best, witness = min_refining_image(n, edges, r, palette=4)
                tag, _tau = min_tag(n, edges, r)
                if best != total:
                    inh_fail += 1
                    if inh_fail <= 8:
                        mismatches.append(
                            ("refine", n, edges, r, chis, total, best, witness)
                        )
                if tag != mx:
                    tag_fail += 1
                    if tag_fail <= 8:
                        mismatches.append(("tag", n, edges, r, chis, mx, tag))
        lines.append("n=%d graphs=%d r-pairs=%d" % (n, len(graphs), local_pairs))
    lines.append("inherited mismatches %d tag mismatches %d" % (inh_fail, tag_fail))

    lines.append("=== swapped answers on one pair (not a graph-level impossibility) ===")
    swapped = [[(0, 0), (1, 1)], [(0, 1), (1, 0)]]
    edges = conflict_edges(swapped)
    chi = chromatic_number(2, edges)
    k, rho = min_reports(2, swapped)
    systems_equality += 1
    lines.append(
        "tasks=%s edges=%s chi=%s min_reports=%s rho=%s feasible=%s"
        % (swapped, sorted(edges), chi, k, rho, feasible(swapped, rho))
    )
    if sorted(edges) != [(0, 1)] or chi != 2 or k != 2:
        mismatches.append(("swapped", swapped, sorted(edges), chi, k, rho))
    lines.append(
        "DOCUMENT: a single task cannot list the same vertex twice, so "
        "'two answers for one vertex inside one task' is not a task in this model "
        "and is not encoded. Two separate tasks on the same pair with swapped "
        "answers still yield one conflict edge. chi=2 and a 2-report decoder is "
        "feasible, because feasibility is per task: a report group inside each "
        "task is single-answer, even though the tasks disagree about which answer "
        "vertex 0 (and vertex 1) gets. Cross-task answer clash is not a conflict-graph "
        "phenomenon and does not make min_reports undefined."
    )

    lines.append("=== SUMMARY ===")
    lines.append("oriented_systems_nle3 %d" % oriented_count)
    lines.append("equality_systems_including_triple_partial_c5_swapped %d" % systems_equality)
    lines.append("graphs_whose_chi_was_compared_to_min_reports %d" % graphs_n4_chi)
    lines.append("graph_r_pairs_inherited %d" % graph_r_pairs)
    lines.append("mismatch_count %d" % len(mismatches))
    lines.append("inherited_fail %d" % inh_fail)
    lines.append("tag_fail %d" % tag_fail)
    # equality_systems counts oriented + triple + partial + 5 c5 edges + c5 family + swapped
    # graphs_n4_chi is a separate family (undirected graphs n<=4), not added into oriented.
    lines.append(
        "all_assertions_passed %s"
        % (len(mismatches) == 0 and inh_fail == 0 and tag_fail == 0)
    )
    if mismatches:
        lines.append("MISMATCHES:")
        for item in mismatches:
            lines.append(repr(item))
    text = "\n".join(lines) + "\n"
    out_path = str(Path(__file__).resolve().with_name("check_tasks_results.txt"))
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(text)
    print(text)


if __name__ == "__main__":
    main()

