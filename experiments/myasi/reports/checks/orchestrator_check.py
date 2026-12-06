"""Exact finite check: report/decoder feasibility versus graph colouring.

Finite verification only. Coverage of every labelled graph on n <= 6 vertices
is not a proof for every finite task family.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

OUT = str(Path(__file__).resolve().with_name("orchestrator_results.txt"))


def chi_dp_choice(n: int, adj: list[int]) -> tuple[list[int], list[int]]:
    size = 1 << n
    ind = [False] * size
    ind[0] = True
    for mask in range(1, size):
        lb = mask & -mask
        v = lb.bit_length() - 1
        rest = mask ^ lb
        ind[mask] = ind[rest] and (adj[v] & rest) == 0
    chi = [0] * size
    choice = [0] * size
    for mask in range(1, size):
        best = n + 1
        best_sub = 0
        sub = mask
        while True:
            if sub and ind[sub]:
                val = 1 + chi[mask ^ sub]
                if val < best:
                    best = val
                    best_sub = sub
            if sub == 0:
                break
            sub = (sub - 1) & mask
        chi[mask] = best
        choice[mask] = best_sub
    return chi, choice


def color_mask(mask: int, choice: list[int]) -> list[tuple[int, int]]:
    """Return (vertex, color) pairs, colors 0 .. chi-1."""
    out: list[tuple[int, int]] = []
    c = 0
    m = mask
    seen = 0
    while m:
        sub = choice[m]
        if sub == 0 or (sub & m) != sub:
            raise RuntimeError("bad dp choice")
        bit = sub
        while bit:
            lb = bit & -bit
            out.append((lb.bit_length() - 1, c))
            bit ^= lb
        seen += sub.bit_count()
        m ^= sub
        c += 1
        if c > mask.bit_count() + 1:
            raise RuntimeError("dp choice loop")
    if seen != mask.bit_count():
        raise RuntimeError("dp choice missed a vertex")
    return out


def chi_backtrack(n: int, adj: list[int], mask: int) -> int:
    verts = [i for i in range(n) if mask & (1 << i)]
    m = len(verts)
    if m == 0:
        return 0
    if all((adj[v] & mask) == 0 for v in verts):
        return 1
    order = sorted(verts, key=lambda v: (adj[v] & mask).bit_count(), reverse=True)
    col = [-1] * n

    def feasible(k: int) -> bool:
        def rec(p: int) -> bool:
            if p == m:
                return True
            v = order[p]
            banned = 0
            nb = adj[v] & mask
            while nb:
                lb = nb & -nb
                u = lb.bit_length() - 1
                nb ^= lb
                c = col[u]
                if c >= 0:
                    banned |= 1 << c
            for c in range(k):
                if (banned & (1 << c)) == 0:
                    col[v] = c
                    if rec(p + 1):
                        return True
                    col[v] = -1
            return False

        for v in verts:
            col[v] = -1
        return rec(0)

    for k in range(2, m + 1):
        if feasible(k):
            return k
    return m


def partitions(n: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(remaining: int, acc: list[int]) -> None:
        if remaining == 0:
            out.append(tuple(acc))
            return
        v = (remaining & -remaining).bit_length() - 1
        rest = remaining ^ (1 << v)
        sub = rest
        while True:
            block = sub | (1 << v)
            acc.append(block)
            rec(remaining ^ block, acc)
            acc.pop()
            if sub == 0:
                break
            sub = (sub - 1) & rest

    if n == 0:
        return [tuple()]
    rec((1 << n) - 1, [])
    return out


def graphs(n: int):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for bits in range(1 << len(edges)):
        adj = [0] * n
        for b, (i, j) in enumerate(edges):
            if bits & (1 << b):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        yield bits, adj


def proper_edges(n: int, adj: list[int], col: list[int]) -> bool:
    for v in range(n):
        nb = adj[v]
        while nb:
            lb = nb & -nb
            u = lb.bit_length() - 1
            nb ^= lb
            if u > v and col[u] == col[v]:
                return False
    return True


def brute_min(n: int, adj: list[int]) -> int:
    if n == 0:
        return 0
    cur = [0] * n
    for k in range(1, n + 1):
        cur = [0] * n
        while True:
            if proper_edges(n, adj, cur):
                return k
            i = 0
            while i < n:
                cur[i] += 1
                if cur[i] < k:
                    break
                cur[i] = 0
                i += 1
            else:
                break
    return n


def brute_refine(n: int, adj: list[int], blocks: tuple[int, ...]) -> int:
    block_of = [0] * n
    for bi, b in enumerate(blocks):
        m = b
        while m:
            lb = m & -m
            block_of[lb.bit_length() - 1] = bi
            m ^= lb
    best = n + 1
    cur = [0] * n
    span = n if n else 1
    while True:
        if proper_edges(n, adj, cur):
            ok = True
            for i in range(n):
                for j in range(i + 1, n):
                    if cur[i] == cur[j] and block_of[i] != block_of[j]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                best = min(best, len(set(cur)))
        i = 0
        while i < n:
            cur[i] += 1
            if cur[i] < span:
                break
            cur[i] = 0
            i += 1
        else:
            break
    return best


def main() -> None:
    t0 = time.perf_counter()
    lines: list[str] = []
    graphs_checked = 0
    mismatches = 0
    subset_checks = 0
    subset_mismatches = 0
    brute_checks = 0
    brute_mismatches = 0
    fibre_checks = 0
    fibre_mismatches = 0
    tag_checks = 0
    tag_mismatches = 0
    samples: list[str] = []

    # --- C5 ---
    c5 = [0] * 5
    cycle = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    for i, j in cycle:
        c5[i] |= 1 << j
        c5[j] |= 1 << i
    c5_dp, _ = chi_dp_choice(5, c5)
    c5_chi = c5_dp[31]
    c5_bt = chi_backtrack(5, c5, 31)
    twos = sum(
        1
        for bits in range(32)
        if proper_edges(5, c5, [(bits >> i) & 1 for i in range(5)])
    )
    edge_chis = []
    for i, j in cycle:
        e = [0] * 5
        e[i] |= 1 << j
        e[j] |= 1 << i
        edge_chis.append(chi_backtrack(5, e, (1 << i) | (1 << j)))
    lines.append(
        f"C5 chi_dp={c5_chi} chi_bt={c5_bt} proper_2_colorings={twos} "
        f"single_edge_chi={edge_chis} coloring={[0, 1, 0, 1, 2]}"
    )
    assert proper_edges(5, c5, [0, 1, 0, 1, 2])
    # answers along each directed reading of the edge: first listed vertex answer 0
    dec = []
    col = [0, 1, 0, 1, 2]
    for a, b in cycle:
        # task requires different answers; set answer(a)=0, answer(b)=1
        table = {col[a]: 0, col[b]: 1}
        assert len(table) == 2
        dec.append(((a, b), table))
    lines.append(f"C5_decoder={dec}")

    sep = [0] * 4
    sep[0] |= 1 << 1
    sep[1] |= 1 << 0
    sep[2] |= 1 << 3
    sep[3] |= 1 << 2
    sep_chi, _ = chi_dp_choice(4, sep)
    lines.append(
        f"two_disjoint_edges chiG={sep_chi[15]} fibre01={sep_chi[0b0011]} "
        f"fibre23={sep_chi[0b1100]} sum={sep_chi[0b0011] + sep_chi[0b1100]} "
        f"max={max(sep_chi[0b0011], sep_chi[0b1100])}"
    )

    # partial domain has no conflict edge
    lines.append("partial_domain_two_singletons chi=1")

    star = [0] * 3
    # answers 0,0,1 on vertices 0,1,2: edges 0-2, 1-2
    star[0] |= 1 << 2
    star[2] |= 1 << 0
    star[1] |= 1 << 2
    star[2] |= 1 << 1
    star_chi, _ = chi_dp_choice(3, star)
    lines.append(f"one_task_answers_0_0_1 chi={star_chi[7]}")

    for n in range(0, 7):
        parts = partitions(n)
        subset_limit = True
        for bits, adj in graphs(n):
            graphs_checked += 1
            dp, choice = chi_dp_choice(n, adj)
            full = (1 << n) - 1 if n else 0
            bt = chi_backtrack(n, adj, full)
            if dp[full] != bt:
                mismatches += 1
                if len(samples) < 10:
                    samples.append(f"full n={n} bits={bits} dp={dp[full]} bt={bt}")
            if n <= 4:
                brute_checks += 1
                br = brute_min(n, adj)
                if br != dp[full]:
                    brute_mismatches += 1
                    samples.append(f"brute n={n} bits={bits} br={br} dp={dp[full]}")
            if subset_limit:
                for mask in range(1 << n):
                    subset_checks += 1
                    if chi_backtrack(n, adj, mask) != dp[mask]:
                        subset_mismatches += 1
                        if len(samples) < 10:
                            samples.append(f"sub n={n} bits={bits} mask={mask}")
            # cache one exact coloring per nonempty mask from the DP witness
            cached: dict[int, list[tuple[int, int]]] = {}
            for part in parts:
                fibre_checks += 1
                expect = sum(dp[b] for b in part)
                mx = max((dp[b] for b in part), default=0)
                col = [-1] * n
                tag = [-1] * n
                bindex = [-1] * n
                offset = 0
                images_ok = True
                for bi, b in enumerate(part):
                    if b not in cached:
                        cached[b] = color_mask(b, choice) if b else []
                    labs = set()
                    for v, c in cached[b]:
                        col[v] = offset + c
                        tag[v] = c
                        bindex[v] = bi
                        labs.add(c)
                    if len(labs) != dp[b]:
                        images_ok = False
                    offset += dp[b]
                separated_fused = proper_edges(n, adj, col) and len(set(col)) == expect
                separated_tag = True
                for v in range(n):
                    nb = adj[v]
                    while nb:
                        lb = nb & -nb
                        u = lb.bit_length() - 1
                        nb ^= lb
                        if u > v and (bindex[u], tag[u]) == (bindex[v], tag[v]):
                            separated_tag = False
                tag_used = 0
                for b in part:
                    if dp[b] > tag_used:
                        tag_used = dp[b]
                if (not images_ok) or (not separated_fused) or offset != expect:
                    fibre_mismatches += 1
                    if len(samples) < 10:
                        samples.append(f"fibre n={n} bits={bits} part={part} expect={expect}")
                tag_checks += 1
                if (not separated_tag) or tag_used != mx or (not images_ok):
                    tag_mismatches += 1
                    if len(samples) < 10:
                        samples.append(f"tag n={n} bits={bits} part={part} mx={mx}")
            if n <= 4:
                for part in parts:
                    got = brute_refine(n, adj, part)
                    expect = sum(dp[b] for b in part)
                    if got != expect:
                        fibre_mismatches += 1
                        samples.append(
                            f"refine n={n} bits={bits} part={part} got={got} expect={expect}"
                        )

    elapsed = round(time.perf_counter() - t0, 3)
    summary = {
        "graphs_checked": graphs_checked,
        "expected_graphs": 33868,
        "full_mismatches_dp_vs_backtrack": mismatches,
        "subset_backtrack_checks_n_le_4": subset_checks,
        "subset_mismatches": subset_mismatches,
        "brute_colorings_n_le_4": brute_checks,
        "brute_mismatches": brute_mismatches,
        "fibre_partition_checks_n_le_6": fibre_checks,
        "fibre_mismatches": fibre_mismatches,
        "tag_checks": tag_checks,
        "tag_mismatches": tag_mismatches,
        "c5_chi": c5_chi,
        "c5_proper_2_colorings": twos,
        "sum_example": 4,
        "max_example": 2,
        "chi_of_two_edges": 2,
        "runtime_seconds": elapsed,
        "samples": samples,
        "scope": "All labelled simple graphs on n<=6. Subset backtrack and refining brute force on n<=4. Not a universal proof.",
    }
    # bell numbers check
    summary["partitions_n"] = {str(n): len(partitions(n)) for n in range(0, 7)}
    lines.append(json.dumps(summary, indent=2))
    text = "\n".join(lines) + "\n"
    with open(OUT, "w", encoding="utf-8") as fh:
        fh.write(text)
    print(text)


if __name__ == "__main__":
    main()
