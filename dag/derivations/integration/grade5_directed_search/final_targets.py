"""Replay finite controls for the final nine directed-search targets. Standard library only."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import pairwise, product
from math import gcd


def require(condition, message):
    if not condition:
        raise ValueError(message)


def swap_histories(start):
    """Index every prefix of every directed history by its endpoint."""
    histories = defaultdict(set)
    todo = [(start, ())]
    while todo:
        word, path = todo.pop()
        histories[word].add(path)
        for i in range(len(word) - 1):
            if word[i : i + 2] == "12":
                todo.append((word[:i] + "21" + word[i + 2 :], path + (i,)))
    return histories


def swap_controls():
    require(swap_histories("1212")["2121"] == {(0, 2), (2, 0)}, "two object moves on each path")
    pairs = paths = 0
    for n in range(7):
        for letters in product("12", repeat=n):
            for end, histories in swap_histories("".join(letters)).items():
                seed = min(histories)
                connected = {seed}
                todo = [seed]
                while todo:
                    path = todo.pop()
                    for i, (left, right) in enumerate(pairwise(path)):
                        if abs(left - right) < 2:
                            continue
                        alt = path[:i] + (right, left) + path[i + 2 :]
                        require(alt in histories, "interchange changed the endpoint")
                        if alt not in connected:
                            connected.add(alt)
                            todo.append(alt)
                require(connected == histories, f"disconnected routes to {end}")
                pairs += 1
                paths += len(histories)
    return pairs, paths


def compare_generators(left, right):
    """A machine is a tuple of (bit, successor) rows. Its initial state is zero."""
    for machine in (left, right):
        require(
            machine and all(b in (0, 1) and 0 <= j < len(machine) for b, j in machine),
            "invalid finite generator",
        )
    state = (0, 0)
    first = {}
    while state not in first:
        k = len(first)
        first[state] = k
        a, b = left[state[0]], right[state[1]]
        if a[0] != b[0]:
            return "mismatch at residue index", k + 1
        state = a[1], b[1]
    return "all digits agree", (first[state], len(first) - first[state])


def fixture_spin(sites, occupied):
    """Identify doubled spin from the rank-18 symmetric amplitudes, before the geometric join."""
    states = range(1 << sites)
    amplitudes = [int(w.bit_count() == occupied) for w in states]
    bits = [1 << i for i in range(sites)]
    raised = [sum(amplitudes[w ^ bit] for bit in bits if w & bit) for w in states]
    transformed = []
    for w in states:
        weight = 2 * w.bit_count() - sites
        lower_raise = sum(raised[w ^ bit] for bit in bits if not w & bit)
        transformed.append(4 * lower_raise + weight * (weight + 2) * amplitudes[w])
    labels = [d for d in range(sites + 1)
              if all(q == d*(d+2)*a for q, a in zip(transformed, amplitudes))]
    require(any(amplitudes) and len(labels) == 1, "fixture has no unique spin")
    return labels[0]


def crossing(geom, event, labels, spin, edges, *, reverse=False):
    """Single transverse cut in a binary side model with independent event labels."""
    require(
        event in geom and event in labels and labels[event] == spin,
        "event/spin mismatch",
    )
    start, end = geom[event][::-1] if reverse else geom[event]
    require(
        edges and edges[0][0] == start and edges[-1][1] == end, "event endpoints differ"
    )
    require(all(a[1] == b[0] for a, b in pairwise(edges)), "disconnected edges")
    require(
        all(side in (-1, 1) for edge in edges for side in edge),
        "point on cut or invalid side",
    )
    hits = [v for u, v in edges if u != v]
    require(len(hits) <= 1, "more than one elementary crossing")
    return (event, spin, len(hits), sum(hits))


def chart_results(n, links):
    """Poles 2*i and 2*i+1 are opposite. A link asserts equal quotient poles."""
    adjacency = [[] for _ in range(2 * n)]
    for u, v in links:
        require(0 <= u < 2 * n and 0 <= v < 2 * n, "bad pole")
        adjacency[u].append(v)
        adjacency[v].append(u)
    cls = {}
    for start in range(2 * n):
        if start in cls:
            continue
        cls[start] = start
        todo = [start]
        while todo:
            for v in adjacency[todo.pop()]:
                if v not in cls:
                    cls[v] = start
                    todo.append(v)
    graph = {root: [] for root in set(cls.values())}
    for u in range(0, 2 * n, 2):
        a, b = cls[u], cls[u + 1]
        graph[a].append(b)
        graph[b].append(a)
    color, path = {}, {}
    odd_cycle = None
    for start in graph:
        if start in color:
            continue
        queue = deque([start])
        color[start], path[start] = 0, [start]
        while queue:
            a = queue.popleft()
            for b in graph[a]:
                if b not in color:
                    color[b], path[b] = 1 - color[a], path[a] + [b]
                    queue.append(b)
                elif color[a] == color[b] and odd_cycle is None:
                    left, right = path[a], path[b]
                    k = 0
                    while (
                        k + 1 < min(len(left), len(right))
                        and left[k + 1] == right[k + 1]
                    ):
                        k += 1
                    odd_cycle = left[k:] + right[k:][::-1]
    if odd_cycle is not None:
        require(
            odd_cycle[0] == odd_cycle[-1]
            and (len(odd_cycle) - 1) % 2 == 1
            and all(b in graph[a] for a, b in pairwise(odd_cycle)),
            "invalid parity certificate",
        )
    else:
        require(
            all(color[a] != color[b] for a in graph for b in graph[a]), "bad coloring"
        )
    bad = next(((u, v) for u, v in links if cls[u ^ 1] != cls[v ^ 1]), None)
    partner = None if bad else {cls[u]: cls[u ^ 1] for u in cls}
    if partner is not None:
        require(
            all(partner[partner[a]] == a for a in partner), "partner not involutive"
        )
    fixed = None if partner is None else {a for a in partner if partner[a] == a}
    return color if odd_cycle is None else None, odd_cycle, partner, bad, fixed


def prefix_control(queries):
    """Transcript of all-zero answers, including the empty transcript."""
    k = max(queries, default=0)
    require(all(n >= 0 for n in queries), "invalid residue index")
    other = 2**k
    require(all(other % 2**n == 0 for n in queries), "transcript split too early")
    require(other % 2 ** (k + 1) != 0, "missing separation")
    return k + 1


def encode(words):
    """A wire of natural numbers. Length zero is a valid word prefix."""
    return tuple(x for w in words for x in (len(w), *w))


def support(wire):
    flips = set()
    pos = 0
    while pos < len(wire):
        n = wire[pos]
        require(
            isinstance(n, int) and n >= 0 and pos + n + 1 <= len(wire), "bad word frame"
        )
        w = tuple(wire[pos + 1 : pos + n + 1])
        require(all(isinstance(x, int) and x >= 0 for x in w), "invalid wire symbol")
        flips.symmetric_difference_update([w])
        pos += n + 1
    return tuple(sorted(flips))


def discrete_controls():
    chain = tuple((0, i + 1) for i in range(64)) + ((1, 64),)
    zero = ((0, 0),)
    require(
        compare_generators(chain, zero) == ("mismatch at residue index", 65),
        "late digit",
    )
    require(
        compare_generators(chain, chain) == ("all digits agree", (64, 1)),
        "repeated pair",
    )
    geom = {"A": (-1, 1), "B": (-1, 1)}
    labels = {"A": fixture_spin(6, 3), "B": fixture_spin(1, 1)}
    require(labels == {"A": 6, "B": 1}, "rank-18 fixture spin")
    for e, spin in labels.items():
        for mid in (-1, 1):
            require(
                crossing(geom, e, labels, spin, [(-1, mid), (mid, 1)])
                == (e, spin, 1, 1),
                "subdivision",
            )
        require(
            crossing(geom, e, labels, spin, [(1, -1)], reverse=True)
            == (e, spin, 1, -1),
            "reversal",
        )
    for g, spin, edges in [
        (geom, 1, [(-1, 1)]),
        ({"A": (-1, -1)}, 6, [(-1, 1), (1, -1)]),
    ]:
        try:
            crossing(g, "A", labels, spin, edges)
        except ValueError:
            pass
        else:
            raise ValueError("bad event accepted")
    for n in (3, 4):
        links = [(2 * i + 1, 2 * ((i + 1) % n)) for i in range(n)]
        color, odd, partner, conflict, fixed = chart_results(n, links)
        require(
            (color is not None) == (n == 4) and (odd is not None) == (n == 3),
            "cycle color",
        )
        require(partner is None and conflict in links, "cycle partner")
    c, _, p, _, fixed = chart_results(1, [])
    require(
        c == {0: 0, 1: 1} and p == {0: 1, 1: 0} and fixed == set(), "isolated chart"
    )
    _, cycle, p, _, fixed = chart_results(1, [(0, 1)])
    require(cycle == [0, 0] and p == {0: 0} and fixed == {0}, "local collapse")
    words = [(), (0,), (0, 1), (2, 0)]
    for length in range(5):
        for sequence in product(words, repeat=length):
            wire = encode(sequence)
            expected = tuple(sorted(w for w in words if sequence.count(w) % 2))
            canonical = encode(expected)
            require(
                support(wire) == expected and encode(support(canonical)) == canonical,
                "support round trip",
            )
            fresh = (0,) * (1 + max(map(len, sequence), default=0))
            require(fresh not in support(wire), "fresh wire")
    for invalid in [(2, 4), (-1,), (1, -3)]:
        try:
            support(invalid)
        except ValueError:
            pass
        else:
            raise ValueError("invalid word frame accepted")
    # The next index depends on the answer. A transcript-only return sees
    # identical histories even when a different first answer changes the query.
    def interrogate(integer):
        first = integer % 4
        next_index = 3 + first
        return [(2, first), (next_index, integer % 2**next_index)]

    for integer in range(4):
        transcript = interrogate(integer)
        largest = max(n for n, _ in transcript)
        other = integer + 2**largest
        require(interrogate(other) == transcript, "adaptive transcript")
        require(integer % 2**(largest + 1) != other % 2**(largest + 1), "later reading")
    for qs in [[], [4, 1, 4], [0, 63], [3, 2, 9]]:
        prefix_control(qs)
    a = Fraction(5, 2)
    for error in [0, a, 6 * a / 5, 2 * a]:
        require(
            (5 * error < 12 * a - 5 * error) == (error < 6 * a / 5), "panel threshold"
        )
    def compatible(difference, error):
        return tuple(law for law, center in [("root", 0), ("linear", 12 * a)]
                     if abs(difference - center) <= 5 * error)

    require(compatible(0, a) == ("root",) and compatible(12*a, a) == ("linear",), "unique")
    require(compatible(6*a, a) == (), "neither")
    require(compatible(6*a, 6*a/5) == ("root", "linear"), "touching intervals")
    require(16 * a * Fraction(1, 4) - 4 * a == 0, "gain mismatch")
    return swap_controls()


def transpose(a):
    return tuple(zip(*a))


def mul(a, b):
    cols = transpose(b)
    return tuple(
        tuple(sum(x * y for x, y in zip(row, col)) for col in cols) for row in a
    )


def direct_ranks_mod_101():
    """Measure each propagated coordinate vector at each site, independently of the rational closure."""
    prime = 101
    fifth = pow(5, -1, prime)

    def step(column, backward):
        out = [0] * 10
        for x in range(5):
            right = 2 * ((x + 1) % 5)
            left = 2 * ((x - 1) % 5) + 1
            if backward:
                u, d = column[right], column[left]
                out[2*x:2*x+2] = [(3*u - 4*d)*fifth % prime, (4*u + 3*d)*fifth % prime]
            else:
                u, d = column[2*x:2*x+2]
                out[right], out[left] = (3*u + 4*d)*fifth % prime, (-4*u + 3*d)*fifth % prime
        return out

    units = [[int(i == j) for i in range(10)] for j in range(10)]
    forward = backward = units
    pivots = {}
    def observe(columns):
        for x in range(0, 10, 2):
            row = [(u[x]*v[x] + u[x+1]*v[x+1]) % prime
                   for i, u in enumerate(columns) for v in columns[i:]]
            for i in range(len(row)):
                if row[i] == 0:
                    continue
                if i not in pivots:
                    factor = pow(row[i], -1, prime)
                    pivots[i] = [c * factor % prime for c in row]
                    break
                factor = row[i]
                row = [(c - factor*d) % prime for c, d in zip(row, pivots[i])]

    observe(units)
    ranks = [len(pivots)]
    for _ in range(6):
        forward = [step(col, False) for col in forward]
        backward = [step(col, True) for col in backward]
        observe(forward)
        observe(backward)
        ranks.append(len(pivots))
    return ranks


def walk_controls():
    # Five times the source's walk, in site-major order with up then down.
    w = [[0] * 10 for _ in range(10)]
    for i in range(5):
        right, left = 2 * ((i + 1) % 5), 2 * ((i - 1) % 5) + 1
        w[right][2 * i : 2 * i + 2] = (3, 4)
        w[left][2 * i : 2 * i + 2] = (-4, 3)
    w = tuple(map(tuple, w))
    wt = transpose(w)
    require(
        all(
            v == 25 * int(i == j)
            for i, row in enumerate(mul(wt, w))
            for j, v in enumerate(row)
        ),
        "incorrect walk or inverse",
    )

    def advance(vec, matrix=w):
        return tuple(sum(a * b for a, b in zip(row, vec)) / 5 for row in matrix)

    def lag(vec, d):
        return sum(
            vec[2 * x + c] * vec[2 * ((x + d) % 5) + c]
            for x in range(5)
            for c in (0, 1)
        )

    for separation, expected in [(1, Fraction(12, 25)), (2, 0)]:
        v = [Fraction(0)] * 10
        v[0], v[2 * separation] = Fraction(3, 5), Fraction(4, 5)
        require(
            lag(v, 0) == 1
            and sum(v[::2]) ** 2 + sum(v[1::2]) ** 2 == Fraction(49, 25)
            and lag(v, 1) == expected,
            "lag control",
        )
        require(
            all(lag(advance(v, step), d) == lag(v, d) for d in range(5) for step in (w, wt)), "lag not preserved"
        )

    def conjugates(a):
        return (mul(wt, mul(a, w)), mul(w, mul(a, wt)))

    seed = [
        tuple(tuple(int(i == j and i // 2 == x) for j in range(10)) for i in range(10))
        for x in range(5)
    ]
    pivots = {}

    def insert(matrix):
        vec = [matrix[i][j] for i in range(10) for j in range(i, 10)]
        for k, row in sorted(pivots.items()):
            if vec[k]:
                v, p = vec[k], row[k]
                vec = [p * x - v * y for x, y in zip(vec, row)]
                d = gcd(*vec)
                if d:
                    vec = [x // d for x in vec]
        k = next((i for i, x in enumerate(vec) if x), None)
        if k is None:
            return False
        pivots[k] = vec
        return True

    basis = [x for x in seed if insert(x)]
    ranks, current = [len(basis)], list(basis)
    while current:
        following = []
        for a in current:
            for b in conjugates(a):
                if insert(b):
                    following.append(b)
        basis.extend(following)
        ranks.append(len(basis))
        current = following
    require(
        all(not insert(b) for a in basis for b in conjugates(a)), "basis not closed"
    )
    delta = [Fraction(1)] + [Fraction(0)] * 9
    ret = advance(advance(delta))
    flip = tuple(-x if i == 0 else x for i, x in enumerate(ret))

    def site(vec, i):
        return sum(x * x for x in vec[2 * i : 2 * i + 2])

    require(all(site(ret, i) == site(flip, i) for i in range(5)), "current readings")
    next_masses = tuple(site(advance(v), 1) for v in (ret, flip))
    require(
        next_masses == (Fraction(10512, 15625), Fraction(1296, 15625)),
        "future readings",
    )

    def zero_mode(v):
        return sum(v[::2]) ** 2 + sum(v[1::2]) ** 2

    require(
        zero_mode(ret) == 1 and zero_mode(flip) == Fraction(1201, 625),
        "unreachable flip",
    )
    require(ranks == [5, 13, 21, 29, 37, 45, 45], "observation ranks")
    require(direct_ranks_mod_101() == ranks, "independent modular rank disagrees")
    return ranks, next_masses, zero_mode(flip)


if __name__ == "__main__":
    pairs, paths = discrete_controls()
    ranks, probe, flipped = walk_controls()
    print(
        f"Directed swap, lengths 0–6: {pairs} endpoint pairs, {paths} accepted paths."
    )
    print(
        f"Five-site observation ranks by depth: {ranks}. Both generators close on all 45 basis forms; direct ranks mod 101 agree."
    )
    print(
        f"Next site-one readings: {probe[0]}, {probe[1]}. Flipped zero-mode mass: {flipped}."
    )
    print(
        "Generator, crossing, chart, finite-support, finite-transcript and area controls passed."
    )
