"""Exact real finite circuits. Site j is bit j of a computational word."""
from fractions import Fraction
from itertools import combinations


def cycle_edges(n):
    if n < 3:
        raise ValueError("a simple cycle needs at least three vertices")
    return tuple((j, (j + 1) % n) for j in range(n))


def _simple_edges(n, edges):
    """Use the same undirected simple-graph terms for both calculations."""
    if n < 0:
        raise ValueError("negative number of sites")
    pairs = set()
    for edge in edges:
        u, v = sorted(edge)
        if not 0 <= u < v < n or (u, v) in pairs:
            raise ValueError("edges must be distinct pairs of distinct in-range sites")
        pairs.add((u, v))
    return pairs


def graph_signs(n, edges):
    """Unnormalized CZ preparation amplitudes after H on every input zero."""
    pairs = _simple_edges(n, edges)
    return tuple((-1) ** sum(((x >> u) & 1) * ((x >> v) & 1) for u, v in pairs)
                 for x in range(1 << n))


def density(weights):
    """Projector of a real pure state supplied up to a common normalization."""
    norm = sum(a * a for a in weights)
    if not norm:
        raise ValueError("zero state")
    return tuple(tuple(Fraction(a * b, norm) for b in weights) for a in weights)


def mixed(dim):
    return tuple(tuple(Fraction(i == j, dim) for j in range(dim)) for i in range(dim))


def _qubit_count(rho):
    dim = len(rho)
    if dim < 1 or dim & (dim - 1) or any(len(row) != dim for row in rho):
        raise ValueError("expected a square matrix of qubit dimension")
    return dim.bit_length() - 1


def partial_trace(rho, sites):
    n = _qubit_count(rho)
    dim = len(rho)
    if len(set(sites)) != len(sites) or any(not 0 <= j < n for j in sites):
        raise ValueError("retained sites must be distinct and in range")
    kept = sum(1 << j for j in sites)
    outside = (dim - 1) ^ kept
    local = [sum(((x >> j) & 1) << k for k, j in enumerate(sites)) for x in range(dim)]
    side = 1 << len(sites)
    result = [[Fraction(0) for _ in range(side)] for _ in range(side)]
    for x in range(dim):
        for y in range(dim):
            if (x ^ y) & outside == 0:
                result[local[x]][local[y]] += rho[x][y]
    return tuple(map(tuple, result))


def small_report(rho, n):
    if n != _qubit_count(rho):
        raise ValueError("site count must match the matrix dimension")
    return tuple(partial_trace(rho, sites) for size in (1, 2)
                 for sites in combinations(range(n), size))


def xz_expectation(rho, flip, z):
    """Tr(rho X^flip Z^z) for disjoint masks, including X⊗X and graph generators."""
    if flip & z or min(flip, z) < 0 or max(flip, z) >= len(rho):
        raise ValueError("expected disjoint in-range X and Z masks")
    return sum((-1) ** ((x & z).bit_count() % 2) * rho[x][x ^ flip] for x in range(len(rho)))


def walsh(signs):
    """Amplitudes after H on every output of the normalized phase state."""
    dim = len(signs)
    if dim < 1 or dim & (dim - 1) or any(s not in (-1, 1) for s in signs):
        raise ValueError("expected one sign per qubit basis word")
    return tuple(Fraction(sum(s * (-1) ** ((x & y).bit_count() % 2)
                              for x, s in enumerate(signs)), dim) for y in range(dim))


def stabilizer_group(n, edges):
    """Enumerate products of binary Pauli generators as i^p X^x Z^z."""
    neighbors = [0] * n
    for u, v in _simple_edges(n, edges):
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    group = [(0, 0, 0)]
    for site, neighbor_mask in enumerate(neighbors):
        bit = 1 << site
        group += [((p + 2 * (z & bit).bit_count()) % 4, x ^ bit, z ^ neighbor_mask)
                  for p, x, z in group]
    return tuple(group)


def permute(rho, inverse):
    return tuple(tuple(rho[inverse(x)][inverse(y)] for y in range(len(rho))) for x in range(len(rho)))


def hadamard(rho, site):
    """Conjugation by a single H. The two factors of 1/sqrt(2) give 1/2."""
    if not 0 <= site < _qubit_count(rho):
        raise ValueError("Hadamard site out of range")
    mask = 1 << site

    def at(x, y):
        a, b = x & ~mask, y & ~mask
        sx, sy = (-1 if x & mask else 1), (-1 if y & mask else 1)
        return (rho[a][b] + sy * rho[a][b | mask] + sx * rho[a | mask][b]
                + sx * sy * rho[a | mask][b | mask]) * Fraction(1, 2)

    return tuple(tuple(at(x, y) for y in range(len(rho))) for x in range(len(rho)))


def cnot(rho, control, target):
    n = _qubit_count(rho)
    if not (0 <= control < n and 0 <= target < n):
        raise ValueError("CNOT sites out of range")
    if control == target:
        raise ValueError("control and target coincide")
    return permute(rho, lambda x: x ^ (1 << target) if x & (1 << control) else x)
