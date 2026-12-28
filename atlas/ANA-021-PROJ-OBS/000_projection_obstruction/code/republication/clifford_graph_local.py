"""Exact local Clifford propagation on the degree-four bipartite family."""

import math


SIZES = (1_000, 10_000, 1_000_000)
AXES = "XYZ"
LABELS = tuple(a+b for a in AXES for b in AXES) + ("star",)
NOISE = ((0., 0., 0.), (.001, .002, .005), (.005, .01, .02),
         (.015, .03, .05), (.04, .08, .10), (.10, .20, .15))


def incident(n, v):
    """Return (left vertex, right vertex, matching colour) for each edge."""
    m = n//2
    if v < m:
        return [(v, m+(v+j)%m, j) for j in range(4)]
    return [((v-m-j)%m, v, j) for j in range(4)]


def measurement_axes(n, label):
    if label == "star":
        return (0, *range(n//2, n//2+4)), "XZZZZ"
    return (0, n//2), label


def cone(n, label, schedule):
    sites, axes = measurement_axes(n, label)
    support = set(sites)
    for v, axis in zip(sites, axes, strict=True):
        if axis in "XY":
            support.update(w for a,b,_ in incident(n,v) for w in (a,b))
    edges = {edge for v in support for edge in incident(n,v)}
    if schedule == "row":
        ordered = sorted(edges, key=lambda e: (e[0], e[2]))
    elif schedule == "matching":
        ordered = sorted(edges, key=lambda e: (e[2], e[0]))
    else:
        raise ValueError(f"unknown schedule {schedule}")
    qubits = {v:i for i,v in enumerate(sorted(support))}
    # An absent endpoint is represented by -1. Its partner only needs the
    # one-qubit marginal of that edge's depolarizing channel.
    gates = [(qubits.get(a, -1), qubits.get(b, -1)) for a,b,_ in ordered]
    return len(qubits), [qubits[v] for v in sites], axes, gates


def parity_mean(selected, axes, sites, gates, noise):
    p1,p2,q = noise
    x = z = ny = 0
    for bit, (v,axis) in enumerate(zip(sites, axes, strict=True)):
        if selected & (1<<bit):
            if axis in "XY":
                x |= 1<<v
            if axis in "YZ":
                z |= 1<<v
            ny += (axis == "Y")
    phase = 1j**ny
    decay = (1-2*q)**selected.bit_count()
    for a,b in reversed(gates):
        left = 1<<a if a >= 0 else 0
        right = 1<<b if b >= 0 else 0
        if (x|z) & (left|right):
            decay *= 1-p2
        if left and right:
            if x & left and x & right:
                phase = -phase
            if x & left:
                z ^= right
            if x & right:
                z ^= left
        elif x & (left|right):
            raise ValueError("an outside edge meets a measured transverse axis")
    if z:
        return 0.
    if phase.imag:
        raise ValueError("nonreal expectation")
    return phase.real * decay * (1-p1)**x.bit_count()


def outcome_distribution(n, label, schedule, noise):
    _, sites, axes, gates = cone(n, label, schedule)
    dim = 1<<len(sites)
    moments = [parity_mean(mask, axes, sites, gates, noise) for mask in range(dim)]
    distribution = [sum((-1)**((mask&value).bit_count()%2)*moment
                        for mask,moment in enumerate(moments))/dim for value in range(dim)]
    if min(distribution) < 0 or abs(sum(distribution)-1) > 1e-12:
        raise ValueError("invalid distribution")
    return distribution


def star_signal(noise, exposures):
    p1,p2,q = noise
    return (1-p1)*(1-p2)**exposures*(1-2*q)**5


def product_minimax(signal):
    """Exact minimax equation for equal stars and zero X/Z one-site means."""
    def supported_product(r):
        if r <= 1/math.sqrt(2):
            return r**5
        z = min(r, 2/math.sqrt(5))
        return z**4*math.sqrt(1-z*z)
    lo,hi = 0.,1.
    for _ in range(55):
        mid = (lo+hi)/2
        if mid+supported_product(mid) < signal:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2
