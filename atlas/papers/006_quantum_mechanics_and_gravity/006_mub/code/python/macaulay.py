# SPDX-License-Identifier: Apache-2.0
"""Exact modular ranks of the isolated-wall equations and their Macaulay multiples."""
from itertools import combinations_with_replacement as multisets, product

PAIRS = list(multisets(range(6), 2))
OFF = [(i, j) for i in range(21) for j in range(i+1, 21)]


class ModularBasis:
    """Row echelon basis over F_p, with many residue lanes in each Python integer."""

    def __init__(self, prime, columns):
        self.p = prime
        k = prime.bit_length()
        # Enough space for (p² + p) times the Barrett reciprocal with no lane carry.
        self.width = 8*((3*k+7+7)//8)
        self.mask = (1 << self.width)-1
        self.ones = ((1 << (columns*self.width))-1)//self.mask
        self.shift = 2*k+2
        self.reciprocal = (1 << self.shift)//prime
        self.quotient_mask = ((1 << (k+2))-1)*self.ones
        self.guard_shift = k+1
        self.guard_bias = ((1 << self.guard_shift)-prime)*self.ones
        self.padding = prime**2*self.ones
        self.pivots = {}

    def pack(self, row):
        width = self.width//8
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in row), "little")

    def reduce(self, row):
        # Each lane v lies in [0,p²+p). The approximate quotient is at most one
        # below floor(v/p), so a single guarded subtraction completes the reduction.
        q = ((row*self.reciprocal) >> self.shift) & self.quotient_mask
        rem = row-q*self.p
        correction = ((rem+self.guard_bias) >> self.guard_shift) & self.ones
        return rem-correction*self.p

    def insert(self, row):
        while row:
            j = ((row & -row).bit_length()-1)//self.width
            coefficient = (row >> (j*self.width)) & self.mask
            if j not in self.pivots:
                self.pivots[j] = self.reduce(row*pow(coefficient, -1, self.p))
                return True
            row = self.reduce(row+self.padding-coefficient*self.pivots[j])
        return False


def rank_certificate(document, prime, largest):
    select = max if largest else min
    r2, r3, imag = [select(i for i in range(prime) if i*i % prime == v) for v in (2, 3, prime-1)]
    if int(document["denominator"]) % prime == 0:
        raise ValueError("Gram denominator vanishes at the chosen prime")
    q = [[0]*441 for _ in range(441)]
    for i, j, a, b, c, d in document["entries"]:
        q[i][j] = q[j][i] = (int(a)+r2*int(b)+r3*int(c)+r2*r3*int(d)) % prime
    scales = [1 if a == b else r2 for a, b in PAIRS]
    real = r2*pow(2, -1, prime) % prime
    imaginary = r2*pow(2*imag, -1, prime) % prime
    probes = []
    for k in (2, 7, 19):
        x = [(j+k)**2 + 2*j+1 for j in range(6)]
        y = [k**(j%3) + j**3+6 for j in range(6)]
        xy = [x[a]*x[b]*y[c]*y[d] % prime for (a, b), (c, d) in product(PAIRS, repeat=2)]
        h = [[xy[21*a+b]*scales[a]*scales[b] % prime for b in range(21)] for a in range(21)]
        z = ([h[a][a] for a in range(21)] + [real*(h[a][b]+h[b][a]) % prime for a, b in OFF]
             + [imaginary*(h[a][b]-h[b][a]) % prime for a, b in OFF])
        probes.append((xy, z))
    base = ModularBasis(prime, 441)
    selected = []
    for row in q:
        equation = [0]*441
        for a in range(21):
            equation[22*a] = row[a]*scales[a]**2 % prime
        for t, (a, b) in enumerate(OFF):
            re, im = real*row[21+t], imaginary*row[231+t]
            equation[21*a+b] = (re+im)*scales[a]*scales[b] % prime
            equation[21*b+a] = (re-im)*scales[a]*scales[b] % prime
        for xy, z in probes:
            if (sum(a*b for a, b in zip(equation, xy))-sum(a*b for a, b in zip(row, z))) % prime:
                raise ValueError("bidegree (2,2) lift failed direct substitution")
        if base.insert(base.pack(equation)):
            selected.append(equation)
    if len(selected) != 370:
        raise ValueError("unexpected equation rank")
    blocks = [[base.pack(row[i:i+21]) for i in range(0, 441, 21)] for row in selected]
    checks = []
    for degree, hyperplane, expected in ((3, False, 1104), (3, True, 734), (4, True, 1470)):
        variables = range(int(hyperplane), 6)
        lookup = {m: i for i, m in enumerate(multisets(variables, degree))}
        cols = 21*len(lookup)
        mac = ModularBasis(prime, cols)
        multipliers = list(multisets(variables, degree-2))
        for multiplier in multipliers:
            shifts = [(i, mac.width*21*lookup[tuple(sorted(pair+multiplier))]) for i, pair in enumerate(PAIRS)
                      if not hyperplane or 0 not in pair]
            for row in blocks:
                mac.insert(sum(row[i] << shift for i, shift in shifts))
            if len(mac.pivots) == cols:
                break
        rank = len(mac.pivots)
        if rank != expected:
            raise ValueError(f"degree {degree}, x0_zero={hyperplane}, rank {rank}")
        checks.append(dict(degree_x=degree, degree_y=2, x0_zero=hyperplane, rank=rank, columns=cols,
                           rows=len(multipliers)*len(selected), corank=cols-rank))
    return dict(authority_effect="None", prime=prime, largest_roots=largest, s2=r2, s3=r3, imag_unit=imag,
                direct_substitutions_passed=len(probes), bidegree_22_rank=len(selected), checks=checks, accepted=True)
