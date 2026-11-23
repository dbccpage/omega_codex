"""Exact finite replay for the Fano retraction gambit using the Python 3.10+ standard library."""
from collections import Counter
from itertools import product
import json
from random import Random


BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))
INTERIORS = tuple(product(BITS, repeat=4))


def mixed(a, b, c):
    return not a == b == c


def six(a, b, c, u, v, w, z):
    return all(mixed(*row) for row in (
        (a, u, v), (a, w, z), (b, u, w), (b, v, z), (c, u, z), (c, v, w)
    ))


def boundary_tables():
    omitted = {}
    retained = {}
    for a, b, c in TRIPLES:
        omitted[a, b, c] = [
            inside for inside in INTERIORS if six(a, b, c, *inside)
        ]
    for a, u, v in TRIPLES:
        retained[a, u, v] = sum(six(a, b, c, u, v, w, z) for b, c, w, z in INTERIORS)
        assert six(a, a, a, u, v, 1 - a, 1 - a) == mixed(a, u, v)
    legal = [b for b in TRIPLES if omitted[b]]
    assert legal == [(0, 0, 0), (1, 1, 1)]
    sections = list(product(omitted[legal[0]], omitted[legal[1]]))
    equivariant = sum(tuple(1 - bit for bit in x) == y for x, y in sections)
    assert (len(sections), equivariant) == (25, 5)
    for a in BITS:
        signs = [(-1) ** ((u ^ a) * (v ^ a)) for u, v, w, z in omitted[a, a, a]]
        assert Counter(signs) == {1: 2, -1: 3}
    rotated = {(a, b, c): retained[a, b, c] * retained[b, c, a] * retained[c, a, b]
               for a, b, c in TRIPLES}
    assert all(rotated[t] == 3 * mixed(*t) for t in TRIPLES)
    return omitted, retained, rotated, len(sections), equivariant


def wire_test(omitted):
    def wire(a, b):
        return sum(len(omitted[a, b, c]) for c in BITS)

    ordinary_total = signed_total = correction_total = 0
    for a, b, c, d in product(BITS, repeat=4):
        ordinary = wire(a, c) * wire(b, d)
        signed = ordinary * (-1) ** (a * b)
        pinned = int(a == b == c == d == 1)
        adjacent = wire(a, b) * wire(c, d)
        assert ordinary == signed + 50 * pinned
        ordinary_total += ordinary * adjacent
        signed_total += signed * adjacent
        correction_total += 50 * pinned * adjacent
    assert (ordinary_total, signed_total, correction_total) == (1250, 0, 1250)
    return {"ordinary": ordinary_total, "signed": signed_total, "correction": correction_total}


def transformed_nae():
    return [sum(int(mixed(*bits)) * (-1) ** sum(x * y for x, y in zip(bits, index))
                for bits in TRIPLES) for index in TRIPLES]


def seeded_sat_pilot(retained, rotated):
    # Fix the reference to zero. Evaluate signed literals and their complements
    # directly. Private split variables are distinct from clause to clause.
    # This experiment compares every visible readout, with no timing benchmark.
    plain_split, single_cover, triple_cover = {}, {}, {}
    for a, b, c in TRIPLES:
        key = (a, b, c)
        plain_split[key] = sum(mixed(a, b, t) * mixed(1-t, c, 0) for t in BITS)
        single_cover[key] = sum(retained[a, b, t] * retained[1-t, c, 0] for t in BITS)
        triple_cover[key] = sum(rotated[a, b, t] * rotated[1-t, c, 0] for t in BITS)
        assert (plain_split[key] > 0) == bool(a or b or c)
        assert (single_cover[key] > 0) == bool(a or b or c)
        assert triple_cover[key] == 9 * plain_split[key]

    n, m, samples, seed = 6, 28, 128, 526
    rng = Random(seed)
    sat = 0
    comparisons = 0
    for _ in range(samples):
        formula = [tuple((i, rng.randrange(2)) for i in rng.sample(range(n), 3))
                   for _ in range(m)]
        found = False
        for assignment in product(BITS, repeat=n):
            literals = [tuple(assignment[i] ^ neg for i, neg in clause) for clause in formula]
            direct = all(any(clause) for clause in literals)
            singly_covered = all(single_cover[clause] > 0 for clause in literals)
            assert direct == singly_covered
            split_count, rotated_count = 1, 1
            for clause in literals:
                split_count *= plain_split[clause]
                rotated_count *= triple_cover[clause]
            assert rotated_count == 3 ** (2*m) * split_count
            assert (rotated_count > 0) == direct
            found |= direct
            comparisons += 1
        sat += found
    assert 0 < sat < samples
    return {"seed": seed, "instances": samples, "variables": n, "clauses": m,
            "readouts_compared": comparisons, "satisfiable": sat, "unsatisfiable": samples-sat}


def forced_marks_on_easy_chain(m):
    # A chain has triples (x_previous, y, x_next). For any desired mark word
    # choose exactly one of the two differences at each link. This forces that
    # specific mark everywhere. Independently, one global witness is immediate.
    for word in product(BITS, repeat=m):
        previous = 0
        for select_right in word:
            y, following = previous ^ (1-select_right), previous ^ select_right
            assert mixed(previous, y, following)
            assert (previous == y) == bool(select_right)
            assert (previous == following) != bool(select_right)
            previous = following
    assert mixed(0, 1, 0) and mixed(1, 0, 1)
    return 2 ** m


def main():
    omitted, retained, rotated, sections, equivariant = boundary_tables()
    walsh = transformed_nae()
    assert walsh == [6, 0, 0, -2, 0, -2, -2, 0]
    return {
        "omitted_line_counts": [len(omitted[t]) for t in TRIPLES],
        "surviving_line_counts": [retained[t] for t in TRIPLES],
        "rotated_counts": [rotated[t] for t in TRIPLES],
        "ordinary_sections": sections,
        "flip_equivariant_sections": equivariant,
        "exchange_signs_per_legal_fibre": {"positive": 2, "negative": 3},
        "four_patch_closure": wire_test(omitted),
        "walsh_nae_in_lexicographic_order": walsh,
        "random_3sat": seeded_sat_pilot(retained, rotated),
        "distinct_forced_mark_words_on_12_link_chain": forced_marks_on_easy_chain(12),
    }


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
