"""Compare a two-bit-per-site classical model with the quantum probe laws."""

from collections import Counter
from fractions import Fraction
from itertools import product

from correction_carriers import memory_history, erase, probe_law

A, B, C = 1, 2, 4
BITS = (0, 1)
MASKS = range(8)


def swap_sites(word, first, second):
    return word ^ first ^ second if bool(word & first) != bool(word & second) else word


def fanout(x, z):
    if bool(x & A) != bool(x & C):
        x ^= B
    if z & B:
        z ^= A | C
    return x, z


def hadamard(x, z, sites):
    exchange = (x ^ z) & sites
    return x ^ exchange, z ^ exchange


def classical_ensemble(sign):
    cuts = {}
    for z_a, x_b, x_c in product(BITS, repeat=3):
        x, z = sign * A + x_b * B + x_c * C, z_a * A
        cuts.setdefault(0, []).append((x, z))
        x, z = swap_sites(x, A, B), swap_sites(z, A, B)
        cuts.setdefault(1, []).append((x, z))
        x, z = fanout(x, z)
        cuts.setdefault(3, []).append((x, z))
        x, z = fanout(x, z)
        cuts.setdefault(5, []).append((x, z))
        x, z = hadamard(x, z, B)
        cuts.setdefault(7, []).append((x, z))
        x, z = fanout(x, z)
        cuts.setdefault(9, []).append((x, z))
        cuts.setdefault(11, []).append(hadamard(x, z, A | B | C))
    return cuts


def probe_distribution(ensemble, reset, ports, basis, fresh):
    counts = Counter()
    for x, z in ensemble:
        for random_bits in MASKS:
            word = (x & ~reset) | (random_bits & reset) if basis == "X" else z & ~reset
            counts[fresh ^ ((word & ports).bit_count() % 2)] += 1
    total = sum(counts.values())
    return tuple(Fraction(counts[outcome], total) for outcome in BITS)


def main():
    comparisons = 0
    for sign in BITS:
        classical = classical_ensemble(sign)
        quantum = memory_history(sign)
        if set(classical) != set(quantum):
            raise ValueError("Classical and quantum pulse boundaries differ.")
        for cut, ket in quantum.items():
            for reset in MASKS:
                branches = erase(ket, reset)
                for ports, basis, fresh in product(MASKS, ("X", "Z"), BITS):
                    expected = probe_law(branches, ports, basis, fresh)
                    actual = probe_distribution(classical[cut], reset, ports, basis, fresh)
                    if actual != expected:
                        raise ValueError((sign, cut, reset, ports, basis, fresh, actual, expected))
                    comparisons += 1
    print(f"{comparisons} exact classical and quantum probe distributions agree.")


if __name__ == "__main__":
    main()
