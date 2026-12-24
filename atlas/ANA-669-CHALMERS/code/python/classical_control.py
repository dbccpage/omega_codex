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


def verify_ghz_local_ceiling_3_quarters() -> Fraction:
    """Standalone exact check: all 32 local deterministic (a, b, c) strategies cap at 3/4 on cut=3."""
    ensemble_cut3 = classical_ensemble(0)[3]
    if len(ensemble_cut3) != 8:
        raise ValueError("Expected 8 trajectories at cut=3")
    max_avg = Fraction(0, 1)
    for strat_bits in product(BITS, repeat=5):
        a0, a1, b0, b1, c = strat_bits
        a_map, b_map = (a0, a1), (b0, b1)
        wins = sum(
            1
            for x, y in product(BITS, repeat=2)
            if ((a_map[x] ^ b_map[y] ^ c) if y else (a_map[x] ^ b_map[y])) == (x & y)
        )
        avg = Fraction(wins, 4)
        if avg > max_avg:
            max_avg = avg
    if max_avg != Fraction(3, 4):
        raise ValueError(f"Expected local deterministic ceiling 3/4, got {max_avg}")
    return max_avg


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
    if comparisons != 3584:
        raise ValueError(f"Expected 3584 comparisons, got {comparisons}")
    ceiling = verify_ghz_local_ceiling_3_quarters()
    print(f"{comparisons} exact classical and quantum probe distributions agree (local ceiling={ceiling}).")


if __name__ == "__main__":
    main()
