"""Replay the SAME/DIFFERENT colour-pad model with exhaustive probabilities and synthetic ballots."""

from itertools import product
from math import cos, isclose, pi, remainder, sqrt, tau
from random import Random

SIGNS = (-1, 1)
SETTINGS = tuple(product((0, 1), repeat=2))
VISIBILITY = 0.98
GAP = tau * 100  # radians per proper second


def clock_rates():
    """Differential proper seconds per beacon second. All radii are in GM/c²."""
    r_a, r_b, r_beacon = 16, 8, 100_000
    q_a, q_b = (sqrt(1 - 1 / (r - 2)) for r in (r_a, r_b))
    g_a, g_b = (sqrt(1 - 3 / r) for r in (r_a, r_b))
    curved = (g_a - g_b) / sqrt(1 - 2 / r_beacon)
    flat = q_a - q_b
    potential = ((1 - 1 / r_a) * q_a - (1 - 1 / r_b) * q_b) / (1 - 1 / r_beacon)
    return curved, flat, potential


def instrument_cells(residual_phase, rotor=False):
    """Four output correlations, with uniform single-instrument signs in each cell."""
    cells = []
    for x, y in SETTINGS:
        a, b = (0, pi / 2)[x], (pi / 4, -pi / 4)[y]
        angle = a - b - residual_phase
        if rotor:
            correlation = 1 - 2 * abs(remainder(angle, tau)) / pi
        else:
            correlation = cos(angle)
        cells.append(VISIBILITY * correlation)
    return tuple(cells)


def display_movie(hue, slope, probes):
    """Delivered tints for calibrated H=3, L=1 in display coordinates."""
    return tuple(3 * hue + slope * u for u in probes)


def pad_report(hue, slope):
    """Illustrative calibrated mean private report, including one-input biases."""
    return 0.94 * hue * slope + 0.03 * hue + 0.02 * slope


def hue_only(hue, slope):
    return (pad_report(hue, -1) + pad_report(hue, 1)) / 2


def slope_only(hue, slope):
    return (pad_report(-1, slope) + pad_report(1, slope)) / 2


def joint_ballot(report_a, report_b):
    """Mean actual verdict given the two reports. SAME is +1."""
    return 0.02 + 0.96 * report_a * report_b


def binary_probability(sign, mean):
    if not -1 <= mean <= 1:
        raise ValueError("Invalid binary mean")
    return (1 + sign * mean) / 2


def decision_cells(raw_cells, report_a=pad_report, report_b=pad_report, ballot=joint_ballot):
    """Sum the declared joint law, including both possible final ballots."""
    switched = []
    for correlation in raw_cells:
        mass = switched_sum = 0.0
        for ka, kb, switch_a, switch_b, ha, hb, ra, rb, decision in product(SIGNS, repeat=9):
            # The four switches and resting hues together have weight 1/16.
            weight = binary_probability(ka * kb, correlation) / 32
            weight *= binary_probability(ra, report_a(ha, ha * switch_a * ka))
            weight *= binary_probability(rb, report_b(hb, hb * switch_b * kb))
            weight *= binary_probability(decision, ballot(ra, rb))
            mass += weight
            switched_sum += weight * switch_a * switch_b * decision
        if not isclose(mass, 1, rel_tol=0, abs_tol=1e-12):
            raise ArithmeticError("The conditional trial rows do not sum to one")
        switched.append(switched_sum)
    return tuple(switched)


def contrast(cells):
    m00, m01, m10, m11 = cells
    return m00 + m01 + m10 - m11


def simulated_ballots(raw_cells, trials, seed):
    """Yield setting bits, encoder switches and one simulated final verdict per trial."""
    rng = Random(seed)

    def draw_sign(mean):
        return 1 if rng.random() < binary_probability(1, mean) else -1

    for _ in range(trials):
        x, y = rng.randrange(2), rng.randrange(2)
        ka = rng.choice(SIGNS)
        kb = ka * draw_sign(raw_cells[2 * x + y])
        switch_a, switch_b, ha, hb = (rng.choice(SIGNS) for _ in range(4))
        ra = draw_sign(pad_report(ha, ha * switch_a * ka))
        rb = draw_sign(pad_report(hb, hb * switch_b * kb))
        yield x, y, switch_a, switch_b, draw_sign(joint_ballot(ra, rb))


def score_ballots(rows):
    """Estimate each setting mean from the final verdict alone and return its trial count."""
    counts, sums = [0] * 4, [0] * 4
    for x, y, switch_a, switch_b, decision in rows:
        if (x, y) not in SETTINGS or any(s not in SIGNS for s in (switch_a, switch_b, decision)):
            raise ValueError("Expected binary settings, two polarity signs and a signed verdict")
        index = 2 * x + y
        counts[index] += 1
        sums[index] += switch_a * switch_b * decision
    if 0 in counts:
        raise ValueError("Every setting needs at least one issued ballot")
    return tuple(total / n for total, n in zip(sums, counts)), tuple(counts)


def main():
    curved, flat, potential = clock_rates()
    gate = 25 * pi / (2 * GAP * (curved - flat))
    flat_phase = GAP * gate * (flat - curved)
    potential_phase = GAP * gate * (potential - curved)
    full = instrument_cells(0)
    print(f"Beacon gate {gate:.9f} s, differential curved proper time {gate * curved:.9f} s")
    print(f"Curved, flat and potential clock rates: {curved:.10f} {flat:.10f} {potential:.10f}")
    print("Model                     M00        M01        M10        M11        C_D        S_k")
    models = [
        ("Quantum / curved", full, pad_report),
        ("Classical rotor / curved", instrument_cells(0, rotor=True), pad_report),
        ("Quantum / flat", instrument_cells(flat_phase), pad_report),
        ("Quantum / potential", instrument_cells(potential_phase), pad_report),
        ("Resting hue only", full, hue_only),
        ("Signed transfer only", full, slope_only),
    ]
    for label, raw, report in models:
        cells = decision_cells(raw, report, report)
        values = (*cells, contrast(cells), contrast(raw))
        print(f"{label:24s}" + "".join(f" {v:z10.6f}" for v in values))
    probes = (0, 1, 0, -1, 0)
    first = display_movie(1, 1, probes)
    second = display_movie(1, -1, (-u for u in probes))
    next_push = [display_movie(1, slope, (1,))[0] for slope in (1, -1)]
    print(f"Matched display movies: {first} and {second}, next positive push: {next_push}")
    trials, seed = 40_000, 20261120
    observed, counts = score_ballots(simulated_ballots(full, trials, seed))
    print(f"Synthetic ballots only: {trials} trials, seed {seed}, counts {counts}, "
          f"C_D={contrast(observed):.6f}")


if __name__ == "__main__":
    main()
