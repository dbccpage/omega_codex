"""Reproduce the stationary camera, decision, and reserve examples in paper.md.

Run with Python 3.11 or newer. Probabilities are exact Fractions. Light times use
Decimal logarithms and square roots; the analytic bounds are in the derivation.
"""

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import ceil

BIT_PAIRS = tuple(product((0, 1), repeat=2))
HALF = Fraction(1, 2)


def camera_spacing(rate_ratio, receiver_fps=30):
    """Source seconds between samples of the stationary receiver clock."""
    if rate_ratio <= 0 or receiver_fps <= 0:
        raise ValueError("The clock ratio and frame rate must be positive")
    return Fraction(rate_ratio) / Fraction(receiver_fps)


def camera_record(lit_intervals, rate_ratio, *, frames=216_000, receiver_fps=30,
                  source_origin=0, readout="full"):
    """Record disjoint half-open light pulses on the ship clock. Omitted pixels are zero.

    Receiver frame k opens at k/fps. Its mapped source window starts at
    origin + k*width. Both integrators use the same gain, one count per
    illuminated quarter of a full exposure. The instant sampler reports on/off.
    """
    if readout not in ("full", "first_half", "instant") or type(frames) is not int or frames < 1:
        raise ValueError("Supply a positive frame count and a declared readout")
    width = camera_spacing(rate_ratio, receiver_fps)
    origin = Fraction(source_origin)
    pixels = {}
    previous_end = None
    for start, end in sorted((Fraction(a), Fraction(b)) for a, b in lit_intervals):
        if end <= start or (previous_end is not None and start < previous_end):
            raise ValueError("Light pulses must be nonempty and disjoint")
        previous_end = end
        first = max(0, (start - origin) // width)
        stop = min(frames, ceil((end - origin) / width))
        for k in range(first, stop):
            opening = origin + k * width
            if readout == "instant":
                value = int(start <= opening < end)
            else:
                closing = opening + (width if readout == "full" else width / 2)
                overlap = max(0, min(end, closing) - max(start, opening))
                value = 4 * overlap / width
            if value:
                pixels[k] = pixels.get(k, 0) + value
    return frames, tuple(sorted(pixels.items()))


@dataclass(frozen=True)
class AffineClock:
    rate: Fraction
    offset: Fraction

    def __post_init__(self):
        if self.rate <= 0:
            raise ValueError("Clock rate must be positive")

    def display(self, coordinate):
        return self.rate * Fraction(coordinate) + self.offset

    def event(self, display):
        return (Fraction(display) - self.offset) / Fraction(self.rate)

    @classmethod
    def from_pulses(cls, first, second):
        """Each (emission coordinate, display) pair is calibrated for propagation."""
        t1, v1 = map(Fraction, first)
        t2, v2 = map(Fraction, second)
        if t1 == t2:
            raise ValueError("Two distinct emission epochs are required")
        rate = (v2 - v1) / (t2 - t1)
        return cls(rate, v1 - rate * t1)


def cutoff_bounds(pulse_window, pulse_display, cutoff_display, rate_bounds):
    """Bound a later cutoff with uncertain pulse timing and bounded positive clock rate."""
    t0, t1 = map(Fraction, pulse_window)
    low, high = map(Fraction, rate_bounds)
    elapsed = Fraction(cutoff_display) - Fraction(pulse_display)
    if t1 < t0 or not 0 < low <= high or elapsed < 0:
        raise ValueError("Expected ordered epochs, positive rates and a later cutoff")
    return t0 + elapsed / high, t1 + elapsed / low


def branch_from_bounds(arrival, cutoff):
    """An inclusive authenticated cutoff, with no extra correlation information."""
    if arrival[0] > arrival[1] or cutoff[0] > cutoff[1]:
        raise ValueError("Expected ordered time intervals")
    if arrival[1] <= cutoff[0]:
        return "communicate"
    if arrival[0] > cutoff[1]:
        return "measure"
    return "unresolved"


def source_flight_bounds():
    """Rational midpoint/trapezoid bounds for integral of 1/u from 99 to 399."""
    lower = upper = Fraction(300)
    for a in range(99, 399, 30):
        b = a + 30
        lower += Fraction(2 * (b - a), a + b)
        upper += Fraction(b - a, 2) * (Fraction(1, a) + Fraction(1, b))
    return lower, upper


def winning_weight(x, y):
    """Probability of the required parity on the specified maximally entangled pair."""
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("Both inputs must be zero or one")
    crew_axis = ((0, 1), (1, 0))[x]  # X and Z components, in that order
    bob_axis = (Fraction(4 if y == 0 else -4, 5), Fraction(3, 5))
    correlation = sum(a * b for a, b in zip(crew_axis, bob_axis))
    return sum(
        (1 + (-1) ** (a + b) * correlation) / 4
        for a, b in BIT_PAIRS if a ^ b == x * y
    )


def best_local_success():
    """Enumerate the sixteen deterministic assignments before shared-random mixing."""
    return max(
        Fraction(sum((a[x] ^ b[y]) == x * y for x, y in BIT_PAIRS), 4)
        for a in BIT_PAIRS for b in BIT_PAIRS
    )


def measuring_success(cue):
    if cue not in (0, 1):
        raise ValueError("The cue must be zero or one")
    return (winning_weight(cue, 0) + winning_weight(cue, 1)) / 2


def branch_values(cue, send_zero):
    """Early- and late-branch payoffs for a crew-chosen probability of sending zero."""
    send_zero = Fraction(send_zero)
    if not 0 <= send_zero <= 1:
        raise ValueError("The probability of sending zero must lie in [0, 1]")
    measure = 1 - send_zero
    return send_zero + measure * HALF, send_zero * HALF + measure * measuring_success(cue)


def post_cue_guarantee(cue):
    """Equalize the two branch values for a cue the crew has already seen."""
    q = measuring_success(cue)
    send_zero = (q - HALF) / q
    early, late = branch_values(cue, send_zero)
    if early != late:
        raise ArithmeticError("The post-cue policy did not equalize both branches")
    return send_zero, early


def pre_cue_guarantee():
    """Uniform cue, one common unknown branch; see the upper bound in the paper."""
    q0, q1 = (measuring_success(cue) for cue in (0, 1))
    if q0 > q1:
        raise ValueError("This derivation allocates the bias to cue zero first")
    # At a fixed total bias, assigning it to the smaller q loses the least late payoff.
    p0 = ((q0 + q1) / 2 - HALF) / (Fraction(1, 4) + (q0 - HALF) / 2)
    early0, late0 = branch_values(0, p0)
    early1, late1 = branch_values(1, 0)
    early, late = (early0 + early1) / 2, (late0 + late1) / 2
    if early != late:
        raise ArithmeticError("The pre-cue policy did not equalize the common branches")
    return (p0, Fraction(0)), early


def branch_map_payoffs(biases):
    """Uniform fresh cue. The ordered pair gives Bob's branch for cue 0 and cue 1."""
    if len(biases) != 2:
        raise ValueError("Supply one crew mixing probability per cue")
    conditional = [branch_values(x, bias) for x, bias in enumerate(biases)]
    names = ("early", "late")
    return {
        (names[i], names[j]): (conditional[0][i] + conditional[1][j]) / 2
        for i, j in BIT_PAIRS
    }


@dataclass(frozen=True)
class Timing:
    crew_reading: Decimal       # crew clock in units of T0
    source_at_bob: Decimal      # coordinate times below are also in units of T0
    command_at_bob: Decimal
    cutoff: Decimal
    pulse_at_crew: Decimal
    crew_window_seconds: Decimal

    @property
    def bob_procedure(self):
        return "communicate" if self.source_at_bob <= self.cutoff else "measure"


def timing(offset):
    """Hold the stationary geometry fixed and use either declared stable clock zero."""
    if offset not in (0, 1):
        raise ValueError("This example compares clock offsets 0 and 1")
    with localcontext() as ctx:
        ctx.prec = 45
        def flight(inner, outer):
            return Decimal(outer - inner) + (Decimal(outer - 1) / (inner - 1)).ln()

        cl, lr = flight(100, 200), flight(200, 400)
        lapse = (Decimal(199) / 200).sqrt()
        return Timing(
            crew_reading=lapse * cl,
            source_at_bob=flight(100, 400),
            command_at_bob=101 + lr,
            cutoff=Decimal("300.5") + offset,
            pulse_at_crew=-102 + offset + lr,
            crew_window_seconds=lapse * (101 - cl) * 10_000,
        )


@dataclass(frozen=True)
class LampTrial:
    received: int
    inspection: int
    command: str
    remaining: int


def lamp_trial(transit, latch=9):
    """Both people name green; the wiring notice revises their order if jointly accepted in time."""
    if any(type(value) is not int or value < 0 for value in (transit, latch)):
        raise ValueError("Transit and latch must be nonnegative integer ticks")
    received = 4 + transit
    inspection = received + 2
    revise = inspection <= latch
    usable = 4 // 2
    remaining = 7 + usable - 3 - (0 if revise else 3)
    return LampTrial(received, inspection, "Conserve" if revise else "Proceed", remaining)


def main():
    print("Source seconds per camera frame (V, H):", camera_spacing(175320), camera_spacing(20))
    wins = [winning_weight(x, y) for x, y in BIT_PAIRS]
    print("Quantum winning weights out of 20:", *(20 * win for win in wins))
    print("Uniform quantum and best local success:", sum(wins) / 4, best_local_success())
    for offset in (0, 1):
        run = timing(offset)
        print(f"Offset {offset}: source {run.source_at_bob:.6f}, cutoff {run.cutoff}, "
              f"pulse {run.pulse_at_crew:.6f}, Bob will {run.bob_procedure}")
    for cue in (0, 1):
        bias, value = post_cue_guarantee(cue)
        print(f"After cue {cue}: send zero with probability {bias}, guarantee {value}")
    biases, value = pre_cue_guarantee()
    print(f"Before the cue: biases {biases[0]} and {biases[1]}, guarantee {value}")
    robust = tuple(post_cue_guarantee(x)[0] for x in (0, 1))
    robust_payoffs = branch_map_payoffs(robust)
    for branches, payoff in branch_map_payoffs(biases).items():
        print(f"{'/'.join(branches)}: original rule {payoff}, cue-specific rule "
              f"{robust_payoffs[branches]}")
    drift = cutoff_bounds((-102, -102), -102, Fraction(601, 2), (Fraction(805, 807), 1))
    print("One pulse with bounded rate:", *drift, branch_from_bounds(source_flight_bounds(), drift))
    width = camera_spacing(175320)
    early, late = [(0, width / 2)], [(width / 2, width)]
    for mode in ("full", "first_half"):
        print(f"Camera {mode}, frame zero:",
              *(dict(camera_record(h, 175320, readout=mode)[1]).get(0, 0) for h in (early, late)))
    for transit in (3, 8):
        row = lamp_trial(transit)
        print(f"Notice transit {transit}: joint check at {row.inspection}, "
              f"{row.command.lower()}, reserve {row.remaining}")


if __name__ == "__main__":
    main()
