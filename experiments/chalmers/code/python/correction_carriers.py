"""Exact three-register correction experiment. Run directly with standard Python."""

from fractions import Fraction
from itertools import product
from math import isqrt

A, B, C, PROBE = 1, 2, 4, 8
SITES = (A, B, C)
MASKS = range(8)
FULL = A | B | C
BITS = (0, 1)
HALF = Fraction(1, 2)


def hadamard(ket, site):
    # A common factor of sqrt(2) cancels when the final Born law is normalized.
    return tuple(ket[i & ~site] + (-1 if i & site else 1) * ket[i | site]
                 for i in range(len(ket)))


def swap(ket, a, b):
    return tuple(ket[i ^ a ^ b] if bool(i & a) != bool(i & b) else ket[i]
                 for i in range(len(ket)))


def cnot(ket, control, target):
    return tuple(ket[i ^ target] if i & control else ket[i] for i in range(len(ket)))


def fanout(ket):
    return cnot(cnot(ket, B, A), B, C)


def all_hadamards(ket):
    for site in SITES:
        ket = hadamard(ket, site)
    return ket


PULSES = ((1, lambda ket: swap(ket, A, B)), (3, fanout), (5, fanout),
          (7, lambda ket: hadamard(ket, B)), (9, fanout), (11, all_hadamards))


def memory_history(sign):
    incoming = [0] * 16
    incoming[0], incoming[PROBE] = 1, (-1) ** sign
    after_contact = swap(incoming, PROBE, A)
    if any(after_contact[PROBE:]):
        raise ValueError("The outgoing cue must factor in its ground state.")
    ket = after_contact[:PROBE]
    history = {0: ket}
    for tick, pulse in PULSES:
        ket = pulse(ket)
        history[tick] = ket
    return history


def erase(ket, mask):
    """Kraus branches of tracing out the selected registers and resetting them to 0."""
    branches = []
    for value in MASKS:
        if value & ~mask:
            continue
        branch = tuple(0 if i & mask else ket[i | value] for i in MASKS)
        if any(branch):
            branches.append(branch)
    return tuple(branches)


def probe_law(branches, ports, basis, fresh):
    # The fresh probe enters in |+> or |->. Only port controls touch it after H.
    counts = [0, 0]
    for ket in branches:
        joint = ket + tuple((-1) ** fresh * a for a in ket)
        joint = hadamard(joint, PROBE)
        for site in SITES:
            if ports & site:
                if basis == "X":
                    joint = hadamard(joint, site)
                joint = cnot(joint, site, PROBE)
        counts[0] += sum(a*a for a in joint[:PROBE])
        counts[1] += sum(a*a for a in joint[PROBE:])
    return tuple(Fraction(n, sum(counts)) for n in counts)


def reduced_state(branches, mask):
    kept = [i for i in MASKS if not i & ~mask]
    outside = [i for i in MASKS if not i & mask]
    norm = sum(a*a for ket in branches for a in ket)
    return tuple(Fraction(sum(ket[i | e] * ket[j | e] for ket in branches for e in outside), norm)
                 for i in kept for j in kept)


def all_scores(preparations, return_witnesses=False):
    """Search fixed port circuits; check every score against an arbitrary-measurement bound."""
    port_scores = {}
    for ports in MASKS:
        options = []
        for basis in ("X", "Z"):
            correct = sum(probe_law(preparations[s], ports, basis, q)[s ^ q]
                          for s, q in product(BITS, repeat=2)) * Fraction(1, 4)
            options.extend(((correct, ports, basis, 0), (1 - correct, ports, basis, 1)))
        port_scores[ports] = max(options)

    scores = {}
    for mask in MASKS:
        witness = max(w for ports, w in port_scores.items() if not ports & ~mask)
        scores[mask] = witness if return_witnesses else witness[0]
        left, right = (reduced_state(branches, mask) for branches in preparations)
        if left == right:
            optimum = HALF
        elif sum(a*b for a, b in zip(left, right)) == 0:  # tr(rho_0 rho_1), real symmetric
            optimum = 1
        else:
            raise ValueError("These preparations need a nonorthogonal discrimination bound.")
        if witness[0] != optimum:
            raise ValueError("No allowed comparison reached the quantum optimum.")
    return scores


def smallest(masks):
    masks = tuple(masks)
    if not masks:
        return ()
    size = min(m.bit_count() for m in masks)
    return tuple(m for m in masks if m.bit_count() == size)


def sqrt_fraction(value):
    root = Fraction(isqrt(value.numerator), isqrt(value.denominator))
    if root * root != value:
        raise ValueError("This exact example needs rational static clock rates.")
    return root


def clock_intervals(emitter_gap, schwarzschild_radius, chart):
    """Emitter and receiver coordinate gaps and the receiver's clock rate; c=L=1."""
    inner, outer = Fraction(4, 3), Fraction(16, 7)
    if chart == "t":
        inner_scale = outer_scale = 1
    elif chart == "u":
        inner_scale, outer_scale = inner, outer  # u = (r/L) t
    else:
        raise ValueError("Unknown chart")
    inner_rate = sqrt_fraction(1 - schwarzschild_radius / inner) / inner_scale
    outer_rate = sqrt_fraction(1 - schwarzschild_radius / outer) / outer_scale
    emission = emitter_gap / outer_rate
    # A fixed radial null route is a time translation in the static t chart.
    reception = emission * inner_scale / outer_scale
    return emission, reception, inner_rate


def names(masks):
    return ", ".join("".join(letter for site, letter in zip(SITES, "ABC") if mask & site)
                     or "empty" for mask in masks)


def experiment():
    for s in BITS:
        cue = (1, (-1) ** s)
        mixed = hadamard(cue, 1)
        for ket, expected in ((cue, (HALF, HALF)), (mixed, (1 - s, s))):
            norm = sum(a*a for a in ket)
            if tuple(Fraction(a*a, norm) for a in ket) != expected:
                raise ValueError("The original and Hadamard count tables disagree with QM-020.")
    print("Hadamard: both original laws (1/2, 1/2); after mixing (1, 0) and (0, 1).")

    histories = tuple(memory_history(s) for s in BITS)
    cuts = {}
    for tick in histories[0]:
        kets = tuple(h[tick] for h in histories)
        cuts[tick] = all_scores(tuple((ket,) for ket in kets))

    def assess(emission_gap, radius):
        chart_results = []
        coord_gaps = []
        for chart in ("t", "u"):
            emitted, received, rate = clock_intervals(emission_gap, radius, chart)
            coord_gaps.append((emitted, received))
            # Locate the scheduled pulses in this chart, before the arrival event.
            previous = tuple(t for t in cuts if t / rate <= received)
            last = max(previous)
            present = smallest(m for m in MASKS if cuts[last][m] == 1)
            throughout = smallest(m for m in MASKS if all(cuts[t][m] == 1 for t in previous))
            chart_results.append((received * rate, previous, present, throughout))
        if chart_results[0] != chart_results[1] or coord_gaps[0] == coord_gaps[1]:
            raise ValueError("The two coordinate descriptions did not reproduce the same experiment.")
        proper, previous, present, throughout = chart_results[0]
        last = previous[-1]
        kets = tuple(h[last] for h in histories)
        witnesses = all_scores(tuple((ket,) for ket in kets), return_witnesses=True)
        for winner, s, q in product(present, BITS, BITS):
            _, ports, basis, polarity = witnesses[winner]
            if probe_law((kets[s],), ports, basis, q)[s ^ q ^ polarity] != 1:
                raise ValueError("Changing either input must reverse the winning probe's action.")

        # The same pulse and cue ensemble, with an independent decoy replacing the signal.
        if sum(a*a for a in kets[0]) != sum(a*a for a in kets[1]):
            raise ValueError("The matched decoy must mix the two cues with equal weight.")
        if any(score != HALF for score in all_scores((kets, kets)).values()):
            raise ValueError("The matched irrelevant cue leaked the intended distinction.")
        reset_scores = {m: all_scores(tuple(erase(ket, m) for ket in kets)) for m in MASKS}
        if any(reset_scores[m][m] != HALF for m in present):
            raise ValueError("An erased candidate could still correct the fresh probe.")
        fatal = smallest(m for m in MASKS if reset_scores[m][FULL] == HALF)
        z_laws = [tuple(Fraction(a*a, sum(b*b for b in ket)) for a in ket) for ket in kets]
        if last in (0, 1, 3, 5, 11) and z_laws[0] != z_laws[1]:
            raise ValueError("The retained count table alone distinguishes the two cues.")
        return proper, present, throughout, fatal

    print("outer gap | inner gap | smallest at readout | fixed through all cuts | smallest erasures that silence all ports")
    examples = (
        (3, 1, (2, (B,), (A | B,), (B,))),
        (6, 1, (4, (FULL,), (FULL,), (A, B, C))),
        (18, 1, (12, (A, B, C), (FULL,), (FULL,))),
        (6, 0, (6, (B,), (FULL,), (B,))),
        (12, 1, (8, (B,), (FULL,), (B,))),
    )
    results = {}
    for gap, radius, expected in examples:
        result = assess(gap, radius)
        if result != expected:
            raise ValueError(f"Unexpected result at emitter gap {gap} and radius {radius}: {result}")
        tau, present, throughout, fatal = result
        results[(gap, radius)] = result
        print(f"{gap:>9} | {str(tau):>9} | {names(present)} | {names(throughout)} | {names(fatal)}"
              + (" (flat control)" if radius == 0 else ""))
    print("All minimum readouts: intact 1; candidate reset 1/2; matched irrelevant cue 1/2.")
    return results


def verify_standalone_invariants() -> None:
    """Standalone exact checks (kills PY-06 z_laws[0] == z_laws[1] mutant including tick 0)."""
    histories = tuple(memory_history(s) for s in BITS)
    for tick in (0, 1, 3, 5, 11):
        z_laws = [
            tuple(Fraction(a * a, sum(b * b for b in histories[s][tick])) for a in histories[s][tick])
            for s in BITS
        ]
        if z_laws[0] != z_laws[1]:
            raise ValueError(f"Expected identical Z count tables at tick {tick}, got {z_laws}")
    for tick in (7, 9):
        z_laws_distinct = [
            tuple(Fraction(a * a, sum(b * b for b in histories[s][tick])) for a in histories[s][tick])
            for s in BITS
        ]
        if z_laws_distinct[0] == z_laws_distinct[1]:
            raise ValueError(f"Expected distinct Z count tables at tick {tick}")
    if len(histories[0]) != 7:
        raise ValueError("Expected 7 pulse cuts (0, 1, 3, 5, 7, 9, 11)")


if __name__ == "__main__":
    verify_standalone_invariants()
    experiment()
