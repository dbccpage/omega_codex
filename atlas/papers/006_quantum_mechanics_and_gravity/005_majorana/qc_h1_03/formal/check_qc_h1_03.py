#!/usr/bin/env python3
"""Finite exact-Fraction mirror of QcH103.lean (QC-H1-03).

Evidence class: finite exhaustive check over the declared instances and
the admissible t band. Exact Fraction arithmetic only; no inexact
arithmetic anywhere in this file. Mirrors the Lean statements; it is a
second implementation, not a substitute for the kernel check.
"""
import itertools
import json
from fractions import Fraction


def weights(t):
    """Declared weights in sixteenths, order (w00, w01, w10, w11)."""
    return (9 + t, 3 - t, 3 - t, 1 + t)


def probs(t):
    return tuple(Fraction(w, 16) for w in weights(t))


def marginal_x(t):
    w = weights(t)
    return Fraction(w[2] + w[3], 16)


def marginal_y(t):
    w = weights(t)
    return Fraction(w[1] + w[3], 16)


def main():
    checks = []

    def check(name, cond):
        checks.append(name)
        if not cond:
            raise AssertionError(name)

    # --- Section 2 mirror: local bin collision, twist refinement ---
    states = ("topoABS", "disorderABS")
    parity = {"topoABS": True, "disorderABS": False}
    local_bin = {s: 1 for s in states}
    twist = {"topoABS": 1, "disorderABS": -1}

    check("local_collision", local_bin["topoABS"] == local_bin["disorderABS"])
    check("parity_separates", parity["topoABS"] != parity["disorderABS"])
    check("twist_separates", twist["topoABS"] != twist["disorderABS"])

    # Exhaustive: every decoder from the observed local bin values to Bool.
    observed_bins = sorted(set(local_bin.values()))
    local_decoders = [
        dict(zip(observed_bins, outs))
        for outs in itertools.product((False, True), repeat=len(observed_bins))
    ]
    check(
        "no_local_decoder_exhaustive",
        all(
            not all(dec[local_bin[s]] == parity[s] for s in states)
            for dec in local_decoders
        ),
    )
    # Threshold decoders, thresholds spanning below/at/above the bin value.
    check(
        "no_threshold_decoder",
        all(
            not all((c <= local_bin[s]) == parity[s] for s in states)
            for c in range(-2, 5)
        ),
    )
    check(
        "twist_decoder_recovers",
        all((twist[s] > 0) == parity[s] for s in states),
    )
    check(
        "joint_decoder_recovers",
        all(((local_bin[s], twist[s])[1] > 0) == parity[s] for s in states),
    )
    check(
        "twist_injective",
        all(
            a == b
            for a in states
            for b in states
            if twist[a] == twist[b]
        ),
    )

    # --- Section 3 mirror: correlated flip weights ---
    admissible = []
    for t in range(-5, 9):
        w = weights(t)
        p = probs(t)
        check(f"total_eq[t={t}]", sum(w) == 16 and sum(p) == 1)
        check(f"marginals[t={t}]", marginal_x(t) == Fraction(1, 4)
              and marginal_y(t) == Fraction(1, 4))
        check(f"xor[t={t}]", p[1] + p[2] == Fraction(6 - 2 * t, 16))
        check(f"both_excess[t={t}]", p[3] - Fraction(1, 16) == Fraction(t, 16))
        covariance = p[3] - marginal_x(t) * marginal_y(t)
        check(f"covariance[t={t}]", covariance == Fraction(t, 16))
        factorizes = p[3] == marginal_x(t) * marginal_y(t)
        check(f"factorizes_iff[t={t}]", factorizes == (t == 0))
        is_admissible = all(x >= 0 for x in w)
        check(f"admissible_iff[t={t}]", is_admissible == (-1 <= t <= 3))
        if is_admissible:
            admissible.append(t)
            check(f"prob_band[t={t}]", all(Fraction(0) <= x <= Fraction(1) for x in p))

    check("admissible_band", admissible == [-1, 0, 1, 2, 3])
    check("independent_case", weights(0) == (9, 3, 3, 1))
    check("correlated_case", weights(2) == (11, 1, 1, 3)
          and probs(2)[3] == Fraction(3, 16)
          and probs(2)[1] + probs(2)[2] == Fraction(2, 16))
    check("anticorrelated_case", weights(-1) == (8, 4, 4, 0)
          and probs(-1)[1] + probs(-1)[2] == Fraction(8, 16))
    check("inadmissible_outside", any(x < 0 for x in weights(4))
          and any(x < 0 for x in weights(-2)))
    check(
        "undercount_sign",
        all((probs(t)[3] > Fraction(1, 16)) == (t > 0) for t in admissible),
    )
    check(
        "budget_bound",
        all(
            weights(t)[3] <= 1 + cap
            for t in admissible
            for cap in range(-1, 5)
            if t <= cap
        ),
    )

    # --- Section 4 mirror: marginal collision, joint refinement ---
    def marginal_report(t):
        return (marginal_x(t), marginal_y(t))

    check("marginal_collision", marginal_report(0) == marginal_report(2))
    check("bothFlip_separates", weights(0)[3] != weights(2)[3])
    observed_reports = sorted({marginal_report(t) for t in admissible})
    target_values = sorted({weights(t)[3] for t in admissible})
    marginal_decoders = [
        dict(zip(observed_reports, outs))
        for outs in itertools.product(target_values, repeat=len(observed_reports))
    ]
    check(
        "no_marginal_decoder_exhaustive",
        all(
            not all(dec[marginal_report(t)] == weights(t)[3] for t in (0, 2))
            for dec in marginal_decoders
        ),
    )
    check(
        "joint_weights_decoder_recovers",
        all((lambda r: r[3])(weights(t)) == weights(t)[3] for t in admissible),
    )

    receipt = {
        "node": "QC-H1-03",
        "evidence_class": "exact-Fraction mirror: exhaustive admissible band and finite boundary controls",
        "checks_run": len(checks),
        "admissible_t": admissible,
        "marginal_flip_probability": str(marginal_x(0)),
        "both_flip_probability_t0": str(probs(0)[3]),
        "both_flip_probability_t2": str(probs(2)[3]),
        "covariance_t2": str(probs(2)[3] - marginal_x(2) * marginal_y(2)),
        "xor_flip_probability_t0": str(probs(0)[1] + probs(0)[2]),
        "xor_flip_probability_t2": str(probs(2)[1] + probs(2)[2]),
        "status": "PASS",
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
