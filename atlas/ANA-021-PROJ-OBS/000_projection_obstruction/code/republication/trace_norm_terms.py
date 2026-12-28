"""Estimate right Taylor coefficients directly from the 4-by-4 trace norm."""

from hashlib import sha256
import json
from pathlib import Path

import mpmath as mp


def tensor(left, right):
    return mp.matrix(
        [[left[i // 2, j // 2] * right[i % 2, j % 2] for j in range(4)] for i in range(4)]
    )


def trace_norm(hamiltonian, initial, tau):
    state = mp.expm(-mp.j * tau * hamiltonian) * initial
    amplitude = mp.matrix([[state[2 * i + j] for j in range(2)] for i in range(2)])
    left = amplitude * amplitude.H
    right = amplitude.T * amplitude.conjugate()
    residual = state * state.H - tensor(left, right)
    return mp.fsum(abs(value) for value in mp.eighe(residual, eigvals_only=True))


def sweep(delta_numerator, delta_denominator):
    trials = []
    for step_power, digits in [(8, 80), (12, 80), (16, 100)]:
        with mp.workdps(digits):
            delta = mp.mpf(delta_numerator) / delta_denominator
            drive = (1 + delta) / mp.sqrt(2)
            hamiltonian = mp.matrix([[1, drive, drive, 0], [drive, -1, 0, drive],
                                     [drive, 0, -1, drive], [0, drive, drive, 1]])
            c = mp.cos(mp.pi / 12)
            s = mp.sin(mp.pi / 12)
            initial = mp.matrix([c * c, c * s, c * s, s * s])
            step = mp.mpf(2) ** (-step_power)
            nodes = range(1, 10)
            samples = [trace_norm(hamiltonian, initial, node * step) for node in nodes]
            polynomial = mp.lu_solve(
                mp.matrix([[node ** order for order in range(len(nodes))] for node in nodes]),
                mp.matrix([value / (node * step) for node, value in zip(nodes, samples)]),
            )
            trials.append({
                "step_power": step_power,
                "working_digits": digits,
                "sample_trace_norms": [mp.nstr(value, 48) for value in samples],
                "coefficients_tau_1_to_5": [mp.nstr(polynomial[k] / step**k, 32) for k in range(5)],
            })
    return {"detuning": f"{delta_numerator}/{delta_denominator}", "trials": trials}


def main():
    receipt = {
        "method": "matrix exponentiation, partial traces, Hermitian eigenspectrum, polynomial interpolation of D(tau)/tau",
        "scope": "numerical estimates for positive scaled time in the finite model of section 6.4",
        "nodes": list(range(1, 10)),
        "mpmath": mp.__version__,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "cases": [sweep(n, d) for n, d in [(-1, 1), (-1, 16), (0, 1), (1, 16)]],
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
