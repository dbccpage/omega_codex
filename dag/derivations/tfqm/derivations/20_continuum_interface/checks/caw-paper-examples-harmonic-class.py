#!/usr/bin/env python3
"""Independent exact check for CAW-PAPER-EXAMPLES-HARMONIC-CLASS.

AuthorityEffect: None. Imports no repository code; exact SymPy only.

For each example of Lohmiller and Slotine (Proc. R. Soc. A 482: 20250413) built from one action branch,
check the Hamilton-Jacobi equation, the continuity equation for rho = a^2, and the Schrodinger equation for
psi = a exp(i phi / hbar). The free point source (1D), the point hole (3D), a constant amplitude and the
oscillator point source and the free 2D initial-position kernel (a = 1/t) pass all three; a stationary
outgoing radial ansatz in 2D (a = r^(-1/2), phi = p r - p^2 t / 2m) passes the two classical equations and
fails the Schrodinger equation, because r^(-1/2) is not harmonic in two dimensions.
"""
from __future__ import annotations

import sys

import sympy as sp

x, y, z, t = sp.symbols("x y z t", real=True)
h, m, p, w = sp.symbols("hbar m p omega", positive=True)
x0 = sp.symbols("x0", real=True)


def equations(a, phi, V, coords):
    E = sp.exp(sp.I * phi / h)
    lap = lambda f: sum(sp.diff(f, c, 2) for c in coords)
    hj = sp.diff(phi, t) + sum(sp.diff(phi, c) ** 2 for c in coords) / (2 * m) + V
    co = sp.diff(a**2, t) + sum(sp.diff(a**2 * sp.diff(phi, c), c) for c in coords) / m
    sch = (sp.I * h * sp.diff(a * E, t) + h**2 / (2 * m) * lap(a * E) - V * a * E) / E
    return [sp.simplify(sp.expand(e)) == 0 for e in (hj, co, sch)]


def main() -> int:
    r3 = sp.sqrt(x**2 + y**2 + z**2)
    r2 = sp.sqrt(x**2 + y**2)
    phi_ho = m * w / (2 * sp.sin(w * t)) * ((x**2 + x0**2) * sp.cos(w * t) - 2 * x * x0)
    cases = {
        "point_source_1d": (t ** sp.Rational(-1, 2), m * x**2 / (2 * t), 0, (x,), [True, True, True]),
        "point_hole_3d": (1 / r3, p * r3 - p**2 / (2 * m) * t, 0, (x, y, z), [True, True, True]),
        "constant_amplitude": (sp.Integer(1), p * x - p**2 / (2 * m) * t, 0, (x,), [True, True, True]),
        "oscillator_point_source": (sp.sin(w * t) ** sp.Rational(-1, 2), phi_ho, m * w**2 * x**2 / 2, (x,), [True, True, True]),
        "free_kernel_2d": (1 / t, m * (x**2 + y**2) / (2 * t), 0, (x, y), [True, True, True]),
        "stationary_outgoing_radial_2d": (r2 ** sp.Rational(-1, 2), p * r2 - p**2 / (2 * m) * t, 0, (x, y),
                                          [True, True, False]),
    }
    ok = True
    for name, (a, phi, V, coords, expected) in cases.items():
        got = equations(a, phi, V, coords)
        print(f"{name}: HJ={got[0]} continuity={got[1]} Schrodinger={got[2]} expected={expected}")
        ok &= got == expected
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
