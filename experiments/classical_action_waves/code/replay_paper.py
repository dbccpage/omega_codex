"""Exact polynomial and Gaussian calculations accompanying the classical-action paper."""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


def transport_inverse(rhs, displacement, order):
    """Solve (order + d * partial_d) f = rhs coefficient by coefficient."""
    polynomial = sp.Poly(rhs, displacement)
    return sum(
        coefficient * displacement**degree / (order + degree)
        for (degree,), coefficient in polynomial.terms()
    )


def calculate():
    d, y, x = sp.symbols("d y x", real=True)
    mass, hbar, sigma = sp.symbols("m hbar sigma", positive=True)
    force, spring, cubic, fourth, fifth = sp.symbols("F K B C E", real=True)
    lam = sp.Symbol("lambda", positive=True)
    results = {}

    def record(name, observed, expected):
        observed = sp.factor(observed)
        if sp.simplify(observed - expected) != 0:
            raise ValueError(f"{name}: obtained {observed}, expected {expected}")
        results[name] = str(observed)

    def determinant_term(action_term):
        # x = y + d. Differentiation in the source at fixed x is partial_y - partial_d.
        return sp.diff(action_term, d, 2) - sp.diff(action_term, d, y)

    potential = force*x + spring*x**2/2 + cubic*x**3/6 + fourth*x**4/24 + fifth*x**5/120
    s1 = transport_inverse(-potential.subs(x, y + d), d, 1)
    record("first_transport_equation", s1 + d*sp.diff(s1, d) + potential.subs(x, y + d), 0)
    det1 = determinant_term(s1)
    leading = sp.diff(det1, d, 2).subs(d, 0)/(2*mass)
    record("fourth_derivative_curvature", leading, (fourth + fifth*y)/(40*mass))
    quartic = leading.subs({fourth: 24*lam, fifth: 0}) * hbar**2/(2*mass)
    record("quartic_residual_coefficient", quartic, 3*lam*hbar**2/(10*mass**2))
    sextic_s1 = transport_inverse(-lam*(y + d)**6, d, 1)
    sextic_leading = sp.diff(determinant_term(sextic_s1), d, 2).subs(d, 0)/(2*mass)
    record("sextic_source_dependence", sextic_leading, 9*lam*y**2/mass)

    s1 = s1.subs({fourth: 0, fifth: 0})
    d1 = determinant_term(s1)
    rhs = -sp.diff(s1, d)**2/(2*mass)
    s3 = transport_inverse(rhs, d, 3)
    record("third_transport_equation", 3*s3 + d*sp.diff(s3, d) - rhs, 0)
    d3 = determinant_term(s3)
    record("cubic_leading_curvature", sp.diff(d1, d, 2), 0)
    record("cubic_determinant_slope", sp.diff(d1, d), cubic/12)
    record("cubic_next_determinant_curvature", sp.diff(d3, d, 2), 5*cubic**2/(336*mass))

    # D = m/t + t*D1 + t^3*D3. Expand (sqrt(D))_xx/sqrt(D) through t^4.
    fourth_order = (
        sp.diff(d3, d, 2)/(2*mass)
        - d1*sp.diff(d1, d, 2)/(2*mass**2)
        - sp.diff(d1, d)**2/(4*mass**2)
    )
    record("cubic_fourth_order_curvature", fourth_order, 23*cubic**2/(4032*mass**2))
    record("cubic_fourth_order_residual", fourth_order*hbar**2/(2*mass), 23*cubic**2*hbar**2/(8064*mass**3))
    record("quadratic_first_determinant_slope", sp.diff(d1.subs(cubic, 0), d), 0)
    record("quadratic_third_determinant_slope", sp.diff(d3.subs(cubic, 0), d), 0)

    density = sp.exp(-x**2/(2*sigma**2))/(sp.sqrt(2*sp.pi)*sigma)
    amplitude = sp.sqrt(density)
    curvature = sp.simplify(sp.diff(amplitude, x, 2)/amplitude)
    record("gaussian_origin_residual", (hbar**2*curvature/(2*mass)).subs(x, 0), -hbar**2/(4*mass*sigma**2))
    speed_squared = (hbar/(2*mass))**2*sp.integrate(curvature**2*density, (x, -sp.oo, sp.oo))
    record("gaussian_initial_error_speed_squared", speed_squared, 3*hbar**2/(64*mass**2*sigma**4))
    theta = sp.Symbol("theta", real=True)
    overlap = (1 + sp.I*theta)**(-sp.S.Half)
    distance_squared = 2 - overlap - overlap.subs(theta, -theta)
    record("gaussian_squared_distance_quadratic_term", sp.diff(distance_squared, theta, 2).subs(theta, 0)/2, sp.Rational(3, 4))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-receipt", type=Path)
    mode.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    receipt = {
        "format": "classical-action-wave-analytic-checks-v1",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "quantities": calculate(),
    }
    if args.check_receipt:
        if json.loads(args.check_receipt.read_text(encoding="utf-8")) != receipt:
            parser.exit(1, "Receipt differs from the current checker or its exact results.\n")
    elif args.write_receipt:
        args.write_receipt.write_bytes((json.dumps(receipt, indent=2) + "\n").encode())
    else:
        print(json.dumps(receipt, indent=2))
    print(f"{len(receipt['quantities'])} exact quantities matched.")


if __name__ == "__main__":
    main()
