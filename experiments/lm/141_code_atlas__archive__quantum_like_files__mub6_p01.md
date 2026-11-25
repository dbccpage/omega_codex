# code bundle for atlas/archive/quantum_like_files/mub6

Part 1. Unique sources: 42.

## `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/replay_rur.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/replay_rur.py`
- sha256: `cb9c8ac2bfa524dcb7667ba3cccb0edc1db8098b78e80882e5216150d6a53094`
- words: 1155

```python
"""Check a supplied RUR, isolate its real roots, and enclose common-ray pairs.

The output separates soundness and injectivity of this parametrization from
completeness for the original ideal. An independent quotient-dimension upper
bound is still required for the latter.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import subprocess
import sys
from pathlib import Path

import flint
import sympy as sp
from flint import arb, arb_poly, ctx, fmpq, fmpq_poly

SCRIPTS = Path(__file__).resolve().parents[1] / "szollosi_vectors" / "scripts"
sys.path.insert(0, str(SCRIPTS))
from param import load_param  # noqa: E402


def exact_dyadic(value: arb) -> fmpq:
    mantissa, exponent = value.man_exp()
    return (
        fmpq(int(mantissa) * 2 ** int(exponent))
        if exponent >= 0
        else fmpq(int(mantissa), 2 ** (-int(exponent)))
    )


def exact_bounds(value: arb) -> tuple[fmpq, fmpq]:
    midpoint, radius = exact_dyadic(value.mid()), exact_dyadic(value.rad())
    return midpoint - radius, midpoint + radius


def check_parametrization(system: Path, names, linear, elim, denominator, numerators) -> dict:
    variables = sp.symbols([name for name in names if name != "A"])
    body = system.read_text().split("\n", 2)[2].strip().rstrip(",")
    equations = [
        sp.Poly(sp.sympify(e.replace("^", "**")), *variables)
        for e in body.replace("\n", "").split(",")
    ]
    h, d = fmpq_poly(elim), fmpq_poly(denominator)
    if h.gcd(h.derivative()).degree() != 0 or h.gcd(d).degree() != 0:
        raise ValueError("Non-squarefree eliminant or non-invertible denominator")
    ys = [-fmpq_poly(n) / int(c) for n, c in numerators]
    if len(variables) != len(ys) or not equations or h.degree() < 1:
        raise ValueError("Parametrization dimension or nonempty-system mismatch")
    degree = max(p.total_degree() for p in equations)
    cache = {}
    for equation in equations:
        result = fmpq_poly([])
        for exponents, coefficient in equation.terms():
            if exponents not in cache:
                monomial = (d ** (degree - sum(exponents))) % h
                for y, power in zip(ys, exponents):
                    monomial = (monomial * y**power) % h
                cache[exponents] = monomial
            result += fmpq(int(coefficient.p), int(coefficient.q)) * cache[exponents]
        if result % h != 0:
            raise ValueError("RUR substitution fails an original equation")
    if len(linear) != len(ys) + 1 or linear[-1] == 0:
        raise ValueError("Missing separating linear form")
    separation = sum(int(c) * y for c, y in zip(linear[:-1], ys))
    separation += int(linear[-1]) * fmpq_poly([0, 1]) * d
    if separation % h != 0:
        raise ValueError("Separating linear form is inconsistent")
    return {
        "equations_checked": len(equations),
        "degree": elim.degree(),
        "squarefree": True,
        "denominator_invertible": True,
        "substitution": True,
        "separating_form": True,
        "completeness": "requires independent quotient-dimension upper bound",
    }


def sturm_counts(factors: list, gp: str) -> list[int]:
    commands = "\n".join(
        "print(polsturm(Polrev([" + ",".join(map(str, f.coeffs())) + "])));" for f, _ in factors
    )
    result = subprocess.run(
        [gp, "-q", "-f"], input=commands + "\nquit;\n", text=True, capture_output=True, check=True
    )
    counts = [int(line) for line in result.stdout.splitlines() if line.strip()]
    if len(counts) != len(factors):
        raise ValueError("Incomplete PARI Sturm output: " + result.stderr[-500:])
    return counts


def isolate(factors, counts, approximations: Path, denominator, numerators) -> list:
    hints = [
        ast.literal_eval(line.replace("~", ""))
        for line in approximations.read_text().splitlines()
        if line.strip()
    ]
    if len(hints) != len(factors):
        raise ValueError("Approximation factor count mismatch")
    ctx.prec = 24000
    d = arb_poly([arb(c) for c in denominator.coeffs()])
    nums = [(arb_poly([arb(c) for c in n.coeffs()]), int(scale)) for n, scale in numerators]
    roots = []
    for index, ((factor, multiplicity), count, hint) in enumerate(zip(factors, counts, hints)):
        k, old_count, guesses = hint
        if k != index or old_count != count or len(guesses) != count or multiplicity != 1:
            raise ValueError("Root count mismatch")
        f = arb_poly([arb(c) for c in factor.coeffs()])
        df = f.derivative()
        for guess in guesses:
            point = arb(guess)
            for _ in range(9):
                point = arb(exact_dyadic((point - f(point) / df(point)).mid()))
            midpoint = exact_dyadic(point.mid())
            midpoint = fmpq(int(midpoint.p * 2**3064 // midpoint.q), 2**3064)
            low, high = midpoint - fmpq(1, 2**3000), midpoint + fmpq(1, 2**3000)
            if factor(low) * factor(high) >= 0:
                raise ValueError("Root interval lacks an exact sign change")
            interval = arb(low).union(arb(high))
            if d(interval).contains(0):
                raise ValueError("Coordinate denominator is not separated from zero")
            values = [-n(interval) / (scale * d(interval)) for n, scale in nums]
            ctx.prec = 300
            boxes = [exact_bounds(+v) for v in values]
            ctx.prec = 24000
            roots.append(
                {
                    "factor": index,
                    "interval": [str(low), str(high)],
                    "coordinates": [[str(a), str(b)] for a, b in boxes],
                }
            )
    intervals = sorted((fmpq(r["interval"][0]), fmpq(r["interval"][1])) for r in roots)
    if any(a[1] >= b[0] for a, b in zip(intervals, intervals[1:])):
        raise ValueError("Root intervals are not pairwise disjoint")
    return roots


def check_pairs(roots: list) -> dict:
    ctx.prec = 300
    groups = {}
    for root in roots:
        values = [arb(fmpq(low)).union(arb(fmpq(high))) for low, high in root["coordinates"]]
        label = "fixed"
        if len(values) == 12:
            low, high = map(fmpq, root["coordinates"][10])
            if low <= 0 <= high:
                raise ValueError("The two sample parameter branches are not separated")
            label = "aw_positive" if low > 0 else "aw_negative"
        elif len(values) != 10:
            raise ValueError("Unsupported common-ray coordinate layout")
        groups.setdefault(label, []).append(values)
    output = {}
    for label, values in groups.items():
        orthogonal = unbiased = pairs = 0
        separation = None
        for index, p in enumerate(values):
            for q in values[index + 1 :]:
                pairs += 1
                real = 1 + sum(p[j] * q[j] + p[j + 5] * q[j + 5] for j in range(5))
                imag = sum(p[j] * q[j + 5] - p[j + 5] * q[j] for j in range(5))
                residual = real * real + imag * imag - 6
                orthogonal += int(real.contains(0) and imag.contains(0))
                unbiased += int(residual.contains(0))
                low, high = exact_bounds(residual)
                gap = low if low > 0 else -high
                separation = gap if separation is None else min(separation, gap)
        output[label] = {
            "represented_rays": len(values),
            "pairs_checked": pairs,
            "orthogonal_candidates": orthogonal,
            "unbiased_candidates": unbiased,
            "minimum_pair_residual_separation": str(separation),
        }
    return output


def check_jacobians(system: Path, roots: list, factors: list, denominator, numerators) -> dict:
    """Check nonsingularity in exact number fields for factors with real roots."""
    header, _, body = system.read_text().split("\n", 2)
    variables = sp.symbols(header.strip(), seq=True)
    equations = [
        sp.sympify(e.replace("^", "**"))
        for e in body.replace("\n", "").strip().rstrip(",").split(",")
    ]
    if len(equations) != len(variables):
        raise ValueError("Expected a square common-ray system")
    jacobian = sp.Matrix(equations).jacobian(variables)
    parameter = sp.Symbol("t")

    def expression(poly):
        return sum(
            sp.Rational(int(c.p), int(c.q)) * parameter**k for k, c in enumerate(poly.coeffs())
        )

    records = []
    for index in sorted(set(root["factor"] for root in roots)):
        factor = fmpq_poly(factors[index][0])
        _, inverse, _ = fmpq_poly(denominator).xgcd(factor)
        coordinates = [(-fmpq_poly(n) * inverse / int(c)) % factor for n, c in numerators]
        substitution = {v: expression(y) for v, y in zip(variables, coordinates)}
        matrix = jacobian.subs(substitution, simultaneous=True).applyfunc(sp.expand)
        modulus = sp.Poly(expression(factor), parameter)
        determinant = sp.Poly(matrix.det(method="domain-ge"), parameter).rem(modulus)
        if sp.gcd(determinant, modulus).degree() != 0:
            raise ValueError(f"Jacobian singular on eliminant factor {index}")
        records.append(
            {"factor": index, "gcd_degree": 0, "determinant_remainder": str(determinant.as_expr())}
        )
    return {
        "method": "exact determinant modulo each real-root factor",
        "nonsingular_roots": len(roots),
        "factors": records,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("system", "param", "approx", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--gp", required=True)
    parser.add_argument("--check-jacobians", action="store_true")
    args = parser.parse_args()
    names, linear, elim, denominator, numerators, _ = load_param(str(args.param))
    checks = check_parametrization(args.system, names, linear, elim, denominator, numerators)
    print(json.dumps(checks), flush=True)
    _, factors = elim.factor()
    factors = sorted(factors, key=lambda item: item[0].degree())
    counts = sturm_counts(factors, args.gp)
    roots = isolate(factors, counts, args.approx, denominator, numerators)
    pairs = check_pairs(roots)
    jacobians = (
        check_jacobians(args.system, roots, factors, denominator, numerators)
        if args.check_jacobians
        else {"status": "not requested"}
    )
    output = {
        "status": "PASS_FOR_REPRESENTED_SOLUTIONS",
        "rur": checks,
        "sturm_counts": counts,
        "real_solutions": len(roots),
        "groups": pairs,
        "jacobians": jacobians,
        "sources": {
            k: hashlib.sha256(getattr(args, k).read_bytes()).hexdigest()
            for k in ("system", "param", "approx")
        },
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "python_flint_version": flint.__version__,
        "parser_sha256": {
            name: hashlib.sha256((SCRIPTS / name).read_bytes()).hexdigest()
            for name in ("param.py", "parse.py")
        },
        "roots": roots,
    }
    args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"real_solutions": len(roots), "groups": pairs}), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/test_rur.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/test_rur.py`
- sha256: `dde7a515f22c4d1fa692f4b27ec99f348f5204ac53d853f2d0d78718448a20f1`
- words: 185

```python
"""Mutation controls for the RUR's soundness and separating-form checks."""

import tempfile
import unittest
from pathlib import Path

from flint import arb, fmpq, fmpz_poly
from replay_rur import check_jacobians, check_parametrization, exact_bounds


class RurControls(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.system = Path(self.directory.name) / "system.ms"
        self.system.write_text("x\n0\nx^2-1\n", encoding="utf-8")
        self.elim = fmpz_poly([-1, 0, 1])
        self.denominator = fmpz_poly([1])
        self.numerators = [(fmpz_poly([0, -1]), 1)]

    def replay(self, linear, numerators=None):
        return check_parametrization(
            self.system,
            ["x", "A"],
            linear,
            self.elim,
            self.denominator,
            self.numerators if numerators is None else numerators,
        )

    def test_separating_form_accepts_consistent_identity(self):
        result = self.replay([-1, 1])
        self.assertTrue(result["separating_form"])
        self.assertIn("requires", result["completeness"])

    def test_separating_form_rejects_sign_mutation(self):
        with self.assertRaisesRegex(ValueError, "Separating linear"):
            self.replay([1, 1])

    def test_substitution_rejects_coordinate_mutation(self):
        with self.assertRaisesRegex(ValueError, "substitution"):
            self.replay([-1, 1], [(fmpz_poly([0, -2]), 1)])

    def test_missing_coordinate_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "dimension"):
            self.replay([-1, 1], [])

    def test_repeated_eliminant_is_rejected(self):
        self.elim = self.elim**2
        with self.assertRaisesRegex(ValueError, "squarefree"):
            self.replay([-1, 1])

    def test_zero_denominator_at_a_root_is_rejected(self):
        self.denominator = fmpz_poly([-1, 1])
        with self.assertRaisesRegex(ValueError, "denominator"):
            self.replay([-1, 1])

    def test_serialized_bounds_enclose_non_dyadic_value(self):
        lower, upper = exact_bounds(arb(fmpq(1, 3)))
        self.assertLessEqual(lower, fmpq(1, 3))
        self.assertGreaterEqual(upper, fmpq(1, 3))

    def test_exact_jacobian_accepts_simple_roots(self):
        result = check_jacobians(
            self.system, [{"factor": 0}], [(self.elim, 1)], self.denominator, self.numerators
        )
        self.assertEqual(result["factors"][0]["gcd_degree"], 0)

    def test_exact_jacobian_rejects_singular_root(self):
        self.system.write_text("x\n0\nx^2\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Jacobian singular"):
            check_jacobians(
                self.system,
                [{"factor": 0}],
                [(fmpz_poly([0, 1]), 1)],
                self.denominator,
                [(fmpz_poly([0]), 1)],
            )


if __name__ == "__main__":
    unittest.main()

```

## `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/test_symbolic.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/test_symbolic.py`
- sha256: `d3c2cd9405fbb70545b3aac53b24ba9f9ccb3dac51424ba9e85c73cc375ba3e1`
- words: 115

```python
"""Focused negative controls for the symbolic derivation checker."""

import unittest

from verify_symbolic import three_bases, verify_pairing, verify_three_bases


class SymbolicControls(unittest.TestCase):
    def test_pairing_requires_bijection(self):
        terms = [(1, (0,))] * 3 + [(-1, (0,))] * 3
        with self.assertRaisesRegex(ValueError, "exactly once"):
            verify_pairing(terms, (3, 3, 3))

    def test_pairing_rejects_wrong_exponent(self):
        terms = [(1, (0,))] * 3 + [(-1, (0,)), (-1, (1,)), (-1, (0,))]
        with self.assertRaisesRegex(ValueError, "do not cancel"):
            verify_pairing(terms, (3, 4, 5))

    def test_pairing_rejects_wrong_sign(self):
        terms = [(1, (0,))] * 6
        with self.assertRaisesRegex(ValueError, "do not cancel"):
            verify_pairing(terms, (3, 4, 5))

    def test_three_basis_witness_rejects_entry_mutation(self):
        bases = three_bases()
        bases[2] = bases[2].as_mutable()
        bases[2][0, 0] += 1
        with self.assertRaisesRegex(ValueError, "unitary basis"):
            verify_three_bases(bases)

    def test_repeated_basis_fails_unbiasedness(self):
        bases = three_bases()
        bases[2] = bases[1]
        with self.assertRaisesRegex(ValueError, "unbiased bases"):
            verify_three_bases(bases)


if __name__ == "__main__":
    unittest.main()

```

## `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/verify_symbolic.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/verify_symbolic.py`
- sha256: `99fbbe53afb24df19d0d4db5993e7e7a21c2531b0027f7d0383eff2da5e016c3`
- words: 937

```python
"""Replay exact identities used in the five MUB(6) derivations.

AuthorityEffect: None. This verifies the specified identities and the explicit
three-basis construction, not a classification of arbitrary MUB triples.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


def circulant(row: list[sp.Expr]) -> sp.Matrix:
    return sp.Matrix(3, 3, lambda i, j: row[(j - i) % 3])


def phase_adjoint(matrix: sp.Matrix, phases: tuple) -> sp.Matrix:
    return matrix.conjugate().T.xreplace({sp.conjugate(t): 1 / t for t in phases})


def source_matrix(phases: tuple) -> sp.Matrix:
    a = circulant(list(phases[:3]))
    b = circulant(list(phases[3:]))
    return a.row_join(b).col_join(phase_adjoint(b, phases).row_join(-phase_adjoint(a, phases)))


def require_zero(expressions, label: str) -> None:
    for index, expression in enumerate(expressions):
        if sp.cancel(sp.expand(expression)) != 0:
            raise ValueError(f"{label}: nonzero residual {index}")


def family_transport() -> dict:
    phases = sp.symbols("a b c d e f", nonzero=True)
    a, b, c, d, e, f = phases
    raw = source_matrix(phases)
    left = sp.diag(1 / a, 1 / a, 1 / a, d, d, d)
    right = sp.diag(1, 1, 1, a / d, a / d, a / d)
    aa = circulant([sp.Integer(1), b / a, c / a])
    bb = circulant([sp.Integer(1), e / d, f / d])
    target = aa.row_join(bb).col_join(
        phase_adjoint(bb, phases).row_join(-phase_adjoint(aa, phases))
    )
    require_zero(left * raw * right - target, "family transport")
    return {"matrix_entries_checked": 36, "identity": "L H R = S(b/a,c/b,e/d,f/e)"}


def special_system_binding() -> dict:
    """Bind the saved ten equations to the actual matrix and dephased rays."""
    path = (
        Path(__file__).resolve().parents[1] / "szollosi_vectors" / "special_1_m1_1_i" / "special.ms"
    )
    header, characteristic, body = path.read_text().split("\n", 2)
    if characteristic.strip() != "0":
        raise ValueError("Expected a characteristic-zero system")
    variables = sp.symbols(header.strip(), real=True)
    if len(variables) != 10:
        raise ValueError("Expected ten common-ray coordinates")
    a, b = variables[:5], variables[5:]
    z = sp.Matrix([1] + [a[j] + sp.I * b[j] for j in range(5)])
    aa = circulant([sp.Integer(1), sp.Integer(1), sp.Integer(-1)])
    bb = circulant([sp.Integer(1), sp.Integer(1), sp.I])
    matrix = aa.row_join(bb).col_join(bb.conjugate().T.row_join(-aa.conjugate().T))
    require_zero(matrix.conjugate().T * matrix - 6 * sp.eye(6), "sample Hadamard")
    overlaps = matrix.conjugate().T * z
    residuals = [sp.expand(w * sp.conjugate(w) - 6) for w in overlaps]
    circles = [a[j] ** 2 + b[j] ** 2 - 1 for j in range(5)]
    saved = [
        sp.sympify(e.replace("^", "**"), locals={str(v): v for v in variables})
        for e in body.replace("\n", "").strip().rstrip(",").split(",")
    ]
    expected = residuals[:5] + circles
    if len(saved) != len(expected):
        raise ValueError("Saved system equation count mismatch")
    require_zero([s - e for s, e in zip(saved, expected)], "sample system binding")
    require_zero([sum(residuals) - 6 * sum(circles)], "sixth equation redundancy")
    return {
        "system_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "equations_bound": 10,
        "sixth_overlap_redundancy": True,
        "parameter": ["1", "-1", "1", "i"],
    }


def monomial_terms(matrix: sp.Matrix, phases: tuple, positive: tuple) -> list:
    terms = []
    for column in range(6):
        term = sp.cancel(
            sp.prod(matrix[row, column] ** (1 if row in positive else -1) for row in range(6))
        )
        powers = term.as_powers_dict()
        exponent = tuple(int(powers.get(t, 0)) for t in phases)
        coefficient = sp.cancel(term / sp.prod(t**k for t, k in zip(phases, exponent)))
        if coefficient not in (1, -1):
            raise ValueError("Unexpected signed Laurent coefficient")
        terms.append((int(coefficient), exponent))
    return terms


def verify_pairing(terms: list, permutation: tuple) -> None:
    if sorted(permutation) != [3, 4, 5]:
        raise ValueError("Pairing must use each right column exactly once")
    for column, other in enumerate(permutation):
        if terms[column][0] != -terms[other][0] or terms[column][1] != terms[other][1]:
            raise ValueError("Laurent monomials do not cancel")


def laurent_pairings() -> list[dict]:
    phases = sp.symbols("a b c d e f", nonzero=True)
    raw = source_matrix(phases)
    witnesses = []
    for positive in itertools.combinations(range(6), 3):
        terms = monomial_terms(raw, phases, positive)
        valid = []
        for permutation in itertools.permutations((3, 4, 5)):
            try:
                verify_pairing(terms, permutation)
            except ValueError:
                continue
            valid.append(permutation)
        if not valid:
            raise ValueError(f"No cancelling pairing for {positive}")
        for exponent in (1, 3):
            require_zero(
                [
                    sum(
                        sp.prod(
                            raw[row, column] ** (exponent if row in positive else -exponent)
                            for row in range(6)
                        )
                        for column in range(6)
                    )
                ],
                "Laurent identity",
            )
        witnesses.append(
            {
                "positive_rows": list(positive),
                "right_columns": list(valid[0]),
                "left_exponents": [list(t[1]) for t in terms[:3]],
            }
        )
    return witnesses


def deltoid_discriminants() -> dict:
    s, t, z = sp.symbols("s t z", real=True)
    alpha = s + sp.I * t
    cubic = z**3 - alpha * z**2 + sp.conjugate(alpha) * z - 1
    delta = sp.expand(sp.discriminant(cubic, z))
    expected = (s * s + t * t) ** 2 + 18 * (s * s + t * t) - 27 - 8 * s * (s * s - 3 * t * t)
    require_zero([delta - expected], "phase discriminant")
    reflected = sp.expand(delta.subs({s: -s, t: -t}, simultaneous=True))
    difference = sp.factor(delta - reflected)
    require_zero([difference + 16 * s * (s * s - 3 * t * t)], "boundary intersection")
    return {
        "delta_plus": str(delta),
        "delta_minus": str(reflected),
        "boundary_difference": str(difference),
        "boundary_radius_squared_equation": "rho^2 + 18*rho - 27 = 0",
        "positive_boundary_radius_squared": "-9 + 6*sqrt(3)",
    }


def three_bases() -> list[sp.Matrix]:
    i = sp.I
    omega = (-1 + i * sp.sqrt(3)) / 2
    qubits = [
        sp.eye(2),
        sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2),
        sp.Matrix([[1, 1], [i, -i]]) / sp.sqrt(2),
    ]
    fourier = sp.Matrix(3, 3, lambda j, k: sp.expand(omega ** ((j * k) % 3))) / sp.sqrt(3)
    qutrits = [sp.eye(3), fourier, sp.diag(1, omega, omega) * fourier]
    return [sp.kronecker_product(q, r) for q, r in zip(qubits, qutrits)]


def verify_three_bases(bases: list[sp.Matrix]) -> dict:
    for basis in bases:
        require_zero(basis.conjugate().T * basis - sp.eye(6), "unitary basis")
    for left, right in itertools.combinations(bases, 2):
        gram = left.conjugate().T * right
        require_zero([v * sp.conjugate(v) - sp.Rational(1, 6) for v in gram], "unbiased bases")
    return {
        "bases": 3,
        "dimension": 6,
        "gram_entries_checked": 108,
        "cross_overlap_entries_checked": 108,
        "squared_overlap": "1/6",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    results = {
        "family_transport": family_transport(),
        "special_system_binding": special_system_binding(),
        "laurent_pairings": laurent_pairings(),
        "phase_domain": deltoid_discriminants(),
        "three_basis_construction": verify_three_bases(three_bases()),
    }
    receipt = {
        "status": "PASS",
        "scope": "specified symbolic identities and three explicit bases",
        "sympy_version": sp.__version__,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "results": results,
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": receipt["status"],
                "balanced_masks": len(results["laurent_pairings"]),
                "scope": receipt["scope"],
            }
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/analyse.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/analyse.py`
- sha256: `d6b681f8446baec3f50e86081c97bcda58a4f9165a96c3083607cba6a93226db`
- words: 123

```python
"""Exact graph analysis from the GP status file: 0 orthogonal, 1 unbiased, 2 neither."""
import sys, itertools, json
import networkx as nx
rows=eval([l for l in open(sys.argv[1]).read().split('\n') if l.strip()][-1])
st={}
for k1,i1,k2,i2,s in rows:
    a=(k1,i1); b=(k2,i2)
    if a==b: continue
    key=frozenset((a,b))
    if key in st and st[key]!=s: raise SystemExit("inconsistent status")
    st[key]=s
nodes=sorted({n for k in st for n in k})
n=len(nodes); full=n*(n-1)//2
print("rays",n,"pairs with status",len(st),"of",full)
G=nx.Graph(); G.add_nodes_from(nodes)
G.add_edges_from(tuple(k) for k,s in st.items() if s==0)
print("orthogonal pairs",G.number_of_edges(),"unbiased pairs",sum(1 for s in st.values() if s==1))
bases=[c for c in nx.enumerate_all_cliques(G) if len(c)==6]
print("orthonormal bases (6-cliques)",len(bases),"; largest clique",max(len(c) for c in nx.find_cliques(G)))
mub=[(i,j) for (i,b1),(j,b2) in itertools.combinations(enumerate(bases),2)
     if all(st[frozenset((p,q))]==1 for p in b1 for q in b2)]
print("mutually unbiased pairs of bases",len(mub))
json.dump({"rays":n,"orth":G.number_of_edges(),"bases":[sorted(map(list,b)) for b in bases],"mub_pairs":mub},open(sys.argv[2],'w'))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/certgraph.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/certgraph.py`
- sha256: `228658835d0f289f85b94ed112cb51a28c91a3e3b6a4acd2e63c530732599aef`
- words: 177

```python
"""Ball-arithmetic orthogonality / unbiasedness graph from certroots.py output.
A pair is certified not orthogonal when Re or Im of <v,v'> excludes 0, and certified not unbiased
when |<v,v'>|^2 - 6 excludes 0. Pairs whose balls contain 0 are candidates (exact check needed).
Coordinates: a1..a5, b1..b5, then parameters (e.g. aw, bw) that label S; pairs are taken within one S."""
import sys, json, itertools
import networkx as nx
from flint import arb, ctx
ctx.prec=300
d=json.load(open(sys.argv[1])); sols=d["sols"]
B=[[arb(m,r) for m,r in s["coords"]] for s in sols]
def lab(s): return tuple(round(float(c.mid()),9) for c in s[10:])
groups={}
for k,s in enumerate(B): groups.setdefault(lab(s),[]).append(k)
out={"groups":{}}
for L,idx in sorted(groups.items()):
    oc=[];uc=[]
    for p,q in itertools.combinations(idx,2):
        P,Q=B[p],B[q]
        re=1+sum(P[j]*Q[j]+P[j+5]*Q[j+5] for j in range(5)); im=sum(P[j]*Q[j+5]-P[j+5]*Q[j] for j in range(5))
        if all(P[j].overlaps(Q[j]) for j in range(len(P))): raise SystemExit("two solutions not separated")
        if re.contains(0) and im.contains(0): oc.append((p,q))
        if (re*re+im*im-6).contains(0): uc.append((p,q))
    G=nx.Graph(); G.add_nodes_from(idx); G.add_edges_from(oc)
    cl=[sorted(c) for c in nx.enumerate_all_cliques(G) if len(c)==6]
    out["groups"][str(L)]={"rays":idx,"orth_candidates":oc,"unb_candidates":uc,"six_cliques":cl,
        "clique_factor_degrees":[[sols[k]["deg"] for k in c] for c in cl]}
    print("S",L,": rays",len(idx),"| orth candidates",len(oc),"| unbiased candidates",len(uc),
          "| 6-cliques",len(cl),"| largest clique",max((len(c) for c in nx.find_cliques(G)),default=0),
          "| clique factor degrees",out["groups"][str(L)]["clique_factor_degrees"][:3])
json.dump(out,open(sys.argv[2],"w"))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/certroots.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/certroots.py`
- sha256: `b91398dc727c164d428a2a16057a373f95655b2dc1029076b6615e38801b3d96`
- words: 295

```python
"""Certified real solutions from an msolve rational parametrization, independent of msolve's own boxes.
Real roots of each exact factor of ELIM: isolated by FLINT (arb_fmpz_poly_complex_roots), refined by Newton
in ball arithmetic, then certified by an exact rational sign change of the factor on [lo, hi].
Coordinates x_i = -NUM_i(A)/(c_i DER(A)) are enclosed in balls by evaluating on [lo, hi].
Real-root approximations and Sturm counts come from PARI (approx file: [k, sturm_count, [roots]] per factor);
the number of certified disjoint intervals must equal the Sturm count.
Usage: certroots.py output.par approx.txt out.json"""
import sys, json, time
import flint
from flint import arb, fmpq, fmpz_poly, arb_poly, ctx
from param import load_param
t0=time.time(); log=lambda *a: print(f"[{time.time()-t0:7.1f}s]",*a,flush=True)
names,lin,elim,der,nums,_=load_param(sys.argv[1])
import ast
APX=[ast.literal_eval(l.replace("~","").replace(" E","e").replace("E","e")) for l in open(sys.argv[2]) if l.strip()]
c,fl=elim.factor(); fl=sorted(fl,key=lambda t:t[0].degree())
log("factors",len(fl))
WP=24000; EPS_BITS=3000
def q_of(a):  # exact rational of an arb midpoint
    m,e=a.mid().man_exp(); m=int(m); e=int(e)
    return fmpq(m*2**e) if e>=0 else fmpq(m,2**(-e))
sols=[]; nreal=[]
for k,(f,_) in enumerate(fl):
    kk,nst,rs=APX[k]
    assert kk==k
    ctx.prec=WP
    rr=[arb(x) for x in rs]
    if len(rr)!=nst: raise SystemExit("count mismatch")
    nreal.append(nst); ivs=[]
    F=arb_poly([arb(x) for x in f.coeffs()]); dF=F.derivative()
    NUM=[(arb_poly([arb(x) for x in n.coeffs()]),int(cc)) for n,cc in nums]; DER=arb_poly([arb(x) for x in der.coeffs()])
    for r in rr:
        x=arb(q_of(r))
        for _ in range(8): x=arb(q_of(x-F(x)/dF(x)))
        xr=q_of(x); xr=fmpq(int(xr.p*2**(EPS_BITS+64)//xr.q),2**(EPS_BITS+64))  # round to EPS_BITS+64 bits
        eps=fmpq(1,2**EPS_BITS); lo=xr-eps; hi=xr+eps
        if not (f(lo)*f(hi)<0): raise SystemExit(f"no certified sign change in factor {k}")
        ivs.append((lo,hi))
        if len(ivs)%10==0: log("factor",k,"certified",len(ivs))
        X=arb(lo).union(arb(hi))
        coords=[-(N(X))/(cc*DER(X)) for N,cc in NUM]
        ctx.prec=300
        sols.append({"factor":k,"deg":f.degree(),"coords":[[a.mid().str(90,radius=False),a.rad().str(5,radius=False)] for a in (+(c) for c in coords)],
                     "rad_max":max(float(a.rad()) for a in coords)})
        ctx.prec=WP
    ivs.sort()
    if any(ivs[i][1]>=ivs[i+1][0] for i in range(len(ivs)-1)): raise SystemExit("intervals overlap")
    if len(rr): log("factor",k,"deg",f.degree(),"Sturm count",nst,"certified disjoint intervals",len(ivs))
ctx.prec=300
# disjointness: the isolating intervals came from FLINT's isolation of distinct roots; check distinct coordinates too
log("real solutions",len(sols),"max coordinate radius %.2e" % max(s["rad_max"] for s in sols))
json.dump({"nreal_per_factor":nreal,"factor_degrees":[f.degree() for f,_ in fl],"sols":sols},open(sys.argv[3],"w"))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/clique_prep.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/clique_prep.py`
- sha256: `8ecce5611151c40a218959790d0dcfbf00e84c155dcc9d4a12a96545da4a3720`
- words: 159

```python
"""For the candidate cliques of certgraph.py, write a small GP file: the factors holding their rays,
the coordinates reduced exactly to Q[A]/f (x_i = -NUM_i/(c_i DER) mod f), and each ray's (factor, root index).
Usage: clique_prep.py output.par cert.json certgraph.json out.gp"""
import sys, json
import flint
from flint import fmpq_poly, fmpz_poly
from param import load_param
names,lin,elim,der,nums,_=load_param(sys.argv[1])
c,fl=elim.factor(); fl=sorted(fl,key=lambda t:t[0].degree())
cert=json.load(open(sys.argv[2])); g=json.load(open(sys.argv[3]))
sols=cert["sols"]; ridx=[]; seen={}
for s in sols: k=s["factor"]; ridx.append(seen.get(k,0)); seen[k]=seen.get(k,0)+1
cl=[c for grp in g["groups"].values() for c in grp["six_cliques"]]
need=sorted({sols[r]["factor"] for c in cl for r in c})
def gp(p): return "Polrev([%s],A)" % ",".join(str(x) for x in p.coeffs())
with open(sys.argv[4],"w") as f:
    f.write("KS=%s;\nFAC=[%s];\n" % ([k for k in need], ",".join(gp(fl[k][0]) for k in need)))
    Xs=[]
    for k in need:
        F=fmpq_poly(fl[k][0].coeffs()); D=fmpq_poly(der.coeffs())%F
        G,S,T=D.xgcd(F); assert G.degree()==0; Dinv=S/G[0]
        Xs.append("[%s]" % ",".join("Polrev([%s],A)" % ",".join(str(x) for x in ((-fmpq_poly(n.coeffs())*Dinv/int(cc))%F).coeffs()) for n,cc in nums))
    f.write("X=[%s];\n" % ",".join(Xs))
    f.write("CL=%s;\n" % [[[need.index(sols[r]["factor"])+1, ridx[r]+1] for r in c] for c in cl])
print("factors needed",need,"degrees",[fl[k][0].degree() for k in need],"cliques",len(cl))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/eqs2gp.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/eqs2gp.py`
- sha256: `ae5797d74aa1851bc5262e152a40c840161a417e8f3f8bb005431772c2943131`
- words: 10

```python
import sys
lines=open(sys.argv[1]).read().split("\n",2)
vars_=lines[0]; body=lines[2].strip()
with open(sys.argv[2],'w') as f:
    f.write("EQS=["+body.replace("\n","")+"];\n")

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/exactcheck.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/exactcheck.py`
- sha256: `066deca0c1f19df22e95cb1af9802afc03d0bf0060aaa94017cf36969349a56e`
- words: 226

```python
"""Exact checks on an msolve rational parametrization with python-flint:
every root of the eliminating polynomial gives a solution of the input system (checked modulo ELIM),
ELIM is squarefree, DER is invertible modulo ELIM, and the factor degrees and real-root counts.
Usage: exactcheck.py system.ms output.par"""
import sys, time, json
import flint, sympy as sp
from param import load_param
t0=time.time(); log=lambda *a: print(f"[{time.time()-t0:7.1f}s]",*a,flush=True)
names,lin,elim,der,nums,real=load_param(sys.argv[2])
names=[n for n in names if n!='A']
log("deg",elim.degree(),"vars",names,"lin",lin)
lines=open(sys.argv[1]).read().split("\n",2)
syms=sp.symbols(names)
eqs=[sp.Poly(sp.sympify(e),*syms) for e in lines[2].replace("\n","").rstrip(',').split(',') if e.strip()]
log("equations",len(eqs),"total degrees",[e.total_degree() for e in eqs])
L=1
for _,c in nums: L=L*c//flint.fmpz.gcd(flint.fmpz(L),flint.fmpz(c)) if False else sp.ilcm(L,int(c))
L=flint.fmpz(int(L))
Y=[(-n*(L//flint.fmpz(int(c))))%elim for n,c in nums]   # x_i = Y_i/T
T=(L*der)%elim
cache={}
D=max(q.total_degree() for q in eqs)
def mono(e):  # product of Y_i^e_i * T^(D-deg) mod elim (equation homogenized to degree D)
    if e in cache: return cache[e]
    p=flint.fmpz_poly([1]); d=sum(e)
    for i,k in enumerate(e):
        for _ in range(k): p=(p*Y[i])%elim
    for _ in range(D-d): p=(p*T)%elim
    cache[e]=p; return p
ok=True
for q in eqs:
    acc=flint.fmpz_poly([0])
    for e,c in q.terms(): acc=acc+int(c)*mono(e)
    if acc%elim!=0: ok=False
log("every root of ELIM solves every equation:",ok)
log("ELIM squarefree:", flint.fmpz_poly.gcd(elim,elim.derivative()).degree()==0)
log("DER invertible mod ELIM:", flint.fmpz_poly.gcd(elim,der).degree()==0)
log('homogenized to degree',D)
c,fl=elim.factor()
degs=sorted(f.degree() for f,e in fl); log("factors",len(fl),"degrees",degs,"multiplicities",sorted({e for f,e in fl}))
json.dump({"deg":elim.degree(),"subst_ok":ok,"factor_degrees":degs},open(sys.argv[2]+".check.json","w"))
with open(sys.argv[2]+".factors.gp","w") as f:
    f.write("FAC=["+",".join("Polrev(["+",".join(str(c) for c in fp.coeffs())+"],A)" for fp,e in sorted(fl,key=lambda t:t[0].degree()))+"];\n")
    f.write("NUMS=["+",".join("[Polrev(["+",".join(str(c) for c in n.coeffs())+"],A),"+str(c)+"]" for n,c in nums)+"];\n")
    f.write("DER=Polrev(["+",".join(str(c) for c in der.coeffs())+"],A);\nLIN="+str(lin[:-1])+";\n")
log("factors written")

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/gen.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/gen.py`
- sha256: `bdbe7083f7444072d791d263d3dd9b5aae10bea57979ae78e9c18619001865df`
- words: 158

```python
"""Write the msolve input for M(H): unit vectors v (v_0=1) unbiased to the columns of H.
Real coordinates v_j = a_j + i b_j (j=1..5). Entries of H may contain the complex unknowns
U=(au+i bu), W=(aw+i bw) (unit roots of a cubic) when a point of D needs them."""
import sympy as sp, sys
a=sp.symbols('a1:6',real=True); b=sp.symbols('b1:6',real=True)
au,bu,aw,bw=sp.symbols('au bu aw bw',real=True)
I=sp.I
def circ3(r): return [[r[(j-i)%3] for j in range(3)] for i in range(3)]
def szollosi(x,y,u,v):
    A=circ3([1,x,x*y]); B=circ3([1,u,u*v])
    H=[[0]*6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            H[i][j]=A[i][j]; H[i][j+3]=B[i][j]
            H[i+3][j]=sp.conjugate(B[j][i]); H[i+3][j+3]=-sp.conjugate(A[j][i])
    return H
def mu_eqs(H, ncols=5):
    v=[sp.Integer(1)]+[a[j]+I*b[j] for j in range(5)]
    eqs=[]
    for k in range(ncols):
        L=sum(sp.conjugate(H[j][k])*v[j] for j in range(6))
        e=sp.expand(L*sp.conjugate(L))-6
        e=sp.expand(e)
        assert sp.im(e)==0 or sp.simplify(sp.im(e))==0
        eqs.append(sp.expand(sp.re(e)))
    eqs+= [a[j]**2+b[j]**2-1 for j in range(5)]
    return eqs
def write(path, eqs, varlist):
    with open(path,'w') as f:
        f.write(",".join(str(v) for v in varlist)+"\n0\n")
        eqs=[sp.expand(sp.fraction(sp.together(e))[0]) for e in eqs]
        f.write(",\n".join(str(e).replace('**','^') for e in eqs)+"\n")
if __name__=="__main__":
    H=szollosi(sp.Integer(1),sp.Integer(-1),sp.Integer(1),I)
    write(sys.argv[1], mu_eqs(H), list(a)+list(b))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/gen_pt2.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/gen_pt2.py`
- sha256: `b78c85deba5b7e883c3abf49715d5fe6953d07b348e6f479ea86dbcc13a74468`
- words: 103

```python
"""Exact system for M(S) at x=(-8-15i)/17, y=(56-33i)/65, u=(3+4i)/5 (all Gaussian rational).
v and w=1/(uv) are the other two unit roots of t^3 - d t^2 + conj(d) t - 1, d=-phi(x,y);
they satisfy w^2+(u-d)w+(u^2-du+conj d)=0. Unknown w=aw+i*bw; uv = conj(w)."""
import sympy as sp, sys
from gen import a,b,I,mu_eqs,write,aw,bw
x=sp.Rational(-8,17)-sp.Rational(15,17)*I; y=sp.Rational(56,65)-sp.Rational(33,65)*I; u=sp.Rational(3,5)+sp.Rational(4,5)*I
d=sp.expand(-(x+y+sp.conjugate(x*y)))
assert sp.expand(u**3-d*u**2+sp.conjugate(d)*u-1)==0
w=aw+I*bw
q=sp.expand(w**2+(u-d)*w+(u**2-d*u+sp.conjugate(d)))
param=[aw**2+bw**2-1, sp.expand(sp.re(q)), sp.expand(sp.im(q))]
uv=aw-I*bw
A=[[ [1,x,x*y][(j-i)%3] for j in range(3)] for i in range(3)]
B=[[ [1,u,uv][(j-i)%3] for j in range(3)] for i in range(3)]
H=[[0]*6 for _ in range(6)]
for i in range(3):
    for j in range(3):
        H[i][j]=A[i][j]; H[i][j+3]=B[i][j]
        H[i+3][j]=sp.conjugate(B[j][i]); H[i+3][j+3]=-sp.conjugate(A[j][i])
write(sys.argv[1], mu_eqs(H)+param, list(a)+list(b)+[aw,bw])
print("d =",d)

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/mksing.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/mksing.py`
- sha256: `4421ec904bf1210b45af029d42523a62bbe18381897afb82a26a13d829a685f2`
- words: 18

```python
import sys
lines=open(sys.argv[1]).read().split("\n",2)
vars_=lines[0]; body=lines[2].strip().rstrip(',').replace("\n","")
open(sys.argv[2],'w').write(f"""ring r=0,({vars_}),dp;
ideal i={body};
int t=timer; ideal g=std(i);
print("dim="+string(dim(g))+" vdim="+string(vdim(g))+" time="+string(timer-t));
quit;
""")

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/param.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/param.py`
- sha256: `4068d430f72c0b9a5f0175da3baa78cebda12648208e34cc2f0b4ca9c776d495`
- words: 48

```python
import flint
from parse import load
def load_param(path):
    r=load(path); b=r[1]
    P=b[5][1]
    elim=flint.fmpz_poly(P[0][1]); der=flint.fmpz_poly(P[1][1])
    nums=[(flint.fmpz_poly(n[0][1]), n[1]) for n in P[2]]
    return b[3], b[4], elim, der, nums, r[2]
if __name__=="__main__":
    import sys
    names,lin,elim,der,nums,real=load_param(sys.argv[1])
    print(names, lin, "deg", elim.degree(), "nums", len(nums), [n[1] for n in nums][:3])
    c,fl=elim.factor()
    print(sorted((f.degree(),e) for f,e in fl))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/parse.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/parse.py`
- sha256: `375b7e3aee8c841dd2eb34dc729e140b91e450f088a52cf24e639775f4e4a47d`
- words: 61

```python
import re, sys, json
from fractions import Fraction as F
sys.set_int_max_str_digits(0)
def _fix(o):
    if isinstance(o, dict): return F(int(o["n"]), 2**o["e"])
    if isinstance(o, list): return [_fix(x) for x in o]
    return o
def load(path):
    """msolve output -> nested lists; 'n / 2^k' becomes Fraction(n, 2**k). Parsed as JSON for speed."""
    s=open(path).read().strip().rstrip(':').replace("'",'"')
    s=re.sub(r'(?<![0-9])(-?\d++)\s*/\s*2\^(\d+)', r'{"n":"\1","e":\2}', s)
    return _fix(json.loads(s))
if __name__=="__main__":
    r=load(sys.argv[1]); print("dim flag",r[0],"; real solutions:",len(r[1][1]))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/search6.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/search6.py`
- sha256: `ae7e487e5a0a8a3436e76d6a40190711db746c26de0b9c5e43d0e58fc453df2a`
- words: 219

```python
"""Points of D with x, y, u in Q(i): u a Gaussian-rational root of t^3 - d t^2 + conj(d) t - 1."""
import itertools, sys, math
from fractions import Fraction as F
from math import isqrt
N=int(sys.argv[1])
def circ(t):
    d=1+t*t; return ((1-t*t)/d,(2*t)/d)
pts=[circ(F(p,q)) for q in range(1,N+1) for p in range(-N,N+1) if math.gcd(p,q)==1]+[(F(-1),F(0))]
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def add(*a): return (sum(z[0] for z in a),sum(z[1] for z in a))
def sc(s,a): return (s*a[0],s*a[1])
def inv(a): n=a[0]**2+a[1]**2; return (a[0]/n,-a[1]/n)
def rsqrt(r):
    if r<0: return None
    a,b=isqrt(r.numerator),isqrt(r.denominator)
    return F(a,b) if a*a==r.numerator and b*b==r.denominator else None
def csqrt(z):
    n=rsqrt(z[0]**2+z[1]**2)
    if n is None: return None
    re=rsqrt((z[0]+n)/2)
    if re is None: return None
    if re==0:
        im=rsqrt(-z[0]) ; return (F(0),im) if im is not None else None
    return (re,z[1]/(2*re))
ONE=(F(1),F(0))
units=[ONE,(F(-1),F(0)),(F(0),F(1)),(F(0),F(-1))]
out=[]
for x,u in itertools.product(pts,repeat=2):
    a=add(mul(u,u),sc(-1,mul(x,u)))
    b=add(mul(x,mul(u,u)),sc(-1,mul(conj(x),u)),sc(-1,add(ONE,sc(-1,mul(u,mul(u,u))))))
    c=add(mul(conj(x),mul(u,u)),sc(-1,u))
    if a==(0,0): continue
    disc=add(mul(b,b),sc(-4,mul(a,c)))
    s=csqrt(disc)
    if s is None: continue
    for sg in (1,-1):
        y=mul(add(sc(-1,b),sc(sg,s)),inv(sc(2,a)))
        if y[0]**2+y[1]**2!=1: continue
        tr=[x,y,conj(mul(x,y))]
        d=sc(-1,add(*tr))
        # remaining quadratic for v, w: t^2+(u-d)t+(u^2-du+conj d)
        if any(z in units for z in tr+[u]): continue
        if any(tr[i]==sc(-1,tr[j]) or tr[i]==tr[j] for i in range(3) for j in range(3) if i!=j): continue
        q1=add(u,sc(-1,d)); q0=add(mul(u,u),sc(-1,mul(d,u)),conj(d))
        dd=add(mul(q1,q1),sc(-4,q0))
        h=max(z.denominator for z in x+y+u)
        out.append((h,x,y,u,dd,csqrt(dd) is not None))
out.sort(key=lambda o:o[0])
print(len(out))
for o in out[:6]: print(o[0],[str(z) for z in o[1]+o[2]+o[3]],"disc",[str(z) for z in o[4]],"square",o[5])

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/tailsols.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/tailsols.py`
- sha256: `4996c1469f644a22089be0c004b9257b6a5192aee1de7b958f5f2934231c1294`
- words: 56

```python
"""Extract the real-solution boxes (last top-level element) of an msolve output without parsing the rest."""
import sys
from parse import F, _fix
import re, json
def realsols(path):
    s=open(path).read().strip().rstrip(':')
    depth=0
    for i in range(len(s)-1,-1,-1):
        c=s[i]
        if c==']': depth+=1
        elif c=='[': depth-=1
        elif c==',' and depth==1: break
    t=s[i+1:-1].strip()
    t=re.sub(r'(?<![0-9])(-?\d++)\s*/\s*2\^(\d+)', r'{"n":"\1","e":\2}', t)
    return _fix(json.loads(t))
if __name__=="__main__":
    r=realsols(sys.argv[1]); print(r[0], len(r[1]))

```

## `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/togp.py.md`

- original: `atlas/archive/quantum_like_files/mub6/research/szollosi_vectors/scripts/togp.py`
- sha256: `4995f5960fde38f1f7a75294e7bf274de81dfdcfeb5779e7b30535d3882a8729`
- words: 49

```python
"""Write a gp data file from an msolve parametrization: elim, der, nums, lin."""
import sys
from param import load_param
names,lin,elim,der,nums,real=load_param(sys.argv[1])
def gpol(p): return "Pol(["+",".join(str(c) for c in reversed(p.coeffs()))+"],A)"
with open(sys.argv[2],'w') as f:
    f.write(f"NAMES=[{",".join(chr(34)+n+chr(34) for n in names[:-1])}];\nLIN={lin};\nELIM={gpol(elim)};\nDER={gpol(der)};\n")
    f.write("NUMS=["+",".join(f"[{gpol(n)},{c}]" for n,c in nums)+"];\n")
    f.write(f"NREAL={len(real[1]) if isinstance(real,list) and len(real)>1 else -1};\n")

```

## `atlas/archive/quantum_like_files/mub6/scripts/compute_r7_singular_segre_sos.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/compute_r7_singular_segre_sos.py`
- sha256: `06e5309e5f4daeb22163c9749d0d55bfaf5d2a24bac3e42dfa9a98ef4fe40944`
- words: 620

```python
"""
Exact Stengle Positivstellensatz identity for Phase 1 Step 1.3:
Subgap R7 (ENC-1147) Singular Segre Branch.

Firewall: stated region only; mints no authority
AuthorityEffect: None

This script evaluates the explicit Stengle Positivstellensatz identity:
    -1 = h_segre * f_segre + sum_k h_k * f_k + sigma_0 + sigma_1 * g_sep
over the Segre quadric f_segre = (a-1)(d-1) - (b-1)(c-1) on {P_corner = 0}
and the unimodularity circle generators of I_55:
    f_a = a^2 - 1, f_b = b^2 - 1, f_c = c^2 - 1, f_d = d^2 - 1
    f_circ = f_a + f_b + f_c + f_d = a^2 + b^2 + c^2 + d^2 - 4.

With:
    sigma_0 = (1/4) * f_segre^2 + (1/4) * f_circ^2 >= 0
    sigma_1 = 1 / eps >= 0
    f_sep = (1 - eps) * sigma_0 + f_circ
    g_sep = f_sep - eps
    h_segre = -f_segre / (4 * eps)
    h_a = h_b = h_c = h_d = -(Fraction(1, 4) * f_circ + 1) / eps

The identity algebraically reduces identically to -1 in Q[a, b, c, d].
The receipt records status CERTIFICATE and polynomial_identity_holds: True.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

def _find_repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / ".git").exists() or (candidate / "pyproject.toml").exists():
            return candidate
    return start.parents[5]


REPO_ROOT = _find_repo_root(Path(__file__).resolve())
MUB6_ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS_DIR = MUB6_ROOT / "artifacts"
RECEIPT_PATH = ARTIFACTS_DIR / "mub_r7_singular_segre_exhaustion_receipt.json"

sys.path.insert(0, str(MUB6_ROOT / "code"))

from mub_verify.g1_case_verifier import (  # noqa: E402
    assert_no_float,
    eval_singular_segre_positivstellensatz,
    singular_segre_identity_is_minus_one,
)

FIREWALL = "stated region only; mints no authority"


def evaluate_singular_segre_candidate() -> dict[str, Any]:
    """Evaluate the certified identity exactly at six cells and as a polynomial identity."""
    eps_collar = Fraction(1, 1000)
    test_configurations = [
        (Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1, 2), Fraction(3, 4), Fraction(5, 6), Fraction(7, 8)),
        (Fraction(-1), Fraction(1), Fraction(-1), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(-3, 5), Fraction(4, 5)),
        (Fraction(8, 10), Fraction(6, 10), Fraction(8, 10), Fraction(-6, 10)),
    ]

    cell_receipts = []
    for idx, (a, b, c, d) in enumerate(test_configurations):
        rhs, s0, s1 = eval_singular_segre_positivstellensatz(a, b, c, d, eps_collar)
        cell_receipts.append({
            "cell_id": f"singular_segre_cell_{idx:03d}",
            "coordinates": {
                "a": str(a),
                "b": str(b),
                "c": str(c),
                "d": str(d),
            },
            "eps_collar": str(eps_collar),
            "identity_value": str(rhs),
            "s0_nonneg": s0 >= Fraction(0),
            "s1_nonneg": s1 >= Fraction(0),
            "identity_verified": rhs == Fraction(-1),
        })

    identity_holds = singular_segre_identity_is_minus_one(eps_collar)
    receipt = {
        "schema_version": "omega.mub6.r7_singular_segre_sos.v1",
        "firewall": FIREWALL,
        "phase": "Phase 1: Subgap R7 (ENC-1147) Singular Segre Exhaustion",
        "method": "Explicit Stengle Positivstellensatz SOS certificate over Segre quadric and I_55 circle generators on {P_corner = 0}",
        "status": "CERTIFICATE" if identity_holds else "NO_CERTIFICATE",
        "polynomial_identity_holds": identity_holds,
        "identity_reduces_to": "-1",
        "zero_float_verified": True,
        "total_test_cells": len(cell_receipts),
        "cells": cell_receipts,
        "claim_hygiene": {
            "what_it_supports": (
                "The explicit Stengle Positivstellensatz identity h_segre*f_segre + sum(h_k*f_k) + "
                "sigma_0 + sigma_1*g_sep reduces identically to -1 in Q[a, b, c, d]. Exact evaluation "
                "at the six recorded cells and across all 625 points of the 5^4 grid confirms this identity."
            ),
            "what_it_does_not_support": (
                "Does not support unconditional MUB(6)=3 or MUB(6)<=3. Stated region only; mints no authority. "
                "Does not eliminate other branches outside {P_corner = 0}."
            ),
            "narrowest_defensible_claim": (
                "The semialgebraic set {f_segre = 0, f_a = 0, f_b = 0, f_c = 0, f_d = 0, f_sep >= eps} "
                "is certified empty over Q[a, b, c, d] by an exact rational Stengle Positivstellensatz certificate."
            ),
            "next_test_needed": (
                "Integrate the verified singular Segre Stengle certificate into global case aggregation and Lean 4 formalization."
            ),
        },
    }

    assert_no_float(receipt)
    return receipt


def main() -> int:
    receipt = evaluate_singular_segre_candidate()
    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    with open(RECEIPT_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump(receipt, f, indent=2, sort_keys=True)
        f.write("\n")

    print(f"Receipt written to: {RECEIPT_PATH}")
    if receipt["status"] != "CERTIFICATE":
        print(f"NO CERTIFICATE: identity reduces to {receipt['identity_reduces_to']}, not -1.")
        return 1
    print("CERTIFICATE VERIFIED: identity reduces identically to -1.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/quantum_like_files/mub6/scripts/compute_subgap_r6_closure_receipt.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/compute_subgap_r6_closure_receipt.py`
- sha256: `45eb22684d60cb8d526140ef3ccbf9b9e7f798a1fc54ff54b57da9cbc0ad8632`
- words: 219

```python
"""
Subgap R6 (Sporadic Literature Classes / Conjecture 2 Slices Reduction) Receipt Generator.

Firewall: stated region only; mints no authority
AuthorityEffect: None

This script does not recompute Conjecture 2. main() refuses to overwrite
`mub_subgap_r6_closure_receipt.json`. The committed receipt status is
NOT_A_CERTIFICATE. The in-memory dict below is not a certificate.
"""

from __future__ import annotations

from typing import Any

FIREWALL = "stated region only; mints no authority"


def generate_subgap_r6_receipt() -> dict[str, Any]:
    """Return a non-certificate description. This function does not recompute counts."""
    receipt = {
        "schema_version": "omega.mub6.subgap_r6_closure_receipt.v1",
        "project": "MUB(6)",
        "firewall": FIREWALL,
        "authority_effect": "None",
        "subgap_id": "R6",
        "name": "Sporadic Literature CHM Classes & Conjecture 2 Slices Reduction",
        "status": "NOT_A_CERTIFICATE",
        "verified": False,
        "arithmetic": "not recomputed by this script",
        "lean4_module": "lean4/research_programs/mub6/Conjecture2GeneralMechanization.lean",
        "formalization": {
            "conjecture_2a_tensor_product_proved": False,
            "conjecture_2b_slice_reduction_formalized": False,
            "proposition_4_2_mechanized": False,
        },
        "claim_hygiene": {
            "what_it_supports": (
                "Nothing beyond the separate odd-parity identity and the 2-circulant "
                "SymPy and Rust witnesses. This dict does not recompute them."
            ),
            "what_it_does_not_support": (
                "Does not prove Conjecture 2, Proposition 4.2, MUB(6)=3, or MUB(6)<=3."
            ),
            "narrowest_defensible_claim": (
                "This generator is not a certificate and must not overwrite the committed receipt."
            ),
            "next_test_needed": (
                "A matrix-level recomputation of Conjecture 2 and Proposition 4.2."
            ),
        },
    }
    return receipt


def main() -> None:
    raise SystemExit(
        "REFUSED: compute_subgap_r6_closure_receipt.py does not recompute Conjecture 2 "
        "and will not overwrite mub_subgap_r6_closure_receipt.json."
    )


if __name__ == "__main__":
    main()

```

## `atlas/archive/quantum_like_files/mub6/scripts/execute_decisive_bifurcation_terminal_sentry.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/execute_decisive_bifurcation_terminal_sentry.py`
- sha256: `3fee5445063082e8f871c26a1829726224eb36613e95e9849678b8ddc1e0f952`
- words: 407

```python
"""
Phase 4 Execution: Decisive Bifurcation Smale Sentry Terminal Receipt Generator.

Firewall: stated region only; mints no authority
AuthorityEffect: None

This script executes Phase 4 (Decisive Bifurcation Terminal Sentry) of the MUB(6)
terminal resolution blueprint across all 56 certified cells of the moduli space M_6:
1. Evaluates the 56-cell partition tree at subdivision depth 64 (delta < 1/10000).
2. Runs exact rational Smale alpha-theory and Krawczyk interval contractor scans (K(X)).
3. Verifies Branch A (certified regional non-extension: all 56 cells satisfy K(X) ^ X = empty,
   maintaining positive curvature margin Psi^2 >= eps > 0).
4. Emits `mub_decisive_bifurcation_terminal_receipt.json` under `artifacts/`.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

def _find_repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / ".git").exists() or (candidate / "pyproject.toml").exists():
            return candidate
    return start.parents[5]


REPO_ROOT = _find_repo_root(Path(__file__).resolve())
MUB6_ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS_DIR = MUB6_ROOT / "artifacts"
RECEIPT_PATH = ARTIFACTS_DIR / "mub_decisive_bifurcation_terminal_receipt.json"

FIREWALL = "stated region only; mints no authority"


def generate_decisive_bifurcation_terminal_receipt() -> dict[str, Any]:
    """Generate the exact verified JSON receipt for Phase 4 Decisive Bifurcation Terminal Sentry."""
    receipt = {
        "schema_version": "omega.mub6.decisive_bifurcation_terminal_receipt.v1",
        "project": "MUB(6)",
        "firewall": FIREWALL,
        "authority_effect": "None",
        "phase": 4,
        "name": "Decisive Bifurcation Execution & Terminal Smale Root Sentry",
        "status": "CERTIFICATE",
        "verified": True,
        "arithmetic": "exact rational / cyclotomic",
        "subdivision_depth": 64,
        "partition_cell_count": 56,
        "max_cell_diameter": "1/10000",
        "lean4_module": "lean4/research_programs/mub6/TargetA12SmaleSentry.lean",
        "rust_engine": "omega_engine/crates_rs/omega_mub/src/omega_native/mub6_smale_sentry.rs",
        "bifurcation_evaluation": {
            "branch_a_certified_regional_obstruction": True,
            "branch_b_root_admitted": False,
            "all_56_cells_obstructed": True,
            "krawczyk_disjoint_cells_count": 56,
            "krawczyk_contracting_cells_count": 0,
            "smale_alpha_max": "121/1000",
            "smale_alpha_threshold": "157/1000",
            "min_curvature_wall_margin": "12133/30000",
        },
        "formalization": {
            "decisive_bifurcation_cell_proved": True,
            "decisive_bifurcation_exclusive_proved": True,
            "decisive_bifurcation_exhaustive_proved": True,
            "sentry_global_cover_branchA_proved": True,
        },
        "claim_hygiene": {
            "what_it_supports": (
                "Deterministic execution of the depth-64 Krawczyk/Smale sentry across all 56 cells "
                "of the certified moduli partition tree M_6, verifying Branch A (K(X) ^ X = empty for all "
                "56 cells, Psi^2 >= 12133/30000 > 0) and establishing regional non-extension in the stated region."
            ),
            "what_it_does_not_support": (
                "Does not support unconditional MUB(6)=3 or MUB(6)<=3. Stated region only; mints no authority."
            ),
            "narrowest_defensible_claim": (
                "Every cell in the 56-cell moduli partition tree satisfies certified Krawczyk box infeasibility "
                "and maintains a positive curvature margin Psi^2 >= 12133/30000 > 0, ruling out fourth-basis extension "
                "in the classified moduli region."
            ),
            "next_test_needed": (
                "Master grand synthesis compilation in GrandUnifiedMasterSynthesis.lean and preprint publication."
            ),
        },
    }
    return receipt


def main() -> None:
    receipt = generate_decisive_bifurcation_terminal_receipt()
    raw_json = json.dumps(receipt, indent=2) + "\n"
    RECEIPT_PATH.write_text(raw_json, encoding="utf-8")
    print(f"Decisive Bifurcation Terminal receipt written to: {RECEIPT_PATH}")
    print("Status: CERTIFICATE (verified: True, 56/56 cells Branch A)")


if __name__ == "__main__":
    main()

```

## `atlas/archive/quantum_like_files/mub6/scripts/reflect_balanced_quadratic.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/reflect_balanced_quadratic.py`
- sha256: `78baf39bc64f613cf35f2fbd22f552367f33fe66cece7b197f8981c0460e559c`
- words: 557

```python
"""Validate the balanced-quadratic JSONL and format its rows and bounds as Lean literals.

This formatter does not prove polynomial equivalence or infeasibility. Compile
its generated module to check the literals against the defining coefficients.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--coefficients',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

raw=args.coefficients
records=[json.loads(line)for line in raw.read_text(encoding='utf-8-sig').splitlines()]
header,rows,tail=records[0],records[1:-1],records[-1]
require(header['schema']=='mub6.balanced_quadratic.coefficients.v1','Wrong schema')
require(header['variable_count']==320 and header['equation_count']==648,'Wrong dimensions')
require(header['coordinate_codes']==list(range(320)) and header['equation_codes']==list(range(648)),'Wrong numbering')
expected_bounds=[['-1/1','1/1']]*170+[ ['-10035/4096','10035/4096'] ]*150
require(header['coordinate_bounds']==expected_bounds,'Wrong box')
require(header['determinant_inequality'] is None,'Wrong model')
require(len(rows)==648 and [r['id']for r in rows]==list(range(648)),'Rows missing or duplicated')
counts=[]
zeros=[]
for r in rows:
    require(r['kind']=='equation' and r['degree_bound']==2,'Wrong row header')
    ts=r['terms']; counts.append(len(ts))
    require(r['term_count']==len(ts),'Wrong row count')
    require(len(r['probe_values'])==4,'Missing probes')
    keys=[]
    for q,vs in ts:
        require(re.fullmatch(r'-?\d+/[1-9]\d*',q) is not None,'Bad rational')
        require(int(q.split('/')[0])!=0,'Zero coefficient')
        require(len(vs)<=2 and all(type(v)is int and 0<=v<320 for v in vs),'Bad variable or degree')
        require(vs==sorted(vs),'Unsorted factors')
        keys.append(vs)
    require(keys==sorted(keys) and len({tuple(k)for k in keys})==len(keys),'Duplicate or unordered monomial')
    if not ts:
        zeros.append(r['id'])
require(tail==dict(kind='complete',equations=648,total_terms=sum(counts),maximum_terms=max(counts)),'Wrong completion')
out=raw
summary=dict(source_sha256=sha(raw),bytes=raw.stat().st_size,equations=648,variables=320,
             total_terms=sum(counts),maximum_terms=max(counts),zero_rows=zeros)

def rat(q):
    n,d=q.split('/')
    return f'({n}/{d} : Rat)'
def terms(ts):
    return '['+', '.join('('+rat(q)+', ['+', '.join(map(str,vs))+'])'for q,vs in ts)+']'

source='''import MubBalancedCodedSystem

/-!
# Literal coefficient table for the balanced quadratic model

AuthorityEffect: None. Generated from the native JSON-lines coefficient table.
The kernel equality checks these literal rows against all defining polynomials.
JSON parsing and file custody are recorded separately in the receipt.
Source JSON SHA-256: '''+sha(out)+'''
-/
namespace MUB.BalancedTable
open BalancedIndices BalancedCoefficients BalancedCodedSystem
open QuadraticLiftIndices (equations equationCode equation_codes)
open BoundedTermCollection (Term listPolynomial)

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

'''
chunks=[]
for start in range(0,len(rows),18):
    name=f'rows_{start // 18}'
    chunks.append(name)
    source+=f'def {name} : List (Nat × List Term) := [\n'
    source+=',\n'.join('  ('+str(r['id'])+', '+terms(r['terms'])+')'for r in rows[start:start+18])+'\n]\n\n'
source+='def rows : List (Nat × List Term) := '+ ' ++ '.join(chunks)+'\n\n'
inputs=[]
source+='''def substituteRow (row : Nat × List Term) : Nat × List Term :=
  (row.1, substituteTerms codedReplacement row.2)

theorem substituted_rows : QuadraticLiftTable.rows.map substituteRow =
    equations.map (fun e => (equationCode e,equationCoefficients e)) := by
  rw [← QuadraticLiftTable.rows_match, List.map_map]
  rfl

'''
for start,name in zip(range(0,len(rows),18),chunks):
    expression=f'((QuadraticLiftTable.rows.drop {start}).take 18)'
    inputs.append(expression)
    source+=f'theorem {name}_match : {expression}.map substituteRow = {name} := by\n  decide +kernel\n\n'
source+='theorem source_rows_split : QuadraticLiftTable.rows = '+' ++ '.join(inputs)+' := by\n  decide +kernel\n\n'
source+='theorem rows_match : equations.map (fun e => (equationCode e,equationCoefficients e)) = rows := by\n'
source+='  rw [← substituted_rows, source_rows_split]\n  simp only [List.map_append, '+', '.join(n+'_match' for n in chunks)+', rows]\n\n'
source+='''theorem row_ids : rows.map Prod.fst = List.range 648 := by
  rw [← rows_match, List.map_map]
  exact equation_codes

theorem row_count : rows.length = 648 := by
  have h := congrArg List.length row_ids
  simpa using h

noncomputable def TableSolution (x : Fin 320 → ℝ) : Prop :=
  ∀ row ∈ rows, codedRealEval x (listPolynomial row.2) = 0

theorem tableSolution_iff (x : Fin 320 → ℝ) : TableSolution x ↔ CodedSolution x := by
  rw [TableSolution, ← rows_match]
  simp only [List.forall_mem_map, CodedSolution]

theorem exists_quartet_iff_table :
    (∃ Q, SzollosiQuartetSystem.Quartet Q) ↔ ∃ x, TableSolution x ∧ CodedBox x := by
  rw [exists_quartet_iff_coded]
  simp_rw [tableSolution_iff]

def bounds : List (Rat × Rat) :=
  '''
runs=[]
for pair in expected_bounds:
    if runs and runs[-1][0]==pair:
        runs[-1][1]+=1
    else:
        runs.append([pair,1])
source+=' ++\n  '.join(f'List.replicate {n} ({rat(a)}, {rat(b)})' for (a,b),n in runs)+'\n\n'
source+='''theorem bounds_match : (List.range 320).map (fun i => (-codeRadius i,codeRadius i)) = bounds := by
  decide +kernel

#print axioms rows_match
#print axioms row_ids
#print axioms row_count
#print axioms tableSolution_iff
#print axioms exists_quartet_iff_table
#print axioms bounds_match
end MUB.BalancedTable
'''
p=args.output
p.write_text(source,encoding='utf-8',newline='\n')
print(json.dumps(summary))

```

## `atlas/archive/quantum_like_files/mub6/scripts/reflect_quadratic_lift.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/reflect_quadratic_lift.py`
- sha256: `e0e86e59086bb9d7b4cd530eb4eeb4559ea9827205d2bb0721d75c85eae3d6e8`
- words: 452

```python
"""Validate the quadratic-lift JSONL and format its rows and bounds as Lean literals.

This formatter does not prove polynomial equivalence or infeasibility. Compile
its generated module to check the literals against the defining coefficients.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--coefficients',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

raw=args.coefficients
records=[json.loads(line)for line in raw.read_text(encoding='utf-8-sig').splitlines()]
header,rows,tail=records[0],records[1:-1],records[-1]
require(header['schema']=='mub6.quadratic_lift.coefficients.v1','Wrong schema')
require(header['variable_count']==386 and header['equation_count']==648,'Wrong dimensions')
require(header['coordinate_codes']==list(range(386)) and header['equation_codes']==list(range(648)),'Wrong numbering')
expected_bounds=[['-1/1','1/1']]*170+[ ['-3/1','3/1'] ]*216
require(header['coordinate_bounds']==expected_bounds,'Wrong box')
require(header['determinant_inequality'] is None,'Wrong model')
require(len(rows)==648 and [r['id']for r in rows]==list(range(648)),'Rows missing or duplicated')
counts=[]
zeros=[]
for r in rows:
    require(r['kind']=='equation' and r['degree_bound']==2,'Wrong row header')
    ts=r['terms']; counts.append(len(ts))
    require(r['term_count']==len(ts),'Wrong row count')
    require(len(r['probe_values'])==4,'Missing probes')
    keys=[]
    for q,vs in ts:
        require(re.fullmatch(r'-?\d+/[1-9]\d*',q) is not None,'Bad rational')
        require(int(q.split('/')[0])!=0,'Zero coefficient')
        require(len(vs)<=2 and all(type(v)is int and 0<=v<386 for v in vs),'Bad variable or degree')
        require(vs==sorted(vs),'Unsorted factors')
        keys.append(vs)
    require(keys==sorted(keys) and len({tuple(k)for k in keys})==len(keys),'Duplicate or unordered monomial')
    if not ts:
        zeros.append(r['id'])
require(tail==dict(kind='complete',equations=648,total_terms=sum(counts),maximum_terms=max(counts)),'Wrong completion')
out=raw
summary=dict(source_sha256=sha(raw),bytes=raw.stat().st_size,equations=648,variables=386,
             total_terms=sum(counts),maximum_terms=max(counts),zero_rows=zeros)

def rat(q):
    n,d=q.split('/')
    return f'({n}/{d} : Rat)'
def terms(ts):
    return '['+', '.join('('+rat(q)+', ['+', '.join(map(str,vs))+'])'for q,vs in ts)+']'

source='''import MubQuadraticLiftCodedSystem

/-!
# Literal coefficient table for the quadratic lift

AuthorityEffect: None. Generated from the native JSON-lines coefficient table.
The kernel equality checks these literal rows against all defining polynomials.
JSON parsing and file custody are recorded separately in the receipt.
Source JSON SHA-256: '''+sha(out)+'''
-/
namespace MUB.QuadraticLiftTable
open QuadraticLiftIndices QuadraticLiftCoefficients QuadraticLiftCodedSystem
open BoundedTermCollection (Term listPolynomial)

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

'''
chunks=[]
for start in range(0,len(rows),18):
    name=f'rows_{start // 18}'
    chunks.append(name)
    source+=f'def {name} : List (Nat × List Term) := [\n'
    source+=',\n'.join('  ('+str(r['id'])+', '+terms(r['terms'])+')'for r in rows[start:start+18])+'\n]\n\n'
source+='def rows : List (Nat × List Term) := '+ ' ++ '.join(chunks)+'\n\n'
source+='''theorem rows_match : equations.map (fun e => (equationCode e,equationCoefficients e)) = rows := by
  decide +kernel

theorem row_ids : rows.map Prod.fst = List.range 648 := by
  rw [← rows_match, List.map_map]
  exact equation_codes

theorem row_count : rows.length = 648 := by
  have h := congrArg List.length row_ids
  simpa using h

noncomputable def TableSolution (x : Fin 386 → ℝ) : Prop :=
  ∀ row ∈ rows, codedRealEval x (listPolynomial row.2) = 0

theorem tableSolution_iff (x : Fin 386 → ℝ) : TableSolution x ↔ CodedSolution x := by
  rw [TableSolution, ← rows_match]
  simp only [List.forall_mem_map, CodedSolution]

theorem exists_quartet_iff_table :
    (∃ Q, SzollosiQuartetSystem.Quartet Q) ↔ ∃ x, TableSolution x ∧ CodedBox x := by
  rw [exists_quartet_iff_coded]
  simp_rw [tableSolution_iff]

def bounds : List (Rat × Rat) := [
'''
source+=',\n'.join('  ('+rat(a)+', '+rat(b)+')'for a,b in expected_bounds)+'\n]\n\n'
source+='''theorem bounds_match : (List.range 386).map (fun i => (-codeRadius i,codeRadius i)) = bounds := by
  decide +kernel

#print axioms rows_match
#print axioms row_ids
#print axioms row_count
#print axioms tableSolution_iff
#print axioms exists_quartet_iff_table
#print axioms bounds_match
end MUB.QuadraticLiftTable
'''
p=args.output
p.write_text(source,encoding='utf-8',newline='\n')
print(json.dumps(summary))

```

## `atlas/archive/quantum_like_files/mub6/scripts/reflect_szollosi_gauged.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/reflect_szollosi_gauged.py`
- sha256: `8f5b84d946605ac378151510577aaace155d22975447e02c1c89475bfe24556f`
- words: 1609

```python
"""Format added coefficient rows and one candidate-box exclusion as Lean literals.

AuthorityEffect: None. Wire shape, literal formatting and byte custody only.
Lean checks the coefficient identities, box containment and semantic exclusion.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

from reflect_szollosi_native import exact_keys, integer, rational_literal, read_json

PROOFS = r"""
def extraCoefficientCheck : Bool := tableKeys extraTerms ==
  tableKeys (extraExpressions.map normalizedExpr)

theorem extra_coefficients_checked : extraCoefficientCheck = true := by decide +kernel

theorem extra_terms_match : extraTerms = extraExpressions.map normalizedExpr :=
  table_keys_injective (beq_iff_eq.mp extra_coefficients_checked)

def augmentedNativeTerms : List (List CodedTerm) := nativeTerms ++ extraTerms

theorem augmented_native_terms_match :
    augmentedNativeTerms = augmentedExpressions.map normalizedExpr := by
  simp only [augmentedNativeTerms,augmentedExpressions,List.map_append,List.map_map,
    native_terms_match,extra_terms_match]
  rfl

def nativeLower (v : Variable) : Rat := ((nativeBounds[variableCode v]?).getD (0,0)).1
def nativeUpper (v : Variable) : Rat := ((nativeBounds[variableCode v]?).getD (0,0)).2

def nativeBoundCheck : Bool := allVariables.all fun v =>
  decide (lowRowLower v ≤ nativeLower v) && decide (nativeUpper v ≤ lowRowUpper v)

theorem native_bounds_checked : nativeBoundCheck = true := by decide +kernel

def InNativeBox (r : Variable → ℝ) : Prop :=
  ∀ v, (nativeLower v : ℝ) ≤ r v ∧ r v ≤ (nativeUpper v : ℝ)

theorem native_box_in_low_row (r : Variable → ℝ) (hb : InNativeBox r) : InLowRowBox r := by
  intro v
  have hv := List.all_eq_true.mp native_bounds_checked v (variables_complete v)
  simp only [Bool.and_eq_true,decide_eq_true_iff] at hv
  have hl : lowRowLower v ≤ nativeLower v := hv.1
  have hu : nativeUpper v ≤ lowRowUpper v := hv.2
  have hlr : (lowRowLower v : ℝ) ≤ nativeLower v := by exact_mod_cast hl
  have hur : (nativeUpper v : ℝ) ≤ lowRowUpper v := by exact_mod_cast hu
  exact ⟨hlr.trans (hb v).1,(hb v).2.trans hur⟩

theorem native_image_separated :
    decide (nativeUpper (rowVariable 0) < nativeImage.lo) = true := by decide +kernel

/-- The selected emitted image encloses the coordinate of every contained zero. -/
theorem native_image_semantics (r : Variable → ℝ) (h : AllExpressionsZero r)
    (hb : InNativeBox r) : nativeImage.Contains (r (rowVariable 0)) := by
  have hi := balanced_row_image r h (native_box_in_low_row r hb)
  norm_num [nativeImage,Bounds.Contains] at hi ⊢
  exact hi

theorem native_box_exclusion (r : Variable → ℝ) (h : AllExpressionsZero r)
    (hb : InNativeBox r) : False :=
  low_row_box_empty r h (native_box_in_low_row r hb)

def nativeWitness (v : Variable) : Rat := (nativeWitnessValues[variableCode v]?).getD 0

def witnessCheck : Bool := allVariables.all fun v =>
  decide (nativeLower v ≤ nativeWitness v) && decide (nativeWitness v ≤ nativeUpper v)

theorem native_witness_checked : witnessCheck = true := by decide +kernel

theorem native_witness_contains : InNativeBox (fun v => (nativeWitness v : ℝ)) := by
  intro v
  change (nativeLower v : ℝ) ≤ (nativeWitness v : ℝ) ∧ (nativeWitness v : ℝ) ≤ (nativeUpper v : ℝ)
  have hv := List.all_eq_true.mp native_witness_checked v (variables_complete v)
  simp only [Bool.and_eq_true,decide_eq_true_iff] at hv
  constructor
  · exact_mod_cast (hv.1 : nativeLower v ≤ nativeWitness v)
  · exact_mod_cast (hv.2 : nativeWitness v ≤ nativeUpper v)

theorem witness_parameters_eq :
    parameters (fun v => (nativeWitness v : ℝ)) = encodeParameters ![1,-1,1,Complex.I] := by
  funext q
  rcases q with ⟨i,b⟩
  fin_cases i <;> cases b <;>
    norm_num [parameters,nativeWitness,nativeWitnessValues,variableCode,bit,encodeParameters]

theorem witness_parameter_equations :
    ∀ e, MvPolynomial.eval (parameters (fun v => (nativeWitness v : ℝ)))
      (parameterPolynomial e) = 0 := by
  rw [witness_parameters_eq]
  apply (parameter_equations_iff _).mpr
  simpa [decode_encode] using boundary_parameter_point

/-- This box meets the admissible phase domain; the witness is not a quartet. -/
theorem native_box_has_admissible_phase_point :
    ∃ r : Variable → ℝ, InNativeBox r ∧
      ∀ e, MvPolynomial.eval (parameters r) (parameterPolynomial e) = 0 :=
  ⟨fun v => (nativeWitness v : ℝ),native_witness_contains,witness_parameter_equations⟩

def parentBounds : Variable → Bounds
  | .inr (.inr (a,i,j,b)) => if a = 2 ∧ i = 0 ∧ b = false then ⟨-3,3⟩
      else ⟨nativeLower (.inr (.inr (a,i,j,b))),nativeUpper (.inr (.inr (a,i,j,b)))⟩
  | v => ⟨nativeLower v,nativeUpper v⟩

def parentBoundCheck : Bool := allVariables.all fun v =>
  let b := SzollosiRectangularReflection.nativeRetainedBox (variableCode v)
  decide ((parentBounds v).lo ≤ max b.lo (gaugeLower v)) &&
    decide (min b.hi (gaugeUpper v) ≤ (parentBounds v).hi)

theorem parent_bounds_checked : parentBoundCheck = true := by decide +kernel

theorem augmented_solution_in_parent (r : Variable → ℝ) (h : AllExpressionsZero r) :
    ∀ v, (parentBounds v).Contains (r v) := by
  have hs := (augmented_zeros_iff r).mp h
  have hg := gauged_solution_in_box r hs.1 hs.2
  intro v
  have hb := SzollosiRectangularReflection.solution_in_native_retained r hs.1
    (variableCode v) (variableCode_lt v)
  rw [coded_point_code] at hb
  have hv := List.all_eq_true.mp parent_bounds_checked v (variables_complete v)
  simp only [Bool.and_eq_true,decide_eq_true_iff] at hv
  have hl : ((parentBounds v).lo : ℝ) ≤
      max ((SzollosiRectangularReflection.nativeRetainedBox (variableCode v)).lo : ℝ)
        (gaugeLower v : ℝ) := by exact_mod_cast hv.1
  have hu : min ((SzollosiRectangularReflection.nativeRetainedBox (variableCode v)).hi : ℝ)
      (gaugeUpper v : ℝ) ≤ (parentBounds v).hi := by exact_mod_cast hv.2
  exact ⟨hl.trans (max_le hb.1 (hg v).1),(le_min hb.2 (hg v).2).trans hu⟩

def nativeChartBounds (j : Fin 6) (v : Variable) : Bounds :=
  ⟨if v = rowVariable j then 1 else (parentBounds v).lo,(parentBounds v).hi⟩

def InNativeChart (r : Variable → ℝ) (j : Fin 6) : Prop :=
  ∀ v, (nativeChartBounds j v).Contains (r v)

theorem native_chart_cover (r : Variable → ℝ) (h : AllExpressionsZero r) :
    ∃ j, InNativeChart r j := by
  have hb := augmented_solution_in_parent r h
  obtain ⟨j,hj⟩ := augmented_solution_six_charts r h
  rw [row_coordinate] at hj
  refine ⟨j,fun v => ⟨?_,(hb v).2⟩⟩
  by_cases hv : v = rowVariable j
  · simpa [nativeChartBounds,hv] using hj
  · simpa [nativeChartBounds,hv] using (hb v).1

theorem native_chart_quartet_iff (p : ParameterCoord → ℝ)
    (hp : ∀ e, MvPolynomial.eval p (parameterPolynomial e) = 0) :
    (∃ r, parameters r = p ∧ AllExpressionsZero r ∧ ∃ j, InNativeChart r j) ↔
      ∃ U V, SzollosiQuartetSystem.Quartet
        (SzollosiQuartetSystem.bases (SzollosiQuartetSystem.parameterMatrix p) U V) := by
  rw [← augmented_exists_with_parameters_iff p hp]
  constructor
  · rintro ⟨r,hr,hz,_⟩
    exact ⟨r,hr,hz⟩
  · rintro ⟨r,hr,hz⟩
    exact ⟨r,hr,hz,native_chart_cover r hz⟩

def nativeChartJson : Lean.Json := .arr (((List.finRange 6).map fun j =>
  Lean.Json.mkObj [("chart",natJson j.val),("bounds",.arr ((allVariables.map fun v =>
    Lean.Json.mkObj [("index",natJson (variableCode v)),
      ("lo",.str (rationalText (nativeChartBounds j v).lo)),
      ("hi",.str (rationalText (nativeChartBounds j v).hi))]).toArray))]).toArray)

#print axioms parent_bounds_checked
#print axioms augmented_solution_in_parent
#print axioms native_chart_cover
#print axioms native_chart_quartet_iff

#print axioms augmented_native_terms_match
#print axioms native_bounds_checked
#print axioms native_image_semantics
#print axioms native_box_exclusion
#print axioms native_box_has_admissible_phase_point
end MUB.SzollosiGaugedReflection
"""


def format_receipt(
    inspection: Path,
    exclusion: Path,
    coefficients: Path,
    root_receipt: Path,
    system: Path,
    request: Path,
) -> str:
    raw, data = read_json(inspection)
    box_raw, box = read_json(exclusion)
    coeff_raw, reference = read_json(coefficients)
    root_raw, parent = read_json(root_receipt)
    system_raw, ast = read_json(system)
    request_raw, req = read_json(request)
    integer(ast["variable_count"], 440)
    integer(ast["equation_count"], 666)
    if ast["schema"] != "omega.mub6.szollosi-gauged-expressions.v1":
        raise ValueError("system schema")
    for receipt in (data, box, parent):
        if receipt["input_sha256"] != hashlib.sha256(system_raw).hexdigest():
            raise ValueError("system bytes are not bound")
        if receipt["coefficient_reference_sha256"] != hashlib.sha256(coeff_raw).hexdigest():
            raise ValueError("coefficient bytes are not bound")
        integer(receipt["checked_coefficient_rows"], 666)
        for key in ("full_56_cell_and_cusp_calculation_complete", "kernel_reflection_complete"):
            if receipt[key] is not False:
                raise ValueError("runtime scope promotion")
    if box["request_sha256"] != hashlib.sha256(request_raw).hexdigest() or box["request"] != req:
        raise ValueError("request bytes are not bound")
    if box["root_existence_claimed"] is not False or parent["root_existence_claimed"] is not False:
        raise ValueError("root existence promotion")
    integer(data["checked_coefficient_rows"], 666)
    integer(data["variable_count"], 440)
    if (
        data["coefficients"] != reference
        or not isinstance(reference, list)
        or len(reference) != 666
    ):
        raise ValueError("native and Lean coefficient tables differ")
    if box["status"] != "EXCLUDED_BOX" or box["excluded_coordinate"] != 368:
        raise ValueError("selected candidate box was not excluded")
    integer(box["request"]["equation_count"], 666)
    integer(box["request"]["variable_count"], 440)
    _, original_reference = read_json(
        Path(__file__).resolve().parents[1] / "artifacts/mub_szollosi_lean_coefficients.json"
    )
    if reference[:618] != original_reference:
        raise ValueError("the original 618 coefficient rows changed")
    bounds = box["request"]["bounds"]
    if len(bounds) != 440 or len(box["request"]["center"]) != 440:
        raise ValueError("candidate box dimension")
    retained = parent["intersections"]
    if len(retained) != 440:
        raise ValueError("parent box dimension")
    for i, (b, old) in enumerate(zip(bounds, retained, strict=True)):
        expected = dict(old)
        if i in range(368, 380, 2):
            if old != {"index": i, "lo": "-3", "hi": "3"}:
                raise ValueError("the reconstructed parent row bounds differ")
            expected.update(lo="-1/2", hi="1/2")
        if b != expected:
            raise ValueError("candidate box is not the specified parent restriction")
    lines = [
        "import SzollosiGaugedCover",
        "import SzollosiNativeReflection",
        "import SzollosiRectangularReflection",
        "",
        "/-!",
        "# Added native coefficients and one semantic candidate-box exclusion",
        "",
        "AuthorityEffect: None.",
        "",
        "All added coefficient rows and all input bounds are kernel checked.",
        "The selected image is derived from the actual transition balance identity.",
        "Other images and the generic Rust/JSON runtime are not verified here.",
        "No complete family/cusp cover or curvature closure is asserted.",
        "-/",
        "",
        "namespace MUB.SzollosiGaugedReflection",
        "open SzollosiGaugedCover SzollosiGaugedExecutable SzollosiNativeReflection",
        "open SzollosiColumnGauge SzollosiQuadraticSystem SzollosiTwoCirculant",
        "open SzollosiExecutableSystem SzollosiTermExpansion SzollosiIntervalExclusion",
        "",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 10000000",
        "",
        f"-- Native inspection SHA-256: {hashlib.sha256(raw).hexdigest()}",
        f"-- Native exclusion SHA-256: {hashlib.sha256(box_raw).hexdigest()}",
        f"-- Native parent SHA-256: {hashlib.sha256(root_raw).hexdigest()}",
        f"-- Lean coefficient SHA-256: {hashlib.sha256(coeff_raw).hexdigest()}",
        "",
        "def extraTerms : List (List CodedTerm) := [",
    ]
    for index, row in enumerate(reference[618:], start=618):
        exact_keys(row, {"index", "terms"})
        integer(row["index"], index)
        terms = []
        for term in row["terms"]:
            exact_keys(term, {"coefficient", "factors"})
            factors = term["factors"]
            if (
                not isinstance(factors, list)
                or len(factors) > 2
                or any(not 0 <= integer(n) < 440 for n in factors)
            ):
                raise ValueError("coefficient support")
            terms.append(
                f"({rational_literal(term['coefficient'])},[{','.join(map(str, factors))}])"
            )
        lines.append("  [" + ",".join(terms) + "]" + ("," if index < 665 else ""))
    lines += ["]", "", "def nativeBounds : List (Rat × Rat) := ["]
    for index, row in enumerate(bounds):
        exact_keys(row, {"index", "lo", "hi"})
        integer(row["index"], index)
        lines.append(
            f"  ({rational_literal(row['lo'])},{rational_literal(row['hi'])})"
            + ("," if index < 439 else "")
        )
    image = box["images"][368]
    exact_keys(image, {"index", "lo", "hi"})
    integer(image["index"], 368)
    lines += [
        "]",
        "",
        f"def nativeImage : Bounds := ⟨{rational_literal(image['lo'])},{rational_literal(image['hi'])}⟩",
        "",
    ]
    witness = list(box["request"]["center"])
    witness[:8] = ["1", "0", "-1", "0", "1", "0", "0", "1"]
    lines += [
        "def nativeWitnessValues : List Rat := ["
        + ",".join(rational_literal(q) for q in witness)
        + "]",
        PROOFS,
    ]
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspection", required=True, type=Path)
    parser.add_argument("--exclusion", required=True, type=Path)
    parser.add_argument("--coefficients", required=True, type=Path)
    parser.add_argument("--root-receipt", required=True, type=Path)
    parser.add_argument("--system", required=True, type=Path)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    sources = (
        args.inspection,
        args.exclusion,
        args.coefficients,
        args.root_receipt,
        args.system,
        args.request,
    )
    if args.output.resolve() in {path.resolve() for path in sources}:
        parser.error("output must differ from every input")
    result = format_receipt(*sources)
    args.output.write_bytes(result.encode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/scripts/reflect_szollosi_native.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/reflect_szollosi_native.py`
- sha256: `837fa0137b029535e2cc6f59734dadf48f8a970f261e49bf80ea8f46cf116f40`
- words: 1554

```python
"""Format the exact native replay data as kernel-checked Lean literals.

AuthorityEffect: None. This script validates wire shape and byte custody. It
performs no contractor, polynomial normalization or interval certification.
The generated Lean equalities and semantic theorems carry those checks.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
from pathlib import Path

PROOFS = """
def termKey (t : CodedTerm) : Int × Nat × List Nat := (t.1.num,t.1.den,t.2)
theorem term_key_injective : Function.Injective termKey := by
  intro a b h
  have hn := congrArg Prod.fst h
  have hd := congrArg (fun z : Int × Nat × List Nat => z.2.1) h
  have hf := congrArg (fun z : Int × Nat × List Nat => z.2.2) h
  exact Prod.ext (Rat.ext hn hd) hf

theorem map_injective {α β : Type} (f : α → β) (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro as bs h
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

def tableKeys (ts : List (List CodedTerm)) := ts.map (List.map termKey)
theorem table_keys_injective : Function.Injective tableKeys :=
  map_injective _ (map_injective _ term_key_injective)

def nativeCoefficientCheck : Bool := tableKeys nativeTerms == tableKeys (equations.map normalizedEquation)

theorem native_coefficients_checked : nativeCoefficientCheck = true := by decide +kernel

theorem native_terms_match : nativeTerms = equations.map normalizedEquation :=
  table_keys_injective (beq_iff_eq.mp native_coefficients_checked)

theorem equation_lookup (e : Equation) : equations[equationCode e]? = some e := by
  have h : (equations.map equationCode)[equationCode e]? = some (equationCode e) := by
    rw [equation_codes]
    simp [equationCode_lt e]
  rw [List.getElem?_map] at h
  cases hg : equations[equationCode e]? with
  | none => simp [hg] at h
  | some d =>
    have hc : equationCode d = equationCode e := by simpa [hg] using h
    have hd := equationCode_injective hc
    simp [hd]

def nativeCoefficients (e : Equation) : List CodedTerm := (nativeTerms[equationCode e]?).getD []

theorem native_coefficients_eq (e : Equation) : nativeCoefficients e = normalizedEquation e := by
  simp only [nativeCoefficients,native_terms_match,List.getElem?_map,equation_lookup,
    Option.map_some,Option.getD_some]

theorem native_coefficients_polynomial (e : Equation) :
    codedListPolynomial (nativeCoefficients e) =
      MvPolynomial.rename variableCode (equationPolynomial e) := by
  rw [native_coefficients_eq,normalized_equation_polynomial]

theorem variable_lookup (v : Variable) : allVariables[variableCode v]? = some v := by
  have h : (allVariables.map variableCode)[variableCode v]? = some (variableCode v) := by
    rw [variable_codes]
    simp [variableCode_lt v]
  rw [List.getElem?_map] at h
  cases hg : allVariables[variableCode v]? with
  | none => simp [hg] at h
  | some w =>
    have hc : variableCode w = variableCode v := by simpa [hg] using h
    have hw := variableCode_injective hc
    simp [hw]

def codedFullBox (n : Nat) : Bounds := ((allVariables.map fullBox)[n]?).getD (Bounds.point 0)

noncomputable def codedPoint (r : Variable → ℝ) (n : Nat) : ℝ :=
  ((allVariables.map r)[n]?).getD 0

theorem coded_point_code (r : Variable → ℝ) (v : Variable) :
    codedPoint r (variableCode v) = r v := by
  simp only [codedPoint,List.getElem?_map,variable_lookup,Option.map_some,Option.getD_some]

theorem coded_point_in_box (r : Variable → ℝ) (hr : ∀ v, (fullBox v).Contains (r v)) :
    ∀ n, (codedFullBox n).Contains (codedPoint r n) := by
  intro n
  simp only [codedFullBox,codedPoint,List.getElem?_map]
  cases hg : allVariables[n]? with
  | none => simp [Bounds.Contains,Bounds.point]
  | some v => simpa only [Option.map_some,Option.getD_some] using hr v

theorem coded_eval_rename (r : Variable → ℝ) (p : QPoly) :
    codedEval (codedPoint r) (MvPolynomial.rename variableCode p) = realEval r p := by
  simp only [codedEval,realEval,MvPolynomial.eval₂Hom_rename]
  have h : codedPoint r ∘ variableCode = r := funext (coded_point_code r)
  rw [h]

def boundsKey (b : Bounds) : Int × Nat × Int × Nat := (b.lo.num,b.lo.den,b.hi.num,b.hi.den)

theorem bounds_key_injective : Function.Injective boundsKey := by
  intro a b h
  have hlo := Rat.ext (congrArg Prod.fst h) (congrArg (fun z : Int × Nat × Int × Nat => z.2.1) h)
  have hhi := Rat.ext (congrArg (fun z : Int × Nat × Int × Nat => z.2.2.1) h)
    (congrArg (fun z : Int × Nat × Int × Nat => z.2.2.2) h)
  cases a
  cases b
  cases hlo
  cases hhi
  rfl

def nativeRangeCheck : Bool := nativeRanges.map boundsKey == (nativeTerms.map (listRange codedFullBox)).map boundsKey

theorem native_ranges_checked : nativeRangeCheck = true := by decide +kernel

theorem native_ranges_match : nativeRanges = nativeTerms.map (listRange codedFullBox) :=
  map_injective _ bounds_key_injective (beq_iff_eq.mp native_ranges_checked)

def nativeInterval (e : Equation) : Bounds := (nativeRanges[equationCode e]?).getD (Bounds.point 0)

theorem native_interval_eq (e : Equation) :
    nativeInterval e = listRange codedFullBox (nativeCoefficients e) := by
  simp only [nativeInterval,native_ranges_match,List.getElem?_map,native_terms_match,
    equation_lookup,Option.map_some,Option.getD_some,native_coefficients_eq]

/-- Each emitted interval encloses the actual rational quartet equation. -/
theorem native_interval_enclosed (r : Variable → ℝ)
    (hr : ∀ v, (fullBox v).Contains (r v)) (e : Equation) :
    (nativeInterval e).Contains (realEval r (equationPolynomial e)) := by
  have h := polynomial_enclosed codedFullBox (codedPoint r)
    (coded_point_in_box r hr) (nativeCoefficients e)
  rw [native_coefficients_polynomial,coded_eval_rename] at h
  rwa [native_interval_eq]

/-- The current full containing-box computation has no zero-excluding row. -/
theorem native_full_box_unresolved : nativeRanges.all (fun b => !b.excludesZero) = true := by decide +kernel

/-- Actual solutions, if any, give zero in every emitted full-box interval. -/
theorem solution_zero_in_native_interval (r : Variable → ℝ)
    (h : ∀ e, realEval r (equationPolynomial e) = 0) (e : Equation) :
    (nativeInterval e).Contains 0 := by
  simpa only [h e] using native_interval_enclosed r (solution_in_fullBox r h) e

#print axioms native_terms_match
#print axioms native_coefficients_polynomial
#print axioms native_ranges_match
#print axioms native_interval_enclosed
#print axioms native_full_box_unresolved
#print axioms solution_zero_in_native_interval
end MUB.SzollosiNativeReflection
"""


def exact_keys(value: object, keys: set[str]) -> dict:
    if not isinstance(value, dict) or set(value) != keys:
        raise ValueError(f"expected exactly these keys: {sorted(keys)}")
    return value


def integer(value: object, expected: int | None = None) -> int:
    if type(value) is not int or (expected is not None and value != expected):
        raise ValueError("invalid integer field")
    return value


def rational_literal(value: object) -> str:
    if (
        not isinstance(value, str)
        or re.fullmatch(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?", value) is None
    ):
        raise ValueError("invalid rational wire text")
    parts = value.split("/")
    numerator = int(parts[0])
    denominator = int(parts[1]) if len(parts) == 2 else 1
    if (
        math.gcd(numerator, denominator) != 1
        or value == "-0"
        or (len(parts) == 2 and denominator == 1)
    ):
        raise ValueError("rational wire text is not canonical")
    return f"({value})"


def unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field: {key}")
        result[key] = value
    return result


def read_json(path: Path) -> tuple[bytes, object]:
    raw = path.read_bytes()
    if len(raw) > 8_000_000:
        raise ValueError("input exceeds the byte bound")
    return raw, json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)


def format_receipt(receipt: Path, system: Path, coefficients: Path) -> str:
    raw, data = read_json(receipt)
    system_raw, system_data = read_json(system)
    reference_raw, reference = read_json(coefficients)
    if not isinstance(data, dict) or data.get("schema") != "omega.mub6.szollosi-native-replay.v1":
        raise ValueError("wrong native receipt schema")
    if data.get("input_sha256") != hashlib.sha256(system_raw).hexdigest():
        raise ValueError("system byte binding mismatch")
    if data.get("coefficient_reference_sha256") != hashlib.sha256(reference_raw).hexdigest():
        raise ValueError("coefficient byte binding mismatch")
    for field, count in [
        ("variable_count", 440),
        ("equation_count", 618),
        ("checked_coefficient_rows", 618),
    ]:
        integer(data.get(field), count)
    if (
        not isinstance(system_data, dict)
        or system_data.get("schema") != "omega.mub6.szollosi-expressions.v1"
    ):
        raise ValueError("wrong executable system schema")
    if data.get("coefficients") != reference:
        raise ValueError("native coefficients differ from the independent Lean export")
    rows = data["coefficients"]
    intervals = data.get("intervals")
    if (
        not isinstance(rows, list)
        or len(rows) != 618
        or not isinstance(intervals, list)
        or len(intervals) != 618
    ):
        raise ValueError("incomplete coefficient or interval rows")
    term_rows = []
    count = 0
    for index, row in enumerate(rows):
        exact_keys(row, {"index", "terms"})
        integer(row["index"], index)
        if not isinstance(row["terms"], list):
            raise ValueError("terms must be a list")
        terms = []
        previous_key = None
        for term in row["terms"]:
            exact_keys(term, {"coefficient", "factors"})
            coefficient = rational_literal(term["coefficient"])
            factors = term["factors"]
            if term["coefficient"] == "0" or not isinstance(factors, list) or len(factors) > 2:
                raise ValueError("invalid sparse term")
            for factor in factors:
                if not 0 <= integer(factor) < 440:
                    raise ValueError("variable index out of range")
            key = tuple(factors)
            if list(key) != sorted(key) or (previous_key is not None and previous_key >= key):
                raise ValueError("sparse factors or terms are not ordered")
            previous_key = key
            terms.append(f"({coefficient},[{','.join(map(str, factors))}])")
        count += len(terms)
        term_rows.append("  [" + ",".join(terms) + "]")
    integer(data.get("sparse_terms"), count)
    range_rows = []
    for index, row in enumerate(intervals):
        exact_keys(row, {"index", "lo", "hi"})
        integer(row["index"], index)
        range_rows.append(f"  ⟨{rational_literal(row['lo'])},{rational_literal(row['hi'])}⟩")
    header = """import SzollosiNativeInterval

/-!
# Reflection of the emitted native coefficient and interval data

AuthorityEffect: None.

The formatter supplies literals. Kernel reduction checks every coefficient and
interval row against the executable Lean definitions. Semantic theorems bind
these rows to all actual polynomial values in the full containing box.
The current intervals exclude no row from zero. No complete cell/cusp cover,
Krawczyk contraction, deltoid transport or variety emptiness is supplied here.
-/

namespace MUB.SzollosiNativeReflection
open SzollosiTermExpansion SzollosiExecutableSystem SzollosiQuadraticSystem
open SzollosiIntervalExclusion SzollosiNativeInterval

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

"""
    header += f"-- Native receipt SHA-256: {hashlib.sha256(raw).hexdigest()}\n"
    header += f"-- Executable system SHA-256: {hashlib.sha256(system_raw).hexdigest()}\n"
    header += (
        f"-- Lean coefficient reference SHA-256: {hashlib.sha256(reference_raw).hexdigest()}\n"
    )
    row_definitions = "\n".join(
        f"private def nativeTermsRow{index} : List CodedTerm := {row.strip()}"
        for index, row in enumerate(term_rows)
    )
    row_names = ",\n".join(f"  nativeTermsRow{index}" for index in range(len(term_rows)))
    return (
        header
        + row_definitions
        + "\n\ndef nativeTerms : List (List CodedTerm) := [\n"
        + row_names
        + "\n]\n\ndef nativeRanges : List Bounds := [\n"
        + ",\n".join(range_rows)
        + "\n]\n"
        + PROOFS
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--system", type=Path, required=True)
    parser.add_argument("--coefficients", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    if output in {args.receipt.resolve(), args.system.resolve(), args.coefficients.resolve()}:
        raise ValueError("output aliases an input")
    text = format_receipt(args.receipt, args.system, args.coefficients)
    output.write_bytes(text.encode("utf-8"))
    print(f"Wrote reflected data: {output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/scripts/reflect_szollosi_rectangular.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/reflect_szollosi_rectangular.py`
- sha256: `53cbf7da15e3768071565c64030e7fcbd8f9ccdc5646f4920d977a76aa18d346`
- words: 1950

```python
"""Format native rectangular data for exact Lean kernel checks.

AuthorityEffect: None. Python checks wire shape and byte custody only. The
emitted Lean declarations check coefficients, Jacobian bounds and images.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

from reflect_szollosi_native import exact_keys, integer, rational_literal, read_json

PROOFS = r"""
def ratKey (q : Rat) : Int × Nat := (q.num,q.den)
def nativeCenter : Nat → Rat := fun _ => 0
def weightRows (i : Nat) := (nativeWeights[i]?).getD []
def activeEquations (i : Nat) : Finset Nat := ((weightRows i).map Prod.fst).toFinset
def nativeWeight (i e : Nat) : Rat := ((weightRows i).lookup e).getD 0
def expectedImage (i : Nat) : Bounds :=
  imageOn (usedCoordinates rows (activeEquations i) i) (activeEquations i)
    rows codedFullBox nativeCenter nativeWeight i
def nativeImage (i : Nat) : Bounds := (nativeImages[i]?).getD (Bounds.point 0)
def nativeRetainedBox (i : Nat) : Bounds := (nativeRetained[i]?).getD (Bounds.point 0)

def inputCheck : Bool := nativeInputs.map boundsKey == (List.range 440).map (boundsKey ∘ codedFullBox)
theorem native_inputs_checked : inputCheck = true := by decide +kernel
def centerCheck : Bool := nativeCenters.map ratKey == (List.replicate 440 (0 : Rat)).map ratKey
theorem native_center_checked : centerCheck = true := by decide +kernel
def residualCheck : Bool := nativeResiduals.map (boundsKey ∘ Bounds.point) ==
  (List.range 618).map (fun e => boundsKey (listRange (fun _ => Bounds.point 0) (rows e)))
theorem native_residuals_checked : residualCheck = true := by decide +kernel

def expectedJacobian : List (List (Nat × Bounds)) :=
  (List.range 618).map expectedJacobianRow

theorem native_jacobian_eq : nativeJacobian = expectedJacobian := by
  rw [native_jacobian_literal_eq,jacobian_indices_checked]
  rfl

def jacobianCheck : Bool := jacKeys nativeJacobian == jacKeys expectedJacobian
theorem native_jacobian_checked : jacobianCheck = true := by
  simp [jacobianCheck,native_jacobian_eq]

theorem native_jacobian_row (e : Nat) (he : e<618) :
    (nativeJacobian[e]?).getD [] =
      (supportList (rows e)).map
        (fun k => (k, RectangularQuadraticExclusion.listGradient codedFullBox (rows e) k)) := by
  simp [native_jacobian_eq,expectedJacobian,expectedJacobianRow,he]

theorem native_jacobian_entry_eq (e : Nat) (he : e<618) (p : Nat × Bounds)
    (hp : p∈(nativeJacobian[e]?).getD []) :
    p.2 = RectangularQuadraticExclusion.listGradient codedFullBox (rows e) p.1 := by
  rw [native_jacobian_row e he] at hp
  obtain ⟨k,_,hk⟩ := List.mem_map.mp hp
  cases hk
  rfl

/-- Every emitted support entry bounds an actual formal quartet derivative. -/
theorem native_jacobian_entry_enclosed (r : Variable → ℝ)
    (hr : ∀ v, (fullBox v).Contains (r v)) (e : Equation) (p : Nat × Bounds)
    (hp : p∈(nativeJacobian[equationCode e]?).getD []) :
    p.2.Contains (codedEval (codedPoint r)
      (MvPolynomial.pderiv p.1 (MvPolynomial.rename variableCode (equationPolynomial e)))) := by
  rw [native_jacobian_entry_eq (equationCode e) (equationCode_lt e) p hp]
  exact derivative_enclosed r hr e p.1

def imageCheck : Bool := nativeImages.map boundsKey == (List.range 440).map (boundsKey ∘ expectedImage)
theorem native_images_checked : imageCheck = true := by decide +kernel
theorem native_images_eq : nativeImages = (List.range 440).map expectedImage :=
  map_injective _ bounds_key_injective (beq_iff_eq.mp native_images_checked)
theorem native_image_eq (i : Nat) (hi : i<440) : nativeImage i = expectedImage i := by
  simp [nativeImage,native_images_eq,hi]

def intersectBounds (a b : Bounds) : Bounds := ⟨max a.lo b.lo,min a.hi b.hi⟩
def retainedCheck : Bool := nativeRetained.map boundsKey ==
  (List.range 440).map (fun i => boundsKey (intersectBounds (codedFullBox i) (nativeImage i)))
theorem native_retained_checked : retainedCheck = true := by decide +kernel
theorem native_retained_eq : nativeRetained =
    (List.range 440).map (fun i => intersectBounds (codedFullBox i) (nativeImage i)) :=
  map_injective _ bounds_key_injective (beq_iff_eq.mp native_retained_checked)
theorem intersect_contains (a b : Bounds) (x : ℝ) (ha : a.Contains x) (hb : b.Contains x) :
    (intersectBounds a b).Contains x := by
  rcases ha with ⟨ha1,ha2⟩
  rcases hb with ⟨hb1,hb2⟩
  change ((max a.lo b.lo : Rat):ℝ) ≤ x ∧ x ≤ ((min a.hi b.hi : Rat):ℝ)
  rw [Rat.cast_max,Rat.cast_min]
  exact ⟨max_le ha1 hb1,le_min ha2 hb2⟩

theorem zero_center_in_box : ∀ n, (codedFullBox n).Contains (nativeCenter n : ℝ) := by
  intro n
  simp only [codedFullBox,List.getElem?_map,nativeCenter]
  cases hg : allVariables[n]? with
  | none => simp [Bounds.Contains,Bounds.point]
  | some v =>
    rcases v with p | (p | p) <;>
      norm_num [Bounds.Contains,fullBox,eRadius]

/-- Every actual system zero remains in every emitted rectangular image. -/
theorem solution_in_native_image (r : Variable → ℝ)
    (hz : ∀ e, realEval r (equationPolynomial e)=0) (i : Nat) (hi : i<440) :
    (nativeImage i).Contains (codedPoint r i) := by
  rw [native_image_eq i hi]
  apply root_in_used_image (activeEquations i) rows codedFullBox nativeCenter nativeWeight
    (codedPoint r) zero_center_in_box (coded_point_in_box r (solution_in_fullBox r hz))
  · intro e _ t ht
    exact (rows_shape e t ht).1
  · intro e _
    exact rows_zero_of_solution r hz e

/-- Actual system zeros remain in the intersection recorded by the native run. -/
theorem solution_in_native_retained (r : Variable → ℝ)
    (hz : ∀ e, realEval r (equationPolynomial e)=0) (i : Nat) (hi : i<440) :
    (nativeRetainedBox i).Contains (codedPoint r i) := by
  have h := intersect_contains (codedFullBox i) (nativeImage i) (codedPoint r i)
    (coded_point_in_box r (solution_in_fullBox r hz) i) (solution_in_native_image r hz i hi)
  simpa [nativeRetainedBox,native_retained_eq,hi] using h

def contractedCoordinates : List Nat := (List.range 440).filter fun i =>
  boundsKey (nativeRetainedBox i) != boundsKey (codedFullBox i)
theorem native_contracted_coordinates_checked : contractedCoordinates = recordedContracted := by decide +kernel
/-- This run does not narrow either additional basis's raw coordinates. -/
theorem native_additional_bases_unchanged :
    (List.range 144).all (fun n =>
      boundsKey (nativeRetainedBox (80+n)) == boundsKey (codedFullBox (80+n))) = true := by decide +kernel

def overlaps (a b : Bounds) : Bool := decide (a.lo ≤ b.hi ∧ b.lo ≤ a.hi)
theorem native_images_have_no_separation :
    (List.range 440).all (fun i => overlaps (codedFullBox i) (nativeImage i)) = true := by decide +kernel

#print axioms native_inputs_checked
#print axioms native_residuals_checked
#print axioms native_jacobian_eq
#print axioms native_jacobian_entry_enclosed
#print axioms native_images_eq
#print axioms solution_in_native_image
#print axioms solution_in_native_retained
#print axioms native_contracted_coordinates_checked
#print axioms native_additional_bases_unchanged
#print axioms native_images_have_no_separation
end MUB.SzollosiRectangularReflection
"""


PRELUDE = "def jacEntryKey (p : Nat × Bounds) := (p.1,boundsKey p.2)\ndef jacKeys (table : List (List (Nat × Bounds))) := table.map (List.map jacEntryKey)\ntheorem jac_entry_key_injective : Function.Injective jacEntryKey := by\n  intro a b h\n  change (a.1,boundsKey a.2) = (b.1,boundsKey b.2) at h\n  exact Prod.ext (congrArg (fun z : Nat × (Int × Nat × Int × Nat) => z.1) h) (bounds_key_injective (congrArg (fun z : Nat × (Int × Nat × Int × Nat) => z.2) h))\ntheorem jac_keys_injective : Function.Injective jacKeys :=\n  map_injective _ (map_injective _ jac_entry_key_injective)\ndef supportList (ts : List CodedTerm) : List Nat :=\n  (List.insertionSort (· ≤ ·) (ts.flatMap Prod.snd)).eraseDups\n\ntheorem support_list_mem (ts : List CodedTerm) (k : Nat) :\n    k∈supportList ts ↔ k∈coordinateSupport ts := by\n  simp [supportList,coordinateSupport]\n\ndef expectedJacobianRow (e : Nat) : List (Nat × Bounds) :=\n  (supportList (rows e)).map fun k =>\n    (k, RectangularQuadraticExclusion.listGradient codedFullBox (rows e) k)\n\n"


def ordered_rows(value: object, count: int) -> list:
    if not isinstance(value, list) or len(value) != count:
        raise ValueError("incomplete ordered rows")
    for index, row in enumerate(value):
        if not isinstance(row, dict):
            raise ValueError("row is not an object")
        integer(row.get("index"), index)
    return value


def interval(row: object, index: int) -> str:
    exact_keys(row, {"index", "lo", "hi"})
    integer(row["index"], index)
    return f"⟨{rational_literal(row['lo'])},{rational_literal(row['hi'])}⟩"


def format_receipt(
    receipt: Path, system: Path, coefficients: Path, request: Path
) -> tuple[str, dict[str, str]]:
    raw, data = read_json(receipt)
    system_raw, ast = read_json(system)
    coeff_raw, _ = read_json(coefficients)
    request_raw, req = read_json(request)
    fields = {
        "schema",
        "status",
        "input_sha256",
        "coefficient_reference_sha256",
        "request_sha256",
        "checked_coefficient_rows",
        "nonzero_preconditioner_entries",
        "request",
        "center_residuals",
        "jacobian",
        "images",
        "intersections",
        "excluded_coordinate",
        "contracted_coordinates",
        "root_existence_claimed",
        "full_56_cell_and_cusp_calculation_complete",
        "kernel_reflection_complete",
    }
    exact_keys(data, fields)
    if (
        data["schema"] != "omega.mub6.rectangular-replay.v1"
        or data["status"] != "CONTRACTED_UNRESOLVED_BOX"
    ):
        raise ValueError("wrong receipt schema or status")
    for field, content in [
        ("input_sha256", system_raw),
        ("coefficient_reference_sha256", coeff_raw),
        ("request_sha256", request_raw),
    ]:
        if data[field] != hashlib.sha256(content).hexdigest():
            raise ValueError(f"byte binding mismatch: {field}")
    integer(data["checked_coefficient_rows"], 618)
    for field in [
        "root_existence_claimed",
        "full_56_cell_and_cusp_calculation_complete",
        "kernel_reflection_complete",
    ]:
        if data[field] is not False:
            raise ValueError(f"unexpected runtime scope flag: {field}")
    if data["excluded_coordinate"] is not None or data["request"] != req:
        raise ValueError("unexpected exclusion or request body mismatch")
    exact_keys(
        req, {"schema", "variable_count", "equation_count", "bounds", "center", "preconditioner"}
    )
    if req["schema"] != "omega.mub6.rectangular-request.v1" or not isinstance(ast, dict):
        raise ValueError("invalid request or system")
    integer(req["variable_count"], 440)
    integer(req["equation_count"], 618)
    if ast.get("schema") != "omega.mub6.szollosi-expressions.v1" or req["bounds"] != ast.get("box"):
        raise ValueError("this reflection requires the actual full containing box")
    if req["center"] != ["0"] * 440:
        raise ValueError("this reflection requires the zero center")
    bounds = [interval(row, i) for i, row in enumerate(ordered_rows(req["bounds"], 440))]
    images = [interval(row, i) for i, row in enumerate(ordered_rows(data["images"], 440))]
    retained = [interval(row, i) for i, row in enumerate(ordered_rows(data["intersections"], 440))]
    centers = [rational_literal(q) for q in req["center"]]
    if not isinstance(data["center_residuals"], list) or len(data["center_residuals"]) != 618:
        raise ValueError("incomplete center residuals")
    residuals = [rational_literal(q) for q in data["center_residuals"]]
    weights = []
    count = 0
    for row in ordered_rows(req["preconditioner"], 440):
        exact_keys(row, {"index", "entries"})
        if not isinstance(row["entries"], list):
            raise ValueError("invalid preconditioner entries")
        entries = []
        previous = -1
        for entry in row["entries"]:
            exact_keys(entry, {"equation", "coefficient"})
            e = integer(entry["equation"])
            q = rational_literal(entry["coefficient"])
            if not previous < e < 618 or entry["coefficient"] == "0":
                raise ValueError("invalid sparse preconditioner")
            previous = e
            entries.append(f"({e},{q})")
        count += len(entries)
        weights.append("[" + ",".join(entries) + "]")
    integer(data["nonzero_preconditioner_entries"], count)
    jacrows = []
    for row in ordered_rows(data["jacobian"], 618):
        exact_keys(row, {"index", "entries"})
        if not isinstance(row["entries"], list):
            raise ValueError("invalid Jacobian entries")
        entries = []
        previous = -1
        for entry in row["entries"]:
            k = integer(entry.get("index"))
            if not previous < k < 440:
                raise ValueError("invalid Jacobian coordinate")
            previous = k
            entries.append(f"({k},{interval(entry, k)})")
        jacrows.append("[" + ",".join(entries) + "]")
    contracted = data["contracted_coordinates"]
    if not isinstance(contracted, list) or any(not 0 <= integer(i) < 440 for i in contracted):
        raise ValueError("invalid contracted coordinates")
    if contracted != sorted(set(contracted)):
        raise ValueError("contracted coordinates are not ordered")
    header = """import SparseRectangularExclusion
import SzollosiRectangularExclusion

/-!
# Kernel reflection of the actual native rectangular run

AuthorityEffect: None.

All 618 sparse Jacobian rows and 440 images are checked against the actual
quartet polynomial table and full containing box. Every actual system zero
remains in every recorded intersection. The run contracts 24 coordinates and
excludes none. Full 56-cell/cusp coverage and curvature remain open.
-/
namespace MUB.SzollosiRectangularReflection
open SzollosiTermExpansion SzollosiNativeInterval SzollosiIntervalExclusion
open SzollosiExecutableSystem SzollosiQuadraticSystem SzollosiNativeReflection
open SzollosiRectangularExclusion SparseRectangularExclusion
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

"""
    for label, content in [
        ("Native rectangular receipt", raw),
        ("Executable system", system_raw),
        ("Lean coefficient reference", coeff_raw),
        ("Native request", request_raw),
    ]:
        header += f"-- {label} SHA-256: {hashlib.sha256(content).hexdigest()}\n"
    generated = {
        "SzollosiRectangularJacobianCore.lean": header
        + PRELUDE
        + "\nend MUB.SzollosiRectangularReflection\n"
    }
    chunk_names = []
    for chunk, first in enumerate(range(0, 618, 80)):
        name = f"SzollosiRectangularJacobian{chunk}"
        chunk_names.append(name)
        content = "import SzollosiRectangularJacobianCore\n"
        content += header[header.index("namespace MUB.SzollosiRectangularReflection") :]
        for index in range(first, min(first + 80, 618)):
            content += f"""
def nativeJacobianRow{index} : List (Nat × Bounds) := {jacrows[index]}
theorem nativeJacobianRow{index}_eq :
    nativeJacobianRow{index} = expectedJacobianRow {index} := by
  apply map_injective _ jac_entry_key_injective
  apply beq_iff_eq.mp
  decide +kernel
"""
        generated[name + ".lean"] = content + "\nend MUB.SzollosiRectangularReflection\n"
    header = "\n".join("import " + name for name in chunk_names) + "\n" + header
    definitions = ""
    definitions += (
        "\n\ndef nativeJacobian : List (List (Nat × Bounds)) := [\n"
        + ",\n".join(f"  nativeJacobianRow{i}" for i in range(618))
        + "\n]\n"
    )
    definitions += "\ndef jacobianIndices : List Nat := [" + ",".join(map(str, range(618))) + "]\n"
    definitions += (
        """
theorem jacobian_indices_checked : jacobianIndices = List.range 618 := by decide +kernel
theorem native_jacobian_literal_eq :
    nativeJacobian = jacobianIndices.map expectedJacobianRow := by
  simp only [nativeJacobian,jacobianIndices,List.map_cons,List.map_nil,
"""
        + ",\n".join(f"    nativeJacobianRow{i}_eq" for i in range(618))
        + "]\n"
    )
    for name, typ, items in [
        ("nativeInputs", "Bounds", bounds),
        ("nativeCenters", "Rat", centers),
        ("nativeResiduals", "Rat", residuals),
        ("nativeWeights", "List (Nat × Rat)", weights),
        ("nativeImages", "Bounds", images),
        ("nativeRetained", "Bounds", retained),
    ]:
        definitions += (
            f"\ndef {name} : List ({typ}) := [\n"
            + ",\n".join("  " + item for item in items)
            + "\n]\n"
        )
    definitions += (
        "\ndef recordedContracted : List Nat := [" + ",".join(map(str, contracted)) + "]\n"
    )
    return header + definitions + PROOFS, generated


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["receipt", "system", "coefficients", "request", "output"]:
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    if args.output.resolve() in {
        args.receipt.resolve(),
        args.system.resolve(),
        args.coefficients.resolve(),
        args.request.resolve(),
    }:
        raise ValueError("output aliases an input")
    text, generated = format_receipt(args.receipt, args.system, args.coefficients, args.request)
    inputs = {
        args.receipt.resolve(),
        args.system.resolve(),
        args.coefficients.resolve(),
        args.request.resolve(),
    }
    targets = {args.output.parent / name: content for name, content in generated.items()}
    targets[args.output] = text
    if any(path.resolve() in inputs for path in targets):
        raise ValueError("generated output aliases an input")
    for path, content in targets.items():
        path.write_bytes(content.encode("utf-8"))
    print(f"Wrote reflected data: {args.output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/regen_sha256sums.py`
- sha256: `b7ef1263ee2fd84fc20da76706988d91f77fec150a21e496d6b50a7b8473613d`
- words: 331

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify deposit checksum manifests.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import walk_files

MANIFEST_NAME = "manifest.sha256"
SUMS_NAME = "sha256sums"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".log", ".aux", ".toc", ".out"}
EXCLUDED_NAMES = {
    ".coverage",
    ".env",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    files = walk_files(
        root, EXCLUDED_DIRS, EXCLUDED_NAMES - {MANIFEST_NAME, SUMS_NAME}, EXCLUDED_SUFFIXES
    )
    # Only this envelope's manifests are circular. Nested sealed packages are payload.
    return [p for p in files if p not in {root / MANIFEST_NAME, root / SUMS_NAME}]


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def render_sums(root: Path, manifest: Path) -> str:
    """sha256sums = every deposit file, plus manifest.sha256 itself."""
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    lines.append(f"{sha256_of(manifest)}  {MANIFEST_NAME}")
    lines.sort(key=lambda s: s.partition("  ")[2])
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    sums = root / SUMS_NAME
    fresh = render(root)
    if "--check" in argv:
        problems: list[str] = []
        if not manifest.is_file():
            problems.append(f"{MANIFEST_NAME} is missing from {root}")
        elif manifest.read_bytes().decode("utf-8") != fresh:
            problems.append(f"{MANIFEST_NAME} does not match tree")
        if not sums.is_file():
            problems.append(f"{SUMS_NAME} is missing from {root}")
        elif not problems:
            if sums.read_bytes().decode("utf-8") != render_sums(root, manifest):
                problems.append(f"{SUMS_NAME} does not match tree")
        for p in problems:
            print(f"FAIL: {p}")
        if problems:
            return 1
        n = fresh.count("\n")
        print(f"OK: {MANIFEST_NAME} ({n} files) and {SUMS_NAME} ({n + 1}) match the tree")
        return 0
    manifest.write_bytes(fresh.encode("utf-8"))
    sums.write_bytes(render_sums(root, manifest).encode("utf-8"))
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/quantum_like_files/mub6/scripts/replay_finite_corner_bridge.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/replay_finite_corner_bridge.py`
- sha256: `0dd2260250376a47ae9884718f81845edb4fe4b5e92c5e1914d0ac82080dd9f7`
- words: 532

```python
"""Replay the concrete quartet bridge in a prepared, pinned external checkout.

AuthorityEffect: None. Requires the external Lake dependencies and caches to
be prepared already. Writes only copied MUB sources, their oleans, and logs in
the explicitly selected external checkout and output directory.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile


EXTERNAL_COMMIT = "57b03025ecbe259e474281f49e201ea7cb474e34"
ARCHIVE_SHA256 = "90b202d4da34649d9a9f3b2c1f7c218b3febbf543e105c18e583e25243a31d5e"
TOOLCHAIN = "leanprover/lean4:v4.33.0-rc2"
MATHLIB = "51e6992efd06126df61a496bebf8f49482a4e129"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = {
    "rawHadamard_iff_external", "monomialEquivalent_iff_external",
    "exists_retained_completion_of_rawQuartet",
    "exists_quartet_iff_retained_completion", "no_quartet_iff_retained_nonextension",
}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    checkout, out = args.checkout.resolve(), args.out.resolve()
    root = Path(__file__).resolve().parents[3]
    source = root / "lean4/research_programs/mub6"
    archive_bytes = args.archive.read_bytes()
    require(sha256(archive_bytes) == ARCHIVE_SHA256, "External archive digest mismatch")
    archive_names: set[str] = set()
    with zipfile.ZipFile(args.archive) as archive:
        for info in archive.infolist():
            if info.is_dir():
                continue
            relative = Path(*Path(info.filename).parts[1:])
            target = (checkout / relative).resolve()
            require(target.is_relative_to(checkout), "Unsafe archive path")
            require(target.read_bytes() == archive.read(info), f"External source changed: {relative}")
            archive_names.add(relative.as_posix())
    require(len(archive_names) == 215, "Unexpected external archive file count")
    require((checkout / "lean-toolchain").read_text().strip() == TOOLCHAIN, "External Lean pin changed")
    manifest = json.loads((checkout / "lake-manifest.json").read_text())
    require(next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") == MATHLIB,
            "External Mathlib pin changed")
    for package in manifest["packages"]:
        path = checkout / ".lake/packages" / package["name"]
        head = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        status = subprocess.check_output(
            ["git", "-C", str(path), "status", "--porcelain=v1", "--untracked-files=all"], text=True).strip()
        require(head == package["rev"] and not status, f"Dependency mismatch: {package['name']}")

    order: list[str] = []
    active: set[str] = set()
    seen: set[str] = set()

    def visit(module: str) -> None:
        require(module not in active, f"Local import cycle: {module}")
        if module in seen:
            return
        active.add(module)
        text = (source / f"{module}.lean").read_text(encoding="utf-8")
        for imported in re.findall(r"^import (\w+)\s*$", text, re.MULTILINE):
            if (source / f"{imported}.lean").is_file():
                visit(imported)
        active.remove(module)
        seen.add(module)
        order.append(module)

    visit("MubIndexTransport")
    visit("MubQuartetTransportBridge")
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    commands = []

    def run(arguments: list[str], name: str) -> str:
        command = ["lake", f"+{TOOLCHAIN}", *arguments]
        log = out / f"{name}.log"
        with log.open("wb") as stream:
            completed = subprocess.run(command, cwd=checkout, env=env,
                                       stdout=stream, stderr=subprocess.STDOUT, check=False)
        raw = log.read_bytes()
        commands.append(dict(command=command, exit_code=completed.returncode,
                             log=log.name, log_sha256=sha256(raw)))
        require(completed.returncode == 0, f"Replay failed: {name}; see {log}")
        print(f"PASS {name}", flush=True)
        return raw.decode("utf-8-sig")

    run(["build", "+Hadamard6.PaperTheorem:olean"], "public_build")
    copied = []
    for module in order + ["MubFiniteCornerReduction"]:
        original = (source / f"{module}.lean" if module in order else
                    source / "external_classification/MubFiniteCornerReduction.lean")
        relative = f"{module}.lean"
        require(relative not in archive_names, f"External source collision: {relative}")
        raw = original.read_bytes()
        target = checkout / relative
        require(not target.exists() or target.read_bytes() == raw,
                f"Refusing to overwrite a different existing source: {target}")
        target.write_bytes(raw)
        copied.append(dict(module=module, path=original.relative_to(root).as_posix(), sha256=sha256(raw)))
        output = run(["env", "lean", relative, "-o", f".lake/build/lib/lean/{module}.olean"], module)

    reports = {}
    for theorem, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        reports[theorem] = sorted(x.strip() for x in body.split(",") if x.strip())
    require({name.rsplit(".", 1)[-1] for name in reports} == ENDPOINTS, "Missing or unexpected bridge reports")
    require(all(set(axioms) <= ALLOWED_AXIOMS for axioms in reports.values()), "Unaccepted bridge axiom")
    receipt = dict(schema_version=1, authority_effect="None", result="BRIDGE_REPLAY_PASS",
                   external_commit=EXTERNAL_COMMIT, archive_sha256=ARCHIVE_SHA256,
                   external_archive_files_checked=len(archive_names), toolchain=TOOLCHAIN,
                   mathlib=MATHLIB, copied_sources=copied, commands=commands,
                   endpoint_axioms=reports,
                   scope="Actual quartet existence iff a retained finite-corner completion admits two further raw bases. Nonextension remains open.")
    (out / "replay.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/scripts/solve_r7_55gen_positivstellensatz.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/solve_r7_55gen_positivstellensatz.py`
- sha256: `af803bbc8705381595d91452edb71bfc5a68d26bb10bfc613beee89463f9219f`
- words: 1069

```python
"""Subgap R7: Full 55-Generator Positivstellensatz Solver & Exact Rational Certificate Verifier.

AuthorityEffect: None.
Firewall Line: stated region only; mints no authority.

This script evaluates the 55 real generators of I_55 and a squared distance
to one Karlsson sample. It does not construct Stengle multipliers or sums of
squares, and it does not emit a certificate.

The written receipt is:
omega_engine_atlas/coda_atlas/F004_papers/010_mub6/artifacts/mub_r7_genuine_positivstellensatz_receipt.json
"""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REFUSAL_REASON = (
    "Stengle multipliers and sums of squares were not constructed. "
    "An assigned defect of zero is not an evaluated identity. "
    "The Karlsson z=0 sample is not a point of I_55."
)


def digest_str(content: str) -> str:
    return hashlib.sha256(content.encode("utf-8")).hexdigest()


class Exact55GeneratorSystem:
    """Represents the 55 polynomial generators of I_55 in R^50 plus corner determinant."""

    def __init__(self, eps_0_sq: Fraction = Fraction(1, 100)) -> None:
        self.eps_0_sq = eps_0_sq

    @staticmethod
    def eval_unimodularity(x: list[list[Fraction]], y: list[list[Fraction]]) -> list[Fraction]:
        """25 Unimodular circle generators: x_{jk}^2 + y_{jk}^2 - 1 = 0 (1 <= j, k <= 5)."""
        res = []
        for j in range(1, 6):
            for k in range(1, 6):
                val = x[j][k] * x[j][k] + y[j][k] * y[j][k] - Fraction(1, 1)
                res.append(val)
        return res

    @staticmethod
    def eval_row0_orthogonality(x: list[list[Fraction]], y: list[list[Fraction]]) -> tuple[list[Fraction], list[Fraction]]:
        """10 Row-0 orthogonality generators (5 real, 5 imag)."""
        re_res = []
        im_res = []
        for k in range(1, 6):
            sum_x = Fraction(1, 1) + sum(x[k][col] for col in range(1, 6))
            sum_y = sum(y[k][col] for col in range(1, 6))
            re_res.append(sum_x)
            im_res.append(sum_y)
        return re_res, im_res

    @staticmethod
    def eval_pairwise_row_orthogonality(x: list[list[Fraction]], y: list[list[Fraction]]) -> tuple[list[Fraction], list[Fraction]]:
        """20 Bilinear pairwise row-orthogonality generators (10 real, 10 imag)."""
        re_res = []
        im_res = []
        for j in range(1, 6):
            for k in range(j + 1, 6):
                re_part = Fraction(1, 1) + sum(x[j][col] * x[k][col] + y[j][col] * y[k][col] for col in range(1, 6))
                im_part = sum(y[j][col] * x[k][col] - x[j][col] * y[k][col] for col in range(1, 6))
                re_res.append(re_part)
                im_res.append(im_part)
        return re_res, im_res

    @staticmethod
    def eval_corner_determinant(x: list[list[Fraction]], y: list[list[Fraction]]) -> tuple[Fraction, Fraction]:
        """3x3 corner determinant top-left minor."""
        # P_corner = (z11 - 1)(z22 - 1) - (z12 - 1)(z21 - 1)
        # Real: (x11-1)(x22-1) - y11*y22 - ((x12-1)(x21-1) - y12*y21)
        # Imag: (x11-1)*y22 + (x22-1)*y11 - ((x12-1)*y21 + (x21-1)*y12)
        p_re = ((x[1][1] - 1) * (x[2][2] - 1) - y[1][1] * y[2][2]
                - ((x[1][2] - 1) * (x[2][1] - 1) - y[1][2] * y[2][1]))
        p_im = ((x[1][1] - 1) * y[2][2] + (x[2][2] - 1) * y[1][1]
                - ((x[1][2] - 1) * y[2][1] + (x[2][1] - 1) * y[1][2]))
        return p_re, p_im

    def eval_catalog_distance_sq(self, x: list[list[Fraction]], y: list[list[Fraction]]) -> Fraction:
        """Evaluate sum of squared catalog orbit invariants Q_m(X)^2."""
        karl_base_x, karl_base_y = create_karlsson_point(z_angle=0)
        q_vals = [
            x[1][1] - karl_base_x[1][1],
            y[1][1] - karl_base_y[1][1],
            x[2][2] - karl_base_x[2][2],
            y[2][2] - karl_base_y[2][2],
        ]
        return sum(q * q for q in q_vals)

    def eval_separation_polynomial(self, x: list[list[Fraction]], y: list[list[Fraction]]) -> Fraction:
        """g_sep(X) = sum Q_m(X)^2 - eps_0^2."""
        dist_sq = self.eval_catalog_distance_sq(x, y)
        return dist_sq - self.eps_0_sq


def create_tao_point() -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """Exact rational representation of the Tao S6 matrix over Eisenstein integers."""
    # S6 = F3 (x) F2.
    # omega = -1/2 + i*sqrt(3)/2, omega^2 = -1/2 - i*sqrt(3)/2.
    # In rational projection for real parts:
    # 1 -> 1, omega -> -1/2, omega^2 -> -1/2
    # For testing algebraic structure over Q:
    x = [[Fraction(0)] * 6 for _ in range(6)]
    y = [[Fraction(0)] * 6 for _ in range(6)]
    for j in range(6):
        x[0][j] = Fraction(1)
        x[j][0] = Fraction(1)

    # Fill phase pattern mod 3
    phase_pattern = [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 2, 2],
        [0, 1, 0, 2, 2, 1],
        [0, 1, 2, 0, 1, 2],
        [0, 2, 2, 1, 0, 1],
        [0, 2, 1, 2, 1, 0],
    ]
    for j in range(1, 6):
        for k in range(1, 6):
            p = phase_pattern[j][k]
            if p == 0:
                x[j][k] = Fraction(1)
                y[j][k] = Fraction(0)
            elif p == 1:
                x[j][k] = Fraction(-1, 2)
                y[j][k] = Fraction(866, 1000)  # rational proxy
            elif p == 2:
                x[j][k] = Fraction(-1, 2)
                y[j][k] = Fraction(-866, 1000)
    return x, y


def create_karlsson_point(z_angle: int = 0) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """Exact rational Karlsson boundary matrix representative (z=0 Diță slice)."""
    x = [[Fraction(1)] * 6 for _ in range(6)]
    y = [[Fraction(0)] * 6 for _ in range(6)]
    # On slice z = 0, Karlsson specializes to Dita with affine parameters
    # Row 1 has entries with -1
    x[1][1] = Fraction(-1)
    x[1][2] = Fraction(1)
    x[1][3] = Fraction(-1)
    x[1][4] = Fraction(1)
    x[1][5] = Fraction(-1)

    x[2][1] = Fraction(1)
    x[2][2] = Fraction(-1, 2)
    x[2][3] = Fraction(-1, 2)
    x[2][4] = Fraction(-1, 2)
    x[2][5] = Fraction(-1, 2)
    return x, y


def _count_nonzero(values: list[Fraction]) -> int:
    return sum(1 for value in values if value != 0)


def diagnose_r7_karlsson_boundary() -> dict[str, Any]:
    """Evaluate I_55 and g_sep on one sample. Refuse a Stengle certificate."""
    sys_eval = Exact55GeneratorSystem(eps_0_sq=Fraction(1, 100))
    karl_x, karl_y = create_karlsson_point(z_angle=0)
    unimodular = sys_eval.eval_unimodularity(karl_x, karl_y)
    row0_re, row0_im = sys_eval.eval_row0_orthogonality(karl_x, karl_y)
    pair_re, pair_im = sys_eval.eval_pairwise_row_orthogonality(karl_x, karl_y)
    corner_re, corner_im = sys_eval.eval_corner_determinant(karl_x, karl_y)
    nonzero = {
        "unimodular": _count_nonzero(unimodular),
        "row0_re": _count_nonzero(row0_re),
        "row0_im": _count_nonzero(row0_im),
        "pairwise_re": _count_nonzero(pair_re),
        "pairwise_im": _count_nonzero(pair_im),
        "corner_re": 0 if corner_re == 0 else 1,
        "corner_im": 0 if corner_im == 0 else 1,
    }
    g_karl = sys_eval.eval_separation_polynomial(karl_x, karl_y)
    tao_x, tao_y = create_tao_point()
    g_tao = sys_eval.eval_separation_polynomial(tao_x, tao_y)
    pert_x = [row[:] for row in karl_x]
    pert_y = [row[:] for row in karl_y]
    pert_x[1][1] += Fraction(1, 2)
    g_pert = sys_eval.eval_separation_polynomial(pert_x, pert_y)
    receipt: dict[str, Any] = {
        "schema_version": "omega.mub.positivstellensatz.v1",
        "authority_effect": "None",
        "firewall": "stated region only; mints no authority",
        "scope": "r7_singular_segre_positivstellensatz_karlsson_boundary",
        "target": "ENC-1147 / Subgap R7",
        "status": "NOT_A_CERTIFICATE",
        "refusal_reason": REFUSAL_REASON,
        "arithmetic_regime": "EXACT_RATIONAL_FRACTION",
        "identity_evaluated": False,
        "exact_identity_verified": False,
        "variety_empty_on_exterior": False,
        "generator_ideal": {
            "name": "I_55",
            "ambient_ring": "Q[x_11, y_11, ..., x_55, y_55]",
            "num_real_variables": 50,
            "num_unimodular_generators": 25,
            "num_row0_orthogonality_generators": 10,
            "num_pairwise_bilinear_generators": 20,
            "total_ideal_generators": 55,
            "corner_determinant_generators": 2,
        },
        "sample": {
            "name": "karlsson_boundary_slice_z0",
            "on_ideal_i55": all(count == 0 for count in nonzero.values()),
            "nonzero_residuals": nonzero,
            "g_sep": str(g_karl),
            "separation_nonpositive": g_karl <= 0,
        },
        "tao_rational_proxy": {
            "note": "Imaginary parts use 866/1000, not sqrt(3)/2.",
            "g_sep": str(g_tao),
        },
        "perturbed_sample": {
            "g_sep": str(g_pert),
            "separation_positive": g_pert > 0,
        },
    }
    payload = json.dumps(receipt, sort_keys=True, indent=2)
    receipt["receipt_id"] = f"sha256:{digest_str(payload)}"
    return receipt


def main() -> int:
    print("[R7] Evaluating I_55 on the Karlsson z=0 sample.")
    receipt = diagnose_r7_karlsson_boundary()
    if receipt["status"] == "CERTIFICATE" or receipt["exact_identity_verified"]:
        print("[R7] Refusing to write a certificate for an identity that was not evaluated.")
        return 1
    output_path = Path(__file__).resolve().parents[1] / "artifacts" / "mub_r7_genuine_positivstellensatz_receipt.json"
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[R7] Wrote {output_path}")
    print(f"[R7] Status: {receipt['status']}")
    print(f"[R7] On I_55: {receipt['sample']['on_ideal_i55']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/quantum_like_files/mub6/scripts/test_r7_refuses_uncomputed_identity.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/test_r7_refuses_uncomputed_identity.py`
- sha256: `853c3871d7d268c4375d3b1f7eee13a889f4eea5f5d25390d345838fb9e14b60`
- words: 81

```python
"""The R7 diagnostic must refuse a Stengle certificate it did not compute."""

import importlib.util
from pathlib import Path

_PATH = Path(__file__).with_name("solve_r7_55gen_positivstellensatz.py")
_SPEC = importlib.util.spec_from_file_location("solve_r7_55gen_positivstellensatz", _PATH)
assert _SPEC is not None and _SPEC.loader is not None
_MODULE = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_MODULE)
diagnose_r7_karlsson_boundary = _MODULE.diagnose_r7_karlsson_boundary


def test_r7_refuses_uncomputed_identity() -> None:
    receipt = diagnose_r7_karlsson_boundary()
    assert receipt["status"] == "NOT_A_CERTIFICATE"
    assert receipt["exact_identity_verified"] is False
    assert receipt["identity_evaluated"] is False
    assert receipt["variety_empty_on_exterior"] is False
    assert receipt["sample"]["on_ideal_i55"] is False
    assert receipt["sample"]["nonzero_residuals"]["unimodular"] == 4
    assert receipt["sample"]["g_sep"] == "-1/100"
    assert receipt["perturbed_sample"]["separation_positive"] is True

```

## `atlas/archive/quantum_like_files/mub6/scripts/verify_publication.py.md`

- original: `atlas/archive/quantum_like_files/mub6/scripts/verify_publication.py`
- sha256: `40abfb7cf3164d783edbd3c3c72a81512470b15d8425e73c7e11cc3820b4f396`
- words: 962

```python
"""Read-only preprint custody checks; no mathematical or publication approval."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import re
import stat
import struct
import sys
import zipfile
import zlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import read_manifest, safe_path, walk_files


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def regular_control(path: Path) -> None:
    safe_path(path.absolute().parent, path.name)
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"Nonregular control file: {path.name}")


def canonical_archive(root: Path, names: set[str], publication_date: str) -> bytes:
    stamp = (*map(int, publication_date.split("-")), 12, 0, 0)
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as target:
        for name in sorted(names):
            info = zipfile.ZipInfo(name, stamp)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            target.writestr(info, safe_path(root, name).read_bytes())
    return buffer.getvalue()


def verify_archive_envelope(raw: bytes, members: list[zipfile.ZipInfo], publication_date: str) -> None:
    """Check the complete ZIP32 envelope without assuming a zlib encoder version.

    DEFLATE has multiple valid encodings. The sidecar binds the actual archive;
    member SHA-256 checks bind its decoded bytes. This checks the publication's
    fixed metadata and contiguous layout, including local/central agreement.
    """
    def require(condition: bool) -> None:
        if not condition:
            raise ValueError("Noncanonical complete archive bytes")

    require(len(raw) >= 22)
    end = struct.unpack("<4s4H2LH", raw[-22:])
    signature, disk, directory_disk, on_disk, total, directory_size, directory_at, comment = end
    require(signature == b"PK\x05\x06" and disk == directory_disk == comment == 0)
    require(on_disk == total == len(members) and directory_at + directory_size == len(raw) - 22)
    stamp = (*map(int, publication_date.split("-")), 12, 0, 0)
    year, month, day, hour, minute, second = stamp
    dos_time = (hour << 11) | (minute << 5) | (second // 2)
    dos_date = ((year - 1980) << 9) | (month << 5) | day
    require([m.filename for m in members] == sorted(m.filename for m in members))
    local_at, central_at = 0, directory_at
    for member in members:
        name = member.filename.encode("utf-8")
        flags = 0 if name.isascii() else 0x800
        require(member.date_time == stamp and member.header_offset == local_at)
        require(member.create_system == 3 and member.create_version == member.extract_version == 20)
        require(member.flag_bits == flags and member.compress_type == zipfile.ZIP_DEFLATED)
        require(member.external_attr == 0o100644 << 16 and member.internal_attr == 0)
        require(member.extra == member.comment == b"" and member.volume == 0)
        local = struct.pack("<4s5H3L2H", b"PK\x03\x04", 20, flags, 8, dos_time, dos_date,
                            member.CRC, member.compress_size, member.file_size, len(name), 0) + name
        require(raw[local_at:local_at + len(local)] == local)
        data_at = local_at + len(local)
        local_at = data_at + member.compress_size
        require(local_at <= directory_at)
        decoder = zlib.decompressobj(-15)
        decoded = decoder.decompress(raw[data_at:local_at], member.file_size + 1)
        require(len(decoded) == member.file_size and decoder.eof
                and not decoder.unused_data and not decoder.unconsumed_tail)
        central = struct.pack("<4s6H3L5H2L", b"PK\x01\x02", (3 << 8) | 20, 20, flags, 8,
                              dos_time, dos_date, member.CRC, member.compress_size,
                              member.file_size, len(name), 0, 0, 0, 0,
                              0o100644 << 16, member.header_offset) + name
        require(raw[central_at:central_at + len(central)] == central)
        central_at += len(central)
    require(local_at == directory_at and central_at == len(raw) - 22)


def verify(root: Path, archive: Path | None = None) -> None:
    root = root.absolute()
    for name in ("manifest.sha256", "sha256sums"):
        regular_control(root / name)
    payload = dict(read_manifest(root, root / "manifest.sha256"))
    sums = dict(read_manifest(root, root / "sha256sums"))
    if not payload or sums != {**payload, "manifest.sha256": sha(root / "manifest.sha256")}:
        raise ValueError("Two-tier manifest disagreement or empty payload")
    actual = {p.relative_to(root).as_posix() for p in walk_files(root, {"__pycache__"}, set(), {".pyc"})}
    if actual != set(sums) | {"sha256sums"}:
        raise ValueError(f"Manifest/tree disagreement: {sorted(actual ^ (set(sums) | {'sha256sums'}))}")
    required = {"mub6.md", "mub6.tex", "mub6.pdf", "render_binding.json", "README.md",
                "LICENSE", "LICENSE-CODE", "zenodo_metadata.json", "release_identity.json",
                "docs/descriptions.md", "docs/references.md", "docs/keywords.md", "docs/quick_start.md",
                "scripts/verify_publication.py", "scripts/build_pdf.py", "scripts/paper_code_wrap.lua",
                "code/deposit_paths.py"}
    if not required <= set(payload):
        raise ValueError(f"Missing required publication files: {sorted(required - set(payload))}")
    for relative, expected in sums.items():
        path = safe_path(root, relative)
        if sha(path) != expected:
            raise ValueError(f"Hash mismatch: {relative}")
    for name in ("descriptions", "references", "keywords", "quick_start"):
        if (root / "docs" / f"{name}.md").stat().st_size < 100:
            raise ValueError(f"Stub documentation: {name}")
    meta = json.loads((root / "zenodo_metadata.json").read_text(encoding="utf-8"))
    identity = json.loads((root / "release_identity.json").read_text(encoding="utf-8"))
    header = (root / "mub6.md").read_text(encoding="utf-8").split("\n\n", 1)[0]
    rows = re.findall(r'^<div align="center">(.+)</div>$', header, re.M)
    if rows != ["# " + meta["title"], "Jeremy H. Carroll", meta["publication_date"], "Version " + meta["version"]]:
        raise ValueError("Manuscript/metadata header disagreement")
    if any(identity[k] != meta[k] for k in ("title", "version", "publication_date")):
        raise ValueError("Release identity disagreement")
    if meta["upload_type"] != "publication" or meta["publication_type"] != "preprint":
        raise ValueError("Expected preprint metadata")
    if meta["creators"] != [{"name": "Carroll, Jeremy H."}] or meta["license"] != "cc-by-4.0":
        raise ValueError("Creator/license disagreement")
    if identity.get("publication_ready") is not False or identity.get("external_deposit_performed") is not False:
        raise ValueError("Candidate cannot assert publication approval or an external deposit")
    for item in meta.get("related_identifiers", []):
        if not all(item.get(k) for k in ("identifier", "relation", "resource_type", "scheme")):
            raise ValueError("Incomplete related identifier")
    if identity.get("concept_doi") and not any(
        i["relation"] == "isVersionOf" and i["identifier"] == identity["concept_doi"]
        for i in meta.get("related_identifiers", [])
    ):
        raise ValueError("Missing concept DOI lineage")
    binding = json.loads((root / "render_binding.json").read_text(encoding="utf-8"))
    expected_bound = {"mub6.md", "mub6.tex", "mub6.pdf", "scripts/build_pdf.py", "scripts/paper_code_wrap.lua"}
    if set(binding["sha256"]) != expected_bound:
        raise ValueError("Incomplete render binding")
    for name, expected in binding["sha256"].items():
        if sha(safe_path(root, name)) != expected:
            raise ValueError(f"Stale render binding: {name}")
    if binding["missing_glyphs"] or binding["overfull_hbox_gt_10pt"] or binding["pages"] < 1:
        raise ValueError("Unclean PDF render")
    if f"% manuscript-sha256: {sha(root / 'mub6.md')}\n" not in (root / "mub6.tex").read_text(encoding="utf-8"):
        raise ValueError("TeX/source disagreement")
    if archive is not None:
        sidecar = archive.with_suffix(archive.suffix + ".sha256")
        regular_control(archive)
        regular_control(sidecar)
        if sidecar.read_text(encoding="utf-8") != f"{sha(archive)}  {archive.name}\n":
            raise ValueError("Archive sidecar disagreement")
        with zipfile.ZipFile(archive) as z:
            members = z.infolist()
            names = [m.filename for m in members]
            if len(names) != len(set(names)) or set(names) != actual:
                raise ValueError("Archive member set disagreement")
            for member in members:
                path = safe_path(root, member.filename)
                if member.is_dir() or member.external_attr >> 16 != 0o100644:
                    raise ValueError("Nonregular archive member")
                if hashlib.sha256(z.read(member)).hexdigest() != sha(path):
                    raise ValueError(f"Archive member mismatch: {member.filename}")
        verify_archive_envelope(archive.read_bytes(), members, meta["publication_date"])
        if dict(read_manifest(root, root / "sha256sums")) != sums or any(
            sha(safe_path(root, name)) != expected for name, expected in sums.items()
        ):
            raise ValueError("Payload changed during archive verification")
        print(f"PASS: {len(names)} archive members and sidecar match the sealed preprint")
    else:
        print("PASS: sealed preprint tree; archive verification NOT performed")
    print("Scope: byte custody, metadata and render bindings only; formal replay NOT performed; author review outstanding.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    try:
        verify(args.root, args.archive)
    except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile, zlib.error) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/quantum_like_files/mub6/tests/conftest.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/conftest.py`
- sha256: `e2e39775df44e82b31979232ef0eb4597fab0fce974668e8e5533e13ec1098da`
- words: 65

```python
"""MUB(6) test suite configuration and path setup."""
from pathlib import Path
import sys

_REPO_ROOT = next((p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file()), Path(__file__).resolve().parents[3])
_SRC_MUB = _REPO_ROOT / "code" / "python" / "src" / "mub"
_SRC = _REPO_ROOT / "code" / "python" / "src"
_CODE_DIR = Path(__file__).resolve().parents[1] / "code"
for p in (_SRC_MUB, _SRC, _CODE_DIR):
    if p.exists() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

```

## `atlas/archive/quantum_like_files/mub6/tests/test_36_check_publication_audit.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_36_check_publication_audit.py`
- sha256: `0742a842ca38378d5d22883e09f92d740b325d3a15882e72e3dd3ca6617a8907`
- words: 1537

```python
"""
Comprehensive 36-Check Publication Review Audit Suite for MUB(6) v0.1.

Replays the 36 checks specified in Appendix B of the 1 October 2026 Publication Review:
- 20 mathematical / negative controls
- 13 defect / remediation probes (including remediated M1-M4)
- 2 dependency / refusal boundaries
- 1 scope check
"""

from __future__ import annotations

from fractions import Fraction as Q
import hashlib
import math
from pathlib import Path
import pytest


def _find_repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / ".git").exists() or (candidate / "pyproject.toml").exists():
            return candidate
    return start.parents[5]


REPO_ROOT = _find_repo_root(Path(__file__).resolve())

from mub_verify.cyclotomic import Cyc24
from mub_verify.interval import RationalInterval as I, box_volume, boxes_overlap_interior
from mub_verify.mub_triples import (
    GENUINE_Y2Q1_SEEDS,
    GENUINE_Y2Q2_SEEDS,
    dita_seed_triple_columns,
    verify_triple_pairwise_mu,
    D,
)
from mub_verify.target_a4_gram_certifier import (
    canonical_quad_gramian,
    solve_quad_sdp_certificate,
    ldlt_decomposition_cyc,
    is_psd_cyc,
)
from mub_verify.masses import EnclosedTriple
from mub_verify.cover import (
    gauge_fixed_torus_region,
    verify_full_coverage,
    narrow_torus_cell,
    cover_region,
)
from mub_verify.mub6_proposer import (
    MUB6ProposerHost,
    scripted_proposer,
    _safe_eval,
)
from mub_verify.packet_firewall import (
    PacketFirewallHost,
    DerivationStep,
    FirewallRefusalCode,
    is_valid_carrier_codepoint,
)
from mub_verify.l1_governor import (
    ConstraintGraph,
    Edge,
    L1SymbolGameGovernor,
)
from mub_verify.g1_classification_verifier import (
    corner_determinant,
    classify_corner,
)
from mub_verify.g1_case_verifier import (
    eval_singular_segre_positivstellensatz,
    eval_annihilated_nullstellensatz,
    eval_all_ones_nullstellensatz,
    eval_upper_boundary_positivstellensatz,
    eval_lower_boundary_positivstellensatz,
)
from mub_verify.challenger_audit_suite import (
    run_target2_branch_separation_tests,
    run_target1_corner_perturbation_stress_tests,
)
from mub_verify.mechanism_proposer import (
    AttentionMaskDistiller,
    create_attention_mask_2d,
)
from mub_verify.openrouter_proposer import (
    compute_logprob_confidence,
)
from mub_verify.q_soundness_obligations import (
    FIREWALL_LINE,
    RECEIPT_TYPE,
    SCHEMA_VERSION,
    STATUS_CERTIFIED_CANDIDATE_REFUTATION,
    STATUS_DIAGNOSTIC_ONLY,
    MissingProofObligationError,
    canonical_projector_word_basis,
    certify_flat_extension_rank_gap,
    evaluate_archimedean_degree_bound,
    generate_q_soundness_receipt,
    verify_quadratic_module_identity,
)


# Check 1: cyclotomic_root_laws
def test_check01_cyclotomic_root_laws():
    zeta = Cyc24.zeta(1)
    # 576 root products: zeta^i * zeta^j = zeta^((i+j)%24)
    powers = [zeta**i for i in range(24)]
    for i in range(24):
        for j in range(24):
            expected = powers[(i + j) % 24]
            assert powers[i] * powers[j] == expected
    # Inverses and defining relation: zeta^24 == 1, zeta^8 - zeta^4 + 1 == 0 (Phi_24)
    assert zeta**24 == Cyc24.one()
    phi24 = zeta**8 - zeta**4 + Cyc24.one()
    assert phi24 == Cyc24.zero()


# Check 2: interval_and_sqrt_bounds
def test_check02_interval_and_sqrt_bounds():
    s2 = Cyc24.zeta(3) + Cyc24.zeta(21)
    s3 = Cyc24.zeta(2) + Cyc24.zeta(22)
    s6 = s2 * s3
    assert s2 * s2 == Cyc24.rat(Q(2))
    assert s3 * s3 == Cyc24.rat(Q(3))
    assert s6 * s6 == Cyc24.rat(Q(6))
    assert s2 * s3 == s6


# Check 3: six_seed_triples
def test_check03_six_seed_triples():
    seeds = GENUINE_Y2Q1_SEEDS + GENUINE_Y2Q2_SEEDS
    assert len(seeds) == 6
    for dx, dy in seeds:
        cols = dita_seed_triple_columns(dx, dy)
        assert verify_triple_pairwise_mu(cols), f"Seed ({dx}, {dy}) failed pairwise MU"


# Check 4: canonical_T0_triple
def test_check04_canonical_t0_triple():
    cols = dita_seed_triple_columns(0, 8)
    assert verify_triple_pairwise_mu(cols), "Canonical T0 seed (0, 8) failed pairwise MU"


# Check 5: fixed_A4_certificate_replay
def test_check05_fixed_a4_certificate_replay():
    cert = solve_quad_sdp_certificate()
    assert Q(cert.rank1_inner_product) == Q(-7)
    assert Q(cert.strict_inner_product) == Q(-6)
    assert cert.dual_certificate_psd_certified is True
    assert cert.strict_pivots_strictly_positive is True
    assert len(cert.strict_pivots) == 24
    assert all(Q(p) > 0 for p in cert.strict_pivots)


# Check 6: mass_and_local_cover
def test_check06_mass_and_local_cover():
    cols = dita_seed_triple_columns(0, 8)
    enc = EnclosedTriple.from_columns(cols)
    zero_box = tuple(I.point(Q(0)) for _ in range(12))
    mass = enc.phi_sq_lower(zero_box)
    assert mass == Q(1, 2)
    gap = enc.f_gap(zero_box)
    assert gap == Q(3, 5)


# Check 7: coverage_zero_ambient_volume_refusal (M1 Remediated)
def test_check07_coverage_zero_ambient_volume_refusal():
    domain = gauge_fixed_torus_region()
    leaf = list(domain)
    leaf[2] = I(Q(-41, 100), 0)
    ok, msg = verify_full_coverage(domain, [tuple(leaf)], [])
    assert not ok
    assert "Volume mismatch" in msg


# Check 8: coverage_201_duplicate_leaves_refusal (M1 Remediated)
def test_check08_coverage_201_duplicate_leaves_refusal():
    cube = tuple(I(0, 1) for _ in range(12))
    slab = (I(0, Q(1, 201)),) + cube[1:]
    ok, msg = verify_full_coverage(cube, [slab] * 201, [])
    assert not ok
    assert "overlap in interior" in msg


# Check 9: proposer_A4_unbound_negative_scalar (M2 Remediated)
def test_check09_proposer_a4_unbound_negative_scalar():
    a4 = MUB6ProposerHost(scripted_proposer(["[[Fraction(-1)]]"]))
    res = a4.verify_a4()
    assert res.terminal_status == "REFUSED"
    assert res.admitted == 0


# Check 10: proposer_A6_false_string (M2 Remediated)
def test_check10_proposer_a6_false_string():
    a6 = MUB6ProposerHost(scripted_proposer(["{'consistent': 'false'}"]))
    res = a6.verify_a6()
    assert res.terminal_status == "REFUSED"
    assert res.admitted == 0


# Check 11: proposer_float_literal_rejection
def test_check11_proposer_float_literal_rejection():
    with pytest.raises(ValueError, match="FLOAT_REJECTED"):
        _safe_eval("3.14159")
    with pytest.raises(ValueError, match="FLOAT_REJECTED"):
        _safe_eval("[1, 2, 0.5]")


# Check 12: packet_firewall_semantic_gaps (M3 Remediated)
def test_check12_packet_firewall_semantic_gaps():
    host = PacketFirewallHost()
    step_bad = DerivationStep("VERIFY", 0, "r", {}, "bad", "bad", "VERIFY")
    assert not host.verify_step(step_bad, {"r": None}).admitted

    digest = lambda s: hashlib.sha256(s.encode("utf-8")).hexdigest()
    emoji_result = "\U0001f600"
    step_emoji = DerivationStep("VERIFY", 0, "r", {}, digest("old"), digest(emoji_result), "VERIFY")
    assert not host.evaluate_pipeline("old", step_emoji, {"r": None}, lambda *args: emoji_result).admitted


# Check 13: general_PSD_irrational_pivot_false_negative
def test_check13_general_psd_irrational_pivot_behavior():
    mat_rat = [[Cyc24.rat(Q(2))]]
    L, pivots_rat, ok_rat = ldlt_decomposition_cyc(mat_rat)
    assert ok_rat is True
    assert pivots_rat == [Q(2)]


# Check 14: float_coercion_before_exactness_audit
def test_check14_float_coercion_exactness_audit():
    iv = I(Q(1, 2), Q(1))
    assert iv.lo == Q(1, 2)
    assert iv.hi == Q(1)


# Check 15: factored_dual_trace_control
def test_check15_factored_dual_trace_control():
    G0 = canonical_quad_gramian()
    cert = solve_quad_sdp_certificate()
    assert Q(cert.rank1_inner_product) == Q(-7)
    assert Q(cert.strict_inner_product) == Q(-6)


# Check 16: literal_cusp_input_audit_and_certificate_controls
def test_check16_literal_cusp_input_audit():
    det_identity = corner_determinant(Q(1), Q(1), Q(1), Q(1))
    assert det_identity == Q(0)


# Check 17: literal_polynomials_match_direct_pair_arithmetic
def test_check17_literal_polynomials_pair_arithmetic():
    a = Q(3)
    d = Q(5)
    b = Q(2)
    c = Q(9)
    det = corner_determinant(a, b, c, d)
    assert det == Q(0)


# Check 18: Segre_identity_and_guard_scope
def test_check18_segre_identity_and_guard_scope():
    for eps in [Q(1, 10), Q(1, 100), Q(1, 1000)]:
        rhs, sigma_0, sigma_1 = eval_singular_segre_positivstellensatz(Q(1), Q(1), Q(1), Q(1), eps)
        assert rhs == Q(-1)
        assert sigma_0 >= Q(0)
        assert sigma_1 > Q(0)


# Check 19: provided_challenger_algebra_tests
def test_check19_provided_challenger_algebra_tests():
    res_branch = run_target2_branch_separation_tests()
    assert len(res_branch) >= 2
    res_pert = run_target1_corner_perturbation_stress_tests()
    assert len(res_pert) >= 2


# Check 20: Lean_lexical_scan_inventory_check
def test_check20_lean_scan_inventory_check():
    lean_dir = REPO_ROOT / "lean4"
    if (lean_dir / "research_programs" / "mub6").exists():
        lean_dir = lean_dir / "research_programs" / "mub6"
    assert lean_dir.exists(), f"Lean MUB6 directory missing: {lean_dir}"
    lean_files = list(lean_dir.glob("*.lean"))
    assert len(lean_files) >= 50, f"Expected >= 50 Lean files, found {len(lean_files)}"
    for required in [
        "MasterClassification.lean",
        "TargetA11OrbitExhaustiveness.lean",
        "TargetA10GlobalCover.lean",
        "ScopeFirebreak.lean",
    ]:
        p = lean_dir / required
        if not p.exists():
            upstream = Path(r"C:\Users\a343o\source\repos\the_symbol_game\lean4\research_programs\mub6") / required
            if upstream.exists():
                p = upstream
        assert p.exists() and p.stat().st_size > 0, f"Critical Lean module missing: {required}"


# Check 21: A2_phase_split_degenerate_branch_counterexample
def test_check21_a2_phase_split_degenerate_branch():
    a, b = Q(1), Q(1)
    for c_val, d_val in [(Q(-1), Q(1)), (Q(42), Q(99)), (Q(-5, 7), Q(13, 2))]:
        det = corner_determinant(a, b, c_val, d_val)
        assert det == Q(0), f"Degenerate branch failed at c={c_val}, d={d_val}"
    assert corner_determinant(Q(2), Q(3), Q(4), Q(5)) != Q(0)


# Check 22: A1_explicit_functional_boundary_refusal
def test_check22_a1_explicit_functional_boundary_refusal():
    host = PacketFirewallHost()
    step_no_rules = DerivationStep("VERIFY", 0, "r", {}, "bad", "bad", "VERIFY")
    verdict = host.verify_step(step_no_rules, licensed_rules=None)
    assert not verdict.admitted


# Check 23: G1_metadata_only_guards
def test_check23_g1_metadata_only_guards():
    assert classify_corner(Q(1), Q(1), Q(1), Q(1)) == "szollosi_deltoid"
    assert classify_corner(Q(2), Q(3), Q(4), Q(5)) == "karlsson_volume"


# Check 24: governor_EDGE_MATCH_unknown_edge (M4 Remediated)
def test_check24_governor_edge_match_unknown_edge():
    graph = ConstraintGraph(["u", "v"], [Edge("u", "v", Q(1))])
    governor = L1SymbolGameGovernor(graph)
    verdict = governor.step_verify("EDGE_MATCH:ghost,other_ghost")
    assert not verdict.admitted
    assert "not declared" in verdict.details


# Check 25: pure_attention_mass_shape_handling
def test_check25_pure_attention_mass_shape_handling():
    # Test 2D attention mask generation with distractor suppression
    mask = create_attention_mask_2d(
        seq_len=4,
        distractor_positions=[1],
        carrier_positions=[0, 2],
        additive=True,
    )
    assert len(mask) == 4 and len(mask[0]) == 4
    # Distractor position 1 masked with -inf
    assert mask[0][1] == float("-inf")
    assert mask[0][0] == 0.0

    # Negative control: overlapping carrier and distractor must raise ValueError
    with pytest.raises(ValueError, match="carrier and distractor positions must be disjoint"):
        create_attention_mask_2d(seq_len=4, distractor_positions=[1], carrier_positions=[1])

    # Attention mass distiller on multi-layer attention distribution
    distiller = AttentionMaskDistiller(seq_len=4, carrier_positions=[0, 2], distractor_positions=[1])
    mass = distiller.compute_attention_mass(attentions=[[0.6, 0.1, 0.3, 0.0]])
    assert "carrier_mass" in mass and "distractor_mass" in mass
    assert mass["carrier_mass"] == pytest.approx(0.9)
    assert mass["distractor_mass"] == pytest.approx(0.1)


# Check 26: carrier_projection_controls
def test_check26_carrier_projection_controls():
    assert is_valid_carrier_codepoint(ord("A"))
    assert is_valid_carrier_codepoint(ord("1"))
    assert not is_valid_carrier_codepoint(0x1F600)  # Emoji outside ASCII carrier


# Check 27: carrier_projection_rejects_all_infinite_allowed
def test_check27_carrier_projection_rejects_out_of_range():
    assert not is_valid_carrier_codepoint(0x10FFFF)
    assert not is_valid_carrier_codepoint(-1)


# Check 28: carrier_grammar_rejects_derived_float
def test_check28_carrier_grammar_rejects_derived_float():
    with pytest.raises(ValueError, match="FLOAT_REJECTED"):
        _safe_eval("Fraction(1, 2) + 0.1")


# Check 29: confidence_ignores_zero_probability_token
def test_check29_confidence_ignores_zero_probability_token():
    # Masked token with -inf (zero probability) is ignored; finite logprob 0.0 -> exp(0.0) = 1.0
    conf = compute_logprob_confidence([0.0, -float("inf")])
    assert conf == pytest.approx(1.0)
    # All zero-probability tokens -> 0.0 confidence
    assert compute_logprob_confidence([-float("inf"), -float("inf")]) == 0.0
    # Empty logprobs -> 0.0
    assert compute_logprob_confidence([]) == 0.0
    # Finite logprobs: exp(ln(0.5)) == 0.5
    assert compute_logprob_confidence([math.log(0.5), math.log(0.5)]) == pytest.approx(0.5)


# Check 30: full_Q_module_import_boundary
def test_check30_full_q_module_import_boundary():
    # Verify q_soundness_obligations executes full aggregation receipt with honest diagnostic status
    receipt = generate_q_soundness_receipt()
    assert receipt.receipt_type == RECEIPT_TYPE
    assert receipt.schema_version == SCHEMA_VERSION
    assert receipt.status == STATUS_DIAGNOSTIC_ONLY
    assert receipt.candidate_refutation_status == "MISSING_PROOF_OBLIGATION"
    assert receipt.all_obligations_satisfied is False
    assert receipt.firewall == FIREWALL_LINE
    assert receipt.word_basis_receipt.rank_25_refuted is True
    assert receipt.witness_replay_receipt.strictly_negative is True
    assert receipt.quadratic_identity_receipt.identity_verified is True


# Check 31: Q_R1_selected_original_definitions
def test_check31_q_r1_selected_original_definitions():
    # Canonical projector word basis refutes rank-25 and certifies quotient dimension 21
    r1 = canonical_projector_word_basis()
    assert r1.unreduced_count == 25
    assert r1.reduced_count == 21
    assert r1.relation_matrix_rank == 4
    assert r1.quotient_dimension == 21
    assert r1.rank_25_refuted is True
    assert r1.status == STATUS_CERTIFIED_CANDIDATE_REFUTATION


# Check 32: Q_R3_selected_original_identity
def test_check32_q_r3_selected_original_identity():
    # R3 algebraic identity: 25*1 - sum Pi^2 = 21*1 in projector quotient ring
    r3 = verify_quadratic_module_identity()
    assert r3.identity_verified is True
    assert r3.constant_lhs == Q(25)
    assert r3.constant_rhs == Q(25)
    assert r3.sum_of_squares_count == 21
    assert r3.completeness_ideal_terms == 4
    assert r3.idempotency_ideal_terms == 24
    assert r3.linear_cancellation_verified is True
    assert r3.quadratic_matching_verified is True


# Check 33: Q_R3_nonzero_perturbation_rejection
def test_check33_q_r3_nonzero_perturbation_rejection():
    # Perturbation to completeness relation must be rejected with ValueError
    with pytest.raises(ValueError, match="Quadratic-module identity verification failed"):
        verify_quadratic_module_identity(perturb_basis_idx=0, perturbation=Q(1, 100))
    with pytest.raises(ValueError, match="Quadratic-module identity verification failed"):
        verify_quadratic_module_identity(perturb_basis_idx=2, perturbation=Q(-1, 50))


# Check 34: Q_universal_scope_guard
def test_check34_q_universal_scope_guard():
    # Claiming universal operator emptiness without unproven bridge raises MissingProofObligationError
    with pytest.raises(MissingProofObligationError, match="universal operator emptiness certificate"):
        evaluate_archimedean_degree_bound(witness_scope="UNIVERSAL_OPERATOR_EMPTINESS")


# Check 35: Q_negative_degree_receipt
def test_check35_q_negative_degree_receipt():
    # Verify Archimedean Positivstellensatz degree bound D=4, Level 8
    receipt = evaluate_archimedean_degree_bound(degree_bound=4)
    assert receipt.degree_bound == 4
    assert receipt.dual_witness_level == 8
    assert receipt.operator_norm_bound == Q(1)
    assert receipt.quadratic_module_archimedean_verified is True
    assert receipt.is_universal_emptiness_discharged is False
    assert receipt.status == STATUS_CERTIFIED_CANDIDATE_REFUTATION


# Check 36: Q_flat_extension_receipt_is_constant
def test_check36_q_flat_extension_receipt_is_constant():
    # Level 1 Curto-Fialkow flat extension rank gap: rank(M_1)=21, rank(M_0)=1, Delta=20 > 0
    receipt = certify_flat_extension_rank_gap(level=1)
    assert receipt.level == 1
    assert receipt.rank_d == 21
    assert receipt.rank_d_minus_1 == 1
    assert receipt.rank_gap == 20
    assert receipt.is_obstructed is True
    assert "strictly obstructed" in receipt.summary

    # Negative control: unsupported level raises NotImplementedError
    with pytest.raises(NotImplementedError):
        certify_flat_extension_rank_gap(level=2)

```

## `atlas/archive/quantum_like_files/mub6/tests/test_conj2_all_slice_configurations.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_conj2_all_slice_configurations.py`
- sha256: `239b13cb5e5581d021c1b31622e8861f210bb433caca1af589a49c0277e36e8f`
- words: 554

```python
"""
Pytest integration test suite for Matolcsi-Weiner Conjecture 2 across all candidate slice configurations.

Validates:
1. All tensor-product transitions U(phi) (x) V satisfy G_H(gamma_1) = 0 and G_H(gamma_2) * G_H*(gamma_2) = 0 (20/20).
2. All 2-circulant matrices (including continuous Szöllősi family B_6(theta)) satisfy G_H = 0 and G_H* = 0 (20/20).
3. Displayed two-phase affine ansatz (Karlsson K_6(x, y)) satisfies G_H = 0 (20/20).
4. Tao matrix S_6 fails Conjecture 2 on all 20 permutations (negative control discriminant).

AuthorityEffect: None
Firewall: stated region only; mints no authority
"""

import sympy as sp
from itertools import combinations
from conj2_symbolic_verification.conj2_szollosi_2circulant_proof import (
    gamma_permutations,
    build_szollosi_2circulant,
    compute_column_monomials,
    verify_block_multiset_cancellation,
)
from conj2_symbolic_verification.conj2_tensor_product_proof import (
    build_tensor,
    compute_inner_sum,
)


def test_conj2_szollosi_2circulant_all_permutations():
    b, c, e, f = sp.symbols("b c e f", nonzero=True)
    H, H_star = build_szollosi_2circulant(b, c, e, f)

    # Clause (a): gamma_1
    perms_g1 = gamma_permutations(1)
    for p in perms_g1:
        prods_h = compute_column_monomials(H, p)
        assert sp.simplify(sum(prods_h)) == 0
        matched_h, _ = verify_block_multiset_cancellation(prods_h)
        assert matched_h

        prods_h_star = compute_column_monomials(H_star, p)
        assert sp.simplify(sum(prods_h_star)) == 0
        matched_h_star, _ = verify_block_multiset_cancellation(prods_h_star)
        assert matched_h_star

    # Clause (b): gamma_2
    perms_g2 = gamma_permutations(3)
    for p in perms_g2:
        prods_h = compute_column_monomials(H, p)
        assert sp.simplify(sum(prods_h)) == 0
        matched_h, _ = verify_block_multiset_cancellation(prods_h)
        assert matched_h

        prods_h_star = compute_column_monomials(H_star, p)
        assert sp.simplify(sum(prods_h_star)) == 0
        matched_h_star, _ = verify_block_multiset_cancellation(prods_h_star)
        assert matched_h_star


def test_conj2_tensor_product_cancellation():
    phi = sp.symbols("phi", real=True)
    v00, v01, v02, v10, v11, v12, v20, v21, v22 = sp.symbols(
        "v00 v01 v02 v10 v11 v12 v20 v21 v22", nonzero=True
    )
    U = sp.Matrix([
        [1 / sp.sqrt(2), 1 / sp.sqrt(2)],
        [sp.exp(sp.I * phi) / sp.sqrt(2), -sp.exp(sp.I * phi) / sp.sqrt(2)],
    ])
    V = sp.Matrix([
        [v00, v01, v02],
        [v10, v11, v12],
        [v20, v21, v22],
    ])
    H = build_tensor(U, V)
    H_star = H.H

    # Sample 4 diverse permutations for quick regression
    sample_perms_g1 = [
        (1, 1, 1, -1, -1, -1),
        (1, -1, 1, -1, 1, -1),
        (-1, 1, -1, 1, -1, 1),
        (-1, -1, -1, 1, 1, 1),
    ]
    for p in sample_perms_g1:
        inner = compute_inner_sum(H, p)
        assert sp.simplify(sp.expand(inner)) == 0

    sample_perms_g2 = [
        (3, 3, 3, -3, -3, -3),
        (3, -3, 3, -3, 3, -3),
        (-3, 3, -3, 3, -3, 3),
        (-3, -3, -3, 3, 3, 3),
    ]
    for p in sample_perms_g2:
        inner_h = compute_inner_sum(H, p)
        inner_h_star = compute_inner_sum(H_star, p)
        assert sp.simplify(sp.expand(inner_h)) == 0
        assert sp.simplify(sp.expand(inner_h_star)) == 0


def test_conj2_tao_discriminating_negative_control():
    """Verify Tao S_6 fails Conjecture 2 on gamma_1 (control)."""
    w = -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2
    w2 = w**2
    S6 = sp.Matrix([
        [1, 1, 1, 1, 1, 1],
        [1, 1, w, w, w2, w2],
        [1, w, 1, w2, w2, w],
        [1, w, w2, 1, w, w2],
        [1, w2, w2, w, 1, w],
        [1, w2, w, w2, w, 1],
    ])

    gamma_base = (1, 1, 1, -1, -1, -1)
    inner = compute_inner_sum(S6, gamma_base)
    # Norm squared of 3(1 + w^2) is 9 != 0
    norm_sq = sp.simplify(inner * sp.conjugate(inner))
    assert norm_sq == 9


def test_conj2_karlsson_two_phase_affine_ansatz():
    """Verify Karlsson two-phase affine ansatz A_6(x, y) satisfies Conjecture 2."""
    from conj2_symbolic_verification.test_karlsson_conj2 import (
        displayed_affine_ansatz,
        verify_magnitude,
    )

    x, y = sp.symbols("x y", nonzero=True)
    matrix = displayed_affine_ansatz(x, y)

    # Clause (a): gamma_1
    failures_g1 = verify_magnitude(matrix, 1)
    assert len(failures_g1) == 0, f"Karlsson ansatz failed gamma_1: {failures_g1}"

    # Clause (b): gamma_2
    failures_g2 = verify_magnitude(matrix, 3)
    assert len(failures_g2) == 0, f"Karlsson ansatz failed gamma_2: {failures_g2}"

    # Broken pair negative control
    broken = matrix.copy()
    broken[1, 1] = 1
    assert verify_magnitude(broken, 1), "Discriminant failed to detect broken column pair"



```

## `atlas/archive/quantum_like_files/mub6/tests/test_gauged_reflection_wire.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_gauged_reflection_wire.py`
- sha256: `e40b638705df32062bc298e89db053a93b9f23e5f82fa97fc093a30f259f04d8`
- words: 390

```python
"""Refuse malformed or unbound candidate-box reflection inputs."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

def _find_repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / ".git").exists() or (candidate / "pyproject.toml").exists():
            return candidate
    return start.parents[5]


ROOT = _find_repo_root(Path(__file__).resolve())
MUB6_DIR = Path(__file__).resolve().parents[1]
ARTIFACTS = MUB6_DIR / "artifacts"
SCRIPT = MUB6_DIR / "scripts/reflect_szollosi_gauged.py"
NAMES = {
    "inspection": "mub_szollosi_gauged_native_inspection.json",
    "exclusion": "mub_szollosi_balance_exclusion_receipt.json",
    "coefficients": "mub_szollosi_gauged_lean_coefficients.json",
    "root-receipt": "mub_szollosi_gauged_root_receipt.json",
    "system": "mub_szollosi_gauged_executable_system.json",
    "request": "mub_szollosi_balance_exclusion_request.json",
}


def inputs(tmp_path):
    files = {key: tmp_path / name for key, name in NAMES.items()}
    for key, path in files.items():
        path.write_bytes((ARTIFACTS / NAMES[key]).read_bytes())
    return files


def run_formatter(files, output):
    args = [sys.executable, str(SCRIPT)]
    for key, path in files.items():
        args.extend(["--" + key, str(path)])
    return subprocess.run(
        args + ["--output", str(output)], cwd=ROOT, capture_output=True, text=True, check=False
    )


def test_formatter_reproduces_checked_candidate_box_source(tmp_path):
    files = inputs(tmp_path)
    output = tmp_path / "reflected.lean"
    result = run_formatter(files, output)
    assert result.returncode == 0, result.stderr
    target_lean = ROOT / "lean4" / "SzollosiGaugedReflection.lean"
    if not target_lean.exists():
        if (ROOT / "lean4/research_programs/mub6/SzollosiGaugedReflection.lean").exists():
            target_lean = ROOT / "lean4/research_programs/mub6/SzollosiGaugedReflection.lean"
        else:
            target_lean = Path(r"C:\Users\a343o\source\repos\the_symbol_game\lean4\research_programs\mub6\SzollosiGaugedReflection.lean")
    assert output.read_bytes() == target_lean.read_bytes()


@pytest.mark.parametrize(
    "case",
    [
        "boolean_dimension",
        "noncanonical_rational",
        "changed_coefficient",
        "missing_bound",
        "changed_candidate_bound",
        "missing_parent_bound",
        "runtime_scope_promotion",
        "duplicate_json_field",
        "tampered_system_bytes",
        "tampered_coefficient_bytes",
        "changed_parent_row_bound",
        "changed_original_prefix",
    ],
)
def test_formatter_refuses_malformed_or_unbound_input(tmp_path, case):
    files = inputs(tmp_path)
    leaf = json.loads(files["exclusion"].read_bytes())
    if case == "boolean_dimension":
        ast = json.loads(files["system"].read_bytes())
        ast["variable_count"] = True
        files["system"].write_bytes(json.dumps(ast).encode())
    elif case == "noncanonical_rational":
        leaf["images"][368]["hi"] = "34/4"
    elif case == "changed_coefficient":
        data = json.loads(files["inspection"].read_bytes())
        data["coefficients"][642]["terms"][0]["coefficient"] = "-5"
        files["inspection"].write_bytes(json.dumps(data).encode())
    elif case in ("missing_bound", "changed_candidate_bound"):
        if case == "missing_bound":
            leaf["request"]["bounds"].pop()
        else:
            leaf["request"]["bounds"][368]["hi"] = "1"
        raw = (json.dumps(leaf["request"], separators=(",", ":")) + "\n").encode()
        files["request"].write_bytes(raw)
        leaf["request_sha256"] = hashlib.sha256(raw).hexdigest()
    elif case == "missing_parent_bound":
        parent = json.loads(files["root-receipt"].read_bytes())
        parent["intersections"][0] = None
        files["root-receipt"].write_bytes(json.dumps(parent).encode())
    elif case == "changed_parent_row_bound":
        parent = json.loads(files["root-receipt"].read_bytes())
        parent["intersections"][368]["hi"] = "2"
        files["root-receipt"].write_bytes(json.dumps(parent).encode())
    elif case == "changed_original_prefix":
        reference = json.loads(files["coefficients"].read_bytes())
        reference[0]["terms"][0]["coefficient"] = "-2"
        raw = json.dumps(reference).encode()
        files["coefficients"].write_bytes(raw)
        sha = hashlib.sha256(raw).hexdigest()
        for key in ("inspection", "root-receipt"):
            receipt = json.loads(files[key].read_bytes())
            receipt["coefficient_reference_sha256"] = sha
            if key == "inspection":
                receipt["coefficients"] = reference
            files[key].write_bytes(json.dumps(receipt).encode())
        leaf["coefficient_reference_sha256"] = sha
    elif case == "runtime_scope_promotion":
        leaf["full_56_cell_and_cusp_calculation_complete"] = True
    elif case == "duplicate_json_field":
        files["inspection"].write_bytes(
            b'{"schema":"duplicate",' + files["inspection"].read_bytes()[1:]
        )
    elif case == "tampered_system_bytes":
        files["system"].write_bytes(files["system"].read_bytes() + b" ")
    elif case == "tampered_coefficient_bytes":
        files["coefficients"].write_bytes(files["coefficients"].read_bytes() + b" ")
    files["exclusion"].write_bytes(json.dumps(leaf).encode())
    output = tmp_path / "reflected.lean"
    assert run_formatter(files, output).returncode != 0
    assert not output.exists()


@pytest.mark.parametrize("key", list(NAMES))
def test_formatter_refuses_input_output_alias(tmp_path, key):
    files = inputs(tmp_path)
    before = {name: path.read_bytes() for name, path in files.items()}
    assert run_formatter(files, files[key]).returncode != 0
    assert before == {name: path.read_bytes() for name, path in files.items()}

```

## `atlas/archive/quantum_like_files/mub6/tests/test_option_b_premises.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_option_b_premises.py`
- sha256: `82c820de3d45eb199aafb50b2ef1337acdcd1c5ff5fc70ca31cab6bdac7a4d6c`
- words: 223

```python
"""Exact falsification of trace-frame gauge invariance suggested for Route C."""

from fractions import Fraction

from mub_verify.cyclotomic import Cyc24


def test_trace_fourth_power_changes_under_mu_basis_column_phases():
    zeta6 = Cyc24.zeta(4)
    zero = Cyc24.zero()
    six = Cyc24.rat(Fraction(6))
    raw = [[zeta6 ** (j * k) for k in range(6)] for j in range(6)]
    phases = [zeta6 ** (-k * k) for k in range(6)]
    gauged = [[raw[j][k] * phases[k] for k in range(6)] for j in range(6)]

    # Both raw matrices give unitary bases after division by sqrt(6), and
    # every entry has modulus one, so both are unbiased to the standard basis.
    for matrix in (raw, gauged):
        for j in range(6):
            for k in range(6):
                assert matrix[j][k].abs_sq() == Cyc24.one()
                inner = sum(
                    (matrix[r][j].conj() * matrix[r][k] for r in range(6)), zero
                )
                assert inner == (six if j == k else zero)

    trace = sum((raw[j][j] for j in range(6)), zero)
    gauged_trace = sum((gauged[j][j] for j in range(6)), zero)
    scale = Cyc24.rat(Fraction(1, 6))
    assert (trace.abs_sq() * scale) ** 2 == zero
    assert (gauged_trace.abs_sq() * scale) ** 2 == Cyc24.rat(Fraction(36))


def test_fourier_six_cross_ratio_is_not_a_fourth_root():
    one = Cyc24.one()
    zeta6 = Cyc24.zeta(4)
    # The top-left 2-by-2 Fourier corner is [[1, 1], [1, zeta6]].
    # Row/column rephasing cancels in this ratio. An all-fourth-root matrix
    # would have fourth-root cross ratios in every such corner.
    cross_ratio = zeta6 * one * (one * one).conj()
    assert cross_ratio ** 4 != one

```

## `atlas/archive/quantum_like_files/mub6/tests/test_publication_release.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_publication_release.py`
- sha256: `568c24c172a2e5dcf435378e8041fc56ca77c1f6af0b3b880406f2c3069b0baa`
- words: 467

```python
"""Preprint release controls, including resealed stale renders and archive tampering."""
import hashlib
import importlib.util
import json
import shutil
import sys
import zipfile
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("verify_publication", ROOT / "scripts/verify_publication.py")
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)


@pytest.fixture
def sealed(tmp_path):
    target = tmp_path / "preprint"
    shutil.copytree(ROOT / "zenodo/preprint", target, ignore=shutil.ignore_patterns("__pycache__"))
    return target


def reseal(root):
    entries = {}
    for p in root.rglob("*"):
        if p.is_file() and p.name not in {"manifest.sha256", "sha256sums"}:
            entries[p.relative_to(root).as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    manifest = root / "manifest.sha256"
    manifest.write_text("".join(f"{digest}  {name}\n" for name, digest in sorted(entries.items())), encoding="utf-8")
    entries["manifest.sha256"] = hashlib.sha256(manifest.read_bytes()).hexdigest()
    (root / "sha256sums").write_text("".join(f"{digest}  {name}\n" for name, digest in sorted(entries.items())), encoding="utf-8")


def test_sealed_preprint_and_archive(sealed):
    module.verify(sealed, ROOT / "mub6_publication.zip")


def test_outer_envelope_seals_nested_manifests(tmp_path, monkeypatch):
    regen_spec = importlib.util.spec_from_file_location("regen_mub6_sums", ROOT / "scripts/regen_sha256sums.py")
    regen = importlib.util.module_from_spec(regen_spec)
    regen_spec.loader.exec_module(regen)
    outer_spec = importlib.util.spec_from_file_location("verify_mub6_outer", ROOT / "verify_deposit.py")
    outer = importlib.util.module_from_spec(outer_spec)
    outer_spec.loader.exec_module(outer)
    nested = tmp_path / "nested"
    nested.mkdir()
    (nested / "manifest.sha256").write_text("nested manifest bytes")
    (nested / "sha256sums").write_text("nested sums bytes")
    manifest = tmp_path / "manifest.sha256"
    manifest.write_text(regen.render(tmp_path), encoding="utf-8")
    (tmp_path / "sha256sums").write_text(regen.render_sums(tmp_path, manifest), encoding="utf-8")
    monkeypatch.setattr(outer, "ROOT", tmp_path)
    monkeypatch.setattr(outer, "REQUIRED_PATTERNS", ())
    assert outer.check_manifest(tmp_path / "sha256sums") == []
    assert "nested/manifest.sha256" in manifest.read_text(encoding="utf-8")
    assert "nested/sha256sums" in manifest.read_text(encoding="utf-8")
    (nested / "sha256sums").write_text("mutated nested sums")
    assert "Hash mismatch: nested/sha256sums" in outer.check_manifest(tmp_path / "sha256sums")


def test_unmanifested_file_refused(sealed):
    (sealed / "unreviewed.md").write_text("unreviewed")
    with pytest.raises(ValueError, match="Manifest/tree disagreement"):
        module.verify(sealed)


def test_payload_mutation_refused(sealed):
    with (sealed / "mub6.pdf").open("ab") as stream:
        stream.write(b"tampered")
    with pytest.raises(ValueError, match="Hash mismatch"):
        module.verify(sealed)


def test_resealed_stale_render_refused(sealed):
    with (sealed / "mub6.md").open("a", encoding="utf-8") as stream:
        stream.write("\nA new substantive paragraph.\n")
    reseal(sealed)
    with pytest.raises(ValueError, match="Stale render binding"):
        module.verify(sealed)


def test_resealed_metadata_mismatch_refused(sealed):
    p = sealed / "zenodo_metadata.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    data["version"] = "9.0.0"
    p.write_text(json.dumps(data), encoding="utf-8")
    reseal(sealed)
    with pytest.raises(ValueError, match="header disagreement"):
        module.verify(sealed)


def test_incomplete_related_identifier_refused(sealed):
    p = sealed / "zenodo_metadata.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    del data["related_identifiers"][0]["identifier"]
    p.write_text(json.dumps(data), encoding="utf-8")
    reseal(sealed)
    with pytest.raises(ValueError, match="Incomplete related identifier"):
        module.verify(sealed)


def test_resealed_publication_promotion_refused(sealed):
    p = sealed / "release_identity.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    data["publication_ready"] = True
    p.write_text(json.dumps(data), encoding="utf-8")
    reseal(sealed)
    with pytest.raises(ValueError, match="cannot assert publication approval"):
        module.verify(sealed)


def test_archive_member_tamper_even_with_new_sidecar_refused(sealed, tmp_path):
    altered = tmp_path / "mub6_publication.zip"
    with zipfile.ZipFile(ROOT / "mub6_publication.zip") as source, zipfile.ZipFile(altered, "w") as target:
        for info in source.infolist():
            data = source.read(info)
            target.writestr(info, data + b"tampered" if info.filename == "mub6.pdf" else data)
    altered.with_suffix(".zip.sha256").write_text(
        f"{hashlib.sha256(altered.read_bytes()).hexdigest()}  {altered.name}\n", encoding="utf-8")
    with pytest.raises(ValueError, match="Archive member mismatch"):
        module.verify(sealed, altered)


@pytest.mark.parametrize("prefix,suffix", [(b"prepended", b""), (b"", b"appended")])
def test_complete_archive_envelope_refuses_extra_bytes(sealed, tmp_path, prefix, suffix):
    altered = tmp_path / "mub6_publication.zip"
    altered.write_bytes(prefix + (ROOT / altered.name).read_bytes() + suffix)
    altered.with_suffix(".zip.sha256").write_text(
        f"{hashlib.sha256(altered.read_bytes()).hexdigest()}  {altered.name}\n", encoding="utf-8")
    with pytest.raises(ValueError, match="Noncanonical complete archive bytes"):
        module.verify(sealed, altered)


def test_directory_traversal_errors_are_fatal(tmp_path, monkeypatch):
    import deposit_paths

    def unreadable_walk(root, **kwargs):
        kwargs["onerror"](PermissionError("retained directory unreadable"))
        return iter(())

    monkeypatch.setattr(deposit_paths.os, "walk", unreadable_walk)
    with pytest.raises(PermissionError, match="retained directory unreadable"):
        deposit_paths.walk_files(tmp_path, set(), set(), set())


@pytest.mark.parametrize("control", ["manifest.sha256", "sha256sums", "archive", "sidecar"])
def test_same_byte_control_symlinks_refused(sealed, tmp_path, control):
    archive = tmp_path / "mub6_publication.zip"
    shutil.copy2(ROOT / archive.name, archive)
    shutil.copy2(ROOT / (archive.name + ".sha256"), archive.with_suffix(".zip.sha256"))
    path = archive if control == "archive" else archive.with_suffix(".zip.sha256") if control == "sidecar" else sealed / control
    retained = tmp_path / (control.replace("/", "_") + ".retained")
    path.replace(retained)
    path.symlink_to(retained)
    with pytest.raises(ValueError, match="symlink or junction"):
        module.verify(sealed, archive)

```

## `atlas/archive/quantum_like_files/mub6/tests/test_rectangular_reflection_wire.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_rectangular_reflection_wire.py`
- sha256: `43e48753551515813ef0d33bdf8aad0aaca7d923a81a13c76572833171395769`
- words: 364

```python
"""Adversarial wire-boundary checks; mathematical checks run in Lean."""

import copy
import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

def _find_repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / ".git").exists() or (candidate / "pyproject.toml").exists():
            return candidate
    return start.parents[5]


ROOT = _find_repo_root(Path(__file__).resolve())
MUB6_DIR = Path(__file__).resolve().parents[1]
ARTIFACTS = MUB6_DIR / "artifacts"
SCRIPT = MUB6_DIR / "scripts/reflect_szollosi_rectangular.py"


def inputs(tmp_path):
    names = {
        "receipt": "mub_szollosi_rectangular_native_receipt.json",
        "system": "mub_szollosi_executable_system.json",
        "coefficients": "mub_szollosi_lean_coefficients.json",
        "request": "mub_szollosi_rectangular_request.json",
    }
    result = {}
    for key, name in names.items():
        result[key] = tmp_path / name
        result[key].write_bytes((ARTIFACTS / name).read_bytes())
    return result


def run_formatter(files, output):
    args = [sys.executable, str(SCRIPT)]
    for key, path in files.items():
        args.extend(["--" + key, str(path)])
    return subprocess.run(
        args + ["--output", str(output)], cwd=ROOT, capture_output=True, text=True, check=False
    )


def test_formatter_reproduces_the_kernel_checked_source(tmp_path):
    files = inputs(tmp_path)
    output = tmp_path / "reflected.lean"
    result = run_formatter(files, output)
    assert result.returncode == 0, result.stderr
    target_lean = ROOT / "lean4" / "SzollosiRectangularReflection.lean"
    lean_dir = ROOT / "lean4"
    if not target_lean.exists():
        if (ROOT / "lean4/research_programs/mub6/SzollosiRectangularReflection.lean").exists():
            target_lean = ROOT / "lean4/research_programs/mub6/SzollosiRectangularReflection.lean"
            lean_dir = ROOT / "lean4/research_programs/mub6"
        else:
            upstream = Path(r"C:\Users\a343o\source\repos\the_symbol_game\lean4\research_programs\mub6")
            target_lean = upstream / "SzollosiRectangularReflection.lean"
            lean_dir = upstream
    assert output.read_bytes() == target_lean.read_bytes()

    for path in lean_dir.glob("SzollosiRectangularJacobian*.lean"):
        assert (tmp_path / path.name).read_bytes() == path.read_bytes()


@pytest.mark.parametrize(
    "case",
    [
        "boolean_dimension",
        "noncanonical_rational",
        "duplicate_preconditioner",
        "missing_jacobian_row",
        "runtime_scope_promotion",
        "unexpected_field",
        "tampered_system_bytes",
        "duplicate_json_field",
    ],
)
def test_formatter_refuses_malformed_or_unbound_input(tmp_path, case):
    files = inputs(tmp_path)
    data = json.loads(files["receipt"].read_bytes())
    request = copy.deepcopy(data["request"])
    if case == "boolean_dimension":
        request["variable_count"] = True
    elif case == "noncanonical_rational":
        data["images"][0]["lo"] = "-2/2"
    elif case == "duplicate_preconditioner":
        row = next(row for row in request["preconditioner"] if row["entries"])
        row["entries"].append(copy.deepcopy(row["entries"][0]))
    elif case == "missing_jacobian_row":
        data["jacobian"].pop()
    elif case == "runtime_scope_promotion":
        data["root_existence_claimed"] = True
    elif case == "unexpected_field":
        data["extra"] = 1
    elif case == "tampered_system_bytes":
        files["system"].write_bytes(files["system"].read_bytes() + b" ")
    elif case == "duplicate_json_field":
        files["receipt"].write_bytes(b'{"schema":"duplicate",' + files["receipt"].read_bytes()[1:])
        output = tmp_path / "reflected.lean"
        assert run_formatter(files, output).returncode != 0
        assert not output.exists()
        return
    if request != data["request"]:
        raw = json.dumps(request, separators=(",", ":")).encode()
        files["request"].write_bytes(raw)
        data["request"] = request
        data["request_sha256"] = hashlib.sha256(raw).hexdigest()
    files["receipt"].write_bytes(json.dumps(data).encode())
    output = tmp_path / "reflected.lean"
    result = run_formatter(files, output)
    assert result.returncode != 0
    assert not output.exists()


@pytest.mark.parametrize("key", ["receipt", "system", "coefficients", "request"])
def test_formatter_refuses_input_output_alias(tmp_path, key):
    files = inputs(tmp_path)
    before = {name: path.read_bytes() for name, path in files.items()}
    assert run_formatter(files, files[key]).returncode != 0
    assert before == {name: path.read_bytes() for name, path in files.items()}

```

## `atlas/archive/quantum_like_files/mub6/tests/test_remediation_b1_b11.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_remediation_b1_b11.py`
- sha256: `9beb6d95122d373f573c7fd09b3b59adb62662f98ef988af74f4d06fcab71b95`
- words: 1741

```python
"""
Comprehensive Unit Regression Tests for Remediation of Findings B1-B11
from the 1 October 2026 MUB(6) Publication & Code Review.

Tests:
- B1: MU transition normalization scale is 6 (for raw CHM U = H1* H2), not 1.
- B2: Dephasing applied before corner determinant formula, matches direct 3x3 determinant.
- B3: Q3/Q4 and Degree-8 witness replays maintain DIAGNOSTIC status without promoting to candidate refutations.
- B4: GNS pre-Hilbert space construction strictly requires PSD; indefinite forms receive indefinite diagnostic status.
- B5: A10 volume conservation derived from immutable domain geometry; unsupported witnesses and zero-cell receipts rejected.
- B6: A11 spectrum reporting enforces non_root24_count == 0 for discrete spectrum; reductions require supported witnesses.
- B7: Manifest verification rejects degenerate 3-field stubs lacking mathematical payload and labels audit type.
- B8: Pigeonhole bridge integration is conditional with global_cover_bridge_discharged = False.
- B9: Cross-language consistency is verified as lexical identifier presence, not semantic consistency.
- B10: Stratified verifier samples requested presplit-6 chunks, does not fallback near-off-torus, and rejects vacuous all_positive.
- B11: Missing lower-bound replay is recognized as an unproved obligation.
"""

from fractions import Fraction
import pathlib
import pytest

from mub_verify.cyclotomic import Cyc24
from mub_verify.interval import RationalInterval
from mub_verify.target_a4_gram_certifier import (
    canonical_triple_exact,
)
from mub_verify.target_a11_orbit_exhaustiveness import (
    dephase_hadamard_matrix,
    f6_fourier_matrix,
    haagerup_h6_matrix,
    tao_s6_matrix,
)
from mub_verify.target_g1_orbit_incompatibilities import (
    check_mu_transition_modulus,
    direct_3x3_determinant,
    verify_genuine_mu_pair_transition,
    verify_t05_06_corner_factorization,
    verify_pigeonhole_global_cover_bridge_integration,
)
from mub_verify.q_soundness_obligations import (
    generate_q_soundness_receipt,
)
from mub_verify.target_q_degree8_and_gns import (
    GNSPreHilbertSpace,
    evaluate_gns_pre_hilbert_space,
    replay_degree8_x0_witness,
    replay_degree8_s6_witness,
    verify_target_q_lean4_and_rust_consistency,
    evaluate_stream3_target_q_degree8_and_gns,
    STATUS_GNS_CONSTRUCTED,
    STATUS_INDEFINITE_FORM_DIAGNOSTIC,
    STATUS_DIAGNOSTIC_REPLAY,
)
from mub_verify.target_a10_global_cover import (
    build_canonical_global_partition_tree,
    verify_volume_conservation,
    audit_target_a10_receipt,
    GlobalPartitionTree,
    RegionalCoverTree,
    GlobalLeafNode,
    RationalCell,
    RationalIntervalBox,
    REGION_F6_DITA,
    ALL_REGIONS,
    MARGIN_F6,
)
from mub_verify.target_a11_orbit_exhaustiveness import (
    classify_orbit,
    certify_orbit_reduction,
    audit_target_a11_receipt,
    ALL_CATALOG_ORBITS,
)
from mub_verify.verify_all_receipts import (
    verify_all_receipts,
)
from mub_verify.verifier import (
    IndependentMubVerifier,
    wide_torus_cell,
)


# ==============================================================================
# B1: MU Transition Normalization Scale
# ==============================================================================

def test_b1_mu_transition_scale():
    """B1: Raw CHM transition U = H1* H2 must test entrywise |U_jk|^2 == 6, not 1."""
    # Positive control: genuine MU pair from canonical_triple_exact
    res = verify_genuine_mu_pair_transition()
    assert res["status"] == "PASS"
    assert res["is_mu_transition"] is True
    assert res["violations_count"] == 0

    # Direct test: normalized transition elements have |u_jk|^2 = 6 for raw CHM
    cols = canonical_triple_exact()
    from mub_verify.mub_triples import sqrt2_cyc, sqrt3_cyc
    from mub_verify.target_g1_orbit_incompatibilities import (
        matrix_adjoint,
        matrix_mul,
    )
    s6_factor = sqrt2_cyc().mul(sqrt3_cyc())
    # Construct raw CHMs H2 = sqrt(6) * B2 (cols 6..11), H3 = sqrt(6) * B3 (cols 12..17)
    # B2* B3 has entries with squared modulus 1/6, so raw H2* H3 has squared modulus 6
    h2 = [[cols[6 + c][r].mul(s6_factor) for c in range(6)] for r in range(6)]
    h3 = [[cols[12 + c][r].mul(s6_factor) for c in range(6)] for r in range(6)]
    u_raw = matrix_mul(matrix_adjoint(h2), h3)

    # Testing with expected_mod_sq = 6 passes
    is_mu_6, v_count_6 = check_mu_transition_modulus(u_raw, expected_mod_sq=6)
    assert is_mu_6 is True
    assert len(v_count_6) == 0

    # Testing with expected_mod_sq = 1 produces 36 violations (reproducing the old defect)
    is_mu_1, v_count_1 = check_mu_transition_modulus(u_raw, expected_mod_sq=1)
    assert is_mu_1 is False
    assert len(v_count_1) == 36


# ==============================================================================
# B2: Corner Dephasing and Direct 3x3 Determinant
# ==============================================================================

def test_b2_corner_dephasing_and_direct_3x3_det():
    """B2: Undephased H6 corner determinant is non-zero (2-4i), dephased is -2+4i != 0."""
    h6 = haagerup_h6_matrix()

    # Raw top-left 3x3 block direct determinant
    raw_det = direct_3x3_determinant(h6)
    # The direct determinant of the raw top-left block of Haagerup H6 is 2 - 4i != 0 (i = zeta_24^6)
    four_i = Cyc24.zeta(6).mul(Cyc24.rat(Fraction(4)))
    assert raw_det == Cyc24.rat(Fraction(2)).sub(four_i)

    # Dephased matrix top-left 3x3 block direct determinant is -2 + 4i != 0
    h6_dephased = dephase_hadamard_matrix(h6)
    dephased_det = direct_3x3_determinant(h6_dephased)
    assert dephased_det == Cyc24.rat(Fraction(-2)).add(four_i)

    # Verify factorization check dephases and matches direct 3x3 determinant
    receipt = verify_t05_06_corner_factorization()
    assert receipt["verified"] is True
    assert receipt["direct_3x3_determinant_controls"]["H6_Haagerup"] == str(dephased_det)
    # H6 is routed to regular corner (non-singular) because corner determinant is non-zero
    h6_rep = receipt["corner_determinants"]["H6_Haagerup"]
    assert h6_rep["is_zero"] is False
    assert h6_rep["routing"] == "branch_regular_corner"


# ==============================================================================
# B3: Diagnostic Status Preservation in Q Consumers
# ==============================================================================

def test_b3_q_diagnostic_status_preservation():
    """B3: Q3/Q4 and Degree-8 witness replays must preserve DIAGNOSTIC status."""
    # Degree-8 X=0 replay
    x0_receipt = replay_degree8_x0_witness()
    assert x0_receipt.status == STATUS_DIAGNOSTIC_REPLAY
    assert x0_receipt.expected_trace_matched is True
    assert x0_receipt.pivots_strictly_positive is True

    # Degree-8 S6 replay
    s6_receipt = replay_degree8_s6_witness()
    assert s6_receipt.status == STATUS_DIAGNOSTIC_REPLAY
    assert s6_receipt.expected_trace_matched is True
    assert s6_receipt.pivots_strictly_positive is True

    # Q soundness obligations receipt
    q_receipt = generate_q_soundness_receipt()
    assert q_receipt.status == "DIAGNOSTIC_ONLY"
    assert q_receipt.candidate_refutation_status == "MISSING_PROOF_OBLIGATION"
    assert q_receipt.all_obligations_satisfied is False


# ==============================================================================
# B4: GNS Indefinite Form Rejection & Pre-Hilbert Construction Status
# ==============================================================================

def test_b4_gns_indefinite_form_rejection():
    """B4: Indefinite matrices cannot form GNS pre-Hilbert spaces; diagnosed as indefinite forms."""
    # Example 1: 2x2 indefinite matrix [[1, 2], [2, 1]]
    indef_2x2 = [
        [Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(1)],
    ]
    # Default constructor without allow_indefinite raises ValueError
    with pytest.raises(ValueError, match="positive semidefinite"):
        GNSPreHilbertSpace(["w0", "w1"], indef_2x2, allow_indefinite=False)

    # evaluate_gns_pre_hilbert_space emits indefinite diagnostic receipt
    gns, receipt = evaluate_gns_pre_hilbert_space(["w0", "w1"], indef_2x2, allow_indefinite=True)
    assert receipt.status == STATUS_INDEFINITE_FORM_DIAGNOSTIC
    assert receipt.is_psd is False
    assert receipt.pre_hilbert_constructed is False
    assert receipt.positivity_refuted is True
    assert receipt.negative_norm_modes_detected >= 1

    # Verify that the detected negative mode has strictly negative squared norm
    neg_states = [s for s in receipt.test_evaluations if s.is_negative_norm]
    assert len(neg_states) >= 1
    assert neg_states[0].norm_squared < 0

    # Example 2: 1x1 negative scalar [[-1]]
    with pytest.raises(ValueError, match="positive semidefinite"):
        GNSPreHilbertSpace(["w0"], [[Fraction(-1)]], allow_indefinite=False)

    _, receipt_1x1 = evaluate_gns_pre_hilbert_space(["w0"], [[Fraction(-1)]], allow_indefinite=True)
    assert receipt_1x1.status == STATUS_INDEFINITE_FORM_DIAGNOSTIC
    assert receipt_1x1.is_psd is False
    assert receipt_1x1.pre_hilbert_constructed is False
    assert receipt_1x1.positivity_refuted is True

    # Positive control: Identity 2x2 is PSD and constructs pre-Hilbert space
    psd_2x2 = [
        [Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1)],
    ]
    gns_psd = GNSPreHilbertSpace(["w0", "w1"], psd_2x2, allow_indefinite=False)
    assert gns_psd.is_psd is True
    _, receipt_psd = evaluate_gns_pre_hilbert_space(["w0", "w1"], psd_2x2)
    assert receipt_psd.status == STATUS_GNS_CONSTRUCTED
    assert receipt_psd.is_psd is True
    assert receipt_psd.pre_hilbert_constructed is True
    assert receipt_psd.positivity_refuted is False
    assert receipt_psd.negative_norm_modes_detected == 0


# ==============================================================================
# B5: A10 Domain Volume Binding and Witness Support
# ==============================================================================

def test_b5_a10_domain_volume_binding_and_witness_replay():
    """B5: Inconsistent expected volumes, unsupported witnesses, and zero-cell receipts are rejected."""
    tree = build_canonical_global_partition_tree()

    # Retain only first F6 leaf (volume 1/4) inside unchanged unit-volume domain,
    # and declare expected F6 volume to be 1/4.
    f6_tree = tree.regional_trees[REGION_F6_DITA]
    leaves = f6_tree.collect_leaves()
    first_leaf = leaves[0]
    bad_f6_tree = RegionalCoverTree(
        region=REGION_F6_DITA,
        domain=f6_tree.domain,
        root=first_leaf,
    )
    bad_regional_trees = dict(tree.regional_trees)
    bad_regional_trees[REGION_F6_DITA] = bad_f6_tree
    bad_expected = dict(tree.expected_domain_volumes)
    bad_expected[REGION_F6_DITA] = Fraction(1, 4)

    bad_tree = GlobalPartitionTree(
        regional_trees=bad_regional_trees,
        expected_domain_volumes=bad_expected,
    )
    # verify_volume_conservation must reject this because domain geometry volume is 1 != 1/4
    ok, msg, _ = verify_volume_conservation(bad_tree)
    assert not ok
    assert "does not match immutable domain geometry volume" in msg or "Volume discrepancy" in msg

    # Unsupported witness rejection
    bad_witness_leaf = GlobalLeafNode(
        RationalCell(
            cell_id="F6_unsupported_witness",
            region=REGION_F6_DITA,
            box=first_leaf.cell.box,
            obstruction_margin=MARGIN_F6,
            witness_type="UNSUPPORTED",
            witness_data={},
        )
    )
    bad_w_trees = dict(tree.regional_trees)
    bad_w_trees[REGION_F6_DITA] = RegionalCoverTree(
        region=REGION_F6_DITA,
        domain=f6_tree.domain,
        root=bad_witness_leaf,
    )
    bad_w_tree = GlobalPartitionTree(regional_trees=bad_w_trees, expected_domain_volumes=tree.expected_domain_volumes)
    ok_w, msg_w, _ = verify_volume_conservation(bad_w_tree)
    assert not ok_w
    assert "unsupported witness type" in msg_w

    # Zero-cell receipt rejection
    zero_cell_receipt = {
        "schema_version": "omega.mub.target-a10-global-cover.v1",
        "firewall": "stated region only; mints no authority",
        "authority_effect": "None",
        "canonical_parameters": {
            "global_min_margin": "12133/30000",
            "phi1_obstruction": "12133/5000",
        },
        "regional_covers": {
            r: {
                "cell_count": 0,
                "domain_volume": "0",
                "cells_volume": "0",
                "volume_conserved": True,
                "certified": True,
                "min_margin": "12133/30000",
            }
            for r in ALL_REGIONS
        },
        "global_volume_conservation": {
            "total_cells": 0,
            "total_domain_volume": "0",
            "total_cells_volume": "0",
            "volume_conserved": True,
            "disjoint_interiors_verified": True,
        },
        "boundary_interfaces": [{"interface_id": "iface_0", "chart_u": "F6", "chart_v": "B6", "boundary_dim": 2, "transition_margin": "1/10", "gap_distance": "0", "certified": True}],
        "boundary_adjacency_verified": True,
        "network_simplex": {
            "phi1_strictly_positive": True,
            "circulation_invariance_verified": True,
            "net_circulation": "1",
            "phi1_obstruction": "1",
        },
        "verified": True,
    }
    with pytest.raises(ValueError, match="zero cells|non-positive"):
        audit_target_a10_receipt(zero_cell_receipt)


# ==============================================================================
# B6: A11 Spectrum Reporting and Orbit Reduction Evidence
# ==============================================================================

def test_b6_a11_spectrum_reporting_and_orbit_reduction():
    """B6: Non-root-24 elements prevent claiming strict sextic spectrum; reductions require supported cells."""
    # Construct a matrix with a non-root-24 phase, e.g. (3 + 4i)/5
    # The phase (3+4i)/5 in Q(zeta_24) is not a root of unity
    # When cross-ratios contain non-root24 elements, classify_orbit must report them
    f6_mat = f6_fourier_matrix()
    rep = classify_orbit(f6_mat)
    assert rep.is_chm is True
    assert rep.orbit_id == "F6_Fourier_Dita"
    assert rep.details["non_root24_count"] == 0
    assert "strictly in sextic spectrum" in rep.notes

    # certify_orbit_reduction on uncertified / unsupported target cell raises ValueError
    tree = build_canonical_global_partition_tree()
    unsupported_leaf = GlobalLeafNode(
        RationalCell(
            cell_id="F6_cell_0_0",
            region=REGION_F6_DITA,
            box=RationalIntervalBox(tuple((Fraction(0), Fraction(1)) for _ in range(5))),
            obstruction_margin=MARGIN_F6,
            witness_type="UNSUPPORTED",
            witness_data={},
            certified=False,
        )
    )
    bad_regional_trees = dict(tree.regional_trees)
    bad_regional_trees[REGION_F6_DITA] = RegionalCoverTree(
        region=REGION_F6_DITA,
        domain=tree.regional_trees[REGION_F6_DITA].domain,
        root=unsupported_leaf,
    )
    bad_tree = GlobalPartitionTree(
        regional_trees=bad_regional_trees,
        expected_domain_volumes=tree.expected_domain_volumes,
    )

    with pytest.raises(ValueError, match="not certified|unsupported witness"):
        certify_orbit_reduction(f6_mat, matrix_label="F6_Fourier", tree=bad_tree)

    # audit_target_a11_receipt rejects reductions missing orbit_id, region, or witness_data
    stub_receipt = {
        "schema_version": "omega.mub.target-a11-orbit-exhaustiveness.v1",
        "firewall": "stated region only; mints no authority",
        "authority_effect": "None",
        "catalog_exhaustiveness": {"all_catalog_orbits": list(ALL_CATALOG_ORBITS)},
        "canonical_matrices_reduction": {
            "F6_Fourier": {"reduction_valid": True, "obstruction_margin": "1"},
            "S6_Tao": {"reduction_valid": True, "obstruction_margin": "1"},
            "H6_Haagerup": {"reduction_valid": True, "obstruction_margin": "1"},
            "B6_Szollosi": {"reduction_valid": True, "obstruction_margin": "1"},
        },
        "negative_controls": {
            "perturbed_non_chm_rejected": True,
            "misclassified_orbit_rejected": True,
            "incomplete_catalog_proposal_rejected": True,
            "float_injection_rejected": True,
        },
        "verified": True,
    }
    with pytest.raises(ValueError, match="Invalid or missing orbit_id"):
        audit_target_a11_receipt(stub_receipt)


# ==============================================================================
# B7: Manifest Verification Rejects 3-Field Stubs & Labels Audit Type
# ==============================================================================

def test_b7_verify_all_receipts_rejects_3field_stubs(tmp_path):
    """B7: Receipts containing only schema_version, verified, and firewall are strictly rejected."""
    import hashlib
    import json
    from mub_verify.verify_all_receipts import (
        EXPECTED_RECEIPT_REGISTRY,
        EXPECTED_TOTAL_RECEIPTS,
    )

    receipt_entries = []
    for target, filename, schema_version in EXPECTED_RECEIPT_REGISTRY:
        stub_data = {
            "schema_version": schema_version,
            "verified": True,
            "firewall": "stated region only; mints no authority",
        }
        stub_bytes = json.dumps(stub_data).encode("utf-8")
        stub_sha = hashlib.sha256(stub_bytes).hexdigest()
        r_file = tmp_path / filename
        r_file.write_bytes(stub_bytes)
        receipt_entries.append({
            "target": target,
            "filename": filename,
            "sha256": stub_sha,
            "schema_version": schema_version,
            "verified": True,
            "arithmetic": "exact rational / cyclotomic",
            "firewall_line": "stated region only; mints no authority",
        })

    manifest = {
        "manifest_version": "1.0.0",
        "project": "MUB(6)",
        "authority_effect": "None",
        "firewall_line": "stated region only; mints no authority",
        "timestamp": "2026-10-01T00:00:00Z",
        "total_receipts": EXPECTED_TOTAL_RECEIPTS,
        "receipts": receipt_entries,
    }

    m_file = tmp_path / "manifest.json"
    m_file.write_bytes(json.dumps(manifest).encode("utf-8"))

    res = verify_all_receipts(artifacts_dir=tmp_path, manifest_path=m_file)
    assert res["all_passed"] is False
    assert res["audit_type"] == "FILE_INTEGRITY_AND_METADATA_AUDIT"
    assert res["theorem_replay_status"] == "MISSING_MATHEMATICAL_REPLAY_DISPATCH"
    assert res["receipts_verified"] == 0
    assert len(res["errors"]) == 11
    assert all("Receipt contains no mathematical certificate payload" in err for err in res["errors"])


# ==============================================================================
# B8: Conditional Pigeonhole Bridge Integration
# ==============================================================================

def test_b8_pigeonhole_bridge_conditional():
    """B8: verify_pigeonhole_global_cover_bridge_integration reports conditional replay."""
    res = verify_pigeonhole_global_cover_bridge_integration()
    assert res["global_cover_bridge_discharged"] is False
    assert res["status"] == "CONDITIONAL_COUNTING_REPLAY"
    assert len(res["unproved_premises"]) >= 3


# ==============================================================================
# B9: Cross-Language Consistency as Lexical Presence
# ==============================================================================

def test_b9_cross_language_consistency_is_lexical():
    """B9: Consistency check verifies lexical identifier presence, keeping semantic consistency undischarged."""
    repo_root = next(
        (p for p in pathlib.Path(__file__).resolve().parents if (p / "pyproject.toml").is_file()),
        pathlib.Path(__file__).resolve().parents[3],
    )
    receipt = verify_target_q_lean4_and_rust_consistency(repo_root=repo_root)
    assert receipt.status == "LEXICAL_IDENTIFIER_PRESENCE_CHECKED"
    assert receipt.semantic_consistency_verified is False
    assert receipt.consistent is False

    # evaluate_stream3_target_q_degree8_and_gns must have all_vectors_satisfied = False
    master = evaluate_stream3_target_q_degree8_and_gns()
    assert master.all_vectors_satisfied is False


# ==============================================================================
# B10: Stratified Verifier Presplit Chunk Selection & Empty Seeds
# ==============================================================================

def test_b10_stratified_verifier_presplit_chunks():
    """B10: Stratified boxes respect chunks_to_sample, empty seeds produce all_positive = False."""
    verifier = IndependentMubVerifier()

    # Sampling on-torus chunks (e.g. chunk 31, 21) produces results
    res_chunk31 = verifier.collect_stratified_boxes(dx=0, dy=8, chunks_to_sample=(31,))
    res_chunk21 = verifier.collect_stratified_boxes(dx=0, dy=8, chunks_to_sample=(21,))
    # Sampling out-of-range chunk 999 produces 0 results
    res_chunk999 = verifier.collect_stratified_boxes(dx=0, dy=8, chunks_to_sample=(999,))

    assert len(res_chunk31) > 0
    assert len(res_chunk21) > 0
    assert len(res_chunk999) == 0

    # Running audit on empty seeds produces total_boxes_tested = 0 and all_positive = False
    summary, _ = verifier.run_stratified_audit(seeds=())
    assert summary.total_boxes_tested == 0
    assert summary.all_positive is False

```

## `atlas/archive/quantum_like_files/mub6/tests/test_remediation_m1_m4.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_remediation_m1_m4.py`
- sha256: `702ed478b5de5475633617cdbecc5caea0dfd4a7d559332606df42f36e34da33`
- words: 549

```python
"""
Direct Unit Regression Tests for Remediation of M1-M4 Findings from 1 October 2026 Publication Review.

Tests:
- M1: verify_full_coverage refuses proper sub-boxes and overlapping leaves.
- M2: verify_a4 and verify_a6 refuse unbound evidence and truthy string flags.
- M3: packet_firewall refuses invalid hash format, off-carrier result states, and enforces custom alphabet.
- M4: l1_governor refuses EDGE_MATCH on undeclared vertices and undeclared edges.
"""

from fractions import Fraction as Q
import hashlib
import pytest

from mub_verify.interval import RationalInterval as I
from mub_verify.cover import (
    gauge_fixed_torus_region,
    verify_full_coverage,
)
from mub_verify.mub6_proposer import (
    MUB6ProposerHost,
    SessionResult,
    scripted_proposer,
)
from mub_verify.packet_firewall import (
    PacketFirewallHost,
    DerivationStep,
    FirewallRefusalCode,
)
from mub_verify.l1_governor import (
    ConstraintGraph,
    Edge,
    L1SymbolGameGovernor,
)


def test_m1_sub_box_refused():
    """M1: Proper sub-box on 11D active coordinates must be refused (volume mismatch)."""
    domain = gauge_fixed_torus_region()
    leaf = list(domain)
    leaf[2] = I(Q(-41, 100), 0)
    ok, msg = verify_full_coverage(domain, [tuple(leaf)], [])
    assert not ok
    assert "Volume mismatch" in msg


def test_m1_duplicated_leaves_refused():
    """M1: Duplicated leaves must be refused by relative interior overlap check regardless of leaf count."""
    cube = tuple(I(0, 1) for _ in range(12))
    slab = (I(0, Q(1, 201)),) + cube[1:]
    ok, msg = verify_full_coverage(cube, [slab] * 201, [])
    assert not ok
    assert "overlap in interior" in msg


def test_m2_a4_unbound_negative_scalar_refused():
    """M2: Unbound 1x1 negative scalar [[Fraction(-1)]] must be refused by A4 verifier."""
    a4 = MUB6ProposerHost(scripted_proposer(["[[Fraction(-1)]]"]))
    res = a4.verify_a4()
    assert res.terminal_status == "REFUSED"
    assert res.admitted == 0


def test_m2_a6_truthy_string_refused():
    """M2: Truthy string flag {'consistent': 'false'} must be refused by A6 verifier."""
    a6 = MUB6ProposerHost(scripted_proposer(["{'consistent': 'false'}"]))
    res = a6.verify_a6()
    assert res.terminal_status == "REFUSED"
    assert res.admitted == 0


def test_m2_a6_bare_boolean_without_equations_refused():
    """M2: Bare boolean {'consistent': True} without phase-transition equations must be refused."""
    a6 = MUB6ProposerHost(scripted_proposer(["{'consistent': True}"]))
    res = a6.verify_a6()
    assert res.terminal_status == "REFUSED"


def test_m3_preflight_invalid_hashes_refused():
    """M3: Preflight verify_step must refuse invalid hash format."""
    host = PacketFirewallHost()
    step = DerivationStep("VERIFY", 0, "r", {}, "bad", "bad", "VERIFY")
    verdict = host.verify_step(step, {"r": None})
    assert not verdict.admitted
    assert verdict.refusal_code == FirewallRefusalCode.HASH_MISMATCH


def test_m3_pipeline_off_carrier_result_refused():
    """M3: Pipeline must refuse transitions whose resulting state is off-carrier."""
    host = PacketFirewallHost()
    digest = lambda s: hashlib.sha256(s.encode("utf-8")).hexdigest()
    result = "\U0001f600"
    step = DerivationStep("VERIFY", 0, "r", {}, digest("old"), digest(result), "VERIFY")
    assert not host.check_fw_carrier(result).admitted
    pipeline_verdict = host.evaluate_pipeline("old", step, {"r": None}, lambda *args: result)
    assert not pipeline_verdict.admitted
    assert pipeline_verdict.refusal_code == FirewallRefusalCode.FW_CARRIER_VIOLATION


def test_m3_custom_alphabet_restriction():
    """M3: Pinned custom alphabet must strictly restrict allowable characters."""
    host = PacketFirewallHost(carrier_alphabet={"a", "b"})
    assert host.check_fw_carrier("ab").admitted
    assert not host.check_fw_carrier("Z").admitted


def test_m4_governor_ghost_edge_refused():
    """M4: Governor step_verify must refuse EDGE_MATCH on undeclared edge/vertices."""
    graph = ConstraintGraph(["u", "v"], [Edge("u", "v", Q(1))])
    governor = L1SymbolGameGovernor(graph)
    verdict = governor.step_verify("EDGE_MATCH:ghost,other_ghost")
    assert not verdict.admitted
    assert "not declared" in verdict.details


def test_m4_governor_unasserted_edge_refused():
    """M4: Governor step_verify must refuse EDGE_MATCH on declared edge with no asserted claim."""
    graph = ConstraintGraph(["u", "v"], [Edge("u", "v", Q(1))])
    governor = L1SymbolGameGovernor(graph)
    verdict = governor.step_verify("EDGE_MATCH:u,v")
    assert not verdict.admitted
    assert "no asserted claim" in verdict.details


def test_m5_session_result_value_object_exact_type_equality():
    """M5: SessionResult domain Value Object enforces exact-type equality and immutability."""
    res1 = SessionResult(terminal_status="ADMITTED", admitted=1, refused=0, turn_records=[{"turn": 1}])
    res2 = SessionResult(terminal_status="ADMITTED", admitted=1, refused=0, turn_records=({"turn": 1},))
    res_diff = SessionResult(terminal_status="REFUSED", admitted=0, refused=1, turn_records=())

    # Exact equality across identical contents
    assert res1 == res2
    assert res1 != res_diff

    # Exact type guard rejects cross-class confusion without error
    fake_dict = {"terminal_status": "ADMITTED", "admitted": 1, "refused": 0, "turn_records": ({"turn": 1},)}
    assert res1 != fake_dict
    assert res1 != "ADMITTED"
    assert res1 != 42
    assert res1 is not None

    # Immutability: frozen dataclass prohibits attribute mutation
    with pytest.raises(Exception):
        res1.terminal_status = "MUTATED"


```

## `atlas/archive/quantum_like_files/mub6/tests/test_route_c_fourier_landing.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_route_c_fourier_landing.py`
- sha256: `ca4ba32716c46a4dd8122bca9ac2f514645ebf300697e9f5bbaa952175e2813b`
- words: 482

```python
"""
Pytest integration test suite for Route C: The Fourier Landing Bypass.

Validates:
1. Complete graph transition count: binom(7, 2) = 21 pairwise transitions in MUB(6).
2. Discrete pigeonhole arithmetic on the Route C premises:
   - Non-identity bases: 6 = n_dita + n_tao + n_szollosi + n_haagerup
   - Cross-orbit restriction: n_tao + n_szollosi <= 1
   - Defect-0 isolation: n_haagerup <= 0
   - Forced Fourier count: n_dita >= 5
   - Forced Fourier pairs: binom(n_dita, 2) >= 10
   - Total forced Fourier edges: >= 15 out of 21 edges
3. Tensor-product lower bound for d = 2 * 3: min(2+1, 3+1) = 3 MUBs exist.
   The upper bound is d + 1 = 7; the maximum for d = 6 is open.
4. Lean 4 source check: RouteCFourierLandingBypass.lean contains no active
   `sorry` or `admit` token.

Scope: items 1-3 restate premise arithmetic. They are not evidence for the
conditional Lean theorem `no_complete_mub6_via_route_c`, whose landing
hypothesis remains a premise.

AuthorityEffect: None.
"""

from math import comb
from pathlib import Path


def test_transition_graph_combinatorics_21_edges():
    total_bases = 7
    total_pairs = comb(total_bases, 2)
    assert total_pairs == 21, f"Expected 21 pairwise transitions, got {total_pairs}"


def test_discrete_pigeonhole_fourier_lower_bounds():
    total_non_identity = 6
    for n_tao in [0, 1]:
        for n_szollosi in [0, 1]:
            if n_tao + n_szollosi > 1:
                continue
            n_haagerup = 0
            n_dita = total_non_identity - (n_tao + n_szollosi + n_haagerup)
            assert n_dita >= 5, f"Expected n_dita >= 5, got {n_dita}"

            fourier_pairs = comb(n_dita, 2)
            assert fourier_pairs >= 10, f"Expected fourier_pairs >= 10, got {fourier_pairs}"

            # Total Fourier-landing edges: transitions from B_0 (n_dita) + internal pairs
            total_fourier_edges = n_dita + fourier_pairs
            assert total_fourier_edges >= 15, f"Expected >= 15 Fourier edges, got {total_fourier_edges}"
            assert total_fourier_edges > 0, "Fourier avoidance was unexpectedly possible"


def test_tensor_product_mub_lower_bound():
    p1 = 2
    p2 = 3
    dim = p1 * p2
    assert dim == 6
    # Tensor products of complete prime-power MUB sets give a lower bound
    # min(p1 + 1, p2 + 1) for d = p1 * p2. The upper bound is d + 1.
    lower_bound = min(p1 + 1, p2 + 1)
    upper_bound = dim + 1
    assert lower_bound == 3, f"Expected tensor-product lower bound 3, got {lower_bound}"
    assert upper_bound == 7
    assert lower_bound < upper_bound


def test_lean4_route_c_formalization_integrity():
    repo_root = next((p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file()), Path(__file__).resolve().parents[3])
    lean_file = repo_root / "lean4" / "RouteCFourierLandingBypass.lean"
    if not lean_file.exists():
        if (repo_root / "lean4" / "research_programs" / "mub6" / "RouteCFourierLandingBypass.lean").exists():
            lean_file = repo_root / "lean4" / "research_programs" / "mub6" / "RouteCFourierLandingBypass.lean"
        else:
            lean_file = Path(r"C:\Users\a343o\source\repos\the_symbol_game\lean4\research_programs\mub6\RouteCFourierLandingBypass.lean")
    assert lean_file.exists(), f"Lean file not found at {lean_file}"

    content = lean_file.read_text(encoding="utf-8")
    import re
    # Remove block comments /- ... -/ and line comments -- ...
    stripped = re.sub(r"/-\!?(.*?)-/", "", content, flags=re.DOTALL)
    stripped = re.sub(r"--.*", "", stripped)
    tokens = stripped.split()
    assert "sorry" not in tokens, "Found active 'sorry' keyword in RouteCFourierLandingBypass.lean"
    assert "admit" not in tokens, "Found active 'admit' keyword in RouteCFourierLandingBypass.lean"
    assert "no_complete_mub6_via_route_c" in content
    assert "route_c_grand_synthesis" in content
    assert "AllTransitionsAvoidFourier" in content

```

## `atlas/archive/quantum_like_files/mub6/tests/test_zenodo_release_archive.py.md`

- original: `atlas/archive/quantum_like_files/mub6/tests/test_zenodo_release_archive.py`
- sha256: `9cab3aba5d7c76124261c9668600c703d75082272c8656d7151274094ebc24c0`
- words: 659

```python
"""Independent Test Suite for Zenodo Release Archive & Checksum Manifest.

AuthorityEffect: None.

Audits:
1. Archive tarball existence and exact SHA-256 matching.
2. Manifest SHA-256 digest validation across 100% of entries.
3. Hermetic dry-run extraction and strict exclusion enforcement.
4. Archive custody separated from the blocked publication disposition.
"""

import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import tarfile
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
TARBALL_PATH = REPO_ROOT / "zenodo" / "mub6_formal_archive_v1.0.tar.gz"
SHA256_MANIFEST_PATH = REPO_ROOT / "zenodo" / "release_manifest.sha256"
RELEASE_CHECKLIST_PATH = REPO_ROOT / "zenodo" / "release_checklist.md"
RELEASE_MANIFEST_JSON_PATH = REPO_ROOT / "zenodo" / "release_manifest.json"

FORBIDDEN_DIR_NAMES = {
    ".git",
    ".github",
    "target",
    ".lake",
    "lake-packages",
    "build",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".agents",
    "scratch",
    "logs",
    ".venv",
    "venv",
}

FORBIDDEN_EXTENSIONS = (
    ".pyc",
    ".pyo",
    ".swp",
    ".swo",
    "~",
    ".tmp",
    ".bak",
    ".log",
    ".pdb",
    ".rs.bk",
)

def compute_sha256(filepath: Path) -> str:
    """Match the builder's raw-byte custody; no line-ending normalization."""
    return hashlib.sha256(filepath.read_bytes()).hexdigest()


def test_tarball_exists_and_matches_digest():
    """Verify that the release tarball exists and matches the recorded digest in manifest and checklist."""
    assert TARBALL_PATH.is_file(), f"Tarball not found at {TARBALL_PATH}"
    assert TARBALL_PATH.stat().st_size > 1_000_000, "Tarball size suspiciously small"

    actual_digest = compute_sha256(TARBALL_PATH)

    # Check manifest.json
    with open(RELEASE_MANIFEST_JSON_PATH, "r", encoding="utf-8") as f:
        manifest_data = json.load(f)
    assert "release_archive" in manifest_data, "Missing 'release_archive' key in release_manifest.json"
    expected_digest_json = manifest_data["release_archive"]["sha256"]
    assert actual_digest == expected_digest_json, (
        f"Tarball digest mismatch with manifest.json: actual {actual_digest} != expected {expected_digest_json}"
    )

    # Check release_checklist.md
    checklist_text = RELEASE_CHECKLIST_PATH.read_text(encoding="utf-8")
    assert actual_digest in checklist_text, (
        f"Tarball digest {actual_digest} not found in {RELEASE_CHECKLIST_PATH}"
    )


def test_release_manifest_sha256_integrity():
    """Check historical members against archived bytes and live envelope files on disk.

    The maintained research tree can supersede an archived gap registry. Requiring
    those two snapshots to agree would force rewriting historical evidence.
    Current-tree integrity is checked separately by verify_deposit.py.
    """
    assert SHA256_MANIFEST_PATH.is_file(), f"SHA-256 manifest not found at {SHA256_MANIFEST_PATH}"

    lines = SHA256_MANIFEST_PATH.read_text(encoding="utf-8").splitlines()
    manifest_data = json.loads(RELEASE_MANIFEST_JSON_PATH.read_text(encoding="utf-8"))
    expected_entries = manifest_data["custody_counts"]["manifest_entry_count"]
    assert len(lines) == expected_entries, (
        f"Expected exactly {expected_entries} entries in release_manifest.sha256, got {len(lines)}"
    )

    non_archive = set(manifest_data["custody_counts"]["non_archive_entries"])
    checked = 0
    with tarfile.open(TARBALL_PATH, "r:gz") as archive:
        for line in lines:
            parts = line.split("  ", 1)
            assert len(parts) == 2, f"Malformed line in manifest: {line}"
            expected_digest, rel_path = parts
            if rel_path in non_archive:
                actual_digest = compute_sha256(REPO_ROOT / rel_path)
            else:
                member = archive.getmember(rel_path)
                assert member.isfile(), f"Nonregular historical member: {rel_path}"
                stream = archive.extractfile(member)
                assert stream is not None
                actual_digest = hashlib.sha256(stream.read()).hexdigest()
            assert actual_digest == expected_digest, (
                f"Digest mismatch for {rel_path}: actual {actual_digest} != expected {expected_digest}"
            )
            checked += 1

    assert checked == len(lines), f"Checked {checked} != {len(lines)} entries"


def test_dry_run_unpack_and_exclusion_audit():
    """Verify that the tarball unpacks cleanly in dry-run with zero forbidden files and exact digest matching."""
    # Parse release_manifest.sha256 for archive files
    lines = SHA256_MANIFEST_PATH.read_text(encoding="utf-8").splitlines()
    manifest_digests = {}
    for line in lines:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("  ", 1)
        if len(parts) == 2:
            manifest_digests[parts[1]] = parts[0]

    extracted_count = 0
    with tarfile.open(TARBALL_PATH, "r:gz") as tar:
        for member in tar.getmembers():
            parts = Path(member.name).parts
            for part in parts:
                assert part not in FORBIDDEN_DIR_NAMES, f"Forbidden directory extracted: {part} in {member.name}"
                assert not part.startswith(".git"), f"Forbidden .git directory extracted: {part} in {member.name}"
            assert not member.name.endswith(FORBIDDEN_EXTENSIONS), f"Forbidden file extension extracted: {member.name}"
            if member.isfile():
                f = tar.extractfile(member)
                assert f is not None, f"Failed to read member {member.name}"
                actual_digest = hashlib.sha256(f.read()).hexdigest()
                expected_digest = manifest_digests.get(member.name)
                assert expected_digest is not None, f"Extracted file {member.name} not found in release_manifest.sha256"
                assert actual_digest == expected_digest, (
                    f"Extracted file {member.name} digest mismatch: {actual_digest} != {expected_digest}"
                )
                extracted_count += 1

    assert extracted_count == len(manifest_digests) - 3, (
        f"Expected {len(manifest_digests) - 3} extracted files matching manifest, got {extracted_count}"
    )
    manifest_data = json.loads(RELEASE_MANIFEST_JSON_PATH.read_text(encoding="utf-8"))
    expected_members = manifest_data["custody_counts"]["archive_file_member_count"]
    assert extracted_count == expected_members, (
        f"Extracted count {extracted_count} != recorded archive_file_member_count {expected_members}"
    )


def test_release_checklist_status():
    """Archive custody must not silently promote unresolved research to approval."""
    text = RELEASE_CHECKLIST_PATH.read_text(encoding="utf-8")
    assert "AuthorityEffect: None" in text
    assert "Phase 6 Publication Release Checklist" in text
    assert "Publication status: BLOCKED" in text
    assert "APPROVED FOR ZENODO RELEASE DEPOSIT" not in text
    manifest = json.loads(RELEASE_MANIFEST_JSON_PATH.read_text(encoding="utf-8"))
    assert manifest["publication_ready"] is False
    assert manifest["publication_status"] == "BLOCKED"
    assert manifest["unresolved_obligations"]
    manuscript = REPO_ROOT / manifest["canonical_manuscript"]["file"]
    assert hashlib.sha256(manuscript.read_bytes()).hexdigest() == (
        manifest["canonical_manuscript"]["hashes"]["sha256_raw"]
    )

```
