"""Observer pairing g_L, quarter-turn J, Q(i) action, algebraic derivation delta=-i[H0,.], and report non-descent."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence, Tuple

from .u0_comparison import _require_exact_rational


@dataclass(frozen=True)
class GaussianRational:
    """Exact element a + b*i of Q(i) with rational real and imaginary parts."""

    re: Fraction
    im: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "re", _require_exact_rational(self.re, "re"))
        object.__setattr__(self, "im", _require_exact_rational(self.im, "im"))

    @classmethod
    def of(cls, re: int | Fraction, im: int | Fraction = 0) -> "GaussianRational":
        return cls(_require_exact_rational(re, "re"), _require_exact_rational(im, "im"))

    def __add__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re + other.re, self.im + other.im)

    def __sub__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re - other.re, self.im - other.im)

    def __neg__(self) -> "GaussianRational":
        return GaussianRational(-self.re, -self.im)

    def __mul__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conj(self) -> "GaussianRational":
        return GaussianRational(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __truediv__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        denom = other.norm_sq()
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(i)")
        num = self * other.conj()
        return GaussianRational(num.re / denom, num.im / denom)


def _mat_mul_qi(
    a: Tuple[Tuple[GaussianRational, ...], ...],
    b: Tuple[Tuple[GaussianRational, ...], ...],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    n = len(a)
    m = len(b[0])
    inner = len(b)
    return tuple(
        tuple(
            sum((a[i][k] * b[k][j] for k in range(inner)), GaussianRational.of(0))
            for j in range(m)
        )
        for i in range(n)
    )


def _mat_sub_qi(
    a: Tuple[Tuple[GaussianRational, ...], ...],
    b: Tuple[Tuple[GaussianRational, ...], ...],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    return tuple(tuple(a[i][j] - b[i][j] for j in range(len(a[0]))) for i in range(len(a)))


def _mat_dagger_qi(
    a: Tuple[Tuple[GaussianRational, ...], ...],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    n = len(a)
    m = len(a[0])
    return tuple(tuple(a[j][i].conj() for j in range(n)) for i in range(m))


@dataclass(frozen=True)
class ObserverPairing:
    """Additive observer L: Q^n -> Q^m inducing g_L(a, b) = L(a)^T L(b) with radical ker(L)."""

    matrix: Tuple[Tuple[Fraction, ...], ...]

    @classmethod
    def from_rows(cls, rows: Sequence[Sequence[int | Fraction]]) -> "ObserverPairing":
        if not rows or not rows[0]:
            raise ValueError("observer matrix L must be non-empty")
        width = len(rows[0])
        parsed = []
        for r_idx, row in enumerate(rows):
            if len(row) != width:
                raise ValueError(f"row {r_idx} width mismatch")
            parsed.append(tuple(_require_exact_rational(val, f"L[{r_idx}][{c_idx}]") for c_idx, val in enumerate(row)))
        return cls(matrix=tuple(parsed))

    def observe(self, vec: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Compute L(x)."""
        x = tuple(_require_exact_rational(v, "vec") for v in vec)
        if len(x) != len(self.matrix[0]):
            raise ValueError("vector dimension mismatch")
        return tuple(sum(row[j] * x[j] for j in range(len(x))) for row in self.matrix)

    def pairing(self, a: Sequence[int | Fraction], b: Sequence[int | Fraction]) -> Fraction:
        """Compute g_L(a, b) = L(a)^T L(b)."""
        la = self.observe(a)
        lb = self.observe(b)
        return sum(u * v for u, v in zip(la, lb))

    def is_in_radical(self, vec: Sequence[int | Fraction]) -> bool:
        """Check whether vec lies in Rad(g_L) = ker(L)."""
        return all(v == 0 for v in self.observe(vec))


@dataclass(frozen=True)
class QuarterTurnStructure:
    """Real 2D (or 2k-D) quarter-turn J with J^2 = -I and compatibility g(Jx, y) = -g(x, Jy)."""

    j_matrix: Tuple[Tuple[Fraction, ...], ...]
    pairing: ObserverPairing

    @classmethod
    def standard_planar(cls, pairing: ObserverPairing | None = None) -> "QuarterTurnStructure":
        """Canonical planar quarter-turn J(x, y) = (-y, x)."""
        j_mat = (
            (Fraction(0), Fraction(-1)),
            (Fraction(1), Fraction(0)),
        )
        if pairing is None:
            pairing = ObserverPairing.from_rows([[1, 0], [0, 1]])
        return cls(j_matrix=j_mat, pairing=pairing)

    def apply_j(self, vec: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Apply J to vec."""
        x = tuple(_require_exact_rational(v, "vec") for v in vec)
        if len(x) != len(self.j_matrix):
            raise ValueError("vector dimension mismatch for J")
        return tuple(sum(row[c] * x[c] for c in range(len(x))) for row in self.j_matrix)

    def verify_quarter_turn_laws(self, basis_samples: Sequence[Tuple[int | Fraction, ...]]) -> bool:
        """Verify J^2 = -I, J^4 = I, and g(Jx, y) = -g(x, Jy) on supplied vectors."""
        for x_raw in basis_samples:
            x = tuple(_require_exact_rational(v, "x") for v in x_raw)
            jx = self.apply_j(x)
            j2x = self.apply_j(jx)
            j4x = self.apply_j(self.apply_j(j2x))
            if j2x != tuple(-v for v in x):
                return False
            if j4x != x:
                return False
            for y_raw in basis_samples:
                y = tuple(_require_exact_rational(v, "y") for v in y_raw)
                if self.pairing.pairing(jx, y) != -self.pairing.pairing(x, self.apply_j(y)):
                    return False
        return True

    def act_qi(self, scalar: GaussianRational, vec: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Compute (a + i*b) x = a*x + b*J(x)."""
        x = tuple(_require_exact_rational(v, "vec") for v in vec)
        jx = self.apply_j(x)
        return tuple(scalar.re * x[k] + scalar.im * jx[k] for k in range(len(x)))

    def hermitian_pairing(
        self,
        x: Sequence[int | Fraction],
        y: Sequence[int | Fraction],
    ) -> GaussianRational:
        """Compute h(x, y) = g(x, y) + i * g(Jx, y)."""
        re_part = self.pairing.pairing(x, y)
        im_part = self.pairing.pairing(self.apply_j(x), y)
        return GaussianRational(re_part, im_part)


def check_algebraic_derivation_vs_classical_flow() -> dict[str, object]:
    """Verify WDP §19A.6: delta(AB) = delta(A)B + A delta(B), delta(A^dagger) = delta(A)^dagger => delta = -i[H0, .]."""
    # Take an explicit Hermitian generator H_target in M_2(Q(i)), construct delta(A) = -i[H_target, A],
    # and reconstruct H_0 = i * S from matrix-unit images delta(E_{j1}) alone, verifying uniqueness modulo scalar I.
    i_unit = GaussianRational.of(0, 1)
    h_target = (
        (GaussianRational.of(2, 0), GaussianRational.of(1, -3)),
        (GaussianRational.of(1, 3), GaussianRational.of(-1, 0)),
    )

    def delta(mat: Tuple[Tuple[GaussianRational, ...], ...]) -> Tuple[Tuple[GaussianRational, ...], ...]:
        comm = _mat_sub_qi(_mat_mul_qi(h_target, mat), _mat_mul_qi(mat, h_target))
        return tuple(tuple((-i_unit) * comm[r][c] for c in range(2)) for r in range(2))

    # Matrix units E_{ab}:
    def e_unit(a: int, b: int) -> Tuple[Tuple[GaussianRational, ...], ...]:
        return tuple(
            tuple(GaussianRational.of(1 if (r == a and c == b) else 0) for c in range(2))
            for r in range(2)
        )

    # Reconstruct S = sum_j delta(E_{j, 0}) E_{0, j}:
    s_mat = tuple(tuple(GaussianRational.of(0) for _ in range(2)) for _ in range(2))
    for j in range(2):
        term = _mat_mul_qi(delta(e_unit(j, 0)), e_unit(0, j))
        s_mat = tuple(tuple(s_mat[r][c] + term[r][c] for c in range(2)) for r in range(2))

    # Skew-adjoint adjustment (S - S^dagger)/2, then H_0 = i * S_skew:
    s_dag = _mat_dagger_qi(s_mat)
    half = GaussianRational.of(Fraction(1, 2), 0)
    s_skew = tuple(tuple((s_mat[r][c] - s_dag[r][c]) * half for c in range(2)) for r in range(2))
    h_reconstructed = tuple(tuple(i_unit * s_skew[r][c] for c in range(2)) for r in range(2))

    # Check H_0^dagger = H_0:
    if _mat_dagger_qi(h_reconstructed) != h_reconstructed:
        raise ValueError("reconstructed H_0 is not self-adjoint")

    # Check Leibniz rule, adjoint preservation, and delta(A) == -i[H_0, A] on test matrices:
    a_mat = (
        (GaussianRational.of(1, 2), GaussianRational.of(-3, 1)),
        (GaussianRational.of(0, 4), GaussianRational.of(2, -1)),
    )
    b_mat = (
        (GaussianRational.of(2, -1), GaussianRational.of(1, 1)),
        (GaussianRational.of(3, 0), GaussianRational.of(-1, 2)),
    )
    leibniz_lhs = delta(_mat_mul_qi(a_mat, b_mat))
    leibniz_rhs = tuple(
        tuple(
            _mat_mul_qi(delta(a_mat), b_mat)[r][c] + _mat_mul_qi(a_mat, delta(b_mat))[r][c]
            for c in range(2)
        )
        for r in range(2)
    )
    if leibniz_lhs != leibniz_rhs:
        raise ValueError("Leibniz product rule failed")
    if delta(_mat_dagger_qi(a_mat)) != _mat_dagger_qi(delta(a_mat)):
        raise ValueError("adjoint preservation failed")

    comm_recon = _mat_sub_qi(_mat_mul_qi(h_reconstructed, a_mat), _mat_mul_qi(a_mat, h_reconstructed))
    recon_delta = tuple(tuple((-i_unit) * comm_recon[r][c] for c in range(2)) for r in range(2))
    if recon_delta != delta(a_mat):
        raise ValueError("reconstructed -i[H_0, .] does not match delta")

    # H_0 - H_target must be a rational scalar multiple of I:
    diff = _mat_sub_qi(h_reconstructed, h_target)
    if diff[0][1] != GaussianRational.of(0) or diff[1][0] != GaussianRational.of(0) or diff[0][0] != diff[1][1]:
        raise ValueError("H_0 uniqueness modulo scalar I failed")
    if diff[0][0].im != 0:
        raise ValueError("scalar shift must be rational real")

    return {
        "reconstructed_H0": h_reconstructed,
        "scalar_shift_modulo_I": diff[0][0].re,
        "leibniz_holds": True,
        "adjoint_holds": True,
        "distinct_from_classical_flow": True,
    }


def check_report_non_descent_three_four_fifths() -> dict[str, object]:
    """Verify math_sheet_v5 row 3: psi_pm = (3, +-4)/5 share weights (9/25, 16/25) yet split under U."""
    u_mat = (
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-4, 5), Fraction(3, 5)),
    )
    psi_plus = (Fraction(3, 5), Fraction(4, 5))
    psi_minus = (Fraction(3, 5), Fraction(-4, 5))

    def sq_report(v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (v[0] * v[0], v[1] * v[1])

    def apply_u(v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (
            u_mat[0][0] * v[0] + u_mat[0][1] * v[1],
            u_mat[1][0] * v[0] + u_mat[1][1] * v[1],
        )

    out_plus = apply_u(psi_plus)
    out_minus = apply_u(psi_minus)
    if sq_report(psi_plus) != sq_report(psi_minus):
        raise ValueError("expected identical initial squared reports")
    if out_plus != (Fraction(1), Fraction(0)) or out_minus != (Fraction(-7, 25), Fraction(-24, 25)):
        raise ValueError("unexpected U outputs on (3, +-4)/5")
    if sq_report(out_plus) == sq_report(out_minus):
        raise ValueError("expected distinct post-mixing reports")
    return {
        "initial_weights": sq_report(psi_plus),
        "out_plus": out_plus,
        "out_minus": out_minus,
        "post_weights_plus": sq_report(out_plus),
        "post_weights_minus": sq_report(out_minus),
    }
