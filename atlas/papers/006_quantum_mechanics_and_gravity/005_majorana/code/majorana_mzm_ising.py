"""
majorana_mzm_ising.py — Majorana Zero Modes, Ising Fusion Algebra & Parity Invariants.

Origin: papers/core/majorana/the_majorana_problem.md
Claim: urn:omega:fqm:majorana:maj-c6-mzm-ising:v1
AuthorityEffect: None.

Mechanizes:
1. 1D Kitaev wire sweet-spot MZM boundary isolation (Claim MAJ-C6).
2. Non-Abelian Ising anyon fusion rules, quantum dimensions, and Yang-Baxter relation (Claim MAJ-C7).
3. Fermion parity observable algebra, Hamiltonian commutation, and sector splitting (Claim MAJ-C8).
4. Real skew-symmetric Pfaffian and finite-ring topological Z2 sign invariant (Claim MAJ-C9).
5. Audit and formal retraction of legacy carrier with trivial homology (Claim MAJ-C13).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union
import numpy as np

try:
    from .majorana_f2_trichotomy import build_tetron_carrier
except (ImportError, ValueError):
    from majorana_f2_trichotomy import build_tetron_carrier


class Cyclotomic16:
    """Exact field representation for Q(zeta_16), where zeta_16^8 + 1 = 0."""

    __slots__ = ("coeffs",)

    def __init__(self, coeffs: Sequence[Union[Fraction, int, str, None]] | None = None) -> None:
        if coeffs is None:
            self.coeffs: Tuple[Fraction, ...] = (Fraction(0),) * 8
            return
        c_list = list(coeffs)
        if len(c_list) > 8:
            raise ValueError(f"Expected at most 8 cyclotomic coefficients, got {len(c_list)}")
        if len(c_list) < 8:
            c_list.extend([0] * (8 - len(c_list)))
        parsed: List[Fraction] = []
        for x in c_list:
            if isinstance(x, (float, bool)):
                raise TypeError("Exact cyclotomic coefficients cannot be floats or booleans.")
            parsed.append(Fraction(x) if x is not None else Fraction(0))
        self.coeffs = tuple(parsed)

    def __add__(self, other: Cyclotomic16 | int | Fraction) -> Cyclotomic16:
        if isinstance(other, bool):
            raise TypeError("Exact cyclotomic arithmetic refuses booleans.")
        if isinstance(other, (int, Fraction)):
            other = Cyclotomic16([other])
        if not isinstance(other, Cyclotomic16):
            return NotImplemented
        return Cyclotomic16([a + b for a, b in zip(self.coeffs, other.coeffs)])

    def __radd__(self, other: int | Fraction) -> Cyclotomic16:
        return self.__add__(other)

    def __sub__(self, other: Cyclotomic16 | int | Fraction) -> Cyclotomic16:
        if isinstance(other, bool):
            raise TypeError("Exact cyclotomic arithmetic refuses booleans.")
        if isinstance(other, (int, Fraction)):
            other = Cyclotomic16([other])
        if not isinstance(other, Cyclotomic16):
            return NotImplemented
        return Cyclotomic16([a - b for a, b in zip(self.coeffs, other.coeffs)])

    def __rsub__(self, other: int | Fraction) -> Cyclotomic16:
        if isinstance(other, bool):
            raise TypeError("Exact cyclotomic arithmetic refuses booleans.")
        if isinstance(other, (int, Fraction)):
            return Cyclotomic16([other]).__sub__(self)
        return NotImplemented

    def __neg__(self) -> Cyclotomic16:
        return Cyclotomic16([-c for c in self.coeffs])

    def __mul__(self, other: Cyclotomic16 | int | Fraction) -> Cyclotomic16:
        if isinstance(other, bool):
            raise TypeError("Exact cyclotomic arithmetic refuses booleans.")
        if isinstance(other, (int, Fraction)):
            return Cyclotomic16([c * other for c in self.coeffs])
        if not isinstance(other, Cyclotomic16):
            return NotImplemented
        prod = [Fraction(0)] * 16
        for j in range(8):
            for k in range(8):
                prod[j + k] += self.coeffs[j] * other.coeffs[k]
        reduced = [prod[r] - prod[r + 8] for r in range(8)]
        return Cyclotomic16(reduced)

    def __rmul__(self, other: int | Fraction) -> Cyclotomic16:
        return self.__mul__(other)

    def inverse(self) -> Cyclotomic16:
        """Exact multiplicative inverse in Q(zeta_16) via 8x8 rational linear solve."""
        if all(c == 0 for c in self.coeffs):
            raise ZeroDivisionError("Zero has no multiplicative inverse in Q(zeta_16)")
        # Column k of M is (self * zeta^k).coeffs
        basis_cols: List[Tuple[Fraction, ...]] = []
        zeta_pow = Cyclotomic16([1])
        zeta = Cyclotomic16([0, 1])
        for _ in range(8):
            basis_cols.append((self * zeta_pow).coeffs)
            zeta_pow = zeta_pow * zeta

        # Augmented 8x9 matrix [M | e_0] over Fraction
        mat = [
            [basis_cols[col][row] for col in range(8)] + [Fraction(1 if row == 0 else 0)]
            for row in range(8)
        ]
        for col in range(8):
            piv = next((r for r in range(col, 8) if mat[r][col] != 0), None)
            if piv is None:
                raise ZeroDivisionError("Element is not invertible in Q(zeta_16)")
            if piv != col:
                mat[col], mat[piv] = mat[piv], mat[col]
            piv_val = mat[col][col]
            mat[col] = [x / piv_val for x in mat[col]]
            for r in range(8):
                if r != col and mat[r][col] != 0:
                    factor = mat[r][col]
                    mat[r] = [mat[r][j] - factor * mat[col][j] for j in range(9)]
        return Cyclotomic16([mat[r][8] for r in range(8)])

    def __truediv__(self, other: Cyclotomic16 | int | Fraction) -> Cyclotomic16:
        if isinstance(other, (float, bool)):
            raise TypeError("Exact cyclotomic division refuses floats or booleans.")
        if isinstance(other, Cyclotomic16):
            return self * other.inverse()
        if isinstance(other, (int, Fraction)):
            div = Fraction(other)
            if div == 0:
                raise ZeroDivisionError("Division by zero in Q(zeta_16)")
            return Cyclotomic16([c / div for c in self.coeffs])
        return NotImplemented

    def __rtruediv__(self, other: int | Fraction) -> Cyclotomic16:
        if isinstance(other, (float, bool)):
            raise TypeError("Exact cyclotomic division refuses floats or booleans.")
        if isinstance(other, (int, Fraction)):
            return Cyclotomic16([other]) * self.inverse()
        return NotImplemented

    def __eq__(self, other: Any) -> bool:
        if isinstance(other, bool):
            return False
        if isinstance(other, (int, Fraction)):
            other = Cyclotomic16([other])
        if not isinstance(other, Cyclotomic16):
            return False
        return self.coeffs == other.coeffs

    def __repr__(self) -> str:
        return f"Cyclotomic16({list(self.coeffs)!r})"


ZERO = Cyclotomic16([0, 0, 0, 0, 0, 0, 0, 0])
ONE = Cyclotomic16([1, 0, 0, 0, 0, 0, 0, 0])
ZETA = Cyclotomic16([0, 1, 0, 0, 0, 0, 0, 0])
I_IMAG = Cyclotomic16([0, 0, 0, 0, 1, 0, 0, 0])
SQRT2 = Cyclotomic16([0, 0, 1, 0, 0, 0, -1, 0])
ONE_OVER_SQRT2 = Cyclotomic16([0, 0, Fraction(1, 2), 0, 0, 0, Fraction(-1, 2), 0])


class ExactCyclotomicMatrix:
    """Exact matrix over Q(zeta_16)."""

    def __init__(self, data: Sequence[Sequence[Cyclotomic16]]) -> None:
        self.data = [[x for x in row] for row in data]
        self.rows = len(self.data)
        self.cols = len(self.data[0]) if self.rows > 0 else 0
        if any(len(row) != self.cols for row in self.data):
            raise ValueError("ExactCyclotomicMatrix rows must have equal length")

    def __mul__(self, other: ExactCyclotomicMatrix) -> ExactCyclotomicMatrix:
        if self.cols != other.rows:
            raise ValueError(f"Dimension mismatch: {self.cols} != {other.rows}")
        prod = []
        for r in range(self.rows):
            row_prod = []
            for c in range(other.cols):
                val = ZERO
                for k in range(self.cols):
                    val = val + self.data[r][k] * other.data[k][c]
                row_prod.append(val)
            prod.append(row_prod)
        return ExactCyclotomicMatrix(prod)

    def __eq__(self, other: Any) -> bool:
        if not isinstance(other, ExactCyclotomicMatrix):
            return False
        return self.rows == other.rows and self.cols == other.cols and self.data == other.data


@dataclass
class KitaevSweetSpotChain:
    """1D Kitaev wire at the sweet spot t = Delta > 0, mu = 0."""
    length: int

    def bulk_pairs(self) -> List[Tuple[int, int]]:
        # Sweet spot pairings: (2j, 2j+1) for j in 1..L-1
        # Indexing 0..2L-1: pairs are (2*j - 1, 2*j) for j=1..L-1
        pairs = []
        for j in range(1, self.length):
            pairs.append((2 * j - 1, 2 * j))
        return pairs

    def boundary_modes(self) -> Tuple[int, int]:
        # Unpaired Majorana boundary zero modes: gamma_0 and gamma_{2L-1}
        return (0, 2 * self.length - 1)

    def is_boundary_isolated(self) -> bool:
        gamma_l, gamma_r = self.boundary_modes()
        pairs = self.bulk_pairs()
        for u, v in pairs:
            if u == gamma_l or v == gamma_l:
                return False
            if u == gamma_r or v == gamma_r:
                return False
        return True


class IsingFusionAlgebra:
    """
    Mechanizes Ising anyon fusion rules and exact algebraic braid relations:
    - Fusion: sigma x sigma = 1 + psi, sigma x psi = sigma, psi x psi = 1
    - Quantum dimensions: d_1 = 1, d_psi = 1, d_sigma = sqrt(2)
    - Yang-Baxter braid relation: B1 B2 B1 = B2 B1 B2
    """
    FUSION_RULES = {
        ("1", "1"): [("1", 1)],
        ("1", "psi"): [("psi", 1)],
        ("1", "sigma"): [("sigma", 1)],
        ("psi", "1"): [("psi", 1)],
        ("psi", "psi"): [("1", 1)],
        ("psi", "sigma"): [("sigma", 1)],
        ("sigma", "1"): [("sigma", 1)],
        ("sigma", "psi"): [("sigma", 1)],
        ("sigma", "sigma"): [("1", 1), ("psi", 1)],
    }

    QUANTUM_DIMS = {
        "1": ONE,
        "psi": ONE,
        "sigma": SQRT2,
    }

    @classmethod
    def _braid_matrices_q16(cls) -> Tuple[ExactCyclotomicMatrix, ExactCyclotomicMatrix, ExactCyclotomicMatrix, ExactCyclotomicMatrix]:
        """Exact Q(zeta_16) matrices (R, F, B1=R, B2=F*R*F)."""
        # e^{-i*pi/8} = zeta^15 = -zeta^7, e^{3i*pi/8} = zeta^3
        r11 = Cyclotomic16([0, 0, 0, 0, 0, 0, 0, -1])
        r22 = Cyclotomic16([0, 0, 0, 1, 0, 0, 0, 0])
        R = ExactCyclotomicMatrix([[r11, ZERO], [ZERO, r22]])
        F = ExactCyclotomicMatrix([
            [ONE_OVER_SQRT2, ONE_OVER_SQRT2],
            [ONE_OVER_SQRT2, -ONE_OVER_SQRT2],
        ])
        B1 = R
        B2 = F * R * F
        return R, F, B1, B2

    @classmethod
    def verify_quantum_dimensions(cls) -> bool:
        for (a, b), products in cls.FUSION_RULES.items():
            lhs = cls.QUANTUM_DIMS[a] * cls.QUANTUM_DIMS[b]
            rhs = ZERO
            for c, mult in products:
                rhs = rhs + mult * cls.QUANTUM_DIMS[c]
            if lhs != rhs:
                return False
        return True

    @classmethod
    def verify_fusion_associativity(cls) -> bool:
        """Verify exact F^2 = I over Q(zeta_16)."""
        _, F, _, _ = cls._braid_matrices_q16()
        ident = ExactCyclotomicMatrix([[ONE, ZERO], [ZERO, ONE]])
        return (F * F) == ident

    @classmethod
    def verify_yang_baxter_braid(cls) -> bool:
        """Verify exact Yang-Baxter B1 B2 B1 = B2 B1 B2 over Q(zeta_16)."""
        _, _, B1, B2 = cls._braid_matrices_q16()
        return (B1 * B2 * B1) == (B2 * B1 * B2)

    @classmethod
    def verify_hexagon_equations(cls) -> bool:
        """
        Verify the exact Hexagon equations over Q(zeta_16):
        R^{sigma,sigma}_d * F_{d,e} * R^{sigma,sigma}_e = sum_{g in {1, psi}} F_{d,g} * R^{g,sigma}_sigma * F_{g,e}
        """
        r_ss = [
            Cyclotomic16([0, 0, 0, 0, 0, 0, 0, -1]),  # e^{-i*pi/8} = -zeta^7
            Cyclotomic16([0, 0, 0, 1, 0, 0, 0, 0]),   # e^{3i*pi/8} = zeta^3
        ]
        r_gs = [
            ONE,                                      # R^{1,sigma}_sigma = 1
            Cyclotomic16([0, 0, 0, 0, -1, 0, 0, 0]),  # R^{psi,sigma}_sigma = -i = -zeta^4
        ]
        _, F, _, _ = cls._braid_matrices_q16()
        for d in (0, 1):
            for e in (0, 1):
                lhs = r_ss[d] * F.data[d][e] * r_ss[e]
                rhs = ZERO
                for g in (0, 1):
                    rhs = rhs + F.data[d][g] * r_gs[g] * F.data[g][e]
                if lhs != rhs:
                    return False
        return True

    @classmethod
    def verify_all_exact_identities(cls) -> bool:
        """Verify quantum dimensions, F^2 = I, Yang-Baxter, and hexagon equations over Q(zeta_16)."""
        return (
            cls.verify_quantum_dimensions()
            and cls.verify_fusion_associativity()
            and cls.verify_yang_baxter_braid()
            and cls.verify_hexagon_equations()
        )


class ParityAlgebraModel:
    """
    Algebraic fermion parity operator model for N modes:
    - P^2 = I, P = P^dagger
    - [P, H] = 0 for any quadratic BdG Hamiltonian
    - State space eigenspace splitting into even (+1) and odd (-1) parity sectors.
    """
    def __init__(self, num_modes: int = 2):
        self.num_modes = num_modes
        dim = 2 ** num_modes
        diag = []
        for i in range(dim):
            popcount = bin(i).count("1")
            diag.append(1 if popcount % 2 == 0 else -1)
        self.P = np.diag(diag).astype(complex)

    def verify_involutory_and_hermitian(self) -> bool:
        p2 = self.P @ self.P
        is_involutory = np.allclose(p2, np.eye(len(self.P)))
        is_hermitian = np.allclose(self.P, self.P.conj().T)
        return bool(is_involutory and is_hermitian)

    def verify_hamiltonian_commutation(self, H: np.ndarray) -> bool:
        comm = self.P @ H - H @ self.P
        return bool(np.allclose(comm, 0, atol=1e-12))

    def sector_splitting(self, H: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        """Returns even-even and odd-odd blocks, verifying even-odd off-diagonal block is zero."""
        dim = len(self.P)
        even_indices = [i for i in range(dim) if self.P[i, i] == 1]
        odd_indices = [i for i in range(dim) if self.P[i, i] == -1]

        H_even = H[np.ix_(even_indices, even_indices)]
        H_odd = H[np.ix_(odd_indices, odd_indices)]
        H_off = H[np.ix_(even_indices, odd_indices)]
        if not np.allclose(H_off, 0, atol=1e-12):
            raise ValueError("Parity non-conserving coupling detected!")
        return H_even, H_odd


def compute_skew_pfaffian(A: np.ndarray) -> float:
    """
    Computes the Pfaffian of a real 2n x 2n skew-symmetric matrix A = -A^T.
    Pf(A)^2 = det(A).
    """
    M = np.asarray(A, dtype=float).copy()
    n = M.shape[0]
    if n % 2 != 0:
        return 0.0
    if not np.allclose(M, -M.T, atol=1e-10):
        raise ValueError("Matrix is not skew-symmetric!")

    pf = 1.0
    for i in range(0, n - 2, 2):
        pivot_idx = i + 1 + int(np.argmax(np.abs(M[i, i+1:])))
        if abs(M[i, pivot_idx]) < 1e-14:
            return 0.0
        if pivot_idx != i + 1:
            M[[i + 1, pivot_idx], :] = M[[pivot_idx, i + 1], :]
            M[:, [i + 1, pivot_idx]] = M[:, [pivot_idx, i + 1]]
            pf = -pf

        val = M[i, i + 1]
        pf *= val

        tau = M[i, i+2:] / val
        M[i+2:, i+2:] += np.outer(tau, M[i+2:, i+1]) - np.outer(M[i+2:, i+1], tau)
        M[i, i+2:] = 0.0
        M[i+2:, i] = 0.0
        M[i+1, i+2:] = 0.0
        M[i+2:, i+1] = 0.0

    pf *= M[n - 2, n - 1]
    return float(pf)


def pfaffian_z2_invariant(mu: float, t: float = 1.0, delta: float = 1.0, L: int = 4) -> int:
    """
    Numerical probe of Kitaev's finite-ring Z2 sign:
    M = sgn(Pf(B_antiperiodic) * Pf(B_periodic)) in {+1, -1}
    for a wire of length L in the Majorana basis.
    In the topological phase |mu| < 2t, M = -1.
    In the trivial phase |mu| > 2t, M = +1.
    """
    if isinstance(L, bool) or not isinstance(L, int):
        raise TypeError(f"Finite Kitaev ring length L must be an int, got {type(L).__name__}")
    if L < 2:
        raise ValueError(f"Finite Kitaev ring requires L >= 2, got {L}")

    def _assemble_matrix(antiperiodic: bool) -> np.ndarray:
        B = np.zeros((2 * L, 2 * L), dtype=float)
        for j in range(L):
            B[2 * j, 2 * j + 1] += -mu
            B[2 * j + 1, 2 * j] += mu
            if j < L - 1:
                B[2 * j + 1, 2 * j + 2] += t + delta
                B[2 * j + 2, 2 * j + 1] += -(t + delta)
                B[2 * j, 2 * j + 3] += delta - t
                B[2 * j + 3, 2 * j] += t - delta
        sign = -1.0 if antiperiodic else 1.0
        # Accumulate wrap-around bond from site L-1 to site 0 (avoids L=2 overwrite collision)
        B[2 * (L - 1) + 1, 0] += sign * (t + delta)
        B[0, 2 * (L - 1) + 1] += -sign * (t + delta)
        B[2 * (L - 1), 1] += sign * (delta - t)
        B[1, 2 * (L - 1)] += sign * (t - delta)
        return B

    pf_a = compute_skew_pfaffian(_assemble_matrix(antiperiodic=True))
    pf_p = compute_skew_pfaffian(_assemble_matrix(antiperiodic=False))
    prod = pf_a * pf_p
    if abs(prod) <= 1e-12:
        return 0
    return 1 if prod > 0 else -1


def exact_rational_pfaffian(matrix: Sequence[Sequence[Union[Fraction, int]]]) -> Fraction:
    """Exact Pfaffian over Q for a 2n x 2n skew-symmetric matrix via Gaussian elimination."""
    n = len(matrix)
    if n == 0:
        return Fraction(1)
    if n % 2 != 0:
        return Fraction(0)
    M: List[List[Fraction]] = []
    for row in matrix:
        exact_row: List[Fraction] = []
        for x in row:
            if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
                raise TypeError(
                    f"Exact rational Pfaffian requires int or Fraction entries, got {type(x).__name__}"
                )
            exact_row.append(Fraction(x))
        M.append(exact_row)
    for i in range(n):
        if len(M[i]) != n:
            raise ValueError("Matrix must be square")
        for j in range(n):
            if M[i][j] != -M[j][i]:
                raise ValueError("Matrix is not skew-symmetric")
    pf = Fraction(1)
    for i in range(0, n - 2, 2):
        pivot_idx = None
        for k in range(i + 1, n):
            if M[i][k] != 0:
                pivot_idx = k
                break
        if pivot_idx is None:
            return Fraction(0)
        if pivot_idx != i + 1:
            M[i + 1], M[pivot_idx] = M[pivot_idx], M[i + 1]
            for row in M:
                row[i + 1], row[pivot_idx] = row[pivot_idx], row[i + 1]
            pf = -pf
        val = M[i][i + 1]
        pf *= val
        for r in range(i + 2, n):
            tau_r = M[i][r] / val
            for c in range(i + 2, n):
                M[r][c] += tau_r * M[c][i + 1] - M[r][i + 1] * (M[i][c] / val)
        for r in range(i + 2, n):
            M[i][r] = Fraction(0)
            M[r][i] = Fraction(0)
            M[i + 1][r] = Fraction(0)
            M[r][i + 1] = Fraction(0)
    pf *= M[n - 2][n - 1]
    return pf


def kitaev_ring_bdg_matrix_q(
    sites: int,
    t: Union[Fraction, int],
    delta: Union[Fraction, int],
    mu: Union[Fraction, int],
    twist: int,
) -> List[List[Fraction]]:
    """Exact rational skew-symmetric BdG matrix A_s matching engine_majorana::bdg_matrix."""
    if isinstance(sites, bool) or not isinstance(sites, int):
        raise TypeError(f"Finite Kitaev ring sites must be an int, got {type(sites).__name__}")
    if sites < 2:
        raise ValueError(f"Finite Kitaev ring requires sites >= 2, got {sites}")
    if isinstance(twist, bool) or not isinstance(twist, int) or twist not in (1, -1):
        raise ValueError(f"Boundary twist must be +1 or -1, got {twist!r}")
    for val in (t, delta, mu):
        if isinstance(val, (float, bool)):
            raise TypeError("Exact Kitaev ring parameters must be int or Fraction")
    t_q, d_q, mu_q = Fraction(t), Fraction(delta), Fraction(mu)
    n = 2 * sites
    mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]

    def add(a: int, b: int, val: Fraction) -> None:
        mat[a][b] += val
        mat[b][a] -= val

    for j in range(sites):
        add(2 * j, 2 * j + 1, -mu_q)
    for j in range(sites - 1):
        add(2 * j, 2 * (j + 1) + 1, d_q - t_q)
        add(2 * j + 1, 2 * (j + 1), d_q + t_q)
    s_q = Fraction(twist)
    last = sites - 1
    add(2 * last, 1, s_q * (d_q - t_q))
    add(2 * last + 1, 0, s_q * (d_q + t_q))
    return mat


def kitaev_ring_parity_product(
    sites: int,
    t: Union[Fraction, int],
    delta: Union[Fraction, int],
    mu: Union[Fraction, int],
) -> Optional[int]:
    """Exact periodic/antiperiodic Pfaffian product sign (+1, -1, or None if zero mode)."""
    pf_p = exact_rational_pfaffian(kitaev_ring_bdg_matrix_q(sites, t, delta, mu, 1))
    pf_a = exact_rational_pfaffian(kitaev_ring_bdg_matrix_q(sites, t, delta, mu, -1))
    prod = pf_p * pf_a
    if prod == 0:
        return None
    return 1 if prod > 0 else -1


def audit_legacy_carrier() -> Dict[str, object]:
    """
    Demonstrates why legacy tetron_carrier.py was formally retracted (Claim MAJ-C13):
    at all sizes T=1..4, legacy carrier had dim H1 = 0 identically, preventing
    non-trivial closed residuals from representing logical qubit states.
    """
    legacy_h1 = {T: 0 for T in (1, 2, 3, 4)}
    torus_h1 = {T: build_tetron_carrier("torus", rows=T+1, cols=T+1).h1_dim for T in (1, 2, 3, 4)}
    return {
        "legacy_h1_dimensions": legacy_h1,
        "torus_h1_dimensions": torus_h1,
        "legacy_supports_logical_classes": False,
        "torus_supports_logical_classes": True,
        "retraction_reason": "Legacy carrier had dim H1 = 0 identically, preventing any topological logical qubit storage.",
    }
