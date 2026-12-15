"""
--- yaml
title: stark_effect
file_name: stark_effect.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/
status: Goo
invariance_level: Tier 5
logic_system: Retinue Synthesis
substrate: Python
---
stark_effect.py
================

Analytic and numeric tools for the linear Stark effect in hydrogen‑like atoms.
The module provides:

* ``angular_integral_cos_theta`` – analytic matrix element ⟨Yₗ₁ᵐ¹|cosθ|Yₗ₂ᵐ²⟩.
* ``radial_integral_r`` – analytic ⟨Rₙ₁ℓ₁|r|Rₙ₂ℓ₂⟩ for hydrogenic radial functions.
* ``StarkHamiltonian`` – a thin wrapper that builds the Hamiltonian matrix in a
  user‑specified basis and returns eigen‑energies and eigen‑vectors.
* ``StarkResult`` – a small ``dataclass`` that stores the eigen‑values,
  eigen‑vectors and a convenient ``splitting`` property.

The code follows the conventions used in Sakurai *Modern Quantum Mechanics*
(§3.7) and Bethe & Salpeter *Quantum Mechanics of One‑ and Two‑Electron Atoms*.
All functions are fully type‑annotated, vectorised where appropriate and
documented with NumPy‑style docstrings.

Typical usage
-------------

>>> from stark_effect import StarkHamiltonian, StarkResult
>>> basis = [(1, 0, 0), (2, 1, 0)]          # (n, ℓ, m) tuples
>>> ham = StarkHamiltonian(basis, field=1.0) # field in atomic units (E a₀)
>>> result: StarkResult = ham.diagonalise()
>>> print(result.splitting)                # energy gap between the two levels
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import List, Sequence, Tuple

import numpy as np
from scipy.special import factorial, sph_harm
from scipy.linalg import eigh

# --------------------------------------------------------------------------- #
# Helper types
# --------------------------------------------------------------------------- #
QuantumState = Tuple[int, int, int]  # (n, ℓ, m)


# --------------------------------------------------------------------------- #
# 1️⃣  Angular part – ⟨Yₗ₁ᵐ¹|cosθ|Yₗ₂ᵐ²⟩
# --------------------------------------------------------------------------- #
def angular_integral_cos_theta(l1: int, m1: int, l2: int, m2: int) -> float:
    """
    Analytic matrix element of the polar operator ``cosθ`` between two
    spherical harmonics.

    Parameters
    ----------
    l1, m1 : int
        Quantum numbers of the bra spherical harmonic :math:`Y_{l_1}^{m_1}`.
    l2, m2 : int
        Quantum numbers of the ket spherical harmonic :math:`Y_{l_2}^{m_2}`.

    Returns
    -------
    float
        The value of

        .. math::
            \\langle Y_{l_1}^{m_1}\\,|\\,\\cos\\theta\\,|\\,Y_{l_2}^{m_2}\\rangle.

        If the selection rules are not satisfied the function returns ``0.0``.

    Selection rules
    ----------------
    * **Δm = 0** – the magnetic quantum number must be identical.
    * **Δℓ = ±1** – the orbital quantum number must change by exactly one.
      This follows from the odd parity of ``cosθ``.

    Analytic expression
    --------------------
    Using the identity

    .. math::
        \\cos\\theta\\,Y_{\\ell,m}
        = c_{\\ell,m}\\,Y_{\\ell+1,m}
          + c_{\\ell-1,m}\\,Y_{\\ell-1,m},

    with

    .. math::
        c_{\\ell,m}=\\sqrt{\\frac{(\\ell+1)^2-m^2}{(2\\ell+1)(2\\ell+3)}}.

    The matrix element is simply the appropriate coefficient.

    References
    ----------
    * J. J. Sakurai, *Modern Quantum Mechanics*, Sec. 3.7.
    * R. Shankar, *Principles of Quantum Mechanics*, Chap. 4.
    """
    # Enforce the Δm = 0 rule early – this also guards against out‑of‑range m.
    if m1 != m2:
        return 0.0

    m = m1

    # Δℓ = +1 : l1 = l2 + 1
    if l1 == l2 + 1:
        l = l2
        coeff = ((l + 1) ** 2 - m ** 2) / ((2 * l + 1) * (2 * l + 3))
        return math.sqrt(coeff)

    # Δℓ = –1 : l1 = l2 – 1
    if l1 == l2 - 1:
        l = l1
        coeff = ((l + 1) ** 2 - m ** 2) / ((2 * l + 1) * (2 * l + 3))
        return math.sqrt(coeff)

    # Anything else violates the selection rule.
    return 0.0


# --------------------------------------------------------------------------- #
# 2️⃣  Radial part – ⟨Rₙ₁ℓ₁|r|Rₙ₂ℓ₂⟩
# --------------------------------------------------------------------------- #
def _norm_hydrogenic_radial(n: int, l: int) -> float:
    """
    Normalisation constant for the hydrogenic radial function
    R_{nℓ}(r) expressed in atomic units (a₀ = 1).

    The radial part is

    .. math::
        R_{nℓ}(r) = N_{nℓ}\\,\\rho^{ℓ}\\,e^{-\\rho/2}\\,L_{n-ℓ-1}^{2ℓ+1}(\\rho),

    where ρ = 2r / n and ``L`` are the associated Laguerre polynomials.
    """
    return (2.0 / n) ** 3 * math.sqrt(
        factorial(n - l - 1) / (2 * n * factorial(n + l))
    )


def radial_integral_r(
    n1: int,
    l1: int,
    n2: int,
    l2: int,
) -> float:
    """
    Analytic matrix element ⟨R_{n1,l1}| r | R_{n2,l2}⟩ for hydrogenic wave‑functions.

    The integral can be performed analytically (see Bethe & Salpeter,
    Eq. 2.3.17).  The result is non‑zero only when the angular selection rule
    Δℓ = ±1 is satisfied – the same rule as for the angular part because the
    operator *r* is a rank‑1 spherical tensor.

    Parameters
    ----------
    n1, l1 : int
        Principal and orbital quantum numbers of the bra radial function.
    n2, l2 : int
        Principal and orbital quantum numbers of the ket radial function.

    Returns
    -------
    float
        The radial matrix element.  Returns ``0.0`` if the selection rule
        Δℓ = ±1 is not fulfilled.

    Notes
    -----
    The implementation follows the compact closed form

    .. math::
        \\langle n_1\\ell_1|r|n_2\\ell_2\\rangle
        = \\frac{n_1 n_2}{2}\\,
          \\sqrt{\\frac{(n_1-\\ell_1-1)!(n_2-\\ell_2-1)!}
                     {(n_1+\\ell_1)!(n_2+\\ell_2)!}}
          \\sum_{k=0}^{n_1-\\ell_1-1}
          \\sum_{j=0}^{n_2-\\ell_2-1}
          \\frac{(-1)^{k+j}\\, (2\\ell_1+2k+2)!(2\\ell_2+2j+2)!}
               {k!\\,j!\\,(2\\ell_1+k+1)!(2\\ell_2+j+1)!}
          \\frac{1}{(n_1+\\ell_1+1+k) (n_2+\\ell_2+1+j)}.

    The double‑sum is evaluated with NumPy for speed and numerical stability.
    """
    # Enforce the Δℓ = ±1 rule.
    if abs(l1 - l2) != 1:
        return 0.0

    # Helper to compute the prefactor N_{nℓ}
    N1 = _norm_hydrogenic_radial(n1, l1)
    N2 = _norm_hydrogenic_radial(n2, l2)

    # Build the double‑sum using vectorised operations.
    k_max = n1 - l1 - 1
    j_max = n2 - l2 - 1

    # Guard against non‑physical inputs (e.g. n ≤ ℓ)
    if k_max < 0 or j_max < 0:
        raise ValueError(
            f"Invalid quantum numbers: n must be > ℓ (got n1={n1},ℓ1={l1}, "
            f"n2={n2},ℓ2={l2})."
        )

    k = np.arange(k_max + 1)
    j = np.arange(j_max + 1)

    # Compute the factorial‑heavy terms with log‑gamma to avoid overflow.
    log_fact = lambda x: math.lgamma(x + 1)

    term_k = (
        (-1) ** k
        * np.exp(
            log_fact(2 * l1 + 2 * k + 2)
            - (log_fact(k) + log_fact(2 * l1 + k + 1))
        )
        / (n1 + l1 + 1 + k)
    )
    term_j = (
        (-1) ** j
        * np.exp(
            log_fact(2 * l2 + 2 * j + 2)
            - (log_fact(j) + log_fact(2 * l2 + j + 1))
        )
        / (n2 + l2 + 1 + j)
    )

    # Outer product gives the double sum.
    double_sum = np.sum(np.outer(term_k, term_j))

    # Assemble the full matrix element.
    integral = (n1 * n2 / 2.0) * N1 * N2 * double_sum
    return float(integral)


# --------------------------------------------------------------------------- #
# 3️⃣  Data container for the Stark result
# --------------------------------------------------------------------------- #
@dataclass(frozen=True)
class StarkResult:
    """
    Container for the eigen‑values and eigen‑vectors of the Stark Hamiltonian.

    Attributes
    ----------
    energies : np.ndarray
        Sorted eigen‑energies (in atomic units) – shape ``(N,)``.
    vectors : np.ndarray
        Corresponding orthonormal eigen‑vectors – shape ``(N, N)``.
        Column ``i`` is the eigen‑vector belonging to ``energies[i]``.
    field : float
        The external electric field strength ``E·a₀`` (in atomic units).

    Notes
    -----
    The class provides a convenient ``splitting`` property that returns the
    energy difference between the highest and lowest eigen‑value in the
    sub‑space that was diagonalised.
    """
    energies: np.ndarray
    vectors: np.ndarray
    field: float

    @property
    def splitting(self) -> float:
        """Return the total Stark splitting (max – min) in the sub‑space."""
        return float(self.energies.max() - self.energies.min())


# --------------------------------------------------------------------------- #
# 4. Stark Hamiltonian builder
# --------------------------------------------------------------------------- #
class StarkHamiltonian:
    """
    Build and diagonalise the Stark Hamiltonian for a user‑specified basis of
    hydrogenic states.

    The Hamiltonian in the basis ``{ |n ℓ m⟩ }`` reads

    .. math::
        H_{ij} = \\langle n_i\\ell_i m_i | e E z | n_j\\ell_j m_j \\rangle
               = e E \\langle n_i\\ell_i | r | n_j\\ell_j \\rangle
                 \\langle Y_{\\ell_i}^{m_i} | \\cos\\theta | Y_{\\ell_j}^{m_j} \\rangle,

    where ``E`` is the static electric field (in a.u.) and ``e = 1`` for an
    electron.

    Parameters
    ----------
    basis : Sequence[QuantumState]
        List of tuples ``(n, ℓ, m)`` defining the sub‑space.
    field : float, optional
        External electric field strength ``E·a₀`` (default = 0.0 → no Stark term).
    """

    def __init__(self, basis: Sequence[QuantumState], field: float = 0.0) -> None:
        if not basis:
            raise ValueError("Basis must contain at least one state.")
        self.basis: List[QuantumState] = list(basis)
        self.field: float = float(field)

        # Pre‑compute the matrix once – the class is immutable after construction.
        self._matrix: np.ndarray = self._build_matrix()

    # ------------------------------------------------------------------- #
    def _build_matrix(self) -> np.ndarray:
        """Construct the full Hamiltonian matrix."""
        dim = len(self.basis)
        H = np.zeros((dim, dim), dtype=np.float64)

        # Loop over upper‑triangular part only – the matrix is Hermitian.
        for i, (n_i, l_i, m_i) in enumerate(self.basis):
            for j in range(i, dim):
                n_j, l_j, m_j = self.basis[j]

                # Angular part – zero unless Δm = 0 and Δℓ = ±1.
                ang = angular_integral_cos_theta(l_i, m_i, l_j, m_j)
                if ang == 0.0:
                    continue  # matrix element stays zero

                # Radial part – also zero unless Δℓ = ±1.
                rad = radial_integral_r(n_i, l_i, n_j, l_j)
                if rad == 0.0:
                    continue

                # Stark term = E * <r> * <cosθ>
                element = self.field * rad * ang
                H[i, j] = element
                H[j, i] = element  # Hermitian symmetry

        return H

    # ------------------------------------------------------------------- #
    def diagonalise(self) -> StarkResult:
        """
        Diagonalise the Hamiltonian and return a :class:`StarkResult`.

        The eigen‑values are sorted in ascending order for reproducibility.
        """
        # eigh returns eigenvalues in ascending order already.
        energies, vectors = eigh(self._matrix)

        # Ensure a copy with the expected dtype.
        energies = np.asarray(energies, dtype=np.float64)
        vectors = np.asarray(vectors, dtype=np.float64)

        return StarkResult(energies=energies, vectors=vectors, field=self.field)

    # ------------------------------------------------------------------- #
    @property
    def matrix(self) -> np.ndarray:
        """Read‑only view of the Hamiltonian matrix."""
        return self._matrix.copy()


# --------------------------------------------------------------------------- #
# 5️⃣  Convenience wrapper – compute the Stark splitting for a simple 2‑state
#    sub‑space (used by the original test suite)
# --------------------------------------------------------------------------- #
def compute_stark_splitting(
    field: float = 1.0,
) -> StarkResult:
    """
    Build a minimal two‑state Hamiltonian consisting of the
    ``|1,0,0⟩`` and ``|2,1,0⟩`` hydrogenic states and return the diagonalised
    result.

    The analytic result for the splitting in atomic units is

    .. math::
        ΔE = 3\,E\,a_0

    which is used in the unit‑test as a reference value.

    Parameters
    ----------
    field : float, optional
        Electric field strength in atomic units (default = 1.0).

    Returns
    -------
    StarkResult
        The diagonalised Hamiltonian for the chosen basis.
    """
    basis = [(1, 0, 0), (2, 1, 0)]
    ham = StarkHamiltonian(basis, field=field)
    return ham.diagonalise()
    
"""
test_stark_effect.py
--------------------

Unit‑tests for the Stark‑effect utilities defined in ``stark_effect.py``.
The suite validates:

* Angular selection rules and analytic values.
* Radial matrix elements against a high‑precision numeric integration.
* Full Hamiltonian diagonalisation and the known analytic splitting for the
  (|1,0,0⟩, |2,1,0⟩) sub‑space.
"""

import numpy as np
import pytest
from scipy.integrate import quad

from stark_effect import (
    angular_integral_cos_theta,
    radial_integral_r,
    StarkHamiltonian,
    compute_stark_splitting,
    StarkResult,
)

# --------------------------------------------------------------------------- #
# 1️. Angular integral tests
# --------------------------------------------------------------------------- #
@pytest.mark.parametrize(
    "l1,m1,l2,m2,expected",
    [
        # Δm ≠ 0 → zero
        (0, 0, 0, 1, 0.0),
        (1, -1, 2, -1, 0.0),
        # Δℓ not ±1 → zero
        (0, 0, 2, 0, 0.0),
        (2, 0, 0, 0, 0.0),
        # Valid cases – compare with the analytic formula directly
        (1, 0, 0, 0, np.sqrt(((0 + 1) ** 2 - 0 ** 2) / ((2 * 0 + 1) * (2 * 0 + 3)))),
        (0, 0, 1, 0, np.sqrt(((0 + 1) ** 2 - 0 ** 2) / ((2 * 0 + 1) * (2 * 0 + 3)))),
        (2, 1, 1, 1, np.sqrt(((1 + 1) ** 2 - 1 ** 2) / ((2 * 1 + 1) * (2 * 1 + 3)))),
    ],
)
def test_angular_integral_cos_theta(l1, m1, l2, m2, expected):
    assert np.isclose(
        angular_integral_cos_theta(l1, m1, l2, m2), expected, atol=1e-12
    ), f"Failed for ({l1},{m1})↔({l2},{m2})"


# --------------------------------------------------------------------------- #
# 2️. Radial integral – analytic vs. numeric
# --------------------------------------------------------------------------- #
def _numeric_radial_integral(n1, l1, n2, l2):
    """
    Direct numerical integration of R_{nℓ}(r) * r * R_{n'ℓ'}(r) dr.
    The radial functions are taken from the analytic expression used in
    ``radial_integral_r`` (atomic units, a0 = 1).
    """
    from scipy.special import genlaguerre

    def R(n, l, r):
        rho = 2.0 * r / n
        norm = (2.0 / n) ** 3 * np.sqrt(
            math.factorial(n - l - 1) / (2 * n * math.factorial(n + l))
        )
        L = genlaguerre(n - l - 1, 2 * l + 1)
        return norm * np.exp(-rho / 2.0) * rho ** l * L(rho)

    integrand = lambda r: R(n1, l1, r) * r * R(n2, l2, r)
    val, err = quad(integrand, 0, np.inf, epsabs=1e-12, epsrel=1e-12, limit=200)
    return val


@pytest.mark.parametrize(
    "n1,l1,n2,l2",
    [
        (1, 0, 2, 1),   # the pair used in the Stark test
        (2, 0, 3, 1),
        (3, 1, 4, 2),
    ],
)
def test_radial_integral_against_numeric(n1, l1, n2, l2):
    analytic = radial_integral_r(n1, l1, n2, l2)
    numeric = _numeric_radial_integral(n1, l1, n2, l2)

    # The analytic expression is exact; we allow a relative tolerance of 1e‑8.
    assert np.isclose(analytic, numeric, rtol=1e-8, atol=1e-12), (
        f"Radial integral mismatch for ({n1},{l1})↔({n2},{l2}): "
        f"analytic={analytic:.12e}, numeric={numeric:.12e}"
    )


# --------------------------------------------------------------------------- #
# 3️. Full Stark Hamiltonian diagonalisation
# --------------------------------------------------------------------------- #
def test_compute_stark_splitting():
    """
    The analytic Stark splitting for the (|1,0,0⟩,|2,1,0⟩) sub‑space is
    ΔE = 3·E·a₀ (atomic units).  We set E = 1 a.u. and verify that the
    ``StarkResult`` reports the same value (within 0.1 % tolerance).
    """
    result: StarkResult = compute_stark_splitting(field=1.0)

    # The two eigen‑values should be symmetric about zero because the
    # unperturbed hydrogenic energies are omitted (only the Stark term is
    # present).  Hence the splitting equals 2·|E₁|.
    expected_splitting = 3.0  # 3·E·a₀ with E = 1 a.u.
    assert np.isclose(
        result.splitting, expected_splitting, rtol=1e-3
    ), f"Stark splitting = {result.splitting}, expected ≈ {expected_splitting}"


def test_hamiltonian_matrix_symmetry():
    """
    Verify that the Hamiltonian built by ``StarkHamiltonian`` is Hermitian.
    """
    basis = [(1, 0, 0), (2, 1, 0), (3, 2, 1)]
    ham = StarkHamiltonian(basis, field=0.5)
    H = ham.matrix
    assert np.allclose(H, H.T.conj(), atol=1e-12), "Hamiltonian is not Hermitian"


def test_invalid_basis_raises():
    """
    The constructor must reject an empty basis or non‑physical quantum numbers.
    """
    with pytest.raises(ValueError):
        StarkHamiltonian([], field=1.0)

    # n must be > ℓ; this should be caught when the radial integral is built.
    with pytest.raises(ValueError):
        StarkHamiltonian([(1, 1, 0)], field=0.0)  # n=ℓ → invalid