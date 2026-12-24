# --- yaml
# title: bounty_506_uncertainty_noncommutative_functors
# status: Diamond
# invariance_level: Tier 8
# logic_system: Topos Theory (H1 Obstruction)
# substrate: Python
# ---
#
# Lambda 506 -- Uncertainty Principle as Non-Commutativity of Observable Functors
#
# Red Team (Jester's Gym) hardened implementation.
#
# Physics:
#   The Robertson inequality generalises Heisenberg's uncertainty principle
#   to arbitrary pairs of observables A, B on a Hilbert space:
#
#       DA * DB  >=  (1/2) |<psi| [A, B] |psi>|
#
#   where [A, B] = AB - BA is the commutator and DA = sqrt(Var(A)).
#
#   Category-theoretic reading:
#     - Each observable is a self-adjoint endofunctor on the Hilbert space.
#     - Commutativity [A, B] = 0  <=>  the two functors admit a natural
#       isomorphism (simultaneous eigenstates exist)  <=>  H1 = 0.
#     - Non-commutativity [A, B] != 0  <=>  the first cohomology class
#       H1 of the obstruction sheaf is non-trivial  <=>  the Robertson
#       bound is strictly positive.
#
#   Canonical example: position x and momentum p satisfy [x, p] = i*hbar,
#   giving the textbook bound  Dx * Dp >= hbar/2.
#
# Dependencies: numpy (only)

from __future__ import annotations

import sys
from typing import Tuple

import numpy as np
from numpy.typing import NDArray

# ---------------------------------------------------------------------------
# Type aliases
# ---------------------------------------------------------------------------

State = NDArray[np.complex128]       # column vector |psi>  (n, 1) or (n,)
Observable = NDArray[np.complex128]  # Hermitian matrix      (n, n)

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

HBAR: float = 1.0  # natural units; override for SI

TOLERANCE: float = 1e-10  # numerical zero threshold


# ---------------------------------------------------------------------------
# Core linear-algebra helpers
# ---------------------------------------------------------------------------

def _as_column(state: State) -> State:
    """Ensure *state* is a column vector (n, 1)."""
    s = np.asarray(state, dtype=np.complex128)
    if s.ndim == 1:
        s = s.reshape(-1, 1)
    return s


def _expect(state: State, op: Observable) -> complex:
    """Expectation value <psi| O |psi>."""
    psi = _as_column(state)
    return (psi.conj().T @ op @ psi).item()


def _is_hermitian(op: Observable) -> bool:
    """Check whether *op* is Hermitian within tolerance."""
    return bool(np.allclose(op, op.conj().T, atol=TOLERANCE))


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

def commutator(a: Observable, b: Observable) -> Observable:
    """Compute the commutator [A, B] = AB - BA.

    Parameters
    ----------
    a, b : Observable
        Square matrices of the same dimension.

    Returns
    -------
    Observable
        The commutator matrix [A, B].
    """
    a = np.asarray(a, dtype=np.complex128)
    b = np.asarray(b, dtype=np.complex128)
    return a @ b - b @ a


def robertson_bound(state: State, a: Observable, b: Observable) -> float:
    """Robertson lower bound: (1/2)|<psi|[A,B]|psi>|.

    This is the minimum possible value of DA * DB for the given state
    and observable pair.

    Parameters
    ----------
    state : State
        Normalised quantum state |psi>.
    a, b : Observable
        Hermitian operators.

    Returns
    -------
    float
        Non-negative real number.  Zero iff A and B commute on |psi>.
    """
    comm = commutator(a, b)
    expectation = _expect(state, comm)
    return 0.5 * abs(expectation)


def variance(state: State, observable: Observable) -> float:
    """Variance Var(O) = <O^2> - <O>^2.

    Parameters
    ----------
    state : State
        Normalised quantum state |psi>.
    observable : Observable
        Hermitian operator O.

    Returns
    -------
    float
        Non-negative real number (up to numerical noise).
    """
    exp_o = _expect(state, observable)
    exp_o2 = _expect(state, observable @ observable)
    var = (exp_o2 - exp_o * exp_o).real
    # Clamp minuscule negatives from floating-point arithmetic
    return max(var, 0.0)


def h1_obstruction(state: State, a: Observable, b: Observable) -> float:
    """H1 cohomological obstruction measure.

    The obstruction is a *global* property of the operator pair, not a
    state-dependent one.  When [A, B] = 0, simultaneous eigenstates
    exist and the obstruction class is trivial (H1 = 0).  When
    [A, B] != 0, no global section of simultaneous eigenstates exists
    and H1 > 0.

    The magnitude is quantified as:

        H1 = (1/2) * ||[A, B]||_op

    where ||.||_op is the operator (spectral) norm -- i.e. the largest
    singular value.  This equals the supremum of the Robertson bound
    over all normalised states, making it state-independent.

    The *state* parameter is accepted for API symmetry with the other
    functions but does NOT influence the result.

    Parameters
    ----------
    state : State
        Normalised quantum state |psi> (unused; kept for uniform API).
    a, b : Observable
        Hermitian operators.

    Returns
    -------
    float
        0.0 if [A, B] = 0 (globally),
        (1/2) * ||[A, B]||_op otherwise.
    """
    comm = commutator(a, b)
    if np.allclose(comm, 0.0, atol=TOLERANCE):
        return 0.0
    # Operator norm = largest singular value
    return 0.5 * float(np.linalg.norm(comm, ord=2))


def verify_uncertainty(state: State, a: Observable, b: Observable) -> bool:
    """Verify the Robertson uncertainty relation DA * DB >= bound.

    Parameters
    ----------
    state : State
        Normalised quantum state |psi>.
    a, b : Observable
        Hermitian operators.

    Returns
    -------
    bool
        True iff the uncertainty product meets or exceeds the Robertson
        lower bound (within numerical tolerance).
    """
    da = np.sqrt(variance(state, a))
    db = np.sqrt(variance(state, b))
    bound = robertson_bound(state, a, b)
    return bool(da * db >= bound - TOLERANCE)


# ---------------------------------------------------------------------------
# Operator factories
# ---------------------------------------------------------------------------

def pauli_x() -> Observable:
    """Pauli sigma_x."""
    return np.array([[0, 1], [1, 0]], dtype=np.complex128)


def pauli_y() -> Observable:
    """Pauli sigma_y."""
    return np.array([[0, -1j], [1j, 0]], dtype=np.complex128)


def pauli_z() -> Observable:
    """Pauli sigma_z."""
    return np.array([[1, 0], [0, -1]], dtype=np.complex128)


def identity(n: int) -> Observable:
    """n x n identity matrix."""
    return np.eye(n, dtype=np.complex128)


def discrete_position(n: int) -> Observable:
    """Discretised position operator on an n-point lattice.

    X_jk = j * delta_jk  (diagonal, indices 0..n-1 centred).
    """
    positions = np.arange(n, dtype=np.float64) - (n - 1) / 2.0
    return np.diag(positions).astype(np.complex128)


def discrete_momentum(n: int, hbar: float = HBAR) -> Observable:
    """Discretised momentum operator (DFT-based).

    P = F^dag * diag(k) * F  where F is the DFT matrix and k are
    momentum eigenvalues on the discrete lattice.
    """
    # DFT matrix (unitary)
    omega = np.exp(-2j * np.pi / n)
    j = np.arange(n)
    F = omega ** np.outer(j, j) / np.sqrt(n)

    # Momentum eigenvalues centred at zero
    k = np.fft.fftfreq(n, d=1.0) * 2.0 * np.pi * hbar
    K = np.diag(k).astype(np.complex128)

    P = F.conj().T @ K @ F
    # Hermitianise to remove floating-point anti-Hermitian residue
    P = 0.5 * (P + P.conj().T)
    return P


# ---------------------------------------------------------------------------
# Test suite
# ---------------------------------------------------------------------------

class _TestResults:
    """Accumulator for test verdicts."""

    def __init__(self) -> None:
        self.passed: int = 0
        self.failed: int = 0
        self.results: list[Tuple[str, bool, str]] = []

    def record(self, name: str, ok: bool, detail: str = "") -> None:
        self.results.append((name, ok, detail))
        if ok:
            self.passed += 1
        else:
            self.failed += 1

    def print_report(self) -> None:
        width = 72
        print("=" * width)
        print("  Lambda 506 -- Uncertainty Principle Verification")
        print("  Non-Commutativity of Observable Functors")
        print("=" * width)
        for name, ok, detail in self.results:
            tag = "PASS" if ok else "FAIL"
            line = f"  [{tag}]  {name}"
            if detail:
                line += f"  --  {detail}"
            print(line)
        print("-" * width)
        total = self.passed + self.failed
        print(f"  {self.passed}/{total} passed, {self.failed} failed")
        if self.failed == 0:
            print("  VERDICT: DIAMOND")
        else:
            print("  VERDICT: COAL  (uncertainty relation violated)")
        print("=" * width)


def _run_tests() -> bool:
    """Execute all verification tests.  Returns True iff all pass."""

    t = _TestResults()

    # ------------------------------------------------------------------
    # 1. Pauli X, Z  (non-commuting)
    # ------------------------------------------------------------------
    sx = pauli_x()
    sz = pauli_z()
    # [X, Z] = XZ - ZX = -2iY  (non-zero)
    comm_xz = commutator(sx, sz)
    comm_is_nonzero = not np.allclose(comm_xz, 0.0, atol=TOLERANCE)
    t.record("Pauli X,Z commutator non-zero", comm_is_nonzero,
             f"||[X,Z]|| = {np.linalg.norm(comm_xz):.6f}")

    # Verify [X,Z] = -2iY
    sy = pauli_y()
    expected_comm = -2j * sy
    comm_matches = np.allclose(comm_xz, expected_comm, atol=TOLERANCE)
    t.record("Pauli [X,Z] = -2iY", comm_matches)

    # State: (|0> + e^{i*pi/4}|1>) / sqrt(2)
    # Complex phase ensures <psi|[X,Z]|psi> != 0 (real states always
    # give zero because [X,Z] = -2iY is anti-Hermitian with purely
    # imaginary off-diagonals in the computational basis).
    psi_qubit = np.array([1.0, np.exp(1j * np.pi / 4)], dtype=np.complex128)
    psi_qubit /= np.linalg.norm(psi_qubit)

    bound_xz = robertson_bound(psi_qubit, sx, sz)
    t.record("Robertson bound(psi, X, Z) > 0", bound_xz > TOLERANCE,
             f"bound = {bound_xz:.6f}")

    h1_xz = h1_obstruction(psi_qubit, sx, sz)
    t.record("H1 obstruction(psi, X, Z) > 0", h1_xz > TOLERANCE,
             f"H1 = {h1_xz:.6f}")

    unc_xz = verify_uncertainty(psi_qubit, sx, sz)
    t.record("Uncertainty satisfied for psi, X, Z", unc_xz)

    var_x = variance(psi_qubit, sx)
    var_z = variance(psi_qubit, sz)
    product_xz = np.sqrt(var_x) * np.sqrt(var_z)
    t.record("DA*DB >= bound (explicit check)",
             product_xz >= bound_xz - TOLERANCE,
             f"DA*DB = {product_xz:.6f}, bound = {bound_xz:.6f}")

    # ------------------------------------------------------------------
    # 2. Pauli X, Z with eigenstate |0>  (sz eigenstate)
    # ------------------------------------------------------------------
    ket0 = np.array([1, 0], dtype=np.complex128)

    bound_xz_0 = robertson_bound(ket0, sx, sz)
    t.record("Robertson bound(|0>, X, Z) = 0", bound_xz_0 < TOLERANCE,
             f"bound = {bound_xz_0:.6f}")
    # Note: [X,Z] != 0 globally, but <0|[X,Z]|0> = 0 because |0> is
    # an eigenstate of Z with zero X-expectation.  The H1 obstruction
    # is still non-zero because the commutator itself is non-zero.
    h1_xz_0 = h1_obstruction(ket0, sx, sz)
    t.record("H1 obstruction(|0>, X, Z) > 0 (global non-commutativity)",
             h1_xz_0 > TOLERANCE,
             f"H1 = {h1_xz_0:.6f}")

    # Uncertainty still holds (bound is state-dependent, product can be 0
    # when bound is 0)
    unc_xz_0 = verify_uncertainty(ket0, sx, sz)
    t.record("Uncertainty satisfied for |0>, X, Z", unc_xz_0)

    # ------------------------------------------------------------------
    # 3. Identity and arbitrary Hermitian (commuting)
    # ------------------------------------------------------------------
    eye2 = identity(2)
    h_arb = np.array([[2, 1 - 1j], [1 + 1j, 3]], dtype=np.complex128)

    comm_id = commutator(eye2, h_arb)
    comm_id_zero = np.allclose(comm_id, 0.0, atol=TOLERANCE)
    t.record("[I, H] = 0", comm_id_zero,
             f"||[I,H]|| = {np.linalg.norm(comm_id):.6e}")

    h1_id = h1_obstruction(psi_qubit, eye2, h_arb)
    t.record("H1 obstruction(psi, I, H) = 0", h1_id < TOLERANCE,
             f"H1 = {h1_id:.6e}")

    unc_id = verify_uncertainty(psi_qubit, eye2, h_arb)
    t.record("Uncertainty satisfied for I, H", unc_id)

    # ------------------------------------------------------------------
    # 4. Two commuting Hermitian matrices (non-trivial)
    # ------------------------------------------------------------------
    # Diagonal matrices always commute
    d1 = np.diag([1.0, -2.0, 3.0]).astype(np.complex128)
    d2 = np.diag([0.5, 1.5, -0.5]).astype(np.complex128)
    state3 = np.array([1, 1, 1], dtype=np.complex128) / np.sqrt(3)

    comm_diag = commutator(d1, d2)
    t.record("[D1, D2] = 0 (diagonal)", np.allclose(comm_diag, 0.0, atol=TOLERANCE))

    h1_diag = h1_obstruction(state3, d1, d2)
    t.record("H1 obstruction(psi, D1, D2) = 0", h1_diag < TOLERANCE,
             f"H1 = {h1_diag:.6e}")

    unc_diag = verify_uncertainty(state3, d1, d2)
    t.record("Uncertainty satisfied for D1, D2", unc_diag)

    # ------------------------------------------------------------------
    # 5. Discretised position / momentum  (non-commuting)
    # ------------------------------------------------------------------
    n = 32
    X = discrete_position(n)
    P = discrete_momentum(n)

    # Verify Hermiticity
    t.record("X is Hermitian", _is_hermitian(X))
    t.record("P is Hermitian", _is_hermitian(P))

    comm_xp = commutator(X, P)
    comm_xp_nonzero = not np.allclose(comm_xp, 0.0, atol=TOLERANCE)
    t.record("[X, P] != 0 (discretised)", comm_xp_nonzero,
             f"||[X,P]|| = {np.linalg.norm(comm_xp):.4f}")

    # Gaussian-like state centred on the lattice
    positions = np.arange(n, dtype=np.float64) - (n - 1) / 2.0
    sigma = n / 8.0
    psi_gauss = np.exp(-positions**2 / (2.0 * sigma**2)).astype(np.complex128)
    psi_gauss /= np.linalg.norm(psi_gauss)

    bound_xp = robertson_bound(psi_gauss, X, P)
    t.record("Robertson bound(Gaussian, X, P) > 0", bound_xp > TOLERANCE,
             f"bound = {bound_xp:.6f}")

    h1_xp = h1_obstruction(psi_gauss, X, P)
    t.record("H1 obstruction(Gaussian, X, P) > 0", h1_xp > TOLERANCE,
             f"H1 = {h1_xp:.6f}")

    unc_xp = verify_uncertainty(psi_gauss, X, P)
    t.record("Uncertainty satisfied for Gaussian, X, P", unc_xp)

    var_x_cont = variance(psi_gauss, X)
    var_p_cont = variance(psi_gauss, P)
    product_xp = np.sqrt(var_x_cont) * np.sqrt(var_p_cont)
    t.record("DX*DP >= bound (explicit)",
             product_xp >= bound_xp - TOLERANCE,
             f"DX*DP = {product_xp:.6f}, bound = {bound_xp:.6f}")

    # ------------------------------------------------------------------
    # 6. Stress test: random Hermitian pair
    # ------------------------------------------------------------------
    rng = np.random.default_rng(seed=506)
    dim = 8
    m1 = rng.standard_normal((dim, dim)) + 1j * rng.standard_normal((dim, dim))
    m2 = rng.standard_normal((dim, dim)) + 1j * rng.standard_normal((dim, dim))
    H1_rand = 0.5 * (m1 + m1.conj().T)
    H2_rand = 0.5 * (m2 + m2.conj().T)
    psi_rand = rng.standard_normal(dim) + 1j * rng.standard_normal(dim)
    psi_rand = psi_rand.astype(np.complex128)
    psi_rand /= np.linalg.norm(psi_rand)

    t.record("Random H1 is Hermitian", _is_hermitian(H1_rand))
    t.record("Random H2 is Hermitian", _is_hermitian(H2_rand))

    unc_rand = verify_uncertainty(psi_rand, H1_rand, H2_rand)
    bound_rand = robertson_bound(psi_rand, H1_rand, H2_rand)
    var_r1 = variance(psi_rand, H1_rand)
    var_r2 = variance(psi_rand, H2_rand)
    product_rand = np.sqrt(var_r1) * np.sqrt(var_r2)
    t.record("Uncertainty satisfied for random Hermitian pair", unc_rand,
             f"DA*DB = {product_rand:.6f}, bound = {bound_rand:.6f}")

    # ------------------------------------------------------------------
    # 7. Variance non-negativity
    # ------------------------------------------------------------------
    for label, st, op in [
        ("Var(X) for psi_qubit", psi_qubit, sx),
        ("Var(Z) for psi_qubit", psi_qubit, sz),
        ("Var(X) for Gaussian", psi_gauss, X),
        ("Var(P) for Gaussian", psi_gauss, P),
    ]:
        v = variance(st, op)
        t.record(f"{label} >= 0", v >= -TOLERANCE, f"Var = {v:.6f}")

    # ------------------------------------------------------------------
    # 8. Commutator antisymmetry: [A,B] = -[B,A]
    # ------------------------------------------------------------------
    antisym = np.allclose(commutator(sx, sz), -commutator(sz, sx), atol=TOLERANCE)
    t.record("[X,Z] = -[Z,X] (antisymmetry)", antisym)

    antisym_xp = np.allclose(commutator(X, P), -commutator(P, X), atol=TOLERANCE)
    t.record("[X,P] = -[P,X] (antisymmetry, discretised)", antisym_xp)

    # ------------------------------------------------------------------
    # Report
    # ------------------------------------------------------------------
    t.print_report()
    return t.failed == 0


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    success = _run_tests()
    sys.exit(0 if success else 1)
