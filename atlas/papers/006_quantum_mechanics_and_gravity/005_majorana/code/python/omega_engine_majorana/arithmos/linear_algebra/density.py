"""
density.py

Numerical density-matrix substrate for the Python POC.

WARNING
-------
This module is a numeric/probe backend. It validates and manipulates density
matrices, but it does not assign authority, truth, observer semantics, basis
semantics, or physical interpretation. All authority enters strictly above this
module through packet replay, verifier contracts, terminalizers, and ledgers.

Ported from the Rust density.rs design:
- checked tolerance config
- candidate -> validated density separation
- private-style validation report
- Hermitian / trace-one / PSD validation
- pure states, diagonal probabilities, Bloch qubits, mixtures
- entropy, purity, L1 coherence, partial traces, trace distance
- Kraus channel application with trace-preservation check
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Optional, Sequence, TypeAlias
import math
import numpy as np

C64: TypeAlias = complex
DEFAULT_TOL = 1e-8
ZERO_NORM_TOL = 1e-12


# ---------------------------------------------------------------------------
# Error hierarchy.
# ---------------------------------------------------------------------------

class DensityMatrixError(Exception):
    """Base class for density-matrix numeric errors."""


class ZeroDimension(DensityMatrixError):
    def __str__(self) -> str:
        return "density matrix dimension must be positive"


@dataclass(frozen=True)
class ShapeMismatch(DensityMatrixError):
    expected: int
    actual: int

    def __str__(self) -> str:
        return f"density matrix data length mismatch: expected {self.expected}, actual {self.actual}"


@dataclass(frozen=True)
class NonFiniteEntry(DensityMatrixError):
    index: int

    def __str__(self) -> str:
        return f"density matrix contains non-finite entry at index {self.index}"


class ZeroVector(DensityMatrixError):
    def __str__(self) -> str:
        return "state vector is zero"


@dataclass(frozen=True)
class NegativeProbability(DensityMatrixError):
    index: int
    value: float

    def __str__(self) -> str:
        return f"negative probability at index {self.index}: {self.value}"


@dataclass(frozen=True)
class DimensionMismatch(DensityMatrixError):
    expected: int
    actual: int

    def __str__(self) -> str:
        return f"dimension mismatch: expected {self.expected}, actual {self.actual}"


@dataclass(frozen=True)
class NonUnitary(DensityMatrixError):
    defect: float

    def __str__(self) -> str:
        return f"operator is not unitary; defect={self.defect}"


@dataclass(frozen=True)
class NonTracePreservingChannel(DensityMatrixError):
    defect: float

    def __str__(self) -> str:
        return f"Kraus operators are not trace preserving; defect={self.defect}"


class NonPhysical(DensityMatrixError):
    def __str__(self) -> str:
        return "matrix is not physical"


@dataclass(frozen=True)
class InvalidMatrixRank(DensityMatrixError):
    actual: int

    def __str__(self) -> str:
        return f"invalid matrix rank: expected 2, actual {self.actual}"


@dataclass(frozen=True)
class InvalidTolerance(DensityMatrixError):
    name: str
    value: float

    def __str__(self) -> str:
        return f"invalid tolerance for {self.name}: {self.value}"


@dataclass(frozen=True)
class NonFiniteTolerance(DensityMatrixError):
    name: str
    value: float

    def __str__(self) -> str:
        return f"non-finite tolerance for {self.name}: {self.value}"


@dataclass(frozen=True)
class UnsupportedOperation(DensityMatrixError):
    operation: str

    def __str__(self) -> str:
        return f"unsupported operation: {self.operation}"


class Unsupported(DensityMatrixError):
    def __str__(self) -> str:
        return "unsupported"


@dataclass(frozen=True)
class InvalidTopK(DensityMatrixError):
    top_k: int

    def __str__(self) -> str:
        return f"invalid top k: {self.top_k}"


@dataclass(frozen=True)
class NegativeWeight(DensityMatrixError):
    index: int
    value: float

    def __str__(self) -> str:
        return f"negative weight: index {self.index}, value {self.value}"


@dataclass(frozen=True)
class WeightSumNotOne(DensityMatrixError):
    total: float

    def __str__(self) -> str:
        return f"weight sum not one: sum={self.total}"


@dataclass(frozen=True)
class TraceNotOne(DensityMatrixError):
    trace: float
    tol: float

    def __str__(self) -> str:
        return f"trace not one: trace={self.trace}, tol={self.tol}"


class NoValidStates(DensityMatrixError):
    def __str__(self) -> str:
        return "no valid states"


@dataclass(frozen=True)
class GraphDimensionMismatch(DensityMatrixError):
    graph_dim: int
    state_dim: int

    def __str__(self) -> str:
        return f"graph dimension mismatch: graph_dim={self.graph_dim}, state_dim={self.state_dim}"


@dataclass(frozen=True)
class InvalidKrausShape(DensityMatrixError):
    expected: int
    actual: int

    def __str__(self) -> str:
        return f"invalid kraus shape: expected {self.expected}, actual {self.actual}"


@dataclass(frozen=True)
class NonHermitian(DensityMatrixError):
    defect: float

    def __str__(self) -> str:
        return f"non-hermitian matrix; defect={self.defect}"


@dataclass(frozen=True)
class NotPositiveSemidefinite(DensityMatrixError):
    min_eigenvalue: float
    tol: float

    def __str__(self) -> str:
        return f"not positive semidefinite; min_eigenvalue={self.min_eigenvalue}, tol={self.tol}"


@dataclass(frozen=True)
class InvalidWindow(DensityMatrixError):
    window: int

    def __str__(self) -> str:
        return f"invalid convergence window: window={self.window}"


@dataclass(frozen=True)
class NormalizationDrift(DensityMatrixError):
    delta: float
    tol: float

    def __str__(self) -> str:
        return f"normalization drift: delta={self.delta}, tol={self.tol}"


@dataclass(frozen=True)
class H1NormalizationError(DensityMatrixError):
    delta: float
    tol: float

    def __str__(self) -> str:
        return f"H1 residual normalization error: delta={self.delta}, tol={self.tol}"


@dataclass(frozen=True)
class InvalidProbabilityMass(DensityMatrixError):
    mass: float

    def __str__(self) -> str:
        return f"invalid probability mass: mass={self.mass}"


QuantumDensityError = DensityMatrixError


# ---------------------------------------------------------------------------
# Config and report.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DensityMatrixConfig:
    trace_tol: float = DEFAULT_TOL
    hermitian_tol: float = DEFAULT_TOL
    psd_tol: float = DEFAULT_TOL
    unitary_tol: float = DEFAULT_TOL
    weight_sum_tol: float = DEFAULT_TOL
    zero_norm_tol: float = ZERO_NORM_TOL
    channel_tol: float = DEFAULT_TOL

    @classmethod
    def try_new(
        cls,
        trace_tol: float,
        hermitian_tol: float,
        psd_tol: float,
        unitary_tol: float,
        weight_sum_tol: float,
        zero_norm_tol: float,
        channel_tol: float,
    ) -> "DensityMatrixConfig":
        cfg = cls(
            trace_tol=trace_tol,
            hermitian_tol=hermitian_tol,
            psd_tol=psd_tol,
            unitary_tol=unitary_tol,
            weight_sum_tol=weight_sum_tol,
            zero_norm_tol=zero_norm_tol,
            channel_tol=channel_tol,
        )
        cfg.validate()
        return cfg

    def validate(self) -> None:
        tolerances = [
            ("trace_tol", self.trace_tol),
            ("hermitian_tol", self.hermitian_tol),
            ("psd_tol", self.psd_tol),
            ("unitary_tol", self.unitary_tol),
            ("weight_sum_tol", self.weight_sum_tol),
            ("zero_norm_tol", self.zero_norm_tol),
            ("channel_tol", self.channel_tol),
        ]
        for name, tol in tolerances:
            if not math.isfinite(float(tol)):
                raise NonFiniteTolerance(name, float(tol))
            if float(tol) <= 0.0:
                raise InvalidTolerance(name, float(tol))
        if self.psd_tol < self.hermitian_tol:
            raise InvalidTolerance("psd_tol", self.psd_tol)


@dataclass(frozen=True)
class DensityMatrixValidationReport:
    trace: float
    hermitian_defect: float
    min_eigenvalue: float
    config: DensityMatrixConfig


# ---------------------------------------------------------------------------
# Numeric helpers.
# ---------------------------------------------------------------------------

def _as_complex_matrix(matrix: Sequence[Sequence[C64]] | np.ndarray) -> np.ndarray:
    # Strictly validate entries before constructing a typed complex matrix to
    # avoid silent coercion of strings or other non-numeric values.
    raw = np.asarray(matrix, dtype=object)
    if raw.ndim != 2:
        raise InvalidMatrixRank(actual=raw.ndim)
    rows, cols = int(raw.shape[0]), int(raw.shape[1])
    out = np.empty((rows, cols), dtype=np.complex128)
    for i in range(rows):
        for j in range(cols):
            out[i, j] = _require_complex(raw[i, j], i * cols + j)
    return out


def _require_complex(value: object, index: int) -> complex:
    if isinstance(value, bool):
        raise NonFiniteEntry(index)
    if not isinstance(value, (int, float, complex, np.number)):
        raise NonFiniteEntry(index)
    c = complex(value)
    if not math.isfinite(c.real) or not math.isfinite(c.imag):
        raise NonFiniteEntry(index)
    return c


def _validate_dim(dim: int) -> None:
    if dim <= 0:
        raise ZeroDimension()


def _validate_finite_flat(data: Sequence[C64]) -> None:
    for i, z in enumerate(data):
        _require_complex(z, i)


def _hermitian_defect(rho: np.ndarray) -> float:
    return float(np.linalg.norm(rho - rho.conj().T))


def _eigvalsh_hermitian(rho: np.ndarray) -> np.ndarray:
    herm = 0.5 * (rho + rho.conj().T)
    return np.linalg.eigvalsh(herm)


# Internal matrix utilities (private to arithmos)


# ---------------------------------------------------------------------------
# Candidate -> validated density split.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DensityMatrixCandidate:
    dim: int
    rho_array: np.ndarray

    @classmethod
    def from_raw(cls, dim: int, data_vec: Sequence[C64]) -> "DensityMatrixCandidate":
        _validate_dim(dim)
        expected = dim * dim
        actual = len(data_vec)
        if actual != expected:
            raise ShapeMismatch(expected, actual)
        _validate_finite_flat(data_vec)
        rho = np.array([complex(z) for z in data_vec], dtype=np.complex128).reshape((dim, dim))
        return cls(dim=dim, rho_array=rho)

    @classmethod
    def from_rho(cls, rho: Sequence[Sequence[C64]] | np.ndarray) -> "DensityMatrixCandidate":
        arr = _as_complex_matrix(rho)
        dim = int(arr.shape[0])
        _validate_dim(dim)
        if arr.shape[1] != dim:
            raise ShapeMismatch(dim * dim, dim * int(arr.shape[1]))
        flat = arr.reshape(-1)
        _validate_finite_flat(flat)
        return cls(dim=dim, rho_array=arr.copy())

    def validate(self, config: DensityMatrixConfig) -> "NumericalDensityMatrix":
        config.validate()
        trace_complex = np.trace(self.rho_array)
        if abs(trace_complex.imag) > config.trace_tol:
            raise TraceNotOne(float(trace_complex.real), config.trace_tol)
        trace = float(trace_complex.real)
        if abs(trace - 1.0) > config.trace_tol:
            raise TraceNotOne(trace, config.trace_tol)
        defect = _hermitian_defect(self.rho_array)
        if defect > config.hermitian_tol:
            raise NonHermitian(defect)
        eigenvalues = _eigvalsh_hermitian(self.rho_array)
        min_eigenvalue = float(np.min(eigenvalues))
        if min_eigenvalue < -config.psd_tol:
            raise NotPositiveSemidefinite(min_eigenvalue, config.psd_tol)
        report = DensityMatrixValidationReport(
            trace=trace,
            hermitian_defect=defect,
            min_eigenvalue=min_eigenvalue,
            config=config,
        )
        return NumericalDensityMatrix(dim=self.dim, rho_array=self.rho_array.copy(), validation=report)

    def diagnostic_hermitian_project(self) -> "DensityMatrixCandidate":
        rho = 0.5 * (self.rho_array + self.rho_array.conj().T)
        return DensityMatrixCandidate(self.dim, rho)

    def rho(self) -> np.ndarray:
        return self.rho_array.copy()

    def into_rho(self) -> np.ndarray:
        return self.rho_array.copy()


@dataclass(frozen=True)
class NumericalDensityMatrix:
    dim: int
    rho_array: np.ndarray
    validation: DensityMatrixValidationReport

    @classmethod
    def from_validated(
        cls,
        dim: int,
        data_vec: Sequence[C64],
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        cfg = DensityMatrixConfig() if config is None else config
        return DensityMatrixCandidate.from_raw(dim, data_vec).validate(cfg)

    @classmethod
    def try_maximally_mixed(
        cls,
        dim: int,
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        _validate_dim(dim)
        cfg = DensityMatrixConfig() if config is None else config
        rho = np.eye(dim, dtype=np.complex128) / float(dim)
        return DensityMatrixCandidate.from_rho(rho).validate(cfg)

    @classmethod
    def maximally_mixed(cls, dim: int) -> "NumericalDensityMatrix":
        return cls.try_maximally_mixed(dim)

    @classmethod
    def from_amplitudes(
        cls,
        psi: Sequence[C64],
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        cfg = DensityMatrixConfig() if config is None else config
        cfg.validate()
        dim = len(psi)
        _validate_dim(dim)
        vec = np.array([complex(z) for z in psi], dtype=np.complex128)
        _validate_finite_flat(vec)
        norm2 = float(np.vdot(vec, vec).real)
        if abs(norm2 - 1.0) > cfg.trace_tol:
            raise TraceNotOne(norm2, cfg.trace_tol)
        rho = np.outer(vec, vec.conj())
        return DensityMatrixCandidate.from_rho(rho).validate(cfg)

    @classmethod
    def from_cvector_checked(
        cls,
        psi: Sequence[C64],
        config: DensityMatrixConfig,
    ) -> "NumericalDensityMatrix":
        return cls.from_amplitudes(psi, config)

    @classmethod
    def from_cvector(cls, psi: Sequence[C64]) -> "NumericalDensityMatrix":
        return cls.from_amplitudes(psi, DensityMatrixConfig())

    @classmethod
    def from_diagonal_probs(
        cls,
        probs: Sequence[float],
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        cfg = DensityMatrixConfig() if config is None else config
        cfg.validate()
        dim = len(probs)
        _validate_dim(dim)
        cleaned: list[float] = []
        for index, value in enumerate(probs):
            value = float(value)
            if not math.isfinite(value):
                raise NonFiniteEntry(index)
            if value < 0.0:
                raise NegativeProbability(index, value)
            cleaned.append(value)
        total = float(sum(cleaned))
        if abs(total - 1.0) > cfg.trace_tol:
            raise TraceNotOne(total, cfg.trace_tol)
        rho = np.diag(np.array(cleaned, dtype=np.complex128))
        return DensityMatrixCandidate.from_rho(rho).validate(cfg)

    @classmethod
    def from_embedding(
        cls,
        embedding: Sequence[float],
        phase_fn: Optional[Callable[[int, float], float]] = None,
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        cfg = DensityMatrixConfig() if config is None else config
        cfg.validate()
        dim = len(embedding)
        _validate_dim(dim)
        psi = np.zeros(dim, dtype=np.complex128)
        for index, x in enumerate(embedding):
            x = float(x)
            if not math.isfinite(x):
                raise NonFiniteEntry(index)
            phase = float(phase_fn(index, x)) if phase_fn is not None else 0.0
            if not math.isfinite(phase):
                raise NonPhysical()
            psi[index] = x * complex(math.cos(phase), math.sin(phase))
        norm = float(np.linalg.norm(psi))
        if norm <= cfg.zero_norm_tol:
            raise ZeroVector()
        psi = psi / norm
        return cls.from_amplitudes(psi, cfg)

    @classmethod
    def diagnostic_from_graph_laplacian(
        cls,
        laplacian: Sequence[float],
        dim: int,
    ) -> DensityMatrixCandidate:
        _validate_dim(dim)
        expected = dim * dim
        if len(laplacian) != expected:
            raise ShapeMismatch(expected, len(laplacian))
        vals = []
        for i, value in enumerate(laplacian):
            value = float(value)
            if not math.isfinite(value):
                raise NonPhysical()
            vals.append(value)
        rho = np.array(vals, dtype=np.complex128).reshape((dim, dim))
        trace = float(np.trace(rho).real)
        if trace <= 1e-12:
            raise TraceNotOne(trace, 1e-12)
        rho = rho / trace
        return DensityMatrixCandidate.from_rho(rho)

    @classmethod
    def try_from_bloch(cls, vector: Sequence[float]) -> "NumericalDensityMatrix":
        if len(vector) != 3:
            raise DimensionMismatch(3, len(vector))
        x, y, z = map(float, vector)
        if not (math.isfinite(x) and math.isfinite(y) and math.isfinite(z)):
            raise NonPhysical()
        cfg = DensityMatrixConfig()
        radius = math.sqrt(x * x + y * y + z * z)
        if radius > 1.0 + cfg.psd_tol:
            raise NotPositiveSemidefinite((1.0 - radius) / 2.0, cfg.psd_tol)
        rho = np.array(
            [[1.0 + z, complex(x, -y)], [complex(x, y), 1.0 - z]],
            dtype=np.complex128,
        ) / 2.0
        return DensityMatrixCandidate.from_rho(rho).validate(cfg)

    @classmethod
    def try_mixture(
        cls,
        components: Sequence[tuple["NumericalDensityMatrix", float]],
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        cfg = DensityMatrixConfig() if config is None else config
        cfg.validate()
        if not components:
            raise NoValidStates()
        total = float(sum(float(w) for _, w in components))
        if not math.isfinite(total):
            raise NonPhysical()
        if abs(total - 1.0) > cfg.weight_sum_tol:
            raise WeightSumNotOne(total)
        dim = components[0][0].dim
        rho = np.zeros((dim, dim), dtype=np.complex128)
        for index, (component, weight) in enumerate(components):
            weight = float(weight)
            if not math.isfinite(weight):
                raise NonPhysical()
            if weight < 0.0:
                raise NegativeWeight(index, weight)
            if component.dim != dim:
                raise DimensionMismatch(dim, component.dim)
            rho += weight * component.rho_array
        return DensityMatrixCandidate.from_rho(rho).validate(cfg)

    # ------------------------------------------------------------------
    # Accessors.
    # ------------------------------------------------------------------

    def dimension(self) -> int:
        return self.dim

    def rho(self) -> np.ndarray:
        return self.rho_array.copy()

    def validation_report(self) -> DensityMatrixValidationReport:
        return self.validation

    def into_rho(self) -> np.ndarray:
        return self.rho_array.copy()

    def trace(self) -> float:
        return self.validation.trace

    def get(self, i: int, j: int) -> C64:
        if i < 0 or j < 0 or i >= self.dim or j >= self.dim:
            raise DimensionMismatch(self.dim, max(i, j) + 1)
        return complex(self.rho_array[i, j])

    def to_complex(self) -> list[C64]:
        return [complex(self.rho_array[i, j]) for i in range(self.dim) for j in range(self.dim)]

    # ------------------------------------------------------------------
    # Diagnostics.
    # ------------------------------------------------------------------

    def purity(self) -> float:
        return float(np.trace(self.rho_array @ self.rho_array).real)

    def pure(self) -> bool:
        return abs(self.purity() - 1.0) < self.validation.config.trace_tol

    def l1_coherence(self) -> float:
        off = self.rho_array.copy()
        np.fill_diagonal(off, 0.0)
        return float(np.sum(np.abs(off)))

    def approximate_eigenvalues(self) -> list[float]:
        values = [float(x) for x in _eigvalsh_hermitian(self.rho_array)]
        values.sort(reverse=True)
        return values

    def von_neumann_entropy(self) -> float:
        cfg = self.validation.config
        entropy = 0.0
        for lam in self.approximate_eigenvalues():
            if lam < -cfg.psd_tol:
                raise NotPositiveSemidefinite(lam, cfg.psd_tol)
            if lam > 0.0:
                entropy += -lam * math.log(lam)
        return float(entropy)

    def entropy_bits(self) -> float:
        return self.von_neumann_entropy() / math.log(2.0)

    def trace_distance(self, other: "NumericalDensityMatrix") -> float:
        if self.dim != other.dim:
            raise DimensionMismatch(self.dim, other.dim)
        diff = 0.5 * ((self.rho_array - other.rho_array) + (self.rho_array - other.rho_array).conj().T)
        eigenvalues = np.linalg.eigvalsh(diff)
        return float(0.5 * np.sum(np.abs(eigenvalues)))

    def projection_distortion(self, other: "NumericalDensityMatrix") -> float:
        if self.dim != other.dim:
            raise DimensionMismatch(self.dim, other.dim)
        return float(np.linalg.norm(self.rho_array - other.rho_array))

    # ------------------------------------------------------------------
    # Reductions and channels.
    # ------------------------------------------------------------------

    def partial_trace_b(self, dim_a: int, dim_b: int) -> "NumericalDensityMatrix":
        if self.dim != dim_a * dim_b:
            raise DimensionMismatch(dim_a * dim_b, self.dim)
        reduced = np.zeros((dim_a, dim_a), dtype=np.complex128)
        for i in range(dim_a):
            for j in range(dim_a):
                reduced[i, j] = sum(self.rho_array[i * dim_b + k, j * dim_b + k] for k in range(dim_b))
        return DensityMatrixCandidate.from_rho(reduced).validate(self.validation.config)

    def partial_trace_a(self, dim_a: int, dim_b: int) -> "NumericalDensityMatrix":
        if self.dim != dim_a * dim_b:
            raise DimensionMismatch(dim_a * dim_b, self.dim)
        reduced = np.zeros((dim_b, dim_b), dtype=np.complex128)
        for i in range(dim_b):
            for j in range(dim_b):
                reduced[i, j] = sum(self.rho_array[k * dim_b + i, k * dim_b + j] for k in range(dim_a))
        return DensityMatrixCandidate.from_rho(reduced).validate(self.validation.config)

    def apply_kraus(
        self,
        operators: Sequence[Sequence[Sequence[C64]] | np.ndarray],
        config: Optional[DensityMatrixConfig] = None,
    ) -> "NumericalDensityMatrix":
        cfg = self.validation.config if config is None else config
        cfg.validate()
        if not operators:
            raise NoValidStates()
        ops = [_as_complex_matrix(op) for op in operators]
        completeness = np.zeros((self.dim, self.dim), dtype=np.complex128)
        for op in ops:
            if op.shape != (self.dim, self.dim):
                raise InvalidKrausShape(self.dim, int(op.shape[0]) if op.ndim == 2 else 0)
            completeness += op.conj().T @ op
        defect = float(np.linalg.norm(completeness - np.eye(self.dim, dtype=np.complex128)))
        if defect > cfg.channel_tol:
            raise NonTracePreservingChannel(defect)
        rho = np.zeros((self.dim, self.dim), dtype=np.complex128)
        for op in ops:
            rho += op @ self.rho_array @ op.conj().T
        return DensityMatrixCandidate.from_rho(rho).validate(cfg)

    def to_real_block(self) -> np.ndarray:
        """Return real block representation [[Re,-Im],[Im,Re]]."""
        re = self.rho_array.real
        im = self.rho_array.imag
        return np.block([[re, -im], [im, re]])


DensityMatrix = NumericalDensityMatrix
ComplexDensityMatrix = NumericalDensityMatrix
LegacyRealDensityMatrix = NumericalDensityMatrix


# ---------------------------------------------------------------------------
# Free functions.
# ---------------------------------------------------------------------------

def diagnostic_normalize_density(
    dim: int,
    data: Sequence[C64],
    config: Optional[DensityMatrixConfig] = None,
) -> NumericalDensityMatrix:
    """
    DIAGNOSTIC ONLY. Not an authority source.
    Attempts to project raw data into a valid-looking density matrix by trace-normalization.
    WARNING: This can make invalid raw evidence appear valid. Never use for certification.
    """
    cfg = DensityMatrixConfig() if config is None else config
    cfg.validate()
    candidate = DensityMatrixCandidate.from_raw(dim, data)
    rho = candidate.into_rho()
    trace = float(np.trace(rho).real)
    if trace > 1e-30:
        rho = rho / trace
        candidate = DensityMatrixCandidate.from_rho(rho)
    return candidate.validate(cfg)


def require_unitary(operator: Sequence[Sequence[C64]] | np.ndarray, config: Optional[DensityMatrixConfig] = None) -> np.ndarray:
    cfg = DensityMatrixConfig() if config is None else config
    op = _as_complex_matrix(operator)
    if op.shape[0] != op.shape[1]:
        raise NonUnitary(float("inf"))
    defect = float(np.linalg.norm(op.conj().T @ op - np.eye(op.shape[0], dtype=np.complex128)))
    if defect > cfg.unitary_tol:
        raise NonUnitary(defect)
    return op


def apply_unitary(
    rho: NumericalDensityMatrix,
    operator: Sequence[Sequence[C64]] | np.ndarray,
    config: Optional[DensityMatrixConfig] = None,
) -> NumericalDensityMatrix:
    cfg = rho.validation.config if config is None else config
    op = require_unitary(operator, cfg)
    if op.shape != (rho.dim, rho.dim):
        raise DimensionMismatch(rho.dim, int(op.shape[0]))
    out = op @ rho.rho_array @ op.conj().T
    return DensityMatrixCandidate.from_rho(out).validate(cfg)


__all__ = [
    "C64",
    "DEFAULT_TOL",
    "ZERO_NORM_TOL",
    "DensityMatrixConfig",
    "DensityMatrixValidationReport",
    "DensityMatrixCandidate",
    "NumericalDensityMatrix",
    "DensityMatrix",
    "ComplexDensityMatrix",
    "LegacyRealDensityMatrix",
    "DensityMatrixError",
    "QuantumDensityError",
    "ZeroDimension",
    "ShapeMismatch",
    "NonFiniteEntry",
    "ZeroVector",
    "NegativeProbability",
    "DimensionMismatch",
    "NonUnitary",
    "NonTracePreservingChannel",
    "NonPhysical",
    "InvalidTolerance",
    "NonFiniteTolerance",
    "UnsupportedOperation",
    "Unsupported",
    "InvalidTopK",
    "NegativeWeight",
    "WeightSumNotOne",
    "TraceNotOne",
    "NoValidStates",
    "GraphDimensionMismatch",
    "InvalidKrausShape",
    "NonHermitian",
    "NotPositiveSemidefinite",
    "InvalidWindow",
    "NormalizationDrift",
    "H1NormalizationError",
    "InvalidProbabilityMass",
    "try_normalize_density",
    "require_unitary",
    "apply_unitary",
]
