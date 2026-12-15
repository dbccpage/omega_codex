import math
from .obstruction_engine import Candidate, CandidateGenerator


class XiWitnessError(Exception):
    pass


class DimensionMismatch(XiWitnessError):
    def __init__(self, omega_len, harmonic_len):
        super().__init__(
            f"Dimension mismatch: omega={omega_len}, harmonic={harmonic_len}"
        )


class InvalidXiValue(XiWitnessError):
    pass


class NonFiniteEdgeValue(XiWitnessError):
    pass


class XiWitness:
    def __init__(self, edge_distortions: list, xi_value: float, top_k: int):
        self.edge_distortions = [float(x) for x in edge_distortions]
        self.xi_value = float(xi_value)

        k = (
            len(self.edge_distortions)
            if top_k == 0 or top_k > len(self.edge_distortions)
            else top_k
        )

        indexed = [(i, d) for i, d in enumerate(self.edge_distortions)]
        # Sort descending by distortion magnitude
        indexed.sort(key=lambda x: x[1], reverse=True)

        self.worst_edges = [idx for idx, _ in indexed[:k]]

    @classmethod
    def try_from_distortions(cls, edge_distortions: list, xi_value: float, top_k: int):
        if not math.isfinite(xi_value) or not (0.0 <= xi_value <= 1.0):
            raise InvalidXiValue("xi_value must be in [0, 1]")

        for d in edge_distortions:
            if not math.isfinite(d) or d < 0.0:
                raise NonFiniteEdgeValue(
                    "edge distortions must be finite and non-negative"
                )

        return cls(edge_distortions, xi_value, top_k)

    def is_valid(self) -> bool:
        return (
            math.isfinite(self.xi_value)
            and 0.0 <= self.xi_value <= 1.0
            and all(math.isfinite(d) and d >= 0.0 for d in self.edge_distortions)
            and all(idx < len(self.edge_distortions) for idx in self.worst_edges)
        )

    def is_coherent(self, tol: float) -> bool:
        return (
            math.isfinite(tol)
            and tol >= 0.0
            and all(d < tol for d in self.edge_distortions)
        )

    def max_distortion(self) -> float:
        return max(self.edge_distortions) if self.edge_distortions else 0.0


def try_compute_xi_witness(
    omega: list, harmonic_projection: list, xi_value: float, top_k: int
) -> XiWitness:
    if len(omega) != len(harmonic_projection):
        raise DimensionMismatch(len(omega), len(harmonic_projection))

    if not math.isfinite(xi_value) or not (0.0 <= xi_value <= 1.0):
        raise InvalidXiValue()

    if any(not math.isfinite(x) for x in omega) or any(
        not math.isfinite(y) for y in harmonic_projection
    ):
        raise NonFiniteEdgeValue()

    distortions = [abs(w - h) for w, h in zip(omega, harmonic_projection)]
    return XiWitness(distortions, xi_value, top_k)


class XiDiagnosticError(Exception):
    pass


class XiDiagnostic:
    def __init__(self, harmonic_projection: list, xi_value: float, witness: XiWitness):
        self.harmonic_projection = [float(x) for x in harmonic_projection]
        self.xi_value = float(xi_value)
        self.witness = witness

    def is_valid_for_edge_count(self, edge_count: int) -> bool:
        return (
            len(self.harmonic_projection) == edge_count
            and math.isfinite(self.xi_value)
            and 0.0 <= self.xi_value <= 1.0
            and self.witness.is_valid()
            and abs(self.xi_value - self.witness.xi_value) <= 1e-12
            and all(math.isfinite(x) for x in self.harmonic_projection)
        )


class XiDiagnosticFunctional:
    def diagnose(self, state) -> XiDiagnostic:
        raise NotImplementedError


class CorrectionStrategy:
    HarmonicSnap = "HarmonicSnap"

    # GradientStep is represented as a dict: {"type": "GradientStep", "alpha": float}

    @staticmethod
    def is_valid(strategy) -> bool:
        if strategy == CorrectionStrategy.HarmonicSnap:
            return True
        if isinstance(strategy, dict) and strategy.get("type") == "GradientStep":
            alpha = strategy.get("alpha")
            return (
                isinstance(alpha, (int, float))
                and math.isfinite(alpha)
                and 0.0 <= alpha <= 1.0
            )
        return False


class CycleAwareConfig:
    def __init__(
        self, xi_activation_threshold: float = 0.5, top_k_edges: int = 3, strategy=None
    ):
        self.xi_activation_threshold = xi_activation_threshold
        self.top_k_edges = top_k_edges
        self.strategy = strategy or {"type": "GradientStep", "alpha": 0.5}

    @classmethod
    def default(cls):
        return cls()

    def validate(self):
        if not math.isfinite(self.xi_activation_threshold) or not (
            0.0 <= self.xi_activation_threshold <= 1.0
        ):
            raise ValueError("xi_activation_threshold must be in [0,1]")
        if not CorrectionStrategy.is_valid(self.strategy):
            raise ValueError("invalid correction strategy")


class CycleCorrectableState:
    def edge_values(self) -> list:
        raise NotImplementedError

    def edges(self) -> list:
        raise NotImplementedError

    def node_count(self) -> int:
        raise NotImplementedError

    def with_corrected_edges(self, corrected: list):
        raise NotImplementedError

    def validate_cycle_correctable(self) -> bool:
        return (
            len(self.edge_values()) == len(self.edges())
            and all(
                u < self.node_count() and v < self.node_count() for u, v in self.edges()
            )
            and all(math.isfinite(x) for x in self.edge_values())
        )


def apply_correction(omega: list, harmonic: list, target_edges: list, strategy) -> list:
    if not CorrectionStrategy.is_valid(strategy):
        return list(omega)

    corrected = list(omega)
    for idx in target_edges:
        if idx >= len(corrected) or idx >= len(harmonic):
            continue
        if strategy == CorrectionStrategy.HarmonicSnap:
            corrected[idx] = harmonic[idx]
        elif isinstance(strategy, dict) and strategy.get("type") == "GradientStep":
            alpha = strategy.get("alpha")
            corrected[idx] = omega[idx] + alpha * (harmonic[idx] - omega[idx])

    return corrected


class CycleAwareGenerator(CandidateGenerator):
    def __init__(self, config: CycleAwareConfig, diagnostic: XiDiagnosticFunctional):
        self.config = config
        self.diagnostic = diagnostic

    def generate(self, state) -> list:
        try:
            self.config.validate()
        except ValueError:
            return []

        if (
            not hasattr(state, "validate_cycle_correctable")
            or not state.validate_cycle_correctable()
        ):
            return []

        try:
            diag = self.diagnostic.diagnose(state)
        except Exception:
            return []

        if not diag.is_valid_for_edge_count(len(state.edge_values())):
            return []

        if diag.xi_value >= self.config.xi_activation_threshold:
            return []

        witness = diag.witness
        if not witness.worst_edges:
            return []

        worst_edges = witness.worst_edges[: self.config.top_k_edges]
        if not worst_edges:
            return []

        candidates = []

        # Strategy 1: Correct ALL worst edges simultaneously
        corrected_all = apply_correction(
            state.edge_values(),
            diag.harmonic_projection,
            worst_edges,
            self.config.strategy,
        )
        candidates.append(
            Candidate.new(
                state.with_corrected_edges(corrected_all),
                "cycle_aware.bulk_correction",
                f"corrects {len(worst_edges)} worst edges (max_distortion={witness.max_distortion():.4f}, xi={diag.xi_value:.4f})",
            )
        )

        # Strategy 2: Correct each worst edge individually
        for edge_idx in worst_edges:
            corrected_single = apply_correction(
                state.edge_values(),
                diag.harmonic_projection,
                [edge_idx],
                self.config.strategy,
            )
            candidates.append(
                Candidate.new(
                    state.with_corrected_edges(corrected_single),
                    "cycle_aware.single_edge",
                    f"corrects edge {edge_idx} (distortion={witness.edge_distortions[edge_idx]:.4f})",
                )
            )

        return candidates
