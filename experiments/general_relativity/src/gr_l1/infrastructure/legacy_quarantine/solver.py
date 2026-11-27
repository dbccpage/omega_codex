"""Quarantined legacy solver contract and registry definitions.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any, Callable, Dict, List, Optional, Tuple


@dataclass(frozen=True)
class SolverCertificate:
    certificate_type: str
    witness_data: Mapping[str, Any]
    is_valid: bool
    certificate_hash: str

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "witness_data", MappingProxyType(dict(self.witness_data))
        )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverCertificate):
            return False
        return (
            self.certificate_type == other.certificate_type
            and dict(self.witness_data) == dict(other.witness_data)
            and self.is_valid == other.is_valid
            and self.certificate_hash == other.certificate_hash
        )

    def __hash__(self) -> int:
        return hash(
            (
                self.certificate_type,
                self.is_valid,
                self.certificate_hash,
                tuple(sorted((k, repr(v)) for k, v in self.witness_data.items())),
            )
        )


@dataclass(frozen=True)
class SolverInput:
    problem_id: str
    category: str = "LatticeMonteCarlo"
    data: Optional[Mapping[str, Any]] = None
    parameters: Optional[Mapping[str, Any]] = None

    def __post_init__(self) -> None:
        if self.data is not None:
            object.__setattr__(self, "data", MappingProxyType(dict(self.data)))
        if self.parameters is not None:
            object.__setattr__(
                self, "parameters", MappingProxyType(dict(self.parameters))
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverInput):
            return False
        d_self = dict(self.data) if self.data is not None else None
        d_other = dict(other.data) if other.data is not None else None
        p_self = dict(self.parameters) if self.parameters is not None else None
        p_other = dict(other.parameters) if other.parameters is not None else None
        return (self.problem_id, self.category, d_self, p_self) == (
            other.problem_id,
            other.category,
            d_other,
            p_other,
        )

    def __hash__(self) -> int:
        d_key = (
            tuple(sorted((k, repr(v)) for k, v in self.data.items()))
            if self.data is not None
            else None
        )
        p_key = (
            tuple(sorted((k, repr(v)) for k, v in self.parameters.items()))
            if self.parameters is not None
            else None
        )
        return hash((self.problem_id, self.category, d_key, p_key))


@dataclass(frozen=True)
class CheckedOutput:
    authority_effect: str
    verification_hash: str
    is_valid: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CheckedOutput):
            return False
        return (self.authority_effect, self.verification_hash, self.is_valid) == (
            other.authority_effect,
            other.verification_hash,
            other.is_valid,
        )


@dataclass(frozen=True)
class SolverOutput:
    problem_id: str
    solver_id: str
    status: str
    residual_mass: float
    residual_vector: Tuple[float, ...]
    certificate: SolverCertificate
    metadata: Mapping[str, Any]
    authority_effect: str

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "residual_vector", tuple(float(x) for x in self.residual_vector)
        )
        object.__setattr__(self, "metadata", MappingProxyType(dict(self.metadata)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverOutput):
            return False
        return (
            self.problem_id == other.problem_id
            and self.solver_id == other.solver_id
            and self.status == other.status
            and self.residual_mass == other.residual_mass
            and self.residual_vector == other.residual_vector
            and self.certificate == other.certificate
            and dict(self.metadata) == dict(other.metadata)
            and self.authority_effect == other.authority_effect
        )

    def __hash__(self) -> int:
        meta_key = tuple(sorted((k, repr(v)) for k, v in self.metadata.items()))
        return hash(
            (
                self.problem_id,
                self.solver_id,
                self.status,
                self.residual_mass,
                self.residual_vector,
                self.certificate,
                meta_key,
                self.authority_effect,
            )
        )


class BaseSolver(ABC):
    def __init__(
        self,
        solver_id: str,
        category: str = "General",
        solver_version: str = "v1.0.0",
        descriptor: Any = None,
        dependencies: Optional[Dict[str, Any]] = None,
    ) -> None:
        self.solver_id = solver_id
        self.category = category
        self.solver_version = solver_version
        self.descriptor = descriptor
        self.dependencies = dict(dependencies or {})

    def get_dependency(self, name: str, default: Any = None) -> Any:
        return self.dependencies.get(name, default)

    @abstractmethod
    def solve(self, solver_input: SolverInput) -> SolverOutput:
        raise NotImplementedError

    def verify_output(self, output: SolverOutput) -> CheckedOutput:
        cert = output.certificate
        cert_hash = ""
        valid = False
        if output.status == "SOLVED" and cert is not None and cert.is_valid:
            expected_bytes = json.dumps(
                dict(cert.witness_data), sort_keys=True, default=str
            ).encode("utf-8")
            expected_hash = hashlib.sha256(expected_bytes).hexdigest()
            cert_hash = cert.certificate_hash
            valid = cert.certificate_hash == expected_hash
        content = json.dumps(
            {
                "problem_id": output.problem_id,
                "solver_id": output.solver_id,
                "status": output.status,
                "cert_hash": cert_hash,
            },
            sort_keys=True,
        ).encode("utf-8")
        h = hashlib.sha256(content).hexdigest()
        return CheckedOutput(
            authority_effect="FactOnly" if valid else "None",
            verification_hash=h,
            is_valid=valid,
        )


_SOLVER_REGISTRY: Dict[str, Callable[[], BaseSolver]] = {}


def register_solver(name: str, factory: Callable[[], BaseSolver]) -> None:
    _SOLVER_REGISTRY[name] = factory


def list_available_solvers() -> List[str]:
    return sorted(_SOLVER_REGISTRY.keys())


def create_solver(name: str) -> BaseSolver:
    if name in _SOLVER_REGISTRY:
        return _SOLVER_REGISTRY[name]()
    raise ValueError(f"Unknown solver: {name}. Available: {list_available_solvers()}")


def _regge_susy_factory() -> BaseSolver:
    from gr_l1.infrastructure.legacy_quarantine.regge_susy_saturation_solver import (
        ReggeSUSYSaturationSolverAdapter,
    )

    return ReggeSUSYSaturationSolverAdapter()


register_solver("regge_susy_saturation", _regge_susy_factory)

__all__ = [
    "BaseSolver",
    "CheckedOutput",
    "SolverCertificate",
    "SolverInput",
    "SolverOutput",
    "create_solver",
    "list_available_solvers",
    "register_solver",
]
