"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs
# Rust sha256: ffdc79c2b0fc3fa3082b2b66cfaf6a915d5cee25ba4eaad1076d50c463af7f9b
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any, Protocol


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


ProofSystemId = Enum(
    "ProofSystemId",
    {"Snark": "Snark", "Stark": "Stark", "Halo2": "Halo2", "Nova": "Nova"},
    type=str,
)
ProofSystemId.__doc__ = "Structural mirror of Rust ``ProofSystemId`` variants."


ProofVerificationReason = Enum(
    "ProofVerificationReason",
    {
        "Verified": "Verified",
        "CommitmentMismatch": "CommitmentMismatch",
        "DegreeBoundExceeded": "DegreeBoundExceeded",
        "ColumnCountMismatch": "ColumnCountMismatch",
        "StepBelowMinimum": "StepBelowMinimum",
        "StepMismatch": "StepMismatch",
        "AccumulatorMismatch": "AccumulatorMismatch",
    },
    type=str,
)
ProofVerificationReason.__doc__ = (
    "Structural mirror of Rust ``ProofVerificationReason`` variants."
)


@dataclass(init=False)
class ProofVerificationResult(_RustSurfaceObject):
    """Structural mirror of Rust ``ProofVerificationResult``."""

    system: Any = None
    accepted: Any = None
    reason: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("system", "accepted", "reason")
        if len(args) > len(names):
            raise TypeError(
                "ProofVerificationResult received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class ProofSystem(Protocol):
    """Structural protocol for Rust trait ``ProofSystem``."""

    pass


@dataclass(init=False)
class SnarkProof(_RustSurfaceObject):
    """Structural mirror of Rust ``SnarkProof``."""

    proof_a: Any = None
    proof_b: Any = None
    proof_c: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("proof_a", "proof_b", "proof_c")
        if len(args) > len(names):
            raise TypeError("SnarkProof received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class SnarkVerificationKey(_RustSurfaceObject):
    """Structural mirror of Rust ``SnarkVerificationKey``."""

    circuit_hash: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("circuit_hash",)
        if len(args) > len(names):
            raise TypeError(
                "SnarkVerificationKey received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class SnarkPublicInput(_RustSurfaceObject):
    """Structural mirror of Rust ``SnarkPublicInput``."""

    field_elements: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("field_elements",)
        if len(args) > len(names):
            raise TypeError("SnarkPublicInput received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class SnarkBackend(_RustSurfaceObject):
    """Structural mirror of Rust ``SnarkBackend``."""

    ProofSystemId: Any = None
    vk: Any = None
    proof: Any = None
    public_inputs: Any = None
    system: Any = None
    reason: Any = None
    ProofVerificationReason: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "ProofSystemId",
            "vk",
            "proof",
            "public_inputs",
            "system",
            "reason",
            "ProofVerificationReason",
        )
        if len(args) > len(names):
            raise TypeError("SnarkBackend received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class StarkProof(_RustSurfaceObject):
    """Structural mirror of Rust ``StarkProof``."""

    merkle_root: Any = None
    fri_commitments: Any = None
    claimed_degree: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("merkle_root", "fri_commitments", "claimed_degree")
        if len(args) > len(names):
            raise TypeError("StarkProof received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class StarkVerificationKey(_RustSurfaceObject):
    """Structural mirror of Rust ``StarkVerificationKey``."""

    max_degree: Any = None
    expected_root_hash: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("max_degree", "expected_root_hash")
        if len(args) > len(names):
            raise TypeError(
                "StarkVerificationKey received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class StarkPublicInput(_RustSurfaceObject):
    """Structural mirror of Rust ``StarkPublicInput``."""

    boundary_values: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("boundary_values",)
        if len(args) > len(names):
            raise TypeError("StarkPublicInput received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class StarkBackend(_RustSurfaceObject):
    """Structural mirror of Rust ``StarkBackend``."""

    ProofSystemId: Any = None
    vk: Any = None
    proof: Any = None
    _public_inputs: Any = None
    system: Any = None
    accepted: Any = None
    reason: Any = None
    ProofVerificationReason: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "ProofSystemId",
            "vk",
            "proof",
            "_public_inputs",
            "system",
            "accepted",
            "reason",
            "ProofVerificationReason",
        )
        if len(args) > len(names):
            raise TypeError("StarkBackend received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Halo2Proof(_RustSurfaceObject):
    """Structural mirror of Rust ``Halo2Proof``."""

    accumulator: Any = None
    instance_columns: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("accumulator", "instance_columns")
        if len(args) > len(names):
            raise TypeError("Halo2Proof received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Halo2VerificationKey(_RustSurfaceObject):
    """Structural mirror of Rust ``Halo2VerificationKey``."""

    expected_num_columns: Any = None
    commitment_hash: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("expected_num_columns", "commitment_hash")
        if len(args) > len(names):
            raise TypeError(
                "Halo2VerificationKey received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Halo2PublicInput(_RustSurfaceObject):
    """Structural mirror of Rust ``Halo2PublicInput``."""

    ProofSystemId: Any = None
    vk: Any = None
    proof: Any = None
    _public_inputs: Any = None
    system: Any = None
    accepted: Any = None
    reason: Any = None
    ProofVerificationReason: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "ProofSystemId",
            "vk",
            "proof",
            "_public_inputs",
            "system",
            "accepted",
            "reason",
            "ProofVerificationReason",
        )
        if len(args) > len(names):
            raise TypeError("Halo2PublicInput received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Halo2Backend(_RustSurfaceObject):
    """Structural mirror of Rust ``Halo2Backend``."""

    ProofSystemId: Any = None
    vk: Any = None
    proof: Any = None
    _public_inputs: Any = None
    system: Any = None
    accepted: Any = None
    reason: Any = None
    ProofVerificationReason: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "ProofSystemId",
            "vk",
            "proof",
            "_public_inputs",
            "system",
            "accepted",
            "reason",
            "ProofVerificationReason",
        )
        if len(args) > len(names):
            raise TypeError("Halo2Backend received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class NovaProof(_RustSurfaceObject):
    """Structural mirror of Rust ``NovaProof``."""

    step: Any = None
    running_accumulator: Any = None
    incoming_accumulator: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("step", "running_accumulator", "incoming_accumulator")
        if len(args) > len(names):
            raise TypeError("NovaProof received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class NovaVerificationKey(_RustSurfaceObject):
    """Structural mirror of Rust ``NovaVerificationKey``."""

    min_step: Any = None
    expected_fold_hash: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("min_step", "expected_fold_hash")
        if len(args) > len(names):
            raise TypeError(
                "NovaVerificationKey received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class NovaPublicInput(_RustSurfaceObject):
    """Structural mirror of Rust ``NovaPublicInput``."""

    expected_step: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("expected_step",)
        if len(args) > len(names):
            raise TypeError("NovaPublicInput received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class NovaBackend(_RustSurfaceObject):
    """Structural mirror of Rust ``NovaBackend``."""

    ProofSystemId: Any = None
    vk: Any = None
    proof: Any = None
    public_inputs: Any = None
    system: Any = None
    accepted: Any = None
    reason: Any = None
    ProofVerificationReason: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "ProofSystemId",
            "vk",
            "proof",
            "public_inputs",
            "system",
            "accepted",
            "reason",
            "ProofVerificationReason",
        )
        if len(args) > len(names):
            raise TypeError("NovaBackend received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class ProofSystemValidator(_RustSurfaceObject):
    """Structural mirror of Rust ``ProofSystemValidator``."""

    backend: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("backend",)
        if len(args) > len(names):
            raise TypeError(
                "ProofSystemValidator received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs::new"
    )


@dataclass(init=False)
class ProofEnvelope(_RustSurfaceObject):
    """Structural mirror of Rust ``ProofEnvelope``."""

    proof: Any = None
    verification_key: Any = None
    public_inputs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("proof", "verification_key", "public_inputs")
        if len(args) > len(names):
            raise TypeError("ProofEnvelope received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def compute_snark_circuit_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute_snark_circuit_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs::compute_snark_circuit_hash"
    )


def compute_stark_root_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute_stark_root_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs::compute_stark_root_hash"
    )


def compute_halo2_commitment(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute_halo2_commitment``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs::compute_halo2_commitment"
    )


def compute_nova_fold_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute_nova_fold_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/distributed/proof_backends.rs::compute_nova_fold_hash"
    )


# END GENERATED RUST SURFACE
