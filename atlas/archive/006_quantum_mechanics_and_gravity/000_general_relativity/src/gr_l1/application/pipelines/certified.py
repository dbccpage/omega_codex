"""Certified transformation pipeline with immutable bags and digest verification.

contract_id: urn:omega:math:hashes:v1.0.0
contract_id: urn:omega:math:transport_certificate:v1.0.0
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType

from gr_l1.domain.result import DomainError, Err, Ok, Result

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")


@dataclass(frozen=True, slots=True)
class Tag:
    """Named marker tag for data categorization."""

    name: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Tag):
            return False
        return self.name == other.name


@dataclass(frozen=True, slots=True)
class FingerprintedBag:
    """Immutable key-value container producing deterministic SHA-256 fingerprints."""

    name: str
    entries: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        canonical = tuple(sorted((str(k), str(v)) for k, v in self.entries))
        object.__setattr__(self, "entries", canonical)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, FingerprintedBag):
            return False
        return self.name == other.name and self.entries == other.entries

    @classmethod
    def from_mapping(cls, name: str, data: Mapping[str, str]) -> FingerprintedBag:
        """Construct an immutable FingerprintedBag from a string mapping."""
        return cls(name=name, entries=tuple((k, v) for k, v in data.items()))

    @property
    def data(self) -> Mapping[str, str]:
        """Read-only mapping view of bag entries."""
        return MappingProxyType(dict(self.entries))

    def fingerprint(self) -> str:
        """Deterministic SHA-256 fingerprint using canonical length-prefixed encoding."""
        h = hashlib.sha256()
        name_bytes = self.name.encode("utf-8")
        h.update(f"{len(name_bytes)}:".encode("ascii"))
        h.update(name_bytes)
        h.update(b";")
        for k, v in self.entries:
            k_bytes = k.encode("utf-8")
            v_bytes = v.encode("utf-8")
            h.update(f"{len(k_bytes)}:".encode("ascii"))
            h.update(k_bytes)
            h.update(b"=")
            h.update(f"{len(v_bytes)}:".encode("ascii"))
            h.update(v_bytes)
            h.update(b";")
        return h.hexdigest()


@dataclass(frozen=True, slots=True)
class TransitionCert:
    """State hash integrity certificate tracking sequential container fingerprints."""

    source_hash: str
    target_hash: str
    step_name: str
    ok: bool = True

    def __post_init__(self) -> None:
        if not self.source_hash:
            raise ValueError("source_hash must be non-empty")
        if not self.target_hash:
            raise ValueError("target_hash must be non-empty")
        if not self.step_name:
            raise ValueError("step_name must be non-empty")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, TransitionCert):
            return False
        return (self.source_hash, self.target_hash, self.step_name, self.ok) == (
            other.source_hash,
            other.target_hash,
            other.step_name,
            other.ok,
        )

    def is_valid(self) -> bool:
        """Validate strict lowercase 64-hex SHA-256 format and execution flag."""
        return bool(
            self.ok
            and _SHA256_HEX_RE.fullmatch(self.source_hash) is not None
            and _SHA256_HEX_RE.fullmatch(self.target_hash) is not None
        )

    def verify_against(self, before: FingerprintedBag, after: FingerprintedBag) -> bool:
        """Recompute digests of before/after bags and check certificate match."""
        if not self.is_valid():
            return False
        return (
            self.source_hash == before.fingerprint()
            and self.target_hash == after.fingerprint()
        )


class Step:
    """Individual transformation step emitting a transition certificate."""

    def __init__(self, name: str, transform: Callable[[FingerprintedBag], FingerprintedBag]):
        if not name:
            raise ValueError("Step name must be non-empty")
        self.name = name
        self.transform = transform

    def run(self, bag: FingerprintedBag) -> tuple[FingerprintedBag, TransitionCert]:
        before = bag.fingerprint()
        after_bag = self.transform(bag)
        cert = TransitionCert(
            source_hash=before,
            target_hash=after_bag.fingerprint(),
            step_name=self.name,
        )
        return after_bag, cert


class Pipeline:
    """Sequentially executes steps while verifying transition certificates."""

    def __init__(self, name: str, steps: Sequence[Step]):
        if not name:
            raise ValueError("Pipeline name must be non-empty")
        self.name = name
        self.steps = list(steps)

    def run_checked(
        self, bag: FingerprintedBag
    ) -> Result[tuple[FingerprintedBag, tuple[TransitionCert, ...]], DomainError]:
        current = bag
        certs: list[TransitionCert] = []
        for step in self.steps:
            nxt, cert = step.run(current)
            if not cert.verify_against(current, nxt):
                return Err(
                    DomainError(
                        "CERT_VERIFICATION_FAILED",
                        f"Pipeline halted at step: {step.name}",
                    ),
                    refusal=True,
                )
            certs.append(cert)
            current = nxt
        return Ok((current, tuple(certs)))

    def run(self, bag: FingerprintedBag) -> tuple[FingerprintedBag, list[TransitionCert]]:
        res = self.run_checked(bag)
        if isinstance(res, Err):
            raise RuntimeError(res.error.message)
        final_bag, certs = res.value
        return final_bag, list(certs)


__all__ = [
    "FingerprintedBag",
    "Pipeline",
    "Step",
    "Tag",
    "TransitionCert",
]

