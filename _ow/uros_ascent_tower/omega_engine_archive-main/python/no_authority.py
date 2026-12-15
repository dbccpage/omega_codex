"""No-authority firewall for Python contract artifacts."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Protocol, runtime_checkable, Any

try:
    from omega_contracts.kinds import AuthorityEffect
except Exception:  # pragma: no cover - defensive import fallback
    AuthorityEffect = None  # type: ignore


@runtime_checkable
class AuthorityTagged(Protocol):
    def authority_effect(self) -> Any: ...
    def artifact_id(self) -> str: ...


@dataclass
class AuthorityViolation(Exception):
    artifact_id: str
    artifact_name: str
    effect: Any

    def __str__(self) -> str:
        return f"AuthorityViolation: artifact {self.artifact_id} ({self.artifact_name}) has certified/unauthorized authority effect: {self.effect}"


def _is_none_effect(effect: Any) -> bool:
    if effect is None:
        return True
    if isinstance(effect, str):
        return effect in {"none", "None", "None_"}
    name = getattr(effect, "name", None)
    value = getattr(effect, "value", None)
    return name in {"None", "None_"} or value == "none"


class NoAuthorityGuard:
    @staticmethod
    def validate(artifact: AuthorityTagged, artifact_name: str) -> None:
        effect = artifact.authority_effect()
        if _is_none_effect(effect):
            return
        raise AuthorityViolation(
            artifact_id=artifact.artifact_id(),
            artifact_name=artifact_name,
            effect=effect,
        )


__all__ = ["AuthorityTagged", "AuthorityViolation", "NoAuthorityGuard"]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_contracts/src/no_authority.rs
# Rust sha256: 2966752c45d84cf972274a5c780d9e4b53cdb1afc212907f5a8bccee3c839746
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Protocol  # noqa: E402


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


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_contracts/src/no_authority.rs::validate"
    )


# END GENERATED RUST SURFACE
