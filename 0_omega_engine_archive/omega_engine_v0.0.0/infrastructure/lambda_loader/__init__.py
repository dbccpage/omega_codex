"""
Hardened Lambda Loader — Infrastructure for loading Diamond Press outputs.

Provides hash-based loading and in-memory caching of crystallized lambdas.
Each hardened lambda file defines a callable entrypoint (conventionally `run`
or the first defined function).

This is INFRASTRUCTURE, not domain logic. The actual lambda files live in:
  anomalon_kernel/application/engines/hardened_lambdas/

version: 0.4.0
"""

from __future__ import annotations

import hashlib
import importlib.util
import inspect
import logging
import pathlib
from typing import Final, Protocol

logger = logging.getLogger(__name__)

__all__ = [
    "load_lambda",
    "load_lambda_by_path",
    "cache_size",
    "clear_cache",
    "LambdaEntrypoint",
    "LAMBDA_DIR",
    "ALLOWED_LAMBDA_PREFIXES",
]

# ---------------------------------------------------------------------------
# Security: Allowlist for lambda file prefixes
# Only files matching these prefixes can be loaded via exec_module
# ---------------------------------------------------------------------------
ALLOWED_LAMBDA_PREFIXES: Final[tuple[str, ...]] = (
    # Existing prefixes
    "alien_",
    "base_",
    "bifurcation_",
    "biology_",
    "bounty_",
    "cancellation_",
    "condensed_",
    "connecting_",
    "cr_",
    "crystal_",
    "dimensional_",
    "discrete_",
    "electrodynamics_",
    "enriched_",
    "fluid_",
    "frontier_",
    "general_",
    "green_",
    "grothendieck_",
    "hc_",
    "hott_",
    "kernel",
    "lambda_",
    "lawvere_",
    "optimize_",
    "orbit_",
    "qb_",
    "qft_",
    "qm_",
    "quantum_",
    "series",
    "sign_",
    "stark_",
    "stat_",
    "test_",
    "topos_",
    "universal_",
    # New prefixes for migrated files
    "bedrock",
    "coend_",
    "cohomology",
    "combinators",
    "constraints",
    "cosmology",
    "embodiment",
    "errors",
    "heyting",
    "homotopy",
    "invariant_",
    "latch",
    "laws",
    "lifting",
    "magic",
    "meta6_",
    "meta7_",
    "meta8_",
    "meta9_",
    "meta10_",
    "meta_10_",
    "physics_",
    "standard",
    "temporal_",
    "twisted_",
    "types",
    "witness",
    "xi",
    "k1_",
    "k7_",
    "k15_",
    "governance_",
    "canonical_",
    "m5_",
)


class LambdaEntrypoint(Protocol):
    """Protocol for hardened lambda entrypoints.

    All hardened lambdas must expose a callable matching this signature.
    The actual parameters and return type vary per lambda, but all must
    be callable with keyword arguments.
    """

    def __call__(self, **kwargs: object) -> object:
        """Execute the hardened lambda."""
        ...


_lambda_cache: dict[str, LambdaEntrypoint] = {}

# Canonical location for hardened lambdas
LAMBDA_DIR = pathlib.Path(__file__).parent.parent.parent / "application" / "engines" / "hardened_lambdas"


def _file_content_hash(path: pathlib.Path) -> str:
    """SHA-256 hash of a file's contents."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _is_allowed_lambda(path: pathlib.Path) -> bool:
    """Check if file matches the security allowlist.

    Only files with approved prefixes can be loaded. This prevents
    arbitrary code execution from files dropped into the directory.
    """
    return path.name.startswith(ALLOWED_LAMBDA_PREFIXES)


def load_lambda(hash_: str) -> LambdaEntrypoint:
    """Load a hardened lambda by its content hash.

    Checks the in-memory cache first (O(1)), then scans the directory
    for a file whose SHA-256 matches.  Uses importlib (not eval/exec)
    for safe module loading.

    Security: Only files matching ALLOWED_LAMBDA_PREFIXES are loadable.

    Each hardened lambda must define a callable named ``run``.
    Falls back to the first defined function if ``run`` is absent.

    Raises:
        FileNotFoundError: No file with the given hash exists.
        AttributeError:    The file defines no callable entrypoint.
        PermissionError:   File does not match security allowlist.
    """
    if hash_ in _lambda_cache:
        return _lambda_cache[hash_]

    # Scan for matching file
    for path in LAMBDA_DIR.glob("**/*.py"):
        if path.name == "__init__.py":
            continue
        if not _is_allowed_lambda(path):
            continue
        if _file_content_hash(path) == hash_:
            fn = _load_entrypoint(path)
            _lambda_cache[hash_] = fn
            return fn

    raise FileNotFoundError(f"Hardened lambda with hash {hash_[:16]}... not found")


def load_lambda_by_path(path: pathlib.Path) -> LambdaEntrypoint:
    """Load a hardened lambda by file path.

    Caches by content hash so subsequent lookups are O(1).

    Raises:
        FileNotFoundError: File does not exist.
        PermissionError:   File does not match security allowlist.
    """
    if not path.is_file():
        raise FileNotFoundError(f"Hardened lambda not found: {path}")

    if not _is_allowed_lambda(path):
        raise PermissionError(f"Lambda {path.name} does not match allowlist: {ALLOWED_LAMBDA_PREFIXES}")

    h = _file_content_hash(path)
    if h in _lambda_cache:
        return _lambda_cache[h]

    fn = _load_entrypoint(path)
    _lambda_cache[h] = fn
    return fn


def _load_entrypoint(path: pathlib.Path) -> LambdaEntrypoint:
    """Import a Python file and extract its callable entrypoint.

    Prefers a function named ``run``; falls back to the first
    user-defined function in the module.

    Security: Caller must verify path against allowlist before calling.
    """
    spec = importlib.util.spec_from_file_location(f"lambda_{path.stem}", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot create module spec for {path}")

    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    # Prefer explicit `run` entrypoint
    if hasattr(module, "run") and callable(module.run):
        return module.run  # type: ignore[return-value]

    # Fallback: first user-defined function
    for name, obj in inspect.getmembers(module, inspect.isfunction):
        if not name.startswith("_"):
            logger.debug(f"Hardened lambda {path.name}: no `run`, using `{name}` as entrypoint")
            return obj  # type: ignore[return-value]

    raise AttributeError(f"Hardened lambda {path.name} has no callable entrypoint")


def cache_size() -> int:
    """Number of lambdas currently cached."""
    return len(_lambda_cache)


def clear_cache() -> None:
    """Clear the in-memory lambda cache."""
    _lambda_cache.clear()
