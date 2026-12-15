"""
Tier ⟂ — Bedrock: the 0-simplex.

A Bedrock is an immutable byte constant.  It has identity (SHA-3)
and nothing else — no methods, no parsing, no callables.  Instances
are **interned** so the same bytes always yield the same object.

A GenesisLedger is a canonical name→Bedrock registry that is
**sealed** after bootstrap.  Changing physics requires a Hard Fork.

Blue-team hardenings applied:
    R4  — only bytes accepted; frozen dataclass; __init_subclass__ blocked.
    R5  — canonical UTF-8 encoding; hash is over raw bytes.
    R6  — MAX_CONSTANTS cap prevents Heat-Death spam.
"""
from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass
from threading import Lock
from typing import Dict, Final, Optional

# ---------------------------------------------------------------------------
# SHA-3 helper
# ---------------------------------------------------------------------------

def sha3_hex(b: bytes) -> str:
    """Return the SHA3-256 hex digest of *b*."""
    return hashlib.sha3_256(b).hexdigest()


# ---------------------------------------------------------------------------
# Tier ⟂ — Bedrock (0-simplex)
# ---------------------------------------------------------------------------

_POOL: Dict[bytes, "Bedrock"] = {}
_POOL_LOCK: Final[Lock] = Lock()

MAX_CONSTANTS: Final[int] = 256


@dataclass(frozen=True, slots=True)
class Bedrock:
    """Immutable byte constant — the smallest unit of physics.

    * Created only via ``from_bytes`` or ``from_str`` (interned).
    * ``bytes`` property returns the raw payload.
    * Identity is ``sha3_hex(payload)``.
    * Subclassing is blocked (R4 defense).
    """

    _bytes: bytes

    # -- R4: block subclassing ------------------------------------------
    def __init_subclass__(cls, **kwargs: object) -> None:
        raise TypeError("Bedrock is sealed — subclassing is forbidden")

    # -- factory (interned) ---------------------------------------------
    @staticmethod
    def from_bytes(b: bytes) -> Bedrock:
        """Create or retrieve an interned Bedrock from raw *b*."""
        canonical = bytes(b)
        with _POOL_LOCK:
            existing = _POOL.get(canonical)
            if existing is not None:
                return existing
            inst = object.__new__(Bedrock)
            object.__setattr__(inst, "_bytes", canonical)
            _POOL[canonical] = inst
        return inst

    @staticmethod
    def from_str(s: str, encoding: str = "utf-8") -> Bedrock:
        """Create a Bedrock from a string (UTF-8 by default)."""
        return Bedrock.from_bytes(s.encode(encoding))

    # -- accessors -------------------------------------------------------
    @property
    def bytes(self) -> bytes:
        """Raw payload."""
        return self._bytes

    @property
    def hex_id(self) -> str:
        """SHA3-256 hex identity."""
        return sha3_hex(self._bytes)

    # -- identity --------------------------------------------------------
    def __hash__(self) -> int:
        return int.from_bytes(
            hashlib.sha3_256(self._bytes).digest()[:8], "big"
        )

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Bedrock):
            return NotImplemented
        return self._bytes == other._bytes

    def __repr__(self) -> str:
        preview = self._bytes[:40]
        suffix = "…" if len(self._bytes) > 40 else ""
        return f"Bedrock({preview!r}{suffix})"


# ---------------------------------------------------------------------------
# Genesis Ledger — sealed name→Bedrock registry
# ---------------------------------------------------------------------------

class GenesisLedger:
    """A canonical, seal-once registry of named Bedrock constants.

    * ``register(name, value)`` adds a constant (pre-seal only).
    * ``seal()`` freezes the ledger; further registration raises.
    * ``get(name)`` retrieves a constant (post-seal is fine).
    * ``hard_fork(new_epoch)`` clears everything for a new press.
    """

    def __init__(self, epoch: Optional[str] = None) -> None:
        self._sealed: bool = False
        self._epoch: str = epoch or f"epoch-{int(time.time())}"
        self._by_name: Dict[str, Bedrock] = {}
        self._by_hash: Dict[str, str] = {}

    # -- mutators (pre-seal) --------------------------------------------

    def register(self, name: str, value: Bedrock) -> None:
        """Register a named constant. Raises if sealed or duplicate."""
        if self._sealed:
            raise RuntimeError("Ledger is sealed — register via hard_fork")
        if name in self._by_name:
            raise ValueError(f"Duplicate constant: {name}")
        if len(self._by_name) >= MAX_CONSTANTS:
            raise OverflowError(
                f"Ledger full — MAX_CONSTANTS={MAX_CONSTANTS} reached"
            )
        h = sha3_hex(value.bytes)
        self._by_name[name] = value
        self._by_hash[name] = h

    def seal(self) -> None:
        """Seal the ledger — no further registration allowed."""
        self._sealed = True

    def hard_fork(self, new_epoch: str) -> None:
        """Clear the ledger and open a new epoch for re-registration."""
        self._by_name.clear()
        self._by_hash.clear()
        self._epoch = new_epoch
        self._sealed = False

    # -- readers ---------------------------------------------------------

    def get(self, name: str) -> Bedrock:
        """Retrieve a constant by name. Raises KeyError if absent."""
        return self._by_name[name]

    def hash_of(self, name: str) -> str:
        """Return the SHA3-256 hex digest of a named constant."""
        return self._by_hash[name]

    def contains(self, name: str) -> bool:
        """Check whether *name* is registered."""
        return name in self._by_name

    @property
    def is_sealed(self) -> bool:
        return self._sealed

    @property
    def epoch(self) -> str:
        return self._epoch

    @property
    def size(self) -> int:
        return len(self._by_name)

    def names(self) -> frozenset[str]:
        """Return the set of registered constant names."""
        return frozenset(self._by_name.keys())

    def __repr__(self) -> str:
        state = "sealed" if self._sealed else "open"
        return (
            f"GenesisLedger(epoch={self._epoch!r}, "
            f"constants={len(self._by_name)}, {state})"
        )
