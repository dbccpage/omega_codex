"""Process-local disk ports and narrow text/byte I/O protocols.

The domain does not open filesystem paths directly; infrastructure binds
concrete readers and writers into process-local port slots.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:disk_binding:v1
Scope fence: Pure domain I/O protocol declarations and port binding state; creates no execution authority.
"""

from __future__ import annotations

from typing import Protocol


class TextReader(Protocol):
    """Read text the caller already located. No filesystem import."""

    def exists(self, path: str) -> bool: ...

    def read_text(self, path: str, *, errors: str = "strict") -> str: ...


class TextWriter(Protocol):
    """Write text the caller already located. No filesystem import."""

    def write_text(self, path: str, text: str) -> None: ...


class ByteReader(Protocol):
    """Read bytes the caller already located. No filesystem import."""

    def read_bytes(self, path: str) -> bytes: ...


class TreeRemover(Protocol):
    """Remove one directory tree the caller already located."""

    def remove_tree(self, path: str) -> None: ...


class _DiskPortState:
    """Process-local holder for bound disk port adapters."""

    __slots__ = ("byte_reader", "reader", "writer")

    def __init__(self) -> None:
        self.reader: TextReader | None = None
        self.writer: TextWriter | None = None
        self.byte_reader: ByteReader | None = None


_PORTS = _DiskPortState()


def install_disk_ports(
    *,
    reader: TextReader | None = None,
    writer: TextWriter | None = None,
    byte_reader: ByteReader | None = None,
) -> None:
    """Record ports supplied by infrastructure. None leaves that port unbound."""
    if reader is not None:
        _PORTS.reader = reader
    if writer is not None:
        _PORTS.writer = writer
    if byte_reader is not None:
        _PORTS.byte_reader = byte_reader


def require_text_reader() -> TextReader:
    if _PORTS.reader is None:
        raise RuntimeError("DOMAIN_DISK_READER_UNBOUND")
    return _PORTS.reader


def require_text_writer() -> TextWriter:
    if _PORTS.writer is None:
        raise RuntimeError("DOMAIN_DISK_WRITER_UNBOUND")
    return _PORTS.writer


def require_byte_reader() -> ByteReader:
    if _PORTS.byte_reader is None:
        raise RuntimeError("DOMAIN_DISK_READER_UNBOUND")
    return _PORTS.byte_reader


__all__ = (
    "ByteReader",
    "TextReader",
    "TextWriter",
    "TreeRemover",
    "install_disk_ports",
    "require_byte_reader",
    "require_text_reader",
    "require_text_writer",
)
