"""Outbound repository ports declared by the pure domain."""

from apps.codex_studio.backend.domain.ports.studio_repository import (
    StudioReadWritePort,
    StudioSchemaAuditPort,
)

__all__ = ["StudioReadWritePort", "StudioSchemaAuditPort"]
