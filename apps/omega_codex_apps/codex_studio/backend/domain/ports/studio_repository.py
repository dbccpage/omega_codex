"""Repository protocols for Codex Studio schema verification and read/write access."""

from __future__ import annotations

from typing import Protocol

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    KwikNodeView,
    KwioNodeDeficit,
    SchemaInvariantReport,
    StageRollupRow,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import Refusal, Result


class StudioSchemaAuditPort(Protocol):
    """Port inspecting PostgreSQL catalog metadata for Codd 6NF & zero-NULL invariants."""

    def audit_schema_invariants(self) -> Result[SchemaInvariantReport, Refusal]:
        """Inspect base tables, nullable columns, array columns, triggers, and views."""
        ...


class StudioReadWritePort(Protocol):
    """Port querying live KWIK, KWIO, Long Rectangle rollup, and AS OF snapshots."""

    def list_kwik_nodes(self) -> Result[tuple[KwikNodeView, ...], Refusal]:
        """Return Know-What-Is-Known rows from v_kwik_node_knowledge."""
        ...

    def list_kwio_deficits(self) -> Result[tuple[KwioNodeDeficit, ...], Refusal]:
        """Return Know-What-Is-Owed gap rows from v_kwio_llm_gap_queue."""
        ...

    def list_stage_rollup(self) -> Result[tuple[StageRollupRow, ...], Refusal]:
        """Return Long Rectangle stage rollup rows from v_long_rectangle_live."""
        ...

    def query_kwik_kwio_as_of(self, as_of_iso: str) -> Result[tuple[KwikNodeView, ...], Refusal]:
        """Execute time-travel projection via kwik_kwio_as_of(TIMESTAMPTZ)."""
        ...
