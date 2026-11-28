"""SQLAlchemy 2.0 ORM definitions mapping Codex Studio DKNF and 6NF tables."""

from __future__ import annotations

from collections.abc import Sequence
from datetime import datetime
from typing import Any, ClassVar

from sqlalchemy import (
    BigInteger,
    Boolean,
    Computed,
    DateTime,
    ForeignKey,
    Integer,
    Text,
    func,
)
from sqlalchemy.dialects.postgresql import TSTZRANGE, TSVECTOR, UUID
from sqlalchemy.orm import DeclarativeBase, Mapped, mapped_column
from sqlalchemy.types import UserDefinedType


class Vector384(UserDefinedType[tuple[float, ...]]):
    """Custom pgvector(384) type requiring zero external Python pgvector dependency."""

    cache_ok = True

    def get_col_spec(self, **_kw: Any) -> str:
        return "public.vector(384)"

    def bind_processor(self, _dialect: Any) -> Any:
        def process(value: Sequence[float] | str | None) -> str:
            if value is None:
                raise ValueError("Vector384 cannot bind NULL")
            if isinstance(value, str):
                return value
            return "[" + ",".join(f"{float(x):.8f}" for x in value) + "]"

        return process

    def result_processor(self, _dialect: Any, _coltype: Any) -> Any:
        def process(value: str | Sequence[float] | None) -> tuple[float, ...]:
            if value is None:
                raise ValueError("Vector384 received unexpected NULL")
            if isinstance(value, str):
                stripped = value.strip("[]")
                if not stripped:
                    return ()
                return tuple(float(part) for part in stripped.split(","))
            return tuple(float(x) for x in value)

        return process


class StudioBase(DeclarativeBase):
    """Declarative base for the codex_studio PostgreSQL schema."""


class StageCatalogRow(StudioBase):
    __tablename__ = "stage_catalog"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    stage_key: Mapped[str] = mapped_column(Text, primary_key=True)
    display_name: Mapped[str] = mapped_column(Text, nullable=False)
    sort_order: Mapped[int] = mapped_column(Integer, nullable=False)
    rail_kind: Mapped[str] = mapped_column(Text, nullable=False)
    is_single_stage: Mapped[bool] = mapped_column(Boolean, nullable=False)


class SnapshotRevRow(StudioBase):
    __tablename__ = "snapshot_rev"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    rev_seq: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=True)
    rev_sha256: Mapped[str] = mapped_column(Text, nullable=False, index=True)
    parent_rev_seq: Mapped[int] = mapped_column(BigInteger, nullable=False)
    recorded_at: Mapped[datetime] = mapped_column(
        DateTime(timezone=True), nullable=False, server_default=func.now()
    )


class DagNodeRow(StudioBase):
    __tablename__ = "dag_node"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    dag_id: Mapped[str] = mapped_column(Text, primary_key=True)
    created_at: Mapped[datetime] = mapped_column(
        DateTime(timezone=True), nullable=False, server_default=func.now()
    )


class NodeStageRow(StudioBase):
    __tablename__ = "node_stage"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=True)
    dag_id: Mapped[str] = mapped_column(
        Text, ForeignKey("codex_studio.dag_node.dag_id"), nullable=False
    )
    stage_key: Mapped[str] = mapped_column(
        Text, ForeignKey("codex_studio.stage_catalog.stage_key"), nullable=False
    )
    rev_seq: Mapped[int] = mapped_column(
        BigInteger, ForeignKey("codex_studio.snapshot_rev.rev_seq"), nullable=False
    )
    valid_during: Mapped[Any] = mapped_column(TSTZRANGE, nullable=False)
    is_current: Mapped[bool] = mapped_column(
        Boolean, Computed("upper(valid_during) = 'infinity'::timestamptz", persisted=True), nullable=False
    )


class NodeStatementRow(StudioBase):
    __tablename__ = "node_statement"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=True)
    dag_id: Mapped[str] = mapped_column(
        Text, ForeignKey("codex_studio.dag_node.dag_id"), nullable=False
    )
    statement: Mapped[str] = mapped_column(Text, nullable=False)
    statement_tsv: Mapped[Any] = mapped_column(
        TSVECTOR, Computed("to_tsvector('english', statement)", persisted=True), nullable=False
    )
    rev_seq: Mapped[int] = mapped_column(
        BigInteger, ForeignKey("codex_studio.snapshot_rev.rev_seq"), nullable=False
    )
    valid_during: Mapped[Any] = mapped_column(TSTZRANGE, nullable=False)
    is_current: Mapped[bool] = mapped_column(
        Boolean, Computed("upper(valid_during) = 'infinity'::timestamptz", persisted=True), nullable=False
    )


class NodeEmbeddingRow(StudioBase):
    __tablename__ = "node_embedding"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=True)
    dag_id: Mapped[str] = mapped_column(
        Text, ForeignKey("codex_studio.dag_node.dag_id"), nullable=False
    )
    embedding_model: Mapped[str] = mapped_column(Text, nullable=False)
    embedding: Mapped[tuple[float, ...]] = mapped_column(Vector384(), nullable=False)
    rev_seq: Mapped[int] = mapped_column(
        BigInteger, ForeignKey("codex_studio.snapshot_rev.rev_seq"), nullable=False
    )
    valid_during: Mapped[Any] = mapped_column(TSTZRANGE, nullable=False)
    is_current: Mapped[bool] = mapped_column(
        Boolean, Computed("upper(valid_during) = 'infinity'::timestamptz", persisted=True), nullable=False
    )


class ReceiptRow(StudioBase):
    __tablename__ = "receipt"
    __table_args__: ClassVar[dict[str, str]] = {"schema": "codex_studio"}

    receipt_id: Mapped[Any] = mapped_column(UUID(as_uuid=True), primary_key=True)
    verified_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), primary_key=True)
    artifact_id: Mapped[str] = mapped_column(Text, nullable=False)
    dag_id: Mapped[str] = mapped_column(
        Text, ForeignKey("codex_studio.dag_node.dag_id"), nullable=False
    )
    tool_kind: Mapped[str] = mapped_column(Text, nullable=False)
    status_code: Mapped[str] = mapped_column(Text, nullable=False)
    verified_closure_sha256: Mapped[str] = mapped_column(Text, nullable=False)
    toolchain_sha256: Mapped[str] = mapped_column(Text, nullable=False)
    command_line: Mapped[str] = mapped_column(Text, nullable=False)
    exit_code: Mapped[int] = mapped_column(Integer, nullable=False)
