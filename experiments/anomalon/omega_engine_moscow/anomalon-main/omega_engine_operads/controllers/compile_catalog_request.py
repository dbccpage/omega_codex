from __future__ import annotations

from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)


class CompileCatalogRequest(BaseModel):
    estate_ref: str = Field(default="canonical", description="Logical estate reference")
    correlation_id: str = Field(default="req-001", description="Correlation ID")
    causation_id: str = Field(default="init", description="Causation ID")
    idempotency_key: str | None = Field(default=None, description="Idempotency key")
    expected_version: int | None = Field(default=None, description="Expected catalog version")
