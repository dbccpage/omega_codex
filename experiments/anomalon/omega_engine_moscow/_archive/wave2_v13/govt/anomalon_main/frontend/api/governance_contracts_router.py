"""FastAPI router for governance contract import-boundary verification."""

from __future__ import annotations

import os
from pathlib import Path
from typing import Any, Dict, List, Optional

from fastapi import APIRouter, HTTPException
from pydantic import BaseModel, Field

from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.filesystem import (
    audit_contract_import_boundary,
)

router = APIRouter(prefix="/api/contracts/import-boundary", tags=["Contract Import Boundary"])

DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[3]


class ImportBoundaryAuditRequest(BaseModel):
    repo_root: Optional[str] = Field(
        default=None,
        description="Path to repository root; defaults to workspace root.",
    )
    paths: Optional[List[str]] = Field(
        default=None,
        description="Specific paths to audit relative to repo root.",
    )


class ImportBoundaryAuditResponse(BaseModel):
    authority_effect: Optional[str] = None
    creates_execution_authority: bool
    root: str
    scanned_files: int
    schema_version: str
    status: str
    violations: List[Dict[str, Any]]


@router.post("/audit", response_model=ImportBoundaryAuditResponse)
def run_import_boundary_audit(
    req: Optional[ImportBoundaryAuditRequest] = None,
) -> Dict[str, Any]:
    target_root = Path(req.repo_root) if req and req.repo_root else DEFAULT_REPO_ROOT
    if not target_root.exists():
        raise HTTPException(status_code=400, detail=f"Target root does not exist: {target_root}")
    paths = req.paths if req else None
    report = audit_contract_import_boundary(target_root, paths=paths)
    return report.to_dict()


@router.get("/status")
def get_import_boundary_status() -> Dict[str, Any]:
    return {
        "status": "ACTIVE",
        "service": "contract_import_boundary_enforcement",
        "version": "1.0.0",
    }
