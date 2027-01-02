"""Infrastructure adapter bridging chat_api to omega_engine_applications.omega_codex_apps.codex_papers F5 & F6 pipelines."""

from __future__ import annotations

from pathlib import Path
import tempfile

from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.dag_compile import PaperCompileRequest as PapersCompileReq
from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.external_ingest import (
    DisclosureTerms,
    ExternalEdition,
    ExternalResult,
    ExternalWork,
    IngestSourceRequest as PapersIngestReq,
    ModalityRightsStatus,
    RightsPolicy,
)
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.cas_ingest_store import CasIngestStore
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.dag_v2_fs_reader import DagV2FsReader
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.deposit_envelope_builder import DepositEnvelopeBuilder
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.source_parsers import DeterministicSourceParser
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.external_ingestion_pipeline import ExternalIngestionPipeline
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_from_dag_compiler import PaperFromDagCompiler

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    Err,
    IngestSourceRequest,
    Ok,
    PaperCompileRequest,
    Result,
)


def _map_error_code(http_status: int, code: str) -> ApiErrorCode:
    if http_status == 409 or "CONCURRENCY" in code:
        return ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH
    if http_status == 400:
        return ApiErrorCode.VALIDATION_ERROR
    if http_status in (403, 422):
        return ApiErrorCode.GATE_BLOCKED
    return ApiErrorCode.INTERNAL_ERROR


class CodexPapersAdapter:
    """Implements PaperCompilerPort and ExternalIngestPort via omega_engine_applications.omega_codex_apps.codex_papers."""

    def __init__(
        self,
        workspace_root: Path,
        scratch_dir: Path | None = None,
    ) -> None:
        self._workspace_root = Path(workspace_root).resolve()
        self._scratch_dir = Path(scratch_dir).resolve() if scratch_dir else None
        self._reader = DagV2FsReader(workspace_root=self._workspace_root)
        self._compiler = PaperFromDagCompiler(reader=self._reader, export_port=DepositEnvelopeBuilder())
        self._cas_store = CasIngestStore(workspace_root=self._workspace_root)
        self._parser = DeterministicSourceParser()
        self._ingest_pipeline = ExternalIngestionPipeline(
            reader=self._reader,
            cas_store=self._cas_store,
            parser=self._parser,
        )

    @staticmethod
    def _has_symlink_or_reparse(path: Path) -> bool:
        if path.is_symlink():
            return True
        try:
            st = path.lstat()
        except OSError:
            return False
        return bool(getattr(st, "st_file_attributes", 0) & 0x400)

    def _validate_out_dir(self, raw_out: str) -> Result[str, ApiError]:
        if "\x00" in raw_out:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "out_dir contains null byte", 400))
        raw_path = Path(raw_out)
        if (raw_path.drive or raw_path.root) and not raw_path.is_absolute():
            return Err(
                ApiError(
                    ApiErrorCode.VALIDATION_ERROR,
                    "out_dir cannot be a drive-relative or root-relative path",
                    400,
                )
            )
        if ".." in raw_path.parts:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "out_dir cannot contain '..' traversal segments", 400))

        allowed_roots = [self._workspace_root, Path(tempfile.gettempdir()).resolve()]
        if self._scratch_dir is not None:
            allowed_roots.append(self._scratch_dir)

        if raw_path.is_absolute():
            candidate = raw_path.resolve()
            matched_roots = [r for r in allowed_roots if candidate.is_relative_to(r)]
            if not matched_roots:
                return Err(
                    ApiError(
                        ApiErrorCode.VALIDATION_ERROR,
                        "out_dir must stay within workspace, scratch, or temp directory",
                        400,
                    )
                )
            for check_path in [raw_path, *raw_path.parents]:
                if self._has_symlink_or_reparse(check_path):
                    return Err(
                        ApiError(
                            ApiErrorCode.VALIDATION_ERROR,
                            "out_dir cannot traverse symlinks or reparse points",
                            400,
                        )
                    )
                if any(check_path == r for r in allowed_roots):
                    break
            return Ok(str(candidate))

        base = self._scratch_dir or (self._workspace_root / "storage" / "compiled_papers").resolve()
        joined = base / raw_path
        candidate = joined.resolve()
        if not candidate.is_relative_to(base):
            return Err(
                ApiError(
                    ApiErrorCode.VALIDATION_ERROR,
                    "Relative out_dir escapes allowed output root",
                    400,
                )
            )
        cur = joined
        while True:
            if self._has_symlink_or_reparse(cur):
                return Err(
                    ApiError(
                        ApiErrorCode.VALIDATION_ERROR,
                        "out_dir cannot traverse symlinks or reparse points",
                        400,
                    )
                )
            if cur == base or cur == cur.parent:
                break
            cur = cur.parent
        return Ok(str(candidate))

    def compile_from_dag(self, req: PaperCompileRequest) -> Result[dict[str, object], ApiError]:
        if req.out_dir.strip():
            out_res = self._validate_out_dir(req.out_dir.strip())
            if out_res.is_err():
                return Err(out_res.error)
            out_dir = out_res.value
        elif self._scratch_dir is not None:
            self._scratch_dir.mkdir(parents=True, exist_ok=True)
            out_dir = tempfile.mkdtemp(prefix="compiled_paper_", dir=str(self._scratch_dir))
        else:
            out_dir = tempfile.mkdtemp(prefix="compiled_paper_")

        res = self._compiler.compile(
            PapersCompileReq(
                dag_ids=req.dag_ids,
                out_dir=out_dir,
                allow_conditional=req.allow_conditional,
                include_imagined=req.include_imagined,
                paper_id=req.paper_id,
                title=req.title,
                workspace_root=str(self._workspace_root),
            )
        )
        if res.is_err:
            err = res.unwrap_err()
            return Err(
                ApiError(
                    code=_map_error_code(err.http_status, err.code),
                    message=f"{err.code}: {err.message}",
                    http_status=err.http_status,
                    details=dict(err.details),
                )
            )
        return Ok(dict(res.unwrap().to_dict()))

    def ingest_source(self, req: IngestSourceRequest) -> Result[dict[str, object], ApiError]:
        if req.source_path is not None:
            return Err(
                ApiError(
                    ApiErrorCode.VALIDATION_ERROR,
                    "source_path is not permitted over HTTP; supply content",
                    400,
                )
            )
        rights_obj: RightsPolicy | None = None
        if req.rights_policy is not None:
            rp = req.rights_policy
            for key in ("prose_rights", "code_rights", "data_rights", "disclosure_terms", "license_note"):
                if key in rp and rp[key] is not None and not isinstance(rp[key], str):
                    return Err(
                        ApiError(ApiErrorCode.VALIDATION_ERROR, f"rights_policy.{key} must be a string", 400)
                    )
            rights_obj = RightsPolicy(
                prose_rights=str(rp.get("prose_rights") or ModalityRightsStatus.UNKNOWN.value),
                code_rights=str(rp.get("code_rights") or ModalityRightsStatus.UNKNOWN.value),
                data_rights=str(rp.get("data_rights") or ModalityRightsStatus.UNKNOWN.value),
                disclosure_terms=str(rp.get("disclosure_terms") or DisclosureTerms.PUBLIC.value),
                license_note=str(rp.get("license_note") or ""),
            )

        work_obj: ExternalWork | None = None
        if req.external_work is not None:
            ew = req.external_work
            creators = ew.get("original_creators") or ()
            if not isinstance(creators, (list, tuple)) or any(not isinstance(c, str) for c in creators):
                return Err(
                    ApiError(
                        ApiErrorCode.VALIDATION_ERROR,
                        "external_work.original_creators must be a list of strings",
                        400,
                    )
                )
            work_obj = ExternalWork(
                work_id=str(ew.get("work_id") or ""),
                title=str(ew.get("title") or ""),
                original_creators=tuple(str(c) for c in creators),
                preferred_credit=str(ew.get("preferred_credit") or ""),
                canonical_uri=str(ew.get("canonical_uri") or ""),
            )

        edition_obj: ExternalEdition | None = None
        if req.external_edition is not None:
            ee = req.external_edition
            edition_obj = ExternalEdition(
                edition_id=str(ee.get("edition_id") or ""),
                work_id=str(ee.get("work_id") or (work_obj.work_id if work_obj else "")),
                version_or_commit=str(ee.get("version_or_commit") or ""),
                source_sha256=str(ee.get("source_sha256") or ""),
            )

        result_obj: ExternalResult | None = None
        if req.external_result is not None:
            er = req.external_result
            r_creators = er.get("result_creators") or ()
            if not isinstance(r_creators, (list, tuple)) or any(not isinstance(c, str) for c in r_creators):
                return Err(
                    ApiError(
                        ApiErrorCode.VALIDATION_ERROR,
                        "external_result.result_creators must be a list of strings",
                        400,
                    )
                )
            result_obj = ExternalResult(
                result_id=str(er.get("result_id") or ""),
                work_id=str(er.get("work_id") or (work_obj.work_id if work_obj else "")),
                edition_id=str(er.get("edition_id") or (edition_obj.edition_id if edition_obj else "")),
                pinpoint_citation=str(er.get("pinpoint_citation") or ""),
                result_creators=tuple(str(c) for c in r_creators),
                title=str(er.get("title") or ""),
                local_contribution_role=str(er.get("local_contribution_role") or req.local_contribution_role),
            )

        res = self._ingest_pipeline.ingest(
            PapersIngestReq(
                attach_to=req.attach_to,
                source_path=req.source_path,
                scheme=req.scheme,
                identifier=req.identifier,
                uri=req.uri,
                media_type=req.media_type,
                filename=req.filename,
                content=req.content,
                content_sha256=req.content_sha256,
                snapshot_revision=req.snapshot_revision,
                authority_effect=req.authority_effect,
                requested_bucket=req.requested_bucket,
                requested_gate_status=req.requested_gate_status,
                workspace_root=str(self._workspace_root),
                allow_unplaced=req.allow_unplaced,
                external_work=work_obj,
                external_edition=edition_obj,
                external_result=result_obj,
                rights_policy=rights_obj,
                local_contribution_role=req.local_contribution_role,
                local_contributors=req.local_contributors,
            )
        )
        if res.is_err:
            err = res.unwrap_err()
            return Err(
                ApiError(
                    code=_map_error_code(err.http_status, err.code),
                    message=f"{err.code}: {err.message}",
                    http_status=err.http_status,
                    details=dict(err.details),
                )
            )
        return Ok(dict(res.unwrap().to_dict()))


__all__ = ["CodexPapersAdapter"]
