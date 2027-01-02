"""Pure domain entities and value objects for DAG v2, federated locators, and Edge-Terms-Evidence."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hashlib
from typing import Any, Union

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result
from .identifiers import DagNodeId, Sha256Digest

MAX_INLINE_BLOB_BYTES = 262_144
HEAD_EXCERPT_BYTES = 8_192


class LocatorHealthStatus(str, Enum):
    """Health state of a federated ArtifactLocator pointer."""

    PRESENT = "PRESENT"
    MISSING = "MISSING"
    HASH_MISMATCH = "HASH_MISMATCH"
    TRUNCATED = "TRUNCATED"
    UNVERIFIED_EXTERNAL = "UNVERIFIED_EXTERNAL"


@dataclass(frozen=True)
class BlobTruncationPolicy:
    """Policy thresholds for bounding >256 KB artifacts with an 8 KB head excerpt."""

    max_inline_bytes: int = MAX_INLINE_BLOB_BYTES
    head_excerpt_bytes: int = HEAD_EXCERPT_BYTES


@dataclass(frozen=True)
class BlobTruncationMeta:
    """Result of applying BlobTruncationPolicy to raw artifact bytes."""

    content_sha256: str
    byte_size: int
    body_omitted: bool
    is_truncated: bool
    head_excerpt: str | None
    head_excerpt_bytes: int
    storage_key: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "content_sha256": self.content_sha256,
            "byte_size": self.byte_size,
            "body_omitted": self.body_omitted,
            "is_truncated": self.is_truncated,
            "head_excerpt": self.head_excerpt,
            "head_excerpt_bytes": self.head_excerpt_bytes,
            "storage_key": self.storage_key,
        }


def compute_blob_truncation(
    raw_bytes: bytes,
    policy: BlobTruncationPolicy = BlobTruncationPolicy(),
) -> BlobTruncationMeta:
    """Compute SHA-256 CAS key and UTF-8-safe head excerpt when payload exceeds 256 KB."""
    digest = hashlib.sha256(raw_bytes).hexdigest()
    size = len(raw_bytes)
    storage_key = f"blobs/{digest}"
    if size <= policy.max_inline_bytes:
        return BlobTruncationMeta(
            content_sha256=digest,
            byte_size=size,
            body_omitted=False,
            is_truncated=False,
            head_excerpt=None,
            head_excerpt_bytes=0,
            storage_key=storage_key,
        )
    prefix = raw_bytes[: policy.head_excerpt_bytes]
    while prefix:
        try:
            excerpt = prefix.decode("utf-8")
            break
        except UnicodeDecodeError:
            prefix = prefix[:-1]
    else:
        excerpt = ""
    return BlobTruncationMeta(
        content_sha256=digest,
        byte_size=size,
        body_omitted=True,
        is_truncated=True,
        head_excerpt=excerpt,
        head_excerpt_bytes=len(excerpt.encode("utf-8")),
        storage_key=storage_key,
    )


def _req_nonempty_str(raw: dict[str, Any], key: str) -> Result[str, Refusal]:
    val = raw.get(key)
    if not isinstance(val, str) or not val.strip():
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Locator field {key!r} must be a non-empty string"))
    return Ok(val.strip())


def _opt_pos_int(raw: dict[str, Any], key: str, minimum: int = 1) -> Result[int | None, Refusal]:
    val = raw.get(key)
    if val is None:
        return Ok(None)
    if type(val) is not int or val < minimum:
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Locator field {key!r} must be an integer >= {minimum}"))
    return Ok(val)


@dataclass(frozen=True)
class LocalDiskLocator:
    role: str
    path: str
    line_start: int | None = None
    line_end: int | None = None
    content_sha256: str | None = None
    symbol: str | None = None
    note: str | None = None
    kind: str = "local_disk"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {"kind": self.kind, "role": self.role, "path": self.path}
        if self.line_start is not None:
            out["line_start"] = self.line_start
        if self.line_end is not None:
            out["line_end"] = self.line_end
        if self.content_sha256 is not None:
            out["content_sha256"] = self.content_sha256
        if self.symbol is not None:
            out["symbol"] = self.symbol
        if self.note is not None:
            out["note"] = self.note
        return out


@dataclass(frozen=True)
class GitBlobLocator:
    role: str
    repo: str
    commit_sha: str
    path: str
    git_blob_sha: str | None = None
    line_start: int | None = None
    line_end: int | None = None
    symbol: str | None = None
    kind: str = "git_blob"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "repo": self.repo,
            "commit_sha": self.commit_sha,
            "path": self.path,
        }
        if self.git_blob_sha is not None:
            out["git_blob_sha"] = self.git_blob_sha
        if self.line_start is not None:
            out["line_start"] = self.line_start
        if self.line_end is not None:
            out["line_end"] = self.line_end
        if self.symbol is not None:
            out["symbol"] = self.symbol
        return out


@dataclass(frozen=True)
class LeanDeclLocator:
    role: str
    module: str
    file: str
    theorems: tuple[str, ...]
    receipt_path: str | None = None
    allowed_axioms: tuple[str, ...] = ()
    source_sha256: str | None = None
    kind: str = "lean_decl"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "module": self.module,
            "file": self.file,
            "theorems": list(self.theorems),
        }
        if self.receipt_path is not None:
            out["receipt_path"] = self.receipt_path
        if self.allowed_axioms:
            out["allowed_axioms"] = list(self.allowed_axioms)
        if self.source_sha256 is not None:
            out["source_sha256"] = self.source_sha256
        return out


@dataclass(frozen=True)
class RustCheckLocator:
    role: str
    crate: str
    target: str
    test_name: str | None = None
    file: str | None = None
    receipt_path: str | None = None
    bound_sha256: str | None = None
    kind: str = "rust_check"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "crate": self.crate,
            "target": self.target,
        }
        if self.test_name is not None:
            out["test_name"] = self.test_name
        if self.file is not None:
            out["file"] = self.file
        if self.receipt_path is not None:
            out["receipt_path"] = self.receipt_path
        if self.bound_sha256 is not None:
            out["bound_sha256"] = self.bound_sha256
        return out


@dataclass(frozen=True)
class VectorStoreLocator:
    role: str
    provider: str
    store_id: str
    file_id: str
    chunk_id: str | None = None
    embedding_text_sha256: str | None = None
    kind: str = "vector_store"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "provider": self.provider,
            "store_id": self.store_id,
            "file_id": self.file_id,
        }
        if self.chunk_id is not None:
            out["chunk_id"] = self.chunk_id
        if self.embedding_text_sha256 is not None:
            out["embedding_text_sha256"] = self.embedding_text_sha256
        return out


@dataclass(frozen=True)
class PostgresPgvectorLocator:
    role: str
    dsn_alias: str
    schema: str
    table: str
    primary_key: str
    snapshot_revision: int | str | None = None
    kind: str = "postgres_pgvector"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "dsn_alias": self.dsn_alias,
            "schema": self.schema,
            "table": self.table,
            "primary_key": self.primary_key,
        }
        if self.snapshot_revision is not None:
            out["snapshot_revision"] = self.snapshot_revision
        return out


@dataclass(frozen=True)
class GraphDbLocator:
    role: str
    engine: str
    node_uri: str
    query: str | None = None
    kind: str = "graph_db"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "engine": self.engine,
            "node_uri": self.node_uri,
        }
        if self.query is not None:
            out["query"] = self.query
        return out


@dataclass(frozen=True)
class ObjectStorageLocator:
    role: str
    provider: str
    bucket: str
    storage_key: str
    content_sha256: str
    byte_size: int | None = None
    kind: str = "object_storage"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "provider": self.provider,
            "bucket": self.bucket,
            "storage_key": self.storage_key,
            "content_sha256": self.content_sha256,
        }
        if self.byte_size is not None:
            out["byte_size"] = self.byte_size
        return out


@dataclass(frozen=True)
class ExternalUriLocator:
    role: str
    scheme: str
    uri: str
    identifier: str
    cached_cas_sha256: str | None = None
    triage_disposition: str | None = None
    kind: str = "external_uri"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "kind": self.kind,
            "role": self.role,
            "scheme": self.scheme,
            "uri": self.uri,
            "identifier": self.identifier,
        }
        if self.cached_cas_sha256 is not None:
            out["cached_cas_sha256"] = self.cached_cas_sha256
        if self.triage_disposition is not None:
            out["triage_disposition"] = self.triage_disposition
        return out


ArtifactLocator = Union[
    LocalDiskLocator,
    GitBlobLocator,
    LeanDeclLocator,
    RustCheckLocator,
    VectorStoreLocator,
    PostgresPgvectorLocator,
    GraphDbLocator,
    ObjectStorageLocator,
    ExternalUriLocator,
]


def parse_artifact_locator(raw: Any) -> Result[ArtifactLocator, Refusal]:
    """Validate and parse any of the 9 federated ArtifactLocator variants."""
    if not isinstance(raw, dict):
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "ArtifactLocator must be an object"))
    kind_res = _req_nonempty_str(raw, "kind")
    if kind_res.is_err:
        return Err(kind_res.unwrap_err())
    role_res = _req_nonempty_str(raw, "role")
    if role_res.is_err:
        return Err(role_res.unwrap_err())
    kind = kind_res.unwrap()
    role = role_res.unwrap()

    if kind == "local_disk":
        p_res = _req_nonempty_str(raw, "path")
        ls_res = _opt_pos_int(raw, "line_start", 1)
        le_res = _opt_pos_int(raw, "line_end", 1)
        for r in (p_res, ls_res, le_res):
            if r.is_err:
                return Err(r.unwrap_err())
        sha = raw.get("content_sha256")
        if sha is not None:
            s_res = Sha256Digest.parse(sha, "content_sha256")
            if s_res.is_err:
                return Err(s_res.unwrap_err())
            sha = s_res.unwrap().value
        return Ok(
            LocalDiskLocator(
                role=role,
                path=p_res.unwrap(),
                line_start=ls_res.unwrap(),
                line_end=le_res.unwrap(),
                content_sha256=sha,
                symbol=str(raw["symbol"]) if raw.get("symbol") is not None else None,
                note=str(raw["note"]) if raw.get("note") is not None else None,
            )
        )

    if kind == "git_blob":
        repo_res = _req_nonempty_str(raw, "repo")
        c_res = _req_nonempty_str(raw, "commit_sha")
        p_res = _req_nonempty_str(raw, "path")
        ls_res = _opt_pos_int(raw, "line_start", 1)
        le_res = _opt_pos_int(raw, "line_end", 1)
        for r in (repo_res, c_res, p_res, ls_res, le_res):
            if r.is_err:
                return Err(r.unwrap_err())
        return Ok(
            GitBlobLocator(
                role=role,
                repo=repo_res.unwrap(),
                commit_sha=c_res.unwrap(),
                path=p_res.unwrap(),
                git_blob_sha=str(raw["git_blob_sha"]) if raw.get("git_blob_sha") is not None else None,
                line_start=ls_res.unwrap(),
                line_end=le_res.unwrap(),
                symbol=str(raw["symbol"]) if raw.get("symbol") is not None else None,
            )
        )

    if kind == "lean_decl":
        m_res = _req_nonempty_str(raw, "module")
        f_res = _req_nonempty_str(raw, "file")
        if m_res.is_err:
            return Err(m_res.unwrap_err())
        if f_res.is_err:
            return Err(f_res.unwrap_err())
        theorems = raw.get("theorems")
        if not isinstance(theorems, list):
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "lean_decl requires theorems list"))
        sha = raw.get("source_sha256")
        if sha is not None:
            s_res = Sha256Digest.parse(sha, "source_sha256")
            if s_res.is_err:
                return Err(s_res.unwrap_err())
            sha = s_res.unwrap().value
        return Ok(
            LeanDeclLocator(
                role=role,
                module=m_res.unwrap(),
                file=f_res.unwrap(),
                theorems=tuple(str(t) for t in theorems),
                receipt_path=str(raw["receipt_path"]) if raw.get("receipt_path") is not None else None,
                allowed_axioms=tuple(str(a) for a in (raw.get("allowed_axioms") or ())),
                source_sha256=sha,
            )
        )

    if kind == "rust_check":
        cr_res = _req_nonempty_str(raw, "crate")
        tg_res = _req_nonempty_str(raw, "target")
        if cr_res.is_err:
            return Err(cr_res.unwrap_err())
        if tg_res.is_err:
            return Err(tg_res.unwrap_err())
        sha = raw.get("bound_sha256")
        if sha is not None:
            s_res = Sha256Digest.parse(sha, "bound_sha256")
            if s_res.is_err:
                return Err(s_res.unwrap_err())
            sha = s_res.unwrap().value
        return Ok(
            RustCheckLocator(
                role=role,
                crate=cr_res.unwrap(),
                target=tg_res.unwrap(),
                test_name=str(raw["test_name"]) if raw.get("test_name") is not None else None,
                file=str(raw["file"]) if raw.get("file") is not None else None,
                receipt_path=str(raw["receipt_path"]) if raw.get("receipt_path") is not None else None,
                bound_sha256=sha,
            )
        )

    if kind == "vector_store":
        prov_res = _req_nonempty_str(raw, "provider")
        sid_res = _req_nonempty_str(raw, "store_id")
        fid_res = _req_nonempty_str(raw, "file_id")
        for r in (prov_res, sid_res, fid_res):
            if r.is_err:
                return Err(r.unwrap_err())
        sha = raw.get("embedding_text_sha256")
        if sha is not None:
            s_res = Sha256Digest.parse(sha, "embedding_text_sha256")
            if s_res.is_err:
                return Err(s_res.unwrap_err())
            sha = s_res.unwrap().value
        return Ok(
            VectorStoreLocator(
                role=role,
                provider=prov_res.unwrap(),
                store_id=sid_res.unwrap(),
                file_id=fid_res.unwrap(),
                chunk_id=str(raw["chunk_id"]) if raw.get("chunk_id") is not None else None,
                embedding_text_sha256=sha,
            )
        )

    if kind == "postgres_pgvector":
        dsn_res = _req_nonempty_str(raw, "dsn_alias")
        sch_res = _req_nonempty_str(raw, "schema")
        tbl_res = _req_nonempty_str(raw, "table")
        pk_res = _req_nonempty_str(raw, "primary_key")
        for r in (dsn_res, sch_res, tbl_res, pk_res):
            if r.is_err:
                return Err(r.unwrap_err())
        snap_rev = raw.get("snapshot_revision")
        if snap_rev is not None and not (
            (type(snap_rev) is int and snap_rev >= 0) or (isinstance(snap_rev, str) and snap_rev.strip())
        ):
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "postgres_pgvector snapshot_revision must be non-negative int or non-empty string",
                )
            )
        return Ok(
            PostgresPgvectorLocator(
                role=role,
                dsn_alias=dsn_res.unwrap(),
                schema=sch_res.unwrap(),
                table=tbl_res.unwrap(),
                primary_key=pk_res.unwrap(),
                snapshot_revision=snap_rev,
            )
        )

    if kind == "graph_db":
        eng_res = _req_nonempty_str(raw, "engine")
        uri_res = _req_nonempty_str(raw, "node_uri")
        if eng_res.is_err:
            return Err(eng_res.unwrap_err())
        if uri_res.is_err:
            return Err(uri_res.unwrap_err())
        return Ok(
            GraphDbLocator(
                role=role,
                engine=eng_res.unwrap(),
                node_uri=uri_res.unwrap(),
                query=str(raw["query"]) if raw.get("query") is not None else None,
            )
        )

    if kind == "object_storage":
        prov_res = _req_nonempty_str(raw, "provider")
        bkt_res = _req_nonempty_str(raw, "bucket")
        key_res = _req_nonempty_str(raw, "storage_key")
        sha_res = Sha256Digest.parse(raw.get("content_sha256"), "content_sha256")
        bs_res = _opt_pos_int(raw, "byte_size", 0)
        for r in (prov_res, bkt_res, key_res, sha_res, bs_res):
            if r.is_err:
                return Err(r.unwrap_err())
        return Ok(
            ObjectStorageLocator(
                role=role,
                provider=prov_res.unwrap(),
                bucket=bkt_res.unwrap(),
                storage_key=key_res.unwrap(),
                content_sha256=sha_res.unwrap().value,
                byte_size=bs_res.unwrap(),
            )
        )

    if kind == "external_uri":
        sch_res = _req_nonempty_str(raw, "scheme")
        uri_res = _req_nonempty_str(raw, "uri")
        id_res = _req_nonempty_str(raw, "identifier")
        for r in (sch_res, uri_res, id_res):
            if r.is_err:
                return Err(r.unwrap_err())
        scheme = sch_res.unwrap()
        if scheme not in {"zenodo", "arxiv", "doi", "url"}:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid external_uri scheme: {scheme!r}"))
        cached_sha = raw.get("cached_cas_sha256")
        if cached_sha is not None:
            s_res = Sha256Digest.parse(cached_sha, "cached_cas_sha256")
            if s_res.is_err:
                return Err(s_res.unwrap_err())
            cached_sha = s_res.unwrap().value
        return Ok(
            ExternalUriLocator(
                role=role,
                scheme=scheme,
                uri=uri_res.unwrap(),
                identifier=id_res.unwrap(),
                cached_cas_sha256=cached_sha,
                triage_disposition=str(raw["triage_disposition"])
                if raw.get("triage_disposition") is not None
                else None,
            )
        )

    return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Unknown ArtifactLocator kind: {kind!r}"))


@dataclass(frozen=True)
class EdgeTermsDoc:
    """Typed evidence & terms justification document attached to an EdgeTransitionV2."""

    doc_id: str
    title: str
    rule_ids: tuple[str, ...]
    terms_applied: tuple[str, ...]
    rationale: str
    countermodels_and_excluded_scope: tuple[str, ...]
    witness_locators: tuple[ArtifactLocator, ...]
    approval_status: str
    doc_sha256: str
    reviewer_ref: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "doc_id": self.doc_id,
            "title": self.title,
            "rule_ids": list(self.rule_ids),
            "terms_applied": list(self.terms_applied),
            "rationale": self.rationale,
            "countermodels_and_excluded_scope": list(self.countermodels_and_excluded_scope),
            "witness_locators": [w.to_dict() for w in self.witness_locators],
            "approval_status": self.approval_status,
            "doc_sha256": self.doc_sha256,
        }
        if self.reviewer_ref is not None:
            out["reviewer_ref"] = self.reviewer_ref
        return out

    @classmethod
    def from_dict(cls, raw: dict[str, Any]) -> Result["EdgeTermsDoc", Refusal]:
        if not isinstance(raw, dict):
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "EdgeTermsDoc must be an object"))
        doc_id_res = _req_nonempty_str(raw, "doc_id")
        title_res = _req_nonempty_str(raw, "title")
        rat_res = _req_nonempty_str(raw, "rationale")
        sha_res = Sha256Digest.parse(raw.get("doc_sha256"), "doc_sha256")
        status_res = _req_nonempty_str(raw, "approval_status")
        for r in (doc_id_res, title_res, rat_res, sha_res, status_res):
            if r.is_err:
                return Err(r.unwrap_err())
        status = status_res.unwrap()
        if status not in {"APPROVED", "PENDING", "REJECTED", "LEGACY_UNATTESTED"}:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid approval_status: {status!r}"))
        locators: list[ArtifactLocator] = []
        for item in raw.get("witness_locators") or ():
            loc_res = parse_artifact_locator(item)
            if loc_res.is_err:
                return Err(loc_res.unwrap_err())
            locators.append(loc_res.unwrap())
        return Ok(
            cls(
                doc_id=doc_id_res.unwrap(),
                title=title_res.unwrap(),
                rule_ids=tuple(str(x) for x in (raw.get("rule_ids") or ())),
                terms_applied=tuple(str(x) for x in (raw.get("terms_applied") or ())),
                rationale=rat_res.unwrap(),
                countermodels_and_excluded_scope=tuple(
                    str(x) for x in (raw.get("countermodels_and_excluded_scope") or ())
                ),
                witness_locators=tuple(locators),
                approval_status=status,
                doc_sha256=sha_res.unwrap().value,
                reviewer_ref=str(raw["reviewer_ref"]) if raw.get("reviewer_ref") is not None else None,
            )
        )


@dataclass(frozen=True)
class EdgeTransitionV2:
    """First-class bidirectional edge linking DAG 1 <-> edge_terms_docs[] <-> DAG 2."""

    edge_id: str
    from_id: str
    to_id: str
    kind: str
    is_deductive: bool
    terms_applied: tuple[str, ...]
    edge_terms_docs: tuple[Union[EdgeTermsDoc, str], ...]
    gate_status: str
    note: str
    premise_group_ids: tuple[str, ...] = ()
    gate_receipt_sha256: str | None = None
    note_sha256: str | None = None
    schema_version: str = "2.0.0"

    def to_dict(self) -> dict[str, Any]:
        docs_out: list[Any] = [
            d.to_dict() if isinstance(d, EdgeTermsDoc) else d for d in self.edge_terms_docs
        ]
        out: dict[str, Any] = {
            "schema_version": self.schema_version,
            "edge_id": self.edge_id,
            "from_id": self.from_id,
            "to_id": self.to_id,
            "kind": self.kind,
            "is_deductive": self.is_deductive,
            "terms_applied": list(self.terms_applied),
            "edge_terms_docs": docs_out,
            "gate_status": self.gate_status,
            "note": self.note,
        }
        if self.premise_group_ids:
            out["premise_group_ids"] = list(self.premise_group_ids)
        if self.gate_receipt_sha256 is not None:
            out["gate_receipt_sha256"] = self.gate_receipt_sha256
        if self.note_sha256 is not None:
            out["note_sha256"] = self.note_sha256
        return out

    @classmethod
    def from_dict(cls, raw: dict[str, Any]) -> Result["EdgeTransitionV2", Refusal]:
        if not isinstance(raw, dict):
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "EdgeTransitionV2 must be an object"))
        eid_res = _req_nonempty_str(raw, "edge_id")
        from_res = DagNodeId.parse(str(raw.get("from_id", "")))
        to_res = DagNodeId.parse(str(raw.get("to_id", "")))
        kind_res = _req_nonempty_str(raw, "kind")
        status_res = _req_nonempty_str(raw, "gate_status")
        for r in (eid_res, from_res, to_res, kind_res, status_res):
            if r.is_err:
                return Err(r.unwrap_err())
        kind = kind_res.unwrap()
        if kind not in {"derives", "supplies_terms", "extends_to", "discharges", "motivates_bridge"}:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid edge kind: {kind!r}"))
        is_ded = raw.get("is_deductive")
        if type(is_ded) is not bool:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "is_deductive must be boolean"))
        expected_ded = kind != "motivates_bridge"
        if is_ded != expected_ded:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Edge {eid_res.unwrap()} kind={kind!r} requires is_deductive={expected_ded}",
                )
            )
        docs: list[Union[EdgeTermsDoc, str]] = []
        for entry in raw.get("edge_terms_docs") or ():
            if isinstance(entry, str) and entry.strip():
                docs.append(entry.strip())
            elif isinstance(entry, dict):
                d_res = EdgeTermsDoc.from_dict(entry)
                if d_res.is_err:
                    return Err(d_res.unwrap_err())
                docs.append(d_res.unwrap())
            else:
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Invalid edge_terms_docs entry"))
        return Ok(
            cls(
                edge_id=eid_res.unwrap(),
                from_id=from_res.unwrap().value,
                to_id=to_res.unwrap().value,
                kind=kind,
                is_deductive=is_ded,
                terms_applied=tuple(str(t) for t in (raw.get("terms_applied") or ())),
                edge_terms_docs=tuple(docs),
                gate_status=status_res.unwrap(),
                note=str(raw.get("note", "")),
                premise_group_ids=tuple(str(g) for g in (raw.get("premise_group_ids") or ())),
                gate_receipt_sha256=str(raw["gate_receipt_sha256"])
                if raw.get("gate_receipt_sha256") is not None
                else None,
                note_sha256=str(raw["note_sha256"]) if raw.get("note_sha256") is not None else None,
                schema_version=str(raw.get("schema_version", "2.0.0")),
            )
        )


@dataclass(frozen=True)
class GateReceiptRef:
    """Typed summary of a fail-closed Rust dag_v2_gate GateReceipt."""

    schema_version: str
    target_id: str
    target_kind: str
    status: str
    receipt_sha256: str
    evaluated_at_utc: str
    mode: str | None = None
    checks: tuple[dict[str, Any], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "schema_version": self.schema_version,
            "target_id": self.target_id,
            "target_kind": self.target_kind,
            "status": self.status,
            "receipt_sha256": self.receipt_sha256,
            "evaluated_at_utc": self.evaluated_at_utc,
            "checks": [dict(c) for c in self.checks],
        }
        if self.mode is not None:
            out["mode"] = self.mode
        return out


@dataclass(frozen=True)
class SubjectSystemSpec:
    """Registered multi-domain subject taxonomy system from dag/taxonomy/subject_systems.json."""

    system: str
    domain: str
    label: str
    cross_domain_default_edge: str
    url: str | None = None
    code_pattern: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "system": self.system,
            "domain": self.domain,
            "label": self.label,
            "url": self.url,
            "code_pattern": self.code_pattern,
            "cross_domain_default_edge": self.cross_domain_default_edge,
        }

    @classmethod
    def from_dict(cls, raw: dict[str, Any]) -> "SubjectSystemSpec":
        return cls(
            system=str(raw.get("system", "")).strip(),
            domain=str(raw.get("domain", "")).strip(),
            label=str(raw.get("label", "")).strip(),
            url=str(raw["url"]).strip() if raw.get("url") else None,
            code_pattern=str(raw["code_pattern"]).strip() if raw.get("code_pattern") else None,
            cross_domain_default_edge=str(raw.get("cross_domain_default_edge", "motivates_bridge")).strip(),
        )
