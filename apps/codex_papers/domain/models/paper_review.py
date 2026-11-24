"""Immutable paper containers and source-bound adversarial review attestations.

These records declare review scope and custody, not the truth of mathematics or
the authenticity of a reported execution. Publication authorization is separate.
"""

from __future__ import annotations

import hashlib
import json
import re
import types
from dataclasses import asdict, dataclass, fields
from enum import StrEnum
from pathlib import PurePosixPath
from typing import Any, get_args, get_origin, get_type_hints

SCHEMA_VERSION = "omega.paper_adversarial_review.v1"
_SHA256 = re.compile(r"[0-9a-f]{64}\Z")


class EvidenceGrade(StrEnum):
    ATTESTATION = "attestation"
    WRITTEN_ARGUMENT = "written_argument"
    EXACT_COMPUTATION = "exact_computation"
    LEAN_CHECK = "lean_check"
    TEST_EXECUTION = "test_execution"


class EvidenceStatus(StrEnum):
    PASS = "pass"
    FAIL = "fail"
    NOT_VERIFIED = "not_verified"


class Disposition(StrEnum):
    CONCEDE = "concede"
    REBUT = "rebut"


class RecheckVerdict(StrEnum):
    RESOLVED = "resolved"
    UNRESOLVED = "unresolved"
    NOT_VERIFIED = "not_verified"


class _ReviewRecord:
    def __post_init__(self) -> None:
        for item in fields(self):
            _require_immutable(getattr(self, item.name))


def _require_immutable(value: object) -> None:
    if isinstance(value, tuple):
        for item in value:
            _require_immutable(item)
    elif value is not None and not isinstance(value, (str, int, _ReviewRecord)):
        raise TypeError("review records require immutable scalars, tuples and review records")


@dataclass(frozen=True)
class SourceBinding(_ReviewRecord):
    path: str
    sha256: str


@dataclass(frozen=True)
class Paper(_ReviewRecord):
    """A publication or an internal paper; children do not create new deposits.

    PaperSpecification remains the existing publication metadata contract. This
    type adds review composition without changing that contract or its callers.
    """

    paper_id: str
    title: str
    author_ids: tuple[str, ...]
    child_ids: tuple[str, ...]
    source_paths: tuple[str, ...]
    review_scope: str
    unreviewed_scope: tuple[str, ...]


@dataclass(frozen=True)
class Claim(_ReviewRecord):
    claim_id: str
    paper_id: str
    statement: str
    assumptions: tuple[str, ...]
    scope: str
    evidence_grade: EvidenceGrade
    source_paths: tuple[str, ...]
    dependency_ids: tuple[str, ...]


@dataclass(frozen=True)
class Evidence(_ReviewRecord):
    evidence_id: str
    claim_ids: tuple[str, ...]
    grade: EvidenceGrade
    status: EvidenceStatus
    scope: str
    snapshot_sha256: str
    artifacts: tuple[SourceBinding, ...]
    command: tuple[str, ...]
    tool_versions: tuple[str, ...]
    exit_code: int | None


@dataclass(frozen=True)
class Challenge(_ReviewRecord):
    challenge_id: str
    claim_id: str
    attacker_id: str
    snapshot_sha256: str
    statement: str
    blocking: bool
    evidence_ids: tuple[str, ...]


@dataclass(frozen=True)
class Response(_ReviewRecord):
    response_id: str
    challenge_id: str
    responder_id: str
    snapshot_sha256: str
    disposition: Disposition
    rationale: str
    evidence_ids: tuple[str, ...]


@dataclass(frozen=True)
class Recheck(_ReviewRecord):
    recheck_id: str
    response_id: str
    reviewer_id: str
    snapshot_sha256: str
    verdict: RecheckVerdict
    rationale: str
    evidence_ids: tuple[str, ...]


@dataclass(frozen=True)
class Coverage(_ReviewRecord):
    paper_id: str
    reviewer_id: str
    snapshot_sha256: str
    claim_ids: tuple[str, ...]
    scope: str
    evidence_ids: tuple[str, ...]


@dataclass(frozen=True)
class ReviewBundle(_ReviewRecord):
    schema_version: str
    root_paper_ids: tuple[str, ...]
    papers: tuple[Paper, ...]
    sources: tuple[SourceBinding, ...]
    claims: tuple[Claim, ...]
    evidence: tuple[Evidence, ...]
    challenges: tuple[Challenge, ...]
    responses: tuple[Response, ...]
    rechecks: tuple[Recheck, ...]
    coverage: tuple[Coverage, ...]

    @classmethod
    def from_dict(cls, raw: object) -> ReviewBundle:
        bundle = _parse_record(cls, raw)
        validate_bundle(bundle)
        return bundle

    def payload(self) -> dict[str, Any]:
        return asdict(self)

    @property
    def snapshot_sha256(self) -> str:
        """Any bound source, dependency, premise or scope change stales all events."""
        scope = {
            key: value
            for key, value in self.payload().items()
            if key
            in {
                "schema_version",
                "root_paper_ids",
                "papers",
                "sources",
                "claims",
            }
        }
        return digest(scope)


def canonical_json(value: object) -> str:
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    )


def digest(value: object) -> str:
    return hashlib.sha256(canonical_json(value).encode("utf-8")).hexdigest()


def _parse_record(record_type: type, raw: object) -> Any:
    if not isinstance(raw, dict) or set(raw) != {item.name for item in fields(record_type)}:
        raise ValueError(f"{record_type.__name__}: missing or unknown fields")
    hints = get_type_hints(record_type)
    return record_type(**{name: _parse_value(hints[name], value) for name, value in raw.items()})


def _parse_value(kind: Any, value: object) -> Any:
    origin = get_origin(kind)
    if origin is tuple:
        if not isinstance(value, (list, tuple)):
            raise ValueError("expected an array")
        return tuple(_parse_value(get_args(kind)[0], item) for item in value)
    if origin is types.UnionType:
        if value is None and type(None) in get_args(kind):
            return None
        return _parse_value(next(item for item in get_args(kind) if item is not type(None)), value)
    if kind in (str, bool, int):
        return _parse_primitive(kind, value)
    if issubclass(kind, StrEnum):
        if isinstance(value, kind):
            return value
        return kind(_parse_primitive(str, value))
    return _parse_record(kind, value)


def _parse_primitive(kind: type, value: object) -> Any:
    if type(value) is not kind:
        raise ValueError(f"expected {kind.__name__}, got {type(value).__name__}")
    if kind is str and (not value.strip() or value != value.strip()):
        raise ValueError("strings must be nonempty and have no surrounding whitespace")
    return value


def _unique(items: tuple, name: str) -> set:
    result = set(items)
    if len(result) != len(items):
        raise ValueError(f"duplicate {name}")
    return result


def _index(records: tuple, key: str) -> dict:
    values = tuple(getattr(item, key) for item in records)
    _unique(values, key)
    return dict(zip(values, records, strict=True))


def validate_path(path: str) -> None:
    parsed = PurePosixPath(path)
    if (
        parsed.is_absolute()
        or str(parsed) != path
        or any(part in (".", "..") for part in parsed.parts)
    ):
        raise ValueError(f"source path must be canonical and relative: {path}")
    if "\\" in path or ":" in path or not parsed.parts:
        raise ValueError(f"invalid source path: {path}")


def _binding(binding: SourceBinding) -> None:
    validate_path(binding.path)
    if not _SHA256.fullmatch(binding.sha256):
        raise ValueError(f"invalid SHA-256: {binding.path}")


def _acyclic(graph: dict[str, tuple[str, ...]], name: str) -> None:
    remaining = {key: set(values) for key, values in graph.items()}
    if any(not edges <= graph.keys() for edges in remaining.values()):
        raise ValueError(f"unknown reference in {name}")
    while remaining:
        leaves = {key for key, values in remaining.items() if not values}
        if not leaves:
            raise ValueError(f"cycle in {name}")
        remaining = {key: values - leaves for key, values in remaining.items() if key not in leaves}


def _validate_structure(bundle: ReviewBundle, papers: dict, claims: dict) -> None:
    roots = _unique(bundle.root_paper_ids, "root paper")
    if not roots or not roots <= papers.keys():
        raise ValueError("nonempty known root papers required")
    _acyclic({key: item.child_ids for key, item in papers.items()}, "paper containment")
    _acyclic({key: item.dependency_ids for key, item in claims.items()}, "claim dependencies")
    children = tuple(child for paper in bundle.papers for child in paper.child_ids)
    children_set = _unique(children, "paper parent")
    if children_set & roots or children_set | roots != papers.keys():
        raise ValueError("every paper must be a root or have exactly one parent")
    sources = _index(bundle.sources, "path")
    for source in bundle.sources:
        _binding(source)
    for item in (*bundle.papers, *bundle.claims):
        if not item.source_paths or not _unique(item.source_paths, "source path") <= sources.keys():
            raise ValueError("paper and claim sources must be nonempty and declared")
    _validate_owners(bundle, papers)


def _validate_owners(bundle: ReviewBundle, papers: dict) -> None:
    for paper in bundle.papers:
        if not paper.author_ids:
            raise ValueError("paper authors must be explicit")
        _unique(paper.author_ids, "author")
        if not paper.child_ids and not any(
            claim.paper_id == paper.paper_id for claim in bundle.claims
        ):
            raise ValueError("leaf paper must declare at least one review claim")
    for claim in bundle.claims:
        if claim.paper_id not in papers:
            raise ValueError("claim owner does not exist")
        _unique(claim.dependency_ids, "claim dependency")


def _validate_evidence(bundle: ReviewBundle) -> dict:
    evidence = _index(bundle.evidence, "evidence_id")
    execution = {
        EvidenceGrade.EXACT_COMPUTATION,
        EvidenceGrade.LEAN_CHECK,
        EvidenceGrade.TEST_EXECUTION,
    }
    for item in bundle.evidence:
        if not item.artifacts:
            raise ValueError("evidence must retain at least one artifact")
        _unique(tuple(artifact.path for artifact in item.artifacts), "evidence artifact")
        for artifact in item.artifacts:
            _binding(artifact)
        if item.grade in execution and item.status is EvidenceStatus.PASS:
            if not item.command or not item.tool_versions or item.exit_code != 0:
                raise ValueError(
                    "passing execution evidence requires command, versions and zero exit"
                )
    return evidence


def _validate_events(bundle: ReviewBundle, papers: dict, claims: dict, evidence: dict) -> None:
    challenges = _index(bundle.challenges, "challenge_id")
    responses = _index(bundle.responses, "response_id")
    _index(bundle.rechecks, "recheck_id")
    for item in bundle.evidence:
        if not _unique(item.claim_ids, "evidence claim") <= claims.keys():
            raise ValueError("evidence names an unknown claim")
    for challenge in bundle.challenges:
        if challenge.claim_id not in claims:
            raise ValueError("challenge claim does not exist")
    for response in bundle.responses:
        if response.challenge_id not in challenges:
            raise ValueError("response challenge does not exist")
    for recheck in bundle.rechecks:
        if recheck.response_id not in responses:
            raise ValueError("recheck response does not exist")
    _validate_coverage(bundle, papers, claims)
    _validate_event_bindings(bundle, evidence)


def _validate_coverage(bundle: ReviewBundle, papers: dict, claims: dict) -> None:
    for coverage in bundle.coverage:
        if coverage.paper_id not in papers:
            raise ValueError("coverage paper does not exist")
        expected = {key for key, claim in claims.items() if claim.paper_id == coverage.paper_id}
        if not _unique(coverage.claim_ids, "coverage claim") <= expected:
            raise ValueError("coverage includes unknown or differently owned claims")


def _validate_event_bindings(bundle: ReviewBundle, evidence: dict) -> None:
    for event in (
        *bundle.evidence,
        *bundle.challenges,
        *bundle.responses,
        *bundle.rechecks,
        *bundle.coverage,
    ):
        if not _SHA256.fullmatch(event.snapshot_sha256):
            raise ValueError("event snapshot must be a SHA-256")
        ids = getattr(event, "evidence_ids", ())
        if not _unique(ids, "evidence reference") <= evidence.keys():
            raise ValueError("unknown evidence reference")


def validate_bundle(bundle: ReviewBundle) -> None:
    """Validate strict input types even for callers constructing dataclasses directly."""
    _parse_record(ReviewBundle, bundle.payload())
    if bundle.schema_version != SCHEMA_VERSION:
        raise ValueError("unsupported review schema")
    papers = _index(bundle.papers, "paper_id")
    claims = _index(bundle.claims, "claim_id")
    _validate_structure(bundle, papers, claims)
    _validate_events(bundle, papers, claims, _validate_evidence(bundle))
