"""Hash-bound review of historical outputs, not an execution certificate.

AuthorityEffect: None. The snapshot associates files that coexisted in Git;
it does not establish that a particular program produced their contents.
"""

from __future__ import annotations

import hashlib
import json
import tarfile
from pathlib import Path
from typing import Any

REVIEW_PATH = "evidence/pr204_review_assessments.json"
BINDINGS_PATH = "evidence/reviewed_replay_bindings.json"
ORIGINAL_COMMIT = "7086b91d3e24322252e9842b5468eb361cabed84"
INCOMING_COMMIT = "098348df03830192c91e6c88a0ccc98448e642c9"
ARCHIVE_ENTRY_PREFIX = "coda_all_universe/1_the_tower/riemann_hypothesis/"
EXPECTED_REVIEW_STEPS = frozenset({
    "CP-04a", "CP-08", "CP-02", "CP-03", "CP-04b", "CP-04c", "CP-06",
    "CP-09", "RH-CERT-LADDER", "RH-LEAN-ELEMENTARY", "RH-TERMINAL-VERDICT",
})
EXPECTED_REVIEWED_OUTPUTS = frozenset(
    "evidence/reviewed/" + stem + "_result.json" for stem in (
        "exp_c042_hs_continuity_constants", "exp_c044_yoshida_threshold",
        "exp_c045_m4_enclosure", "exp_c046_path_a_arith",
        "exp_c047_g_side_topology", "exp_c048_hs_density",
        "exp_c049_boas_kac_bridge", "exp_c050_infimum_extremal",
        "exp_c051_cert_ladder", "exp_c052_bridge_statement",
        "exp_c053_terminal_verdict",
    )
)


class ReviewAssessmentError(ValueError):
    """A missing, changed, or malformed assessment fails closed."""


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ReviewAssessmentError(f"DUPLICATE_REVIEW_KEY: {key}")
        result[key] = value
    return result


def _read_mapping(root: Path, relative: str) -> dict[str, Any]:
    try:
        value = json.loads((root / relative).read_text(encoding="utf-8"), object_pairs_hook=_unique_object)
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise ReviewAssessmentError(f"REVIEW_UNAVAILABLE: {relative}: {exc}") from exc
    if not isinstance(value, dict):
        raise ReviewAssessmentError(f"REVIEW_SCHEMA: expected mapping: {relative}")
    return value


def _verify_population(root: Path, bindings: Any, actual: set[str], label: str, *, normalize_lf: bool) -> None:
    if not isinstance(bindings, dict) or not bindings or not actual:
        raise ReviewAssessmentError(f"REVIEW_{label}_CENSUS: empty or malformed population")
    if set(bindings) != actual:
        raise ReviewAssessmentError(
            f"REVIEW_{label}_CENSUS: missing={sorted(actual - set(bindings))}; unexpected={sorted(set(bindings) - actual)}"
        )
    for relative, expected in bindings.items():
        path = (root / relative).resolve()
        if not path.is_relative_to(root.resolve()):
            raise ReviewAssessmentError(f"REVIEW_PATH_ESCAPE: {relative}")
        if not isinstance(expected, str) or len(expected) != 64 or any(c not in "0123456789abcdef" for c in expected):
            raise ReviewAssessmentError(f"REVIEW_DIGEST: {relative}")
        try:
            payload = path.read_bytes()
            if normalize_lf:
                payload.decode("utf-8")  # The declared normalization is UTF8/LF, not arbitrary text.
                payload = payload.replace(b"\r\n", b"\n")
        except (OSError, UnicodeError) as exc:
            raise ReviewAssessmentError(f"REVIEW_BINDING_UNAVAILABLE: {relative}: {exc}") from exc
        if hashlib.sha256(payload).hexdigest() != expected:
            raise ReviewAssessmentError(f"REVIEW_{label}_CHANGED: {relative}")


def validate_current_bindings(root: Path) -> None:
    """Bind current source, proof, and corrected output bytes; infer no execution or truth."""
    data = _read_mapping(root, BINDINGS_PATH)
    if (type(data.get("schema_version")) is not int or data["schema_version"] != 1
            or data.get("evidence_class") != "FILE_BINDINGS_NOT_EXECUTION_RECEIPT"
            or data.get("source_hash_mode") != "UTF8_LF_NORMALIZED"
            or data.get("output_hash_mode") != "RAW_BYTES"):
        raise ReviewAssessmentError("REVIEW_CURRENT_BINDINGS_SCHEMA: unsupported schema or hash semantics")
    sources = {p.relative_to(root).as_posix()
               for folder in ("experiments", "src", "omega_integrity")
               for p in (root / folder).rglob("*.py") if p.is_file()}
    sources |= {"rh_execute.py", "rh_program.py"}
    proofs = {p.relative_to(root).as_posix() for p in (root / "proof").rglob("*.md") if p.is_file()}
    outputs = {p.relative_to(root).as_posix() for p in (root / "evidence/reviewed").glob("exp_*_result.json") if p.is_file()}
    if outputs != EXPECTED_REVIEWED_OUTPUTS:
        raise ReviewAssessmentError(
            f"REVIEW_REQUIRED_OUTPUTS: missing={sorted(EXPECTED_REVIEWED_OUTPUTS - outputs)}; unexpected={sorted(outputs - EXPECTED_REVIEWED_OUTPUTS)}"
        )
    _verify_population(root, data.get("source_sha256_lf"), sources, "SOURCE", normalize_lf=True)
    _verify_population(root, data.get("proof_sha256_lf"), proofs, "PROOF", normalize_lf=True)
    _verify_population(root, data.get("output_sha256"), outputs, "OUTPUT", normalize_lf=False)


def _verify_archive_contents(archive: tarfile.TarFile, bindings: dict[str, str], prefix: str) -> None:
    """Read original entry bytes without extracting any archive member."""
    members = archive.getmembers()
    names = [member.name.rstrip("/") for member in members]
    if len(names) != len(set(names)):
        duplicate = next(name for i, name in enumerate(names) if name in names[:i])
        raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_DUPLICATE_ENTRY: {duplicate}")
    expected = {prefix + relative: digest for relative, digest in bindings.items()}
    allowed_directories = {str(parent).replace("\\", "/")
                           for name in expected for parent in Path(name).parents if str(parent) != "."}
    files = {}
    for member in members:
        if member.isdir() and member.name.rstrip("/") in allowed_directories:
            continue
        if not member.isfile():
            raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_MEMBER_TYPE: {member.name}")
        files[member.name] = member
    if set(files) != set(expected):
        raise ReviewAssessmentError(
            f"HISTORICAL_ARCHIVE_CENSUS: missing={sorted(set(expected)-set(files))}; unexpected={sorted(set(files)-set(expected))}"
        )
    for name, digest in expected.items():
        if not isinstance(digest, str) or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise ReviewAssessmentError(f"REVIEW_DIGEST: {name}")
        stream = archive.extractfile(files[name])
        if stream is None:
            raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_UNREADABLE_ENTRY: {name}")
        with stream:
            actual_digest = hashlib.sha256(stream.read()).hexdigest()
        if actual_digest != digest:
            raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_ENTRY_CHANGED: {name}")


def _verify_historical_archive(root: Path, metadata: Any, bindings: dict[str, str]) -> None:
    if (not isinstance(metadata, dict) or metadata.get("entry_prefix") != ARCHIVE_ENTRY_PREFIX
            or not isinstance(metadata.get("path"), str)):
        raise ReviewAssessmentError("HISTORICAL_ARCHIVE_SCHEMA: explicit path and original repository prefix required")
    path = (root / metadata["path"]).resolve()
    if not path.is_relative_to((root / "evidence/historical").resolve()):
        raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_PATH_ESCAPE: {metadata['path']}")
    try:
        with path.open("rb") as archive_file:
            digest = hashlib.file_digest(archive_file, "sha256").hexdigest()
            if digest != metadata.get("sha256"):
                raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_CHANGED: {metadata['path']}")
            archive_file.seek(0)
            with tarfile.open(fileobj=archive_file, mode="r:") as archive:
                _verify_archive_contents(archive, bindings, metadata["entry_prefix"])
    except (OSError, tarfile.TarError) as exc:
        raise ReviewAssessmentError(f"HISTORICAL_ARCHIVE_UNAVAILABLE: {metadata['path']}: {exc}") from exc


def load_review(root: Path) -> dict[str, Any]:
    data = _read_mapping(root, REVIEW_PATH)
    if type(data.get("schema_version")) is not int or data["schema_version"] != 1:
        raise ReviewAssessmentError("REVIEW_SCHEMA: expected schema_version 1 mapping")
    if data.get("evidence_class") != "REVIEW_ASSESSMENT_NOT_EXECUTION_RECEIPT":
        raise ReviewAssessmentError("REVIEW_EVIDENCE_CLASS: review is not execution evidence")
    if data.get("reviewed_commit") != ORIGINAL_COMMIT:
        raise ReviewAssessmentError("REVIEW_ORIGINAL_SNAPSHOT: expected the exact original review commit")
    if not isinstance(data.get("steps"), dict) or not data["steps"]:
        raise ReviewAssessmentError("REVIEW_STEPS: expected nonempty mapping")
    if set(data["steps"]) != EXPECTED_REVIEW_STEPS:
        raise ReviewAssessmentError(
            f"REVIEW_STEP_CENSUS: missing={sorted(EXPECTED_REVIEW_STEPS - set(data['steps']))}; unexpected={sorted(set(data['steps']) - EXPECTED_REVIEW_STEPS)}"
        )
    for step_id, row in data["steps"].items():
        if (not isinstance(row, dict) or not isinstance(row.get("status"), str)
                or row["status"] not in {"SUPPORTED_AT_DECLARED_SCOPE", "INCOMPLETE", "REFUTED"}
                or not isinstance(row.get("reason"), str) or not row["reason"].strip()):
            raise ReviewAssessmentError(f"REVIEW_STEP_SCHEMA: {step_id}")
    bindings = data.get("historical_receipts")
    if not isinstance(bindings, dict) or not bindings:
        raise ReviewAssessmentError("REVIEW_BINDINGS: expected nonempty mapping")
    actual = {p.relative_to(root).as_posix() for p in (root / "experiments").glob("exp_*_result.json") if p.is_file()}
    if set(bindings) != actual:
        raise ReviewAssessmentError(
            f"REVIEW_RECEIPT_CENSUS: missing={sorted(actual - set(bindings))}; "
            f"unexpected={sorted(set(bindings) - actual)}"
        )
    _verify_historical_archive(root, data.get("historical_archive"), bindings)
    snapshot = data.get("current_snapshot")
    if not isinstance(snapshot, dict) or snapshot.get("commit") != INCOMING_COMMIT:
        raise ReviewAssessmentError("REVIEW_INCOMING_SNAPSHOT: expected the exact incoming commit")
    _verify_population(root, snapshot.get("receipts"), actual, "CURRENT_RECEIPT", normalize_lf=False)
    validate_current_bindings(root)
    return data


def check_review_step(root: Path, step_id: str) -> tuple[bool, str]:
    review = load_review(root)
    row = review["steps"].get(step_id)
    if not isinstance(row, dict):
        raise ReviewAssessmentError(f"REVIEW_STEP_MISSING: {step_id}")
    status, reason = row.get("status"), row.get("reason")
    if status not in {"SUPPORTED_AT_DECLARED_SCOPE", "INCOMPLETE", "REFUTED"} or not isinstance(reason, str) or not reason:
        raise ReviewAssessmentError(f"REVIEW_STEP_SCHEMA: {step_id}")
    return status == "SUPPORTED_AT_DECLARED_SCOPE", f"{step_id}: {status}: {reason}"
