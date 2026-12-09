"""Historical source custody for the challenge harness lints."""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
from collections.abc import Mapping
from pathlib import Path, PurePosixPath
from types import MappingProxyType

# The pilot corpus left this checkout in #1572. Its former local registrations
# are archived in receipts/relocated_pilot_lint_registrations_20261110.json
# (relative to omega_engine_operations) and retired_pilot_dispositions.json
# beside this module. Neither inventory is loaded as active exemptions.
# There are currently no admitted local artifacts. Keep the custody verifier
# strict for any future explicitly registered artifacts: absence is an error,
# and neither an external corpus nor restored local copies inherit exemptions.
# The snapshot layout remains available to the verifier and synthetic fixtures.
EVALUATOR_ROOT = Path(__file__).resolve().parents[3]
HISTORICAL_SNAPSHOT_PARENT = (
    "omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live"
)
HISTORICAL_REPLAY_CONFIGS: Mapping[str, str] = MappingProxyType({})

# No relocated manifest tree remains a locally verified exemption.
HISTORICAL_MANIFEST_TREES: tuple[tuple[str, str, str, str], ...] = ()

# Complete filename -> {sha256, git_blob} maps independently reconstructed from
# original Git commit 0ec97e36e9eccb13c0efd7a4c2988702d49700aa, old Paper011's
# corresponding final_v3/final_v4 adapted_sources trees. Map bytes use sorted
# compact JSON. These fixed pins confer byte custody ONLY, not replay success;
# v3 remains CURRENT_CANONICAL_FLOAT_REFUSAL with custody_closed=false. No v4
# execution receipt is borrowed to turn v3 green.
HISTORICAL_ADAPTATION_INVENTORIES: Mapping[str, tuple[int, str]] = MappingProxyType({})

# Exact pre-relocation paths recorded by the two reviewed manifests. No basename
# fallback or generic retired-folder bypass; current dispatch owners stay live.
RETIRED_RUNNER_PREFIXES = MappingProxyType({
    "omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/manifest.json": (
        "anomalon/omega_engine/pfp/tests/pilot_0000001/misc/retired_mode_trials_runner_v1",
        "omega_engine_education/pilots/mode_trials",
    ),
    "omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/manifest.json": (
        "omega_engine_education/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1",
        "omega_engine_education/pilots/dossier_trials",
    ),
})

# Pre-relocation historical composite extras (empty when retired folders deleted).
HISTORICAL_COMPOSITE_EXTRAS: Mapping[str, tuple[str, ...]] = MappingProxyType({})

class HistoricalCustodyError(ValueError):
    """A registered historical artifact cannot receive a byte-custody disposition."""


def _plain_stat(path: Path) -> os.stat_result:
    metadata = path.lstat()
    if stat.S_ISLNK(metadata.st_mode) or (
        getattr(metadata, "st_file_attributes", 0) & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 1024)
    ):
        raise HistoricalCustodyError(f"reparse or symlink path: {path}")
    return metadata


def _plain_directory_ancestry(path: Path) -> None:
    for directory in (*reversed(path.parents), path):
        if not stat.S_ISDIR(_plain_stat(directory).st_mode):
            raise HistoricalCustodyError(f"not a plain directory: {directory}")


def _historical_relative(value: str) -> PurePosixPath:
    if type(value) is not str or not value or "\\" in value or ":" in value:
        raise HistoricalCustodyError("non-canonical historical source path")
    parts = value.split("/")
    reserved = re.compile(r"(?i:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?\Z")
    if any(
        not part or part in {".", ".."} or part.endswith((".", " "))
        or any(ord(char) < 32 for char in part) or reserved.fullmatch(part)
        for part in parts
    ):
        raise HistoricalCustodyError("non-canonical historical source path")
    return PurePosixPath(value)


def _unique_historical_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise HistoricalCustodyError("duplicate historical manifest key")
        result[key] = value
    return result


def _snapshot_files(snapshot: Path) -> dict[str, Path]:
    if not stat.S_ISDIR(_plain_stat(snapshot).st_mode):
        raise HistoricalCustodyError(f"missing snapshot directory: {snapshot}")
    found: dict[str, Path] = {}
    names: set[str] = set()
    pending = [snapshot]
    while pending:
        folder = pending.pop()
        with os.scandir(folder) as entries:
            for entry in entries:
                path = Path(entry.path)
                relative = path.relative_to(snapshot).as_posix()
                _historical_relative(relative)
                if relative.casefold() in names:
                    raise HistoricalCustodyError("case-colliding snapshot paths")
                names.add(relative.casefold())
                metadata = _plain_stat(path)
                if stat.S_ISDIR(metadata.st_mode):
                    pending.append(path)
                elif stat.S_ISREG(metadata.st_mode):
                    found[relative] = path
                else:
                    raise HistoricalCustodyError(f"not a plain source file: {path}")
    return found


def historical_source_paths(repo_argument: Path) -> frozenset[str]:
    """Validate every admitted artifact; external scans get no exemptions.

    The normal CLI scans its own evaluator checkout. External fixture or research
    scans keep all findings active. A deleted registered artifact at the normal
    checkout is an integrity failure, even when no selected lint matches it.
    """
    if repo_argument.resolve() != EVALUATOR_ROOT:
        return frozenset()
    if ".." in repo_argument.parts:
        raise HistoricalCustodyError("parent traversal cannot receive historical disposition")
    lexical_root = repo_argument if repo_argument.is_absolute() else Path.cwd() / repo_argument
    verified: set[str] = set()
    try:
        _plain_directory_ancestry(lexical_root)
        for name, pinned_config in HISTORICAL_REPLAY_CONFIGS.items():
            if not re.fullmatch(r"[a-z0-9_]+", name) or not re.fullmatch(r"[0-9a-f]{64}", pinned_config):
                raise HistoricalCustodyError("malformed protected historical registry")
            artifact = lexical_root / HISTORICAL_SNAPSHOT_PARENT / name
            _plain_directory_ancestry(artifact)
            config_path = artifact / "config.json"
            if not stat.S_ISREG(_plain_stat(config_path).st_mode):
                raise HistoricalCustodyError(f"not a regular historical config: {name}")
            config_bytes = config_path.read_bytes()
            if hashlib.sha256(config_bytes).hexdigest() != pinned_config:
                raise HistoricalCustodyError(f"historical config digest mismatch: {name}")
            config = json.loads(config_bytes, object_pairs_hook=_unique_historical_object)
            sources = config.get("sources") if isinstance(config, dict) else None
            if not isinstance(sources, dict) or not sources:
                raise HistoricalCustodyError(f"missing source manifest: {name}")
            folded: set[str] = set()
            for source, digest in sources.items():
                _historical_relative(source)
                if source.casefold() in folded or type(digest) is not str or not re.fullmatch(r"[0-9a-f]{64}", digest):
                    raise HistoricalCustodyError(f"invalid or case-colliding source manifest: {name}")
                folded.add(source.casefold())
            actual = _snapshot_files(artifact / "source_snapshot")
            if actual.keys() != sources.keys():
                raise HistoricalCustodyError(f"historical snapshot inventory mismatch: {name}")
            for source, path in actual.items():
                if hashlib.sha256(path.read_bytes()).hexdigest() != sources[source]:
                    raise HistoricalCustodyError(f"historical source digest mismatch: {name}/{source}")
                verified.add(path.relative_to(lexical_root).as_posix())
        for descriptor in HISTORICAL_MANIFEST_TREES:
            if type(descriptor) is not tuple or len(descriptor) != 4:
                raise HistoricalCustodyError("malformed protected historical tree descriptor")
            verified.update(_historical_manifest_tree(lexical_root, *descriptor))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise HistoricalCustodyError(f"historical artifact unavailable or malformed: {error}") from error
    return frozenset(verified)


def _historical_manifest_tree(root: Path, manifest_relative: str, pin: str,
                              subtree: str, layout: str) -> set[str]:
    """Verify an exact reviewed subtree; never admit executable evidence roots."""
    _historical_relative(manifest_relative)
    _historical_relative(subtree)
    if type(pin) is not str or not re.fullmatch(r"[0-9a-f]{64}", pin):
        raise HistoricalCustodyError("malformed protected historical manifest pin")
    if type(layout) is not str:
        raise HistoricalCustodyError("unsupported protected historical layout")
    manifest_path = root / manifest_relative
    _plain_directory_ancestry(manifest_path.parent)
    if not stat.S_ISREG(_plain_stat(manifest_path).st_mode):
        raise HistoricalCustodyError("not a regular historical manifest")
    raw = manifest_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != pin:
        raise HistoricalCustodyError(f"historical manifest digest mismatch: {manifest_relative}")
    manifest = json.loads(raw, object_pairs_hook=_unique_historical_object)
    if not isinstance(manifest, dict):
        raise HistoricalCustodyError("historical manifest must be an object")
    if layout == "publication_outputs":
        return _historical_publication_outputs(root, manifest_path, manifest, subtree)
    if layout == "retired_runner_sources":
        return _historical_retired_sources(root, manifest_path, manifest, subtree)
    if layout == "original_git_adaptations":
        return _historical_original_adaptations(root, manifest_path, subtree)
    git_oids = {}
    entries = manifest.get("files")
    if layout in {"captured_sources", "history_recovered_sources"}:
        entries, git_oids = _recorded_source_entries(manifest, subtree, layout)
        layout = "sized"
    if layout in {"retained", "retained_composite"}:
        rows = manifest.get("retained_evidence")
        if not isinstance(rows, list) or not rows:
            raise HistoricalCustodyError("missing retained evidence inventory")
        entries = {}
        for row in rows:
            if not isinstance(row, dict) or type(row.get("stored")) is not str:
                raise HistoricalCustodyError("malformed retained evidence record")
            key = row["stored"]
            if key in entries:
                raise HistoricalCustodyError("duplicate retained evidence destination")
            if layout == "retained_composite":
                size = row.get("byte_length")
                if "bytes" in row and (type(row["bytes"]) is not int or row["bytes"] != size):
                    raise HistoricalCustodyError("inconsistent composite source byte lengths")
                row = dict(row, bytes=size)
            entries[key] = row
        if layout == "retained_composite":
            extra_key, extra_record = _historical_composite_extra(root, manifest_relative, subtree)
            if extra_key in entries:
                raise HistoricalCustodyError("composite source duplicates retained destination")
            entries[extra_key] = extra_record
    elif layout not in {"digests", "sized"}:
        raise HistoricalCustodyError("unsupported protected historical layout")
    if not isinstance(entries, dict) or not entries:
        raise HistoricalCustodyError("missing historical manifest inventory")
    sources, folded = {}, set()
    for key, record in entries.items():
        _historical_relative(key)
        if key.casefold() in folded:
            raise HistoricalCustodyError("case-colliding historical manifest paths")
        folded.add(key.casefold())
        digest = record if layout == "digests" else record.get("sha256") if isinstance(record, dict) else None
        if type(digest) is not str or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise HistoricalCustodyError("invalid historical source digest")
        size = None
        if layout != "digests":
            size = record.get("bytes")
            if type(size) is not int or size < 0:
                raise HistoricalCustodyError("invalid historical source byte length")
            if "byte_length" in record and (type(record["byte_length"]) is not int or record["byte_length"] != size):
                raise HistoricalCustodyError("inconsistent historical source byte lengths")
        # Digest-only migration keys are relative to frozen_sources; the other
        # manifests describe the whole evidence folder. Admit only the subtree.
        prefix = subtree + "/"
        if layout == "digests":
            sources[key] = (digest, size)
        elif key.startswith(prefix):
            sources[key[len(prefix):]] = (digest, size)
    if not sources:
        raise HistoricalCustodyError("empty reviewed historical subtree")
    snapshot = manifest_path.parent / subtree
    _plain_directory_ancestry(snapshot)
    actual = _snapshot_files(snapshot)
    if actual.keys() != sources.keys():
        raise HistoricalCustodyError(f"historical subtree inventory mismatch: {manifest_relative}")
    verified = set()
    for key, path in actual.items():
        content = path.read_bytes()
        digest, size = sources[key]
        if hashlib.sha256(content).hexdigest() != digest or (size is not None and len(content) != size):
            raise HistoricalCustodyError(f"historical source digest or size mismatch: {path.relative_to(root)}")
        if key in git_oids and hashlib.sha1(
            b"blob " + str(len(content)).encode() + b"\0" + content, usedforsecurity=False
        ).hexdigest() != git_oids[key]:
            raise HistoricalCustodyError(f"historical Git object mismatch: {path.relative_to(root)}")
        verified.add(path.relative_to(root).as_posix())
    return verified


def _historical_original_adaptations(root: Path, manifest_path: Path, subtree: str) -> set[str]:
    """Verify a complete original-Git inventory, never wrapper/receipt verdicts."""
    binding = HISTORICAL_ADAPTATION_INVENTORIES.get(manifest_path.relative_to(root).as_posix())
    if (subtree != "adapted_sources" or type(binding) is not tuple or len(binding) != 2
            or type(binding[0]) is not int or binding[0] <= 0
            or type(binding[1]) is not str or not re.fullmatch(r"[0-9a-f]{64}", binding[1])):
        raise HistoricalCustodyError("invalid protected original adaptation inventory")
    snapshot = manifest_path.parent / subtree
    _plain_directory_ancestry(snapshot)
    actual = _snapshot_files(snapshot)
    if len(actual) != binding[0]:
        raise HistoricalCustodyError("original adaptation inventory count mismatch")
    inventory = {}
    for relative, path in actual.items():
        raw = path.read_bytes()
        inventory[relative] = {
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw,
                                     usedforsecurity=False).hexdigest(),
        }
    encoded = json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode("utf-8")
    if hashlib.sha256(encoded).hexdigest() != binding[1]:
        raise HistoricalCustodyError("original adaptation inventory digest mismatch")
    return {path.relative_to(root).as_posix() for path in actual.values()}


def _historical_retired_sources(root: Path, manifest_path: Path, manifest: dict,
                               legacy: str) -> set[str]:
    """Verify complete exact retired sources, excluding only their pinned manifest."""
    binding = RETIRED_RUNNER_PREFIXES.get(manifest_path.relative_to(root).as_posix())
    if (type(binding) is not tuple or len(binding) != 2 or binding[0] != legacy
            or manifest.keys() != {"schema", "authority_effect", "status", "files"}
            or manifest["schema"] != "pfp.retired-runner-source-custody.v1"
            or manifest["authority_effect"] != "None"
            or manifest["status"] != "retained_exact_bytes_before_relocation"):
        raise HistoricalCustodyError("invalid retired runner identity or relocation binding")
    _historical_relative(binding[1])
    rows = manifest["files"]
    if not isinstance(rows, list) or not rows:
        raise HistoricalCustodyError("missing retired source inventory")
    sources, folded = {}, set()
    prefix = legacy + "/"
    for row in rows:
        if not isinstance(row, dict) or row.keys() != {"original_path", "preserved_path", "sha256"}:
            raise HistoricalCustodyError("malformed retired source record")
        stored, original, digest = row["preserved_path"], row["original_path"], row["sha256"]
        _historical_relative(stored)
        _historical_relative(original)
        if not stored.startswith(prefix):
            raise HistoricalCustodyError("retired source legacy prefix mismatch")
        relative = stored[len(prefix):]
        _historical_relative(relative)
        if (relative == manifest_path.name or relative.casefold() in folded
                or original != binding[1] + "/" + relative
                or type(digest) is not str or not re.fullmatch(r"[0-9a-f]{64}", digest)):
            raise HistoricalCustodyError("invalid retired source path, identity or digest")
        folded.add(relative.casefold())
        sources[relative] = digest
    actual = _snapshot_files(manifest_path.parent)
    if actual.pop(manifest_path.name, None) != manifest_path:
        raise HistoricalCustodyError("retired source manifest disappeared during inventory scan")
    if actual.keys() != sources.keys():
        raise HistoricalCustodyError("retired source inventory mismatch")
    verified = set()
    for relative, path in actual.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != sources[relative]:
            raise HistoricalCustodyError(f"retired source digest mismatch: {path.relative_to(root)}")
        verified.add(path.relative_to(root).as_posix())
    return verified


def _recorded_source_entries(manifest: dict, subtree: str, layout: str) -> tuple[dict, dict]:
    """Translate only the two reviewed record schemas; no artifact execution claim."""
    commit = manifest.get("source_commit")
    if type(commit) is not str or not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise HistoricalCustodyError("invalid recorded source commit")
    history = layout == "history_recovered_sources"
    if history:
        if (subtree != "recovered_sources" or manifest.get("schema") != "paper011.historical_recovery.v1"
                or type(manifest.get("source_tree")) is not str
                or not re.fullmatch(r"[0-9a-f]{40}", manifest["source_tree"])):
            raise HistoricalCustodyError("invalid historical recovery identity")
        rows = manifest.get("entries")
        fields = {"sha256", "byte_count", "git_blob", "source_commit", "source_relative_path",
                  "recovered_relative_path", "custody"}
    else:
        if subtree != "source_files" or type(manifest.get("source_rechecked_before_execution")) is not bool:
            raise HistoricalCustodyError("invalid captured source identity")
        rows = manifest.get("files")
        fields = {"path", "sha256", "size", "git_blob_oid"}
    if not isinstance(rows, list) or not rows:
        raise HistoricalCustodyError("missing recorded source inventory")
    entries, git_oids, folded = {}, {}, set()
    total = 0
    for row in rows:
        if not isinstance(row, dict) or row.keys() != fields:
            raise HistoricalCustodyError("malformed recorded source fields")
        if history:
            prefix = "docs/history_recovery/recovered_sources/"
            stored = row["recovered_relative_path"]
            _historical_relative(stored)
            if not stored.startswith(prefix):
                raise HistoricalCustodyError("historical recovered source prefix mismatch")
            relative = stored[len(prefix):]
            if (row["source_commit"] != commit
                    or row["source_relative_path"] != "omega_engine_projects/mssn_sn_symgam/challenges/k_genesis_19l57g1/" + relative
                    or row["custody"] != "RECOVERED_HISTORICAL_GIT_BLOB_SEPARATE_FROM_CURRENT_SNAPSHOT"):
                raise HistoricalCustodyError("historical source path or custody mismatch")
        else:
            relative = row["path"]
        _historical_relative(relative)
        size = row["byte_count" if history else "size"]
        oid = row["git_blob" if history else "git_blob_oid"]
        digest = row["sha256"]
        if (relative.casefold() in folded or type(size) is not int or size < 0
                or type(oid) is not str or not re.fullmatch(r"[0-9a-f]{40}", oid)
                or type(digest) is not str or not re.fullmatch(r"[0-9a-f]{64}", digest)):
            raise HistoricalCustodyError("invalid or case-colliding recorded source binding")
        folded.add(relative.casefold())
        entries[subtree + "/" + relative] = {"sha256": digest, "bytes": size}
        git_oids[relative] = oid
        total += size
    if history and (type(manifest.get("file_count")) is not int or manifest["file_count"] != len(rows)
                    or type(manifest.get("total_bytes")) is not int or manifest["total_bytes"] != total):
        raise HistoricalCustodyError("historical source count or byte total mismatch")
    return entries, git_oids


def _historical_publication_outputs(root: Path, manifest_path: Path, manifest: dict,
                                    subtree: str) -> set[str]:
    """Only exact listed outputs are frozen; live inputs and unlisted files are not."""
    if (manifest.get("schema") != "pfp.publication-collection.v1"
            or manifest.get("status") != "author-review; not deposited"):
        raise HistoricalCustodyError("not a retained author-review publication collection")
    outputs, inputs = manifest.get("outputs"), manifest.get("inputs")
    if not isinstance(outputs, dict) or not outputs or not isinstance(inputs, dict):
        raise HistoricalCustodyError("missing publication output or input inventory")
    # The collection's keys are relative to the paper root, not its own folder.
    # Match the entire protected prefix against physical ancestors; no fallback.
    base = manifest_path.parent
    for part in reversed(PurePosixPath(subtree).parts):
        if base.name != part:
            raise HistoricalCustodyError("publication output base does not match protected prefix")
        base = base.parent
    if not base.is_relative_to(root):
        raise HistoricalCustodyError("publication output base escapes repository")
    actual = _snapshot_files(manifest_path.parent)
    input_keys = set()
    for key in inputs:
        _historical_relative(key)
        if key.casefold() in input_keys:
            raise HistoricalCustodyError("case-colliding publication inputs")
        input_keys.add(key.casefold())
    prefix, folded, verified = subtree + "/", set(), set()
    for key, digest in outputs.items():
        _historical_relative(key)
        if key.casefold() in folded or key.casefold() in input_keys:
            raise HistoricalCustodyError("case-colliding publication outputs or mixed input/output role")
        folded.add(key.casefold())
        if not key.startswith(prefix) or type(digest) is not str or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise HistoricalCustodyError("invalid publication output scope or digest")
        relative = key[len(prefix):]
        path = actual.get(relative)
        if path is None or path == manifest_path:
            raise HistoricalCustodyError("publication output missing or manifest self-reference")
        if path != base / key or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise HistoricalCustodyError(f"publication output digest mismatch: {key}")
        verified.add(path.relative_to(root).as_posix())
    return verified


def _historical_composite_extra(root: Path, manifest_relative: str, subtree: str) -> tuple[str, dict]:
    descriptor = HISTORICAL_COMPOSITE_EXTRAS.get(manifest_relative)
    if type(descriptor) is not tuple or len(descriptor) != 4:
        raise HistoricalCustodyError("missing protected composite custody descriptor")
    review_relative, review_pin, recorded_relative, extra_relative = descriptor
    _historical_relative(review_relative)
    _historical_relative(recorded_relative)
    _historical_relative(extra_relative)
    if type(review_pin) is not str or not re.fullmatch(r"[0-9a-f]{64}", review_pin):
        raise HistoricalCustodyError("malformed composite review pin")
    review_path = root / review_relative
    _plain_directory_ancestry(review_path.parent)
    if not stat.S_ISREG(_plain_stat(review_path).st_mode):
        raise HistoricalCustodyError("not a regular composite custody review")
    raw = review_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != review_pin:
        raise HistoricalCustodyError("composite custody review digest mismatch")
    review = json.loads(raw, object_pairs_hook=_unique_historical_object)
    records = review.get("source_pins") if isinstance(review, dict) else None
    if not isinstance(records, list):
        raise HistoricalCustodyError("missing composite custody source pins")
    matching = [record for record in records if isinstance(record, dict)
                and type(record.get("path")) is str
                and record["path"].casefold() == recorded_relative.casefold()]
    if len(matching) != 1 or matching[0]["path"] != recorded_relative:
        raise HistoricalCustodyError("missing or duplicate composite source binding")
    extra = PurePosixPath(extra_relative)
    parent = PurePosixPath(manifest_relative).parent
    if extra == parent / subtree or not extra.is_relative_to(parent / subtree):
        raise HistoricalCustodyError("composite source escapes reviewed subtree")
    # The common verifier checks digest and exact integer byte length, then the
    # complete physical subtree inventory. Other review records confer nothing.
    return extra.relative_to(parent).as_posix(), matching[0]
