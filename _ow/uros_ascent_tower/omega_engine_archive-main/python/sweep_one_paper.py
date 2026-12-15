"""Small, single-carrier Paper Sweep experiment.

This module reads one Markdown file, detects the unsupported iteration log,
and writes a proposed replacement beside a short findings report. It never
modifies the source paper and makes no authority-bearing claim.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import difflib
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from typing import Any, Mapping, Optional, Sequence

from omega_symbol_game.research_packets import canonical_bytes, digest_payload


TEST_PAPER_SHA256 = "251ece1368282b877150b7341e274a5d2f5c4c0394cb3b5fe7cf6963a279c6c4"

# Stable relative path used in packets for the sole Step-1 pilot carrier.
# Corpus role: PILOT_FIXTURE — not claim-canonical published identity.
# Published time paper lives under 001_coda/gtoc/001_time/.
PILOT_FIXTURE_SOURCE_REL_PATH = (
    "tests_mvp/fixtures/009_gtoc_ground_up_iteration/001_gtoc_time.md"
)
PILOT_FIXTURE_CORPUS_ROLE = "PILOT_FIXTURE"
# Backward-compatible alias (deprecated name).
CANONICAL_SOURCE_REL_PATH = PILOT_FIXTURE_SOURCE_REL_PATH

STATUS_UPDATE_NEEDED = "UPDATE_NEEDED"
STATUS_NO_UPDATE_NEEDED = "NO_UPDATE_NEEDED"

SCHEMA_VERSION = "omega.paper_sweep.single.v1"
DETECTOR_RULE = "paper_sweep.unbound_iteration_log.v1"

PRESERVED_OBLIGATION_MARKERS: tuple[str, ...] = (
    "P1-C2",
    "PL-GTOC-9",
    "PL-GTOC-34",
)
PRESERVED_ROUTE_MARKERS: tuple[str, ...] = (
    "CounterexampleSearch",
    "LeanObligation",
    "TransportLicenseNeeded",
    "DetectorAdequacyNeeded",
)

_LOG_HEADING = re.compile(rb"(?m)^## GTOC/GTLA Iteration Log[ \t]*(?:\r\n|\n|\r|$)")
_PROVENANCE_HEADING = re.compile(
    rb"(?m)^## GTOC/GTLA Iteration Provenance[ \t]*(?:\r\n|\n|\r|$)"
)
_LOG_ENTRY = re.compile(rb"(?m)^- \*\*Pass [^\r\n]*(?:\r\n|\n|\r|$)")
_DDA_REFERENCE = re.compile(rb"(?:Generated )?DDA module:[ \t]*`[^`\r\n]+`")
_SHA256_IN_TEXT = re.compile(rb"\b[0-9a-fA-F]{64}\b")

_REPLACEMENT_LINES = (
    "## GTOC/GTLA Iteration Provenance",
    "",
    (
        "The previous entries were exploratory iteration outputs. No verified "
        "receipt or content-addressed DDA artifact is bound to this paper for "
        "those entries; they therefore do not establish deletion of any obstruction."
    ),
    "",
    (
        "The cochain realization remains `Unresolved`. The stated "
        "`DetectorAdequacyNeeded`, K6, `TransportLicenseNeeded`, induction, "
        "and `CounterexampleSearch` obligations remain open."
    ),
)

_OUTPUT_FILES = (
    "FINDINGS.md",
    "NEXT_UPDATE.md",
    "candidate_paper.md",
    "manifest.json",
    "proposed_update.patch",
    "paper_sweep_packet.json",
)


class SinglePaperSweepError(RuntimeError):
    """The one-file experiment could not proceed without guessing."""


@dataclass(frozen=True)
class PaperInspection:
    """Pure inspection of one Markdown carrier (no filesystem I/O)."""

    source_sha256: str
    unbound_entry_count: int
    log_start_byte: Optional[int]
    log_end_byte: Optional[int]
    provenance_section_count: int
    status: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": "None",
            "log_end_byte": self.log_end_byte,
            "log_start_byte": self.log_start_byte,
            "provenance_section_count": self.provenance_section_count,
            "source_sha256": self.source_sha256,
            "status": self.status,
            "unbound_artifact_reference_count": self.unbound_entry_count,
        }


@dataclass(frozen=True)
class SweepResult:
    """Summary returned by the single-file sweep."""

    source_sha256: str
    candidate_sha256: str
    unbound_entry_count: int
    log_start_byte: Optional[int]
    log_end_byte: Optional[int]
    output_dir: str
    status: str = STATUS_UPDATE_NEEDED
    semantic_packet_sha256: Optional[str] = None
    finding_count_after: Optional[int] = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": "None",
            "candidate_sha256": self.candidate_sha256,
            "cochain_realization": "UNRESOLVED",
            "finding_count_after": self.finding_count_after,
            "log_end_byte": self.log_end_byte,
            "log_start_byte": self.log_start_byte,
            "output_dir": self.output_dir,
            "semantic_packet_sha256": self.semantic_packet_sha256,
            "source_sha256": self.source_sha256,
            "source_unchanged": True,
            "status": self.status,
            "unbound_artifact_reference_count": self.unbound_entry_count,
        }


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _newline(raw: bytes) -> tuple[bytes, str]:
    crlf = raw.count(b"\r\n")
    bare_lf = raw.count(b"\n") - crlf
    bare_cr = raw.count(b"\r") - crlf
    styles = [
        (b"\r\n", "CRLF", crlf),
        (b"\n", "LF", bare_lf),
        (b"\r", "CR", bare_cr),
    ]
    present = [(value, label) for value, label, count in styles if count]
    if len(present) > 1:
        raise SinglePaperSweepError("mixed newline styles are not supported")
    return present[0] if present else (b"\n", "NONE")


def _decode_utf8(raw: bytes) -> tuple[str, str]:
    encoding = "utf-8-sig" if raw.startswith(b"\xef\xbb\xbf") else "utf-8"
    try:
        return raw.decode(encoding), encoding
    except UnicodeDecodeError as error:
        raise SinglePaperSweepError(
            f"paper is not valid UTF-8 at byte {error.start}"
        ) from error


def _section_end_byte(raw: bytes, section_start: int) -> int:
    """End of a markdown section: next H1/H2 heading, else EOF.

    Does not treat deeper headings (###+) as section boundaries.
    """
    # Next line that is exactly `# ` or `## ` heading (not ###).
    next_heading = re.compile(rb"(?m)^#{1,2}[ \t]+[^\r\n]")
    for match in next_heading.finditer(raw, section_start + 1):
        # Skip the section's own heading line.
        if match.start() <= section_start:
            continue
        return match.start()
    return len(raw)


def _detect_entries(raw: bytes, log_start: int, log_end: int) -> list[tuple[int, int]]:
    """Detect unbound DELETED-OBSTRUCTION log lines within [log_start, log_end).

    Prose is never a receipt. A line remains unbound unless a production
    verifier has validated a referenced receipt *artifact* (not implemented
    in this pilot); the mere words "receipt" + any 64-hex token do not bind.
    """
    spans: list[tuple[int, int]] = []
    for match in _LOG_ENTRY.finditer(raw, log_start, log_end):
        line = match.group(0)
        if b"DELETED OBSTRUCTION" not in line:
            continue
        if _DDA_REFERENCE.search(line) is None:
            continue
        # Never lift to bound via prose/hash co-occurrence.
        spans.append((match.start(), match.end()))
    return spans


def inspect_paper(raw: bytes) -> PaperInspection:
    """Pure byte-level inspection of one paper carrier.

    Does not read or write the filesystem. Absence of an iteration-log heading
    is the normal state of a repaired candidate and yields
    ``NO_UPDATE_NEEDED`` when no unbound entries remain.
    """
    if not isinstance(raw, (bytes, bytearray)):
        raise TypeError("inspect_paper requires raw paper bytes")
    carrier = bytes(raw)
    source_sha256 = _sha256(carrier)
    provenance_section_count = len(list(_PROVENANCE_HEADING.finditer(carrier)))
    headings = list(_LOG_HEADING.finditer(carrier))

    if len(headings) > 1:
        raise SinglePaperSweepError(
            f"expected at most one iteration-log heading, found {len(headings)}"
        )

    if len(headings) == 0:
        log_start_byte: Optional[int] = None
        log_end_byte: Optional[int] = None
        unbound_entry_count = 0
    else:
        log_start_byte = headings[0].start()
        log_end_byte = _section_end_byte(carrier, log_start_byte)
        unbound_entry_count = len(
            _detect_entries(carrier, log_start_byte, log_end_byte)
        )

    status = (
        STATUS_UPDATE_NEEDED if unbound_entry_count > 0 else STATUS_NO_UPDATE_NEEDED
    )
    return PaperInspection(
        source_sha256=source_sha256,
        unbound_entry_count=unbound_entry_count,
        log_start_byte=log_start_byte,
        log_end_byte=log_end_byte,
        provenance_section_count=provenance_section_count,
        status=status,
    )


def _replacement(
    raw: bytes,
    newline: bytes,
    *,
    final_newline: bool,
) -> bytes:
    replacement = newline.join(line.encode("utf-8") for line in _REPLACEMENT_LINES)
    if final_newline:
        replacement += newline
    for required in (
        b"`Unresolved`",
        b"`DetectorAdequacyNeeded`",
        b"K6",
        b"`TransportLicenseNeeded`",
        b"induction",
        b"`CounterexampleSearch`",
    ):
        if required not in raw:
            raise SinglePaperSweepError(
                f"replacement identifier is absent from the carrier: {required!r}"
            )
    return replacement


def _patch_text(source_name: str, original: str, candidate: str) -> str:
    old = original.replace("\r\n", "\n").replace("\r", "\n")
    new = candidate.replace("\r\n", "\n").replace("\r", "\n")
    return "".join(
        difflib.unified_diff(
            old.splitlines(keepends=True),
            new.splitlines(keepends=True),
            fromfile=f"a/{source_name}",
            tofile=f"b/{source_name}.candidate",
            lineterm="\n",
        )
    )


def _packet_source_path(source: Path, source_sha256: str) -> str:
    """Stable relative POSIX path for the packet (not an absolute host path).

    When the bytes match the pilot fixture hash, stamp the pilot relative path
    (corpus role PILOT_FIXTURE), not a claim-canonical publication path.
    """
    if source_sha256 == TEST_PAPER_SHA256:
        return PILOT_FIXTURE_SOURCE_REL_PATH
    return PurePosixPath(source.name).as_posix()


def _markers_present(raw: bytes, markers: Sequence[str]) -> list[str]:
    present = [marker for marker in markers if marker.encode("utf-8") in raw]
    return present


def build_paper_sweep_semantic_payload(
    *,
    source_path: str,
    source_sha256: str,
    finding_count_before: int,
    finding_count_after: int,
    log_start_byte: int,
    log_end_byte: int,
    source_log_span_sha256: str,
    candidate_paper_sha256: str,
    patch_sha256: str,
    preserved_obligations: Sequence[str],
    preserved_routes: Sequence[str],
) -> dict[str, Any]:
    """Semantic body of the paper-sweep packet (hash is computed separately)."""
    return {
        "authority_effect": "None",
        "candidate_paper_sha256": candidate_paper_sha256,
        "candidate_status": "PROPOSED_HASH_BOUND",
        "cochain_realization": "UNRESOLVED",
        "detector_rule": DETECTOR_RULE,
        "finding_count_after": finding_count_after,
        "finding_count_before": finding_count_before,
        "patch_sha256": patch_sha256,
        "preserved_markers": {
            "obligations": list(preserved_obligations),
            "routes": list(preserved_routes),
        },
        "schema_version": SCHEMA_VERSION,
        "source": {
            "path": source_path,
            "sha256": source_sha256,
        },
        "source_log_span": {
            "end_byte": log_end_byte,
            "sha256": source_log_span_sha256,
            "start_byte": log_start_byte,
        },
        "symbol_game": {
            "observed_symbol": "UNBOUND_ITERATION_LOG",
            "proposed_move": "REPLACE_WITH_PROVENANCE_NOTE",
            "realization": "TEXTUAL_STRUCTURE",
            "stage": "PACKETIZE_AND_PROPOSE",
        },
    }


def seal_paper_sweep_packet(semantic_payload: Mapping[str, Any]) -> dict[str, Any]:
    """Attach the canonical semantic hash via research_packets digests."""
    # Both APIs are load-bearing: digest_payload is sha256(canonical_bytes(...)).
    encoded = canonical_bytes(semantic_payload)
    semantic_packet_sha256 = digest_payload(semantic_payload)
    if hashlib.sha256(encoded).hexdigest() != semantic_packet_sha256:
        raise SinglePaperSweepError("canonical_bytes/digest_payload mismatch")
    packet = dict(semantic_payload)
    packet["semantic_packet_sha256"] = semantic_packet_sha256
    return packet


def build_paper_sweep_packet(
    *,
    source_path: str,
    source_sha256: str,
    finding_count_before: int,
    finding_count_after: int,
    log_start_byte: int,
    log_end_byte: int,
    source_log_span_sha256: str,
    candidate_paper_sha256: str,
    patch_sha256: str,
    preserved_obligations: Sequence[str],
    preserved_routes: Sequence[str],
) -> dict[str, Any]:
    """Build the sealed paper-sweep packet (schema + semantic hash)."""
    semantic = build_paper_sweep_semantic_payload(
        source_path=source_path,
        source_sha256=source_sha256,
        finding_count_before=finding_count_before,
        finding_count_after=finding_count_after,
        log_start_byte=log_start_byte,
        log_end_byte=log_end_byte,
        source_log_span_sha256=source_log_span_sha256,
        candidate_paper_sha256=candidate_paper_sha256,
        patch_sha256=patch_sha256,
        preserved_obligations=preserved_obligations,
        preserved_routes=preserved_routes,
    )
    return seal_paper_sweep_packet(semantic)


def semantic_packet_hash(packet: Mapping[str, Any]) -> str:
    """Re-derive the semantic hash from a sealed packet (strips the hash field)."""
    body = {
        key: value for key, value in packet.items() if key != "semantic_packet_sha256"
    }
    return digest_payload(body)


def sweep_one_paper(
    source_path: str | Path,
    output_dir: str | Path,
    *,
    expected_sha256: str | None = None,
) -> SweepResult:
    """Sweep one paper and write proposed-output files when needed.

    When the carrier is already clean, returns ``NO_UPDATE_NEEDED`` without
    writing artifacts and without raising.
    """

    source = Path(source_path)
    destination = Path(output_dir)
    if source.is_symlink() or not source.is_file():
        raise SinglePaperSweepError("source must be one regular Markdown file")
    if source.suffix.casefold() != ".md":
        raise SinglePaperSweepError("source must be Markdown")

    raw = source.read_bytes()
    inspection = inspect_paper(raw)
    if expected_sha256 is not None and inspection.source_sha256 != expected_sha256:
        raise SinglePaperSweepError(
            f"source hash mismatch: expected {expected_sha256}, "
            f"got {inspection.source_sha256}"
        )

    if inspection.status == STATUS_NO_UPDATE_NEEDED:
        if source.read_bytes() != raw:
            raise SinglePaperSweepError("source paper changed during the sweep")
        return SweepResult(
            source_sha256=inspection.source_sha256,
            candidate_sha256=inspection.source_sha256,
            unbound_entry_count=0,
            log_start_byte=inspection.log_start_byte,
            log_end_byte=inspection.log_end_byte,
            output_dir=str(destination.resolve()),
            status=STATUS_NO_UPDATE_NEEDED,
            finding_count_after=0,
        )

    if destination.exists():
        raise SinglePaperSweepError("output directory already exists")
    if inspection.log_start_byte is None:
        raise SinglePaperSweepError(
            "UPDATE_NEEDED requires a single iteration-log heading"
        )

    text, encoding = _decode_utf8(raw)
    newline, newline_name = _newline(raw)
    log_start = inspection.log_start_byte
    log_end = (
        inspection.log_end_byte
        if inspection.log_end_byte is not None
        else _section_end_byte(raw, log_start)
    )
    entry_spans = _detect_entries(raw, log_start, log_end)
    finding_count_before = len(entry_spans)

    # Preserve any trailing sections after the iteration-log section.
    suffix = raw[log_end:]
    # Replacement is a complete section; only force a final newline when the
    # original log section ended the file (no suffix).
    replacement = _replacement(
        raw,
        newline,
        final_newline=(not suffix) and raw.endswith((b"\r\n", b"\n", b"\r")),
    )
    # If suffix does not start with a newline and replacement lacks one, ensure
    # a boundary newline before the next heading.
    if suffix and not replacement.endswith((b"\r\n", b"\n", b"\r")):
        replacement = replacement + newline
    candidate = raw[:log_start] + replacement + suffix
    if candidate[:log_start] != raw[:log_start]:
        raise SinglePaperSweepError("candidate changed bytes before the log")
    if candidate[len(raw[:log_start]) + len(replacement) :] != suffix:
        raise SinglePaperSweepError("candidate changed bytes after the log section")

    candidate_inspection = inspect_paper(candidate)
    finding_count_after = candidate_inspection.unbound_entry_count
    if finding_count_after != 0:
        raise SinglePaperSweepError(
            f"candidate still has {finding_count_after} unbound entries"
        )

    preserved_obligations = _markers_present(candidate, PRESERVED_OBLIGATION_MARKERS)
    preserved_routes = _markers_present(candidate, PRESERVED_ROUTE_MARKERS)
    missing = (
        (set(PRESERVED_OBLIGATION_MARKERS) | set(PRESERVED_ROUTE_MARKERS))
        - set(preserved_obligations)
        - set(preserved_routes)
    )
    if missing:
        raise SinglePaperSweepError(
            f"candidate lost preserved markers: {sorted(missing)}"
        )

    candidate_text, _ = _decode_utf8(candidate)
    patch = _patch_text(source.name, text, candidate_text)
    patch_bytes = patch.encode("utf-8")
    candidate_sha256 = _sha256(candidate)
    patch_sha256 = _sha256(patch_bytes)
    span_sha256 = _sha256(raw[log_start:log_end])
    packet_source_path = _packet_source_path(source, inspection.source_sha256)

    packet = build_paper_sweep_packet(
        source_path=packet_source_path,
        source_sha256=inspection.source_sha256,
        finding_count_before=finding_count_before,
        finding_count_after=finding_count_after,
        log_start_byte=log_start,
        log_end_byte=log_end,
        source_log_span_sha256=span_sha256,
        candidate_paper_sha256=candidate_sha256,
        patch_sha256=patch_sha256,
        preserved_obligations=preserved_obligations,
        preserved_routes=preserved_routes,
    )
    # Prove seal is exactly digest_payload(canonical semantic body).
    expected_hash = digest_payload(
        {k: v for k, v in packet.items() if k != "semantic_packet_sha256"}
    )
    if packet["semantic_packet_sha256"] != expected_hash:
        raise SinglePaperSweepError("semantic packet hash failed to seal")

    result = SweepResult(
        source_sha256=inspection.source_sha256,
        candidate_sha256=candidate_sha256,
        unbound_entry_count=finding_count_before,
        log_start_byte=log_start,
        log_end_byte=log_end,
        output_dir=str(destination.resolve()),
        status=STATUS_UPDATE_NEEDED,
        semantic_packet_sha256=packet["semantic_packet_sha256"],
        finding_count_after=finding_count_after,
    )

    findings = f"""# Paper Sweep Findings

The frozen carrier contains **{finding_count_before}** iteration-log entries that
assert `DELETED OBSTRUCTION` and name a DDA module without a verified receipt
or content hash bound in the paper.

This establishes only that the references are **unbound within this paper**.
The filesystem and the wider research library were not scanned.

- Source SHA-256: `{inspection.source_sha256}`
- Iteration-log byte span: `{log_start}:{log_end}`
- Candidate finding count: `{finding_count_after}`
- Semantic packet SHA-256: `{packet["semantic_packet_sha256"]}`
- Cochain realization: `UNRESOLVED`
- Authority effect: `None`
- Symbol Game stage: `PACKETIZE_AND_PROPOSE` (proposal only; not a proof)
"""
    next_update = """# Next Update

Replace only the `GTOC/GTLA Iteration Log` with the proposed provenance note in
`candidate_paper.md`. This removes no genuine open obligation and does not
claim that the paper's mathematics has been solved.

The original paper remains unchanged.
"""
    manifest = {
        **result.to_dict(),
        "encoding": encoding,
        "final_newline": raw.endswith((b"\r\n", b"\n", b"\r")),
        "newline_style": newline_name,
        "output_files": list(_OUTPUT_FILES),
        "source_file": source.name,
    }

    destination.mkdir(parents=True)
    (destination / "FINDINGS.md").write_text(findings, encoding="utf-8", newline="\n")
    (destination / "NEXT_UPDATE.md").write_text(
        next_update, encoding="utf-8", newline="\n"
    )
    (destination / "candidate_paper.md").write_bytes(candidate)
    (destination / "proposed_update.patch").write_text(
        patch, encoding="utf-8", newline="\n"
    )
    (destination / "manifest.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    # Pretty JSON for humans; semantic hash is over the sorted compact body via
    # digest_payload (canonical_bytes), not over this pretty serialization.
    (destination / "paper_sweep_packet.json").write_text(
        json.dumps(packet, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    if source.read_bytes() != raw:
        raise SinglePaperSweepError("source paper changed during the sweep")
    return result


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Sweep exactly one paper")
    parser.add_argument("source")
    parser.add_argument("output_dir")
    parser.add_argument("--expected-sha256")
    return parser


def main() -> int:
    args = _parser().parse_args()
    result = sweep_one_paper(
        args.source,
        args.output_dir,
        expected_sha256=args.expected_sha256,
    )
    print(json.dumps(result.to_dict(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
