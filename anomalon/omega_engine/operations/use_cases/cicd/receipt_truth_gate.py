#!/usr/bin/env python3
"""Catch receipts that assert results nothing produced.

Consolidates ConsistencyChecker, ResolvabilityChecker, RoadmapChecker, and
ReceiptTruthGate into one bounded use-case module.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/use_cases/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:use_cases:cicd:receipt_truth_gate:v1
Scope fence: Withdraws confidence from inconsistent or dangling execution receipts; creates no execution authority.
"""

from __future__ import annotations

import argparse
import stat
import sys
from collections.abc import Mapping, Sequence
from pathlib import Path

import yaml

from anomalon.omega_engine.operations.domain.cicd.ports import LeanTargetMeasurementPort
from anomalon.omega_engine.operations.domain.cicd.truth_gate_models import (
    ABSTAINS,
    ASSERTS_FAILURE,
    ASSERTS_PROOF,
    ASSERTS_SUCCESS,
    Finding,
    ReceiptCheckSummary,
    receipt_shape_finding,
)
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate.filesystem_cache import (
    _TEST_NAMES,
    _UNBUILDABLE,
    lake_targets,
    test_basenames,
    unbuildable_targets,
)


class ConsistencyChecker:
    """Verifies that a receipt does not assert contradictory claims."""

    def check(self, packet: str, data: dict) -> list[Finding]:
        """A receipt may not assert success alongside failure or unsupported proof claims."""
        malformed = receipt_shape_finding(packet, data)
        if malformed is not None:
            return [malformed]
        out: list[Finding] = []
        status = str(data.get("status", "")).upper()
        arms = {
            arm: str(blk["result"]).upper()
            for arm in ("lean", "python", "rust")
            if isinstance((blk := data.get(arm)), dict) and blk.get("result")
        }
        failing = {
            k: v
            for k, v in arms.items()
            if v not in ABSTAINS and (v in ASSERTS_FAILURE or "FAIL" in v)
        }
        if status in ASSERTS_SUCCESS and failing:
            out.append(
                Finding(
                    packet,
                    "CONTRADICTION",
                    f"status `{status}` asserts success while "
                    + ", ".join(f"{k}.result = `{v}`" for k, v in failing.items())
                    + ". A packet cannot be both.",
                )
            )
        claims = data.get("claims")
        if isinstance(claims, dict) and failing:
            proved = [k for k, v in claims.items() if str(v) in ASSERTS_PROOF]
            if proved:
                sample = ", ".join(proved[:3]) + ("..." if len(proved) > 3 else "")
                out.append(
                    Finding(
                        packet,
                        "CONTRADICTION",
                        f"{len(proved)} claim(s) marked proved/mechanized "
                        f"({sample}) while {', '.join(failing)} did not pass. "
                        "A prose note saying 'unsupported' does not constrain a parser; "
                        "the value must change.",
                    )
                )
        return out


def _test_reference_parts(reference: object) -> tuple[str, ...] | None:
    """Admit canonical relative spelling without normalizing another identity."""
    if (
        not isinstance(reference, str)
        or reference.__class__ is not str
        or not reference
        or reference != reference.strip()
    ):
        return None
    if any(ord(char) < 32 or ord(char) == 127 for char in reference):
        return None
    if "\\" in reference or ":" in reference:
        return None
    parts = tuple(reference.split("/"))
    if any(part in {"", ".", ".."} or part.endswith((" ", ".")) for part in parts):
        return None
    return parts


def _file_reference_finding(
    root: Path,
    packet: str,
    reference: object,
    *,
    field: str,
    invalid_kind: str,
    dangling_kind: str,
) -> Finding | None:
    """Check one root-relative regular file without symlink/reparse components."""
    invalid = Finding(
        packet,
        invalid_kind,
        f"{field} must name a canonical root-relative file without symlink or reparse components",
    )
    parts = _test_reference_parts(reference)
    if parts is None:
        return invalid
    dangling = Finding(
        packet,
        dangling_kind,
        f"{field} `{reference}` is not a regular file at that exact root-relative path",
    )
    try:
        boundary = root.resolve(strict=True)
        target = boundary
        info = boundary.lstat()
        for part in parts:
            target = target / part
            info = target.lstat()
            if stat.S_ISLNK(info.st_mode) or (
                getattr(info, "st_file_attributes", 0) & 0x400
            ):
                return invalid
        if not target.resolve(strict=True).is_relative_to(boundary):
            return invalid
        return None if stat.S_ISREG(info.st_mode) else dangling
    except (FileNotFoundError, NotADirectoryError):
        return dangling
    except (OSError, RuntimeError, ValueError):
        return invalid


def _lean_source_finding(root: Path, packet: str, source: object) -> Finding | None:
    """Require an exact contained regular file; absence is not elaboration evidence."""
    if source is None:
        return None
    finding = _file_reference_finding(
        root,
        packet,
        source,
        field="lean.source",
        invalid_kind="INVALID_SOURCE_REFERENCE",
        dangling_kind="DANGLING_SOURCE",
    )
    if (
        finding is None
        or finding.kind != "DANGLING_SOURCE"
        or not isinstance(source, str)
    ):
        return finding
    stripped = source[:-5] if source.endswith(".lean") else None
    if stripped and (root / stripped).is_dir():
        hint = (
            f" The directory `{stripped}` DOES exist -- the `.lean` suffix "
            "is spurious."
        )
        return Finding(packet, finding.kind, finding.detail + hint)
    return finding


def _test_reference_finding(
    root: Path, packet: str, reference: object
) -> Finding | None:
    return _file_reference_finding(
        root,
        packet,
        reference,
        field="python.test",
        invalid_kind="INVALID_TEST_REFERENCE",
        dangling_kind="DANGLING_TEST",
    )


def _python_reference_findings(
    root: Path, packet: str, python_blk: object
) -> list[Finding]:
    """Check the optional Python citation without adding a discovery fallback."""
    if not isinstance(python_blk, dict):
        return []
    test_ref = python_blk.get("test")
    if test_ref is None:
        return []
    finding = _test_reference_finding(root, packet, test_ref)
    return [] if finding is None else [finding]


class ResolvabilityChecker:
    """Verifies that artifacts cited in receipts exist."""

    def __init__(self, measurer: LeanTargetMeasurementPort) -> None:
        self._measurer = measurer

    def _lean_target_findings(
        self, root: Path, packet: str, target: object, targets: set[str]
    ) -> tuple[list[Finding], bool]:
        if targets and target not in targets:
            return [
                Finding(
                    packet,
                    "DANGLING_TARGET",
                    f"lean.target `{target}` appears in NO lean_lib in the lakefile. "
                    "No build under that name is possible, so any result recorded "
                    "for it was not produced by one.",
                )
            ], False
        measured = unbuildable_targets(root, self._measurer)
        if measured.is_err:
            refusal = measured.unwrap_err()
            return [
                Finding(
                    packet,
                    refusal.code,
                    f"Lean target measurement refused at {refusal.locus}: "
                    f"{refusal.message}",
                )
            ], True
        unbuild = measured.unwrap()
        if not isinstance(target, str) or target not in unbuild:
            return [], False
        count = unbuild[target]
        return [
            Finding(
                packet,
                "UNBUILDABLE_TARGET",
                f"lean.target `{target}` IS declared in the lakefile but cannot "
                f"build: {count} of its declared root(s) resolve to no file, so "
                f"`lake build {target}` fails with 'some modules have bad "
                "imports'. A result recorded for it was not produced by a "
                "build. See lean_target_resolution_gate.py.",
            )
        ], False

    def check(self, root: Path, packet: str, data: dict) -> list[Finding]:
        """Every artifact the receipt names must exist."""
        malformed = receipt_shape_finding(packet, data)
        if malformed is not None:
            return [malformed]
        out: list[Finding] = []
        targets = lake_targets(root)
        lean = data.get("lean") or {}
        if isinstance(lean, dict):
            tgt = lean.get("target")
            declines = str(tgt).strip().upper() in {"NONE", "N/A", "NA", "-", ""}
            if tgt and not declines:
                findings, refused = self._lean_target_findings(
                    root, packet, tgt, targets
                )
                out.extend(findings)
                if refused:
                    return out
            source_finding = _lean_source_finding(root, packet, lean.get("source"))
            if source_finding is not None:
                out.append(source_finding)
        out.extend(_python_reference_findings(root, packet, data.get("python") or {}))
        return out


class RoadmapChecker:
    """Verifies that research frontier roadmaps accurately reflect receipts."""

    def check(self, root: Path, packets: Mapping[str, dict]) -> list[Finding]:
        """A roadmap row must not disagree with the receipt it links to."""
        frontier = (
            root
            / "omega_engine"
            / "research"
            / "ooutwire_docs"
            / "omega_engine_frontier_research"
        )
        if not frontier.is_dir():
            return []
        out: list[Finding] = []
        for md in frontier.glob("*.md"):
            text = md.read_text(encoding="utf-8", errors="replace")
            out.extend(_roadmap_findings_for_doc(md.name, text, packets))
        return out


def _roadmap_findings_for_doc(
    doc_name: str, text: str, packets: Mapping[str, dict]
) -> list[Finding]:
    findings: list[Finding] = []
    lines = text.splitlines()
    for name, data in packets.items():
        receipt_status = str(data.get("status", "")).upper()
        if receipt_status in ASSERTS_SUCCESS:
            continue
        needle = f"{name}/"
        for line in lines:
            if needle in line and "|" in line:
                row = line.upper()
                if "| `PASS`" in row or "| PASS" in row:
                    findings.append(
                        Finding(
                            name,
                            "ROADMAP_DISAGREES",
                            f"{doc_name} records `PASS` while the receipt records "
                            f"`{receipt_status}`.",
                        )
                    )
    return findings


class ReceiptTruthGate:
    """Evaluates all execution receipts against disk truth and internal consistency."""

    def __init__(
        self,
        resolvability_checker: ResolvabilityChecker,
        consistency_checker: ConsistencyChecker | None = None,
        roadmap_checker: RoadmapChecker | None = None,
    ) -> None:
        self.consistency = consistency_checker or ConsistencyChecker()
        self.resolvability = resolvability_checker
        self.roadmap = roadmap_checker or RoadmapChecker()

    def run_check(
        self, root: Path, receipt_files: Sequence[Path]
    ) -> tuple[ReceiptCheckSummary, Mapping[str, dict]]:
        """Run consistency, resolvability, and roadmap checks across receipt files."""
        contradictions: list[Finding] = []
        dangling: list[Finding] = []
        parsed: dict[str, dict] = {}
        for receipt_file in receipt_files:
            name = receipt_file.parent.name
            try:
                data = yaml.safe_load(
                    receipt_file.read_text(encoding="utf-8", errors="replace")
                )
            except yaml.YAMLError as err:
                dangling.append(Finding(name, "UNPARSEABLE", str(err).splitlines()[0]))
                continue
            malformed = receipt_shape_finding(name, data)
            if malformed is not None:
                dangling.append(malformed)
                continue
            parsed[name] = data
            contradictions.extend(self.consistency.check(name, data))
            dangling.extend(self.resolvability.check(root, name, data))

        contradictions.extend(self.roadmap.check(root, parsed))
        summary = ReceiptCheckSummary(
            total_receipts=len(receipt_files),
            contradictions=tuple(contradictions),
            dangling=tuple(dangling),
        )
        return summary, parsed


_consistency = ConsistencyChecker()
_roadmap = RoadmapChecker()


def repo_root() -> Path:
    """Repo root derived dynamically by walking upwards to locate lean4."""
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "lean4").is_dir() or (parent / "omega_engine" / "lean4").is_dir():
            return parent
    print(
        f"error: could not locate lean4 directory in any parent of {here}.",
        file=sys.stderr,
    )
    raise SystemExit(2)


def check_resolvable(
    root: Path,
    packet: str,
    data: dict,
    *,
    checker: ResolvabilityChecker,
) -> list[Finding]:
    """Every artifact the receipt names must exist."""
    return checker.check(root, packet, data)


def check_consistent(packet: str, data: dict) -> list[Finding]:
    """A receipt may not assert P and NOT-P."""
    return _consistency.check(packet, data)


def check_roadmap_agreement(root: Path, packets: Mapping[str, dict]) -> list[Finding]:
    """A roadmap row must not disagree with the receipt it links to."""
    return _roadmap.check(root, packets)


def main() -> int:
    argparse.ArgumentParser(description=__doc__).parse_args()
    print(
        "REFUSED: use anomalon.omega_engine.operations.controllers.receipt_truth_gate_cli; "
        "the application layer does not construct infrastructure adapters.",
        file=sys.stderr,
    )
    return 2


__all__ = [
    "ABSTAINS",
    "ASSERTS_FAILURE",
    "ConsistencyChecker",
    "Finding",
    "ReceiptTruthGate",
    "ResolvabilityChecker",
    "RoadmapChecker",
    "_TEST_NAMES",
    "_UNBUILDABLE",
    "check_consistent",
    "check_resolvable",
    "check_roadmap_agreement",
    "lake_targets",
    "main",
    "repo_root",
    "test_basenames",
    "unbuildable_targets",
]


if __name__ == "__main__":
    raise SystemExit(main())
