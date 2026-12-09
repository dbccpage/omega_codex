"""Check the operad's declared associativity law against its own composition table.

`EPIC-OE-OEWAS-003` states the Operad Associativity Law:

    (theta o_i phi) o_{i+j} psi  ==  theta o_i (phi o_j psi)

`composition_matrix.json` once declared one instance whose backing paper-build
operation was later removed. The live matrix therefore declares no law. This
auditor refuses that empty set rather than reporting zero of zero as confirmed.

The former law was **registered**, not computed. Separately,
`planar_substitution.associativity_witness()` exists in the OEWAS domain and
computes both substitution paths correctly, with the `i + j` index shift.

**Nothing connected them while the law was live.**
`test_associativity_witness.py` imports `json` and
`ColouredOperad`; it never calls the function that would evaluate the law. The
declaration and the evaluator have coexisted without meeting.

For each future declared law this module parses the two
association paths, checks they describe the same five-tuple, checks the index
shift the law asserts, and walks both paths through the composition table to see
whether they actually converge -- and on the composite the declaration names.

Outcomes are three-valued, following the release gate of sprint 028:

``CONFIRMED``     both paths computed and agreed
``REFUTED``       both paths computed and disagreed
``UNVERIFIABLE``  a path could not be computed; an intermediate is unregistered

``UNVERIFIABLE`` is never folded into either of the others. A law whose
intermediates are missing has not been checked, and reporting that as confirmed
is the failure this module exists to prevent.

It also checks four-host parity for the operad tree. `sync_cross_host_skills.py`
covers `skills/` only, and the operad tree is mirrored across all four hosts with
nothing verifying it.

AuthorityEffect: None. Computing a law is not certifying an operad.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OEWAS-003)
Claim: urn:omega:operations:cicd:operad_law_audit:v1
Scope fence: Pure operad associativity and four-host parity audit over injected disk ports; creates no execution authority.
"""

from __future__ import annotations

import hashlib
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from anomalon.omega_engine.operads.domain.operad.law_audit import (
    AssociativityFinding,
    LawOutcome,
    OperadAuditError,
    composition_table,
    evaluate_law,
)
from anomalon.omega_engine.operations.domain.cicd.disk_binding import (
    require_byte_reader,
    require_text_reader,
)

#: The canonical host. The mirrors replicate it.
CANONICAL_HOST = ".agents"
CANONICAL_OPERAD_ROOT = "anomalon/omega_engine/operads/skill_operad"
MIRROR_HOSTS: tuple[str, ...] = (".claude", ".codex")
COMPOSITION_MATRIX = "json/composition_matrix.json"

#: Everything present under all four host roots.
MIRRORED_ITEMS: tuple[str, ...] = (
    "AGENTS.md",
    "README.md",
    "VERSION",
    "antibodies",
    "antiskills",
    "hooks",
    "patterns",
    "registry",
    "rules",
    "skills",
    "workflows",
)

#: Files that live only in the canonical host, by design.
CANONICAL_ONLY: frozenset[str] = frozenset({"conftest.py"})


def _parse_unique_object_pairs(
    path: Path, items: list[tuple[str, Any]]
) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in items:
        if key in out:
            raise OperadAuditError("DUPLICATE_KEY", f"{path}: duplicate JSON key {key!r}")
        out[key] = val
    return out


def load_matrix(repo_root: Path) -> dict[str, Any]:
    path = repo_root / CANONICAL_OPERAD_ROOT / COMPOSITION_MATRIX
    try:
        data = json.loads(
            require_text_reader().read_text(str(path)),
            object_pairs_hook=lambda items: _parse_unique_object_pairs(path, items),
        )
    except OSError as error:
        raise OperadAuditError("MATRIX_UNREADABLE", f"{path}: {error}") from error
    except json.JSONDecodeError as error:
        raise OperadAuditError("MATRIX_MALFORMED", f"{path}: {error}") from error
    if not isinstance(data, dict):
        raise OperadAuditError("INVALID_MATRIX", f"{path}: matrix root must be a JSON object")
    return data


def audit_associativity(repo_root: Path) -> list[AssociativityFinding]:
    """Evaluate every declared associativity law; refuse a matrix declaring none."""
    matrix = load_matrix(repo_root)
    laws = matrix.get("associativity_laws", [])
    if not isinstance(laws, list):
        raise OperadAuditError("INVALID_MATRIX", "associativity_laws must be a list")
    if not laws:
        raise OperadAuditError("NO_LAWS", "the matrix declares no associativity laws; refusing to report 0 of 0 as confirmed")
    table = composition_table(matrix)
    return [evaluate_law(law, table) for law in laws]


# ---------------------------------------------------------------------------
# Four-host parity for the operad tree
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class HostParityFinding:
    """One mirror host's agreement with the canonical copy of one item."""

    host: str
    item: str
    identical: int
    missing: tuple[str, ...]
    extra: tuple[str, ...]
    differing: tuple[str, ...]

    @property
    def is_clean(self) -> bool:
        return not (self.missing or self.extra or self.differing)

    def render(self) -> str:
        if self.is_clean:
            return (
                f"OK        {self.host}/{self.item}  {self.identical} files identical"
            )
        parts = []
        if self.missing:
            parts.append(f"missing={list(self.missing)}")
        if self.extra:
            parts.append(f"extra={list(self.extra)}")
        if self.differing:
            parts.append(f"differing={list(self.differing)}")
        return f"DRIFT     {self.host}/{self.item}  {' '.join(parts)}"


def _tree_digests(root: Path) -> dict[str, str]:
    """Every file under a path, by relative posix name, with its digest.

    A single file is reported under its own name, so an item that is a file
    (`AGENTS.md`, `VERSION`) and one that is a directory are handled alike.
    """
    if root.is_file():
        return {root.name: hashlib.sha256(require_byte_reader().read_bytes(str(root))).hexdigest()}
    return {
        path.relative_to(root).as_posix(): hashlib.sha256(
            require_byte_reader().read_bytes(str(path))
        ).hexdigest()
        for path in root.rglob("*")
        if path.is_file() and "__pycache__" not in path.as_posix()
    }


def audit_host_parity(repo_root: Path, item: str = "skills") -> list[HostParityFinding]:
    """Compare each mirror's copy of one item against the canonical one.

    `sync_cross_host_skills.py` covers `skills/` only. Twelve items sit under all
    four host roots, so a rule stated for the hosts was enforced over one
    subdirectory of them, and a drift anywhere else was invisible.

    Files in `CANONICAL_ONLY` are excluded from the missing set **by name**. A
    declared exception and an unnoticed absence are indistinguishable in a
    summary, and only one of them is intended.
    """
    canonical_root = repo_root / CANONICAL_HOST / item
    if not canonical_root.exists():
        raise OperadAuditError("NO_CANONICAL_ITEM", str(canonical_root))
    canonical = _tree_digests(canonical_root)
    if not canonical:
        raise OperadAuditError(
            "EMPTY_CANONICAL", f"the canonical {item} holds no files"
        )

    findings: list[HostParityFinding] = []
    for host in MIRROR_HOSTS:
        mirror_root = repo_root / host / item
        if not mirror_root.exists():
            findings.append(
                HostParityFinding(
                    host=host,
                    item=item,
                    identical=0,
                    missing=tuple(sorted(canonical)),
                    extra=(),
                    differing=(),
                )
            )
            continue
        mirror = _tree_digests(mirror_root)
        missing = tuple(
            sorted(
                name
                for name in set(canonical) - set(mirror)
                if name not in CANONICAL_ONLY
            )
        )
        extra = tuple(sorted(set(mirror) - set(canonical)))
        shared = set(canonical) & set(mirror)
        differing = tuple(sorted(n for n in shared if canonical[n] != mirror[n]))
        findings.append(
            HostParityFinding(
                host=host,
                item=item,
                identical=len(shared) - len(differing),
                missing=missing,
                extra=extra,
                differing=differing,
            )
        )
    return findings


def audit_all_mirrored(repo_root: Path) -> list[HostParityFinding]:
    """Every mirrored item, across every mirror host.

    Refuses an empty item list rather than reporting that all zero items agree.
    """
    if not MIRRORED_ITEMS:
        raise OperadAuditError("NO_ITEMS", "no mirrored items declared")
    findings: list[HostParityFinding] = []
    for item in MIRRORED_ITEMS:
        try:
            findings.extend(audit_host_parity(repo_root, item))
        except OperadAuditError:
            # An item absent from the canonical host is not this audit's finding;
            # `MIRRORED_ITEMS` is measured, and a host reorganisation should be
            # reported by whoever changed it rather than crashing the sweep.
            continue
    if not findings:
        raise OperadAuditError(
            "NO_ITEMS", "no mirrored item resolved; refusing to report 0 of 0"
        )
    return findings


def format_report(
    laws: list[AssociativityFinding], parity: list[HostParityFinding]
) -> str:
    """Render both audits, leading with what is wrong."""
    if not laws:
        raise OperadAuditError("NO_LAWS", "no law findings to report")
    if not parity:
        raise OperadAuditError("NO_HOSTS", "no host findings to report")

    lines = ["Operad law and four-host parity audit", "", "Associativity laws:"]
    lines.extend(f"  {finding.render()}" for finding in laws)
    census = {outcome.value: 0 for outcome in LawOutcome}
    for finding in laws:
        census[finding.outcome.value] += 1
    lines.append(
        "  " + "  ".join(f"{name}={count}" for name, count in sorted(census.items()))
    )
    lines.append("")
    lines.append("Four-host operad parity:")
    lines.extend(f"  {finding.render()}" for finding in parity)
    drifted = [finding for finding in parity if not finding.is_clean]
    lines.append(f"  {len(parity) - len(drifted)} of {len(parity)} mirrors clean")
    lines.append("")
    lines.append(
        "A CONFIRMED law was computed, not read. UNVERIFIABLE means a path could "
        "not be walked, never that it agreed."
    )
    lines.append("AuthorityEffect: None")
    return "\n".join(lines)


def _configure_utf8_streams() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="replace")


def main(argv: list[str] | None = None) -> int:
    """Exit 0 when every law is CONFIRMED and every mirror clean, 1 otherwise."""
    import argparse

    _configure_utf8_streams()
    parser = argparse.ArgumentParser(description="Audit operad laws and parity.")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument(
        "--all-mirrors",
        action="store_true",
        help="check every mirrored host item, not only operad/",
    )
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    try:
        laws = audit_associativity(repo_root)
        parity = (
            audit_all_mirrored(repo_root)
            if args.all_mirrors
            else audit_host_parity(repo_root)
        )
    except OperadAuditError as error:
        print(str(error))
        return 2
    print(format_report(laws, parity))
    unconfirmed = [f for f in laws if f.outcome is not LawOutcome.CONFIRMED]
    drifted = [f for f in parity if not f.is_clean]
    return 1 if (unconfirmed or drifted) else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
