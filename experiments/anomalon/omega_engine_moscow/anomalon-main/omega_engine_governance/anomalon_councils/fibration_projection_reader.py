"""Read the council fibration projection as data, so its claims can be checked.

`councils_fibration_projection.md` declares a fibration `pi: E -> B` from the
council estate onto 12 primary orchestrators, and states a fiber size for each.
It is referenced by no code anywhere in the tree, so nothing had ever checked
that a declared fiber size matches the members the same row enumerates. Two do
not: `glossa-council` declares 7 and lists 8, `oikonomia-council` declares 17
and lists 18.

The document is not wrong about everything, and that matters for reading it:
all 12 orchestrators resolve to real agent manifests, the 317 dossiers are
exactly 317, and the declared fibers do sum to the 90 the document states. The
defects are local, which is precisely why prose review never caught them --
every individual row looks plausible.

This module parses the table. It decides nothing and changes nothing;
`AuthorityEffect: None`.
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parents[2]
if __package__ in (None, "") and str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (  # noqa: E402
    FORMS_SUBPATH,
)

PROJECTION_DOC = Path(__file__).with_name("councils_fibration_projection.md")
AGENTS_DIR = ROOT_DIR / ".agents" / "agents"
DOSSIER_DIR = ROOT_DIR / FORMS_SUBPATH

# A table row: | **`name`** | ... | ... | ... | fiber | `member`, `member` ... |
_ROW = re.compile(r"^\|\s*\*\*`([\w-]+)`\*\*\s*\|")
_BACKTICKED = re.compile(r"`([^`]+)`")


class FibrationReadError(RuntimeError):
    """The projection document could not be read as a fibration table."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


@dataclass(frozen=True)
class Bundle:
    """One orchestrator row: what it declares, and what it enumerates."""

    orchestrator: str
    declared_fiber: int
    members: tuple[str, ...]

    @property
    def listed_fiber(self) -> int:
        return len(self.members)

    @property
    def agrees(self) -> bool:
        return self.declared_fiber == self.listed_fiber


def read_bundles(doc: Path | None = None) -> tuple[Bundle, ...]:
    path = Path(doc) if doc is not None else PROJECTION_DOC
    if not path.is_file():
        raise FibrationReadError(
            "DOC_MISSING", f"projection document is missing: {path}"
        )

    bundles: list[Bundle] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = _ROW.match(line)
        if not match:
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if len(cells) < 6:
            raise FibrationReadError(
                "ROW_SHAPE",
                f"row for {match.group(1)!r} has {len(cells)} cells, expected 6",
            )
        fiber_digits = re.search(r"(\d+)", cells[4])
        if fiber_digits is None:
            raise FibrationReadError(
                "FIBER_UNPARSEABLE",
                f"row for {match.group(1)!r} states no fiber size: {cells[4]!r}",
            )
        bundles.append(
            Bundle(
                orchestrator=match.group(1),
                declared_fiber=int(fiber_digits.group(1)),
                members=tuple(_BACKTICKED.findall(cells[5])),
            )
        )

    if not bundles:
        raise FibrationReadError(
            "NO_ROWS", f"no orchestrator rows found in {path.name}"
        )
    return tuple(bundles)

COUNCIL_PROFILES_DOC = (
    ROOT_DIR
    / ".agents"
    / "skills"
    / "governance-councils"
    / "references"
    / "council_profiles_and_biases.md"
)


def agent_manifest_names(agents_dir: Path | None = None) -> frozenset[str]:
    directory = Path(agents_dir) if agents_dir is not None else AGENTS_DIR
    if not directory.is_dir():
        raise FibrationReadError(
            "AGENTS_DIR_MISSING", f"agent manifest directory is missing: {directory}"
        )
    names = set(path.stem for path in directory.glob("*.md"))
    if COUNCIL_PROFILES_DOC.is_file():
        text = COUNCIL_PROFILES_DOC.read_text(encoding="utf-8")
        for match in re.finditer(
            r"^###\s*\d+\.\s*([A-Za-z]+)\s+Council", text, re.MULTILINE
        ):
            names.add(f"{match.group(1).lower()}-council")
    return frozenset(names)


def dossier_count(dossier_dir: Path | None = None) -> int:
    directory = Path(dossier_dir) if dossier_dir is not None else DOSSIER_DIR
    if not directory.is_dir():
        raise FibrationReadError(
            "DOSSIER_DIR_MISSING", f"dossier directory is missing: {directory}"
        )
    return len(list(directory.rglob("*.yaml"))) + len(list(directory.rglob("*.yml")))


def main() -> int:
    bundles = read_bundles()
    agents = agent_manifest_names()
    print("council fibration projection")
    print(f"  orchestrator bundles : {len(bundles)}")
    print(f"  declared fiber total : {sum(b.declared_fiber for b in bundles)}")
    print(f"  listed member total  : {sum(b.listed_fiber for b in bundles)}")
    disagreeing = [b for b in bundles if not b.agrees]
    print(f"  rows that disagree   : {len(disagreeing)}")
    for bundle in disagreeing:
        print(
            f"    {bundle.orchestrator}: declares {bundle.declared_fiber}, "
            f"lists {bundle.listed_fiber}"
        )
    unresolved = [b.orchestrator for b in bundles if b.orchestrator not in agents]
    print(f"  orchestrators without a manifest : {len(unresolved)}")
    print(f"  council member dossiers          : {dossier_count()}")
    print()
    print("AuthorityEffect: None. This reports the document; it decides nothing.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
