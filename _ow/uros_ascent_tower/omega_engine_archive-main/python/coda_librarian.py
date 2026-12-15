"""CODA estate inventory + paper publication audit (diagnostic only).

Schemas:
  - omega.coda_estate_census.v1
  - omega.coda_paper_check.v1

AuthorityEffect: None

Does not edit papers, mint release authority, or upgrade proof status.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from datetime import date, datetime, timezone
from pathlib import Path
from typing import Any, Iterable, Optional, Sequence

SCHEMA_VERSION = "omega.coda_estate_census.v1"
PAPER_CHECK_SCHEMA = "omega.coda_paper_check.v1"
AUTHORITY_EFFECT = "None"

# Canonical estate root after the operator rename.
ESTATE_CANDIDATES = (Path("omega_engine/research/published/001_coda"),)

# Expected top-level tower / book directories under the estate.
TOWER_DIRS = (
    "coda_foc",
    "coda_fda",
    "coda_mur",
    "coda_or",
    "coda_cs",
    "coda_a",
    "gtla",
    "coda_q",
)
GTOC_DIR = "gtoc"
BOOK_DIR = "009_coda"
# Flat §5c layout puts each tower layer's math spine + theorem ledger under here.
SPINES_DIR = "_spines"

LAYER_CORE_FILES = ("paper.md", "math_spine.md", "theorem_ledger.md")
GTLA_LOGICAL_ID = "gtla"
GTLA_PACKAGE_DIR = "007_gtla"
GTLA_PAPER_NAME = "007_gtla.md"
GTLA_LEDGER_NAME = "007_gtla_claim_ledger.md"
GTLA_SPINE_PATH = Path("docs/mathematical_spine.md")

# Publish-facing paper identity / primitives / link policy (shared compliance).
PASS = "PASS"
REPAIRABLE = "REPAIRABLE"
BLOCKED = "BLOCKED"
NOT_APPLICABLE = "NOT_APPLICABLE"

PRIMITIVES_HEADING = re.compile(
    r"^##\s+(Omega Engine Primitives|Mechanism inventory)\s*$",
    re.IGNORECASE | re.MULTILINE,
)

# Required slot labels (case-insensitive match on first table column).
REQUIRED_PRIMITIVE_SLOTS = (
    "Primitive Differences",
    "Carriers / Structure",
    "Cochain complex",
    "Coboundary maps",
    "ZeroRel",
    "Licensed repairs / operator family",
    "Quotient / Q1",
    "Residuals",
    "Witnesses",
    "Observers / profiles",
    "Anomalons",
    "CompletionLaw",
    "Terminal / route",
    "AuthorityEffect",
)

TYPED_ABSENCE = {
    "N/A",
    "NA",
    "OPEN",
    "ORACLENEEDED",
    "NOT_APPLICABLE",
    "ABSENT",
    "DEFERRED",
}

# Research-paper layout / filename discipline (Omega research system invariants).
# Dual-accepted shapes (compliance §5c, 2026-07-25):
#   nested: published/{program}/{paper_slug}/{stem}.md
#   flat:   published/{program}/{stem}.md  (+ companions at same root)
SNAKE_SEGMENT_RE = re.compile(r"^[a-z0-9]+(?:_[a-z0-9]+)*$")
SNAKE_FILENAME_RE = re.compile(r"^[a-z0-9]+(?:_[a-z0-9]+)*\.md$")
# Allow optional trailing _vN_N version segment on paper filenames only when policy later tightens.
PUBLISHED_ROOT = Path("omega_engine/research/published")
DEFAULT_AUTHOR = "Jeremy H. Carroll"
# Control / non-primary MD allowed at programme root (flat layout)
FLAT_ROOT_NON_PAPER_NAMES = frozenset(
    {
        "readme.md",
        "readme_workspace.md",
        "gtoc_k_convention_master_table.md",
    }
)

# Required minimum sections (heading or strong lead-in). Coda-librarian owns Reference quality.
REQUIRED_PAPER_SECTIONS = (
    ("title", re.compile(r"(?im)^#\s+\S+|^Title\s*:")),
    (
        "subtitle",
        re.compile(
            r"(?im)^##\s+Subtitle\b|^Subtitle\s*:|\*\*Subtitle\*\*|^-\s*\*\*Subtitle\*\*|\*\*Subtitle:\*\*"
        ),
    ),
    (
        "paper_metadata",
        re.compile(r"(?im)^##\s+Paper\s*Meta.?Data\b|^Author\s*:|^\*\*Author"),
    ),
    (
        "abstract",
        re.compile(r"(?im)^##\s+Abstract\b|^\*\*Abstract\.\*\*|^>\s*\*\*Abstract"),
    ),
    (
        "why_researcher_should_care",
        re.compile(
            r"(?im)^##\s+Why a researcher should care\b|"
            r"^\*\*Why a researcher should care\.\*\*|"
            r"^##\s+Why a researcher"
        ),
    ),
    (
        "falsifiability",
        re.compile(r"(?im)^##\s+Falsifiability\b|^\*\*Falsifiability\.\*\*"),
    ),
    ("references", re.compile(r"(?im)^##\s+References\b")),
)

YAML_FRONTMATTER_RE = re.compile(r"(?ms)\A---\s*\n.*?\n---\s*\n")
CHANGELOG_IN_BODY_RE = re.compile(
    r"(?im)^##\s+(Changelog|Change\s*log|Version history)\b|"
    r"^###\s+v\d+\.\d+",
)

# Markdown link: [text](target)
MD_LINK_RE = re.compile(r"(?<!!)\[[^\]]*\]\(([^)]+)\)")
# Bare path-ish tokens that must not appear as publish-facing URIs.
# Keep patterns tight to avoid LaTeX (`p:\operatorname`) and prose false positives.
REPO_PATH_RE = re.compile(
    r"(?i)(?<![A-Za-z0-9_])("
    r"(?:\.agents|\.claude|\.codex|\.grok)/[A-Za-z0-9_./\\-]+"
    r"|omega_engine/(?:research|crates|lean4|src|products)/[A-Za-z0-9_./\\-]+"
    r"|(?:[A-Za-z]:\\(?:Users|home|tmp|var|Windows|src|source|repos)[^\s)\]`\"']*)"
    r"|(?:/(?:home|Users|tmp|var|etc)/[A-Za-z0-9_./\\-]+)"
    r"|(?:file://[^\s)\]`\"']+|sandbox:[^\s)\]`\"']+)"
    r")"
)
DATE_RE = re.compile(r"\b(20\d{2}-\d{2}-\d{2})\b")
H1_RE = re.compile(r"(?m)^#\s+(.+?)\s*$")
FRONTMATTER_TITLE_RE = re.compile(
    r"(?ms)\A---\s*\n(.*?)\n---",
)
YAML_TITLE_RE = re.compile(r"(?m)^title:\s*[\"']?(.+?)[\"']?\s*$")
MECH_CLAIM_RE = re.compile(
    r"(?i)\b(MECHANIZED|lake\s+build|#print\s+axioms|\.lean\b|lean4/|Paper[A-Z]{2,}\d+)",
)
LEAN_PATH_RE = re.compile(
    r"(?:omega_engine/)?lean4/[A-Za-z0-9_./\-]+\.lean|"
    r"`([A-Za-z0-9_./\-]+\.lean)`|"
    r"\b(Paper[A-Z]{2,}\d+[A-Za-z0-9_/]*)\b",
)


class CodaLibrarianError(RuntimeError):
    """Typed refusal for CODA estate helper."""


@dataclass
class CheckFinding:
    code: str
    severity: str  # PASS is never used here; REPAIRABLE | BLOCKED | INFO
    message: str
    path: str = ""
    evidence: str = ""

    def to_dict(self) -> dict[str, str]:
        return asdict(self)


@dataclass
class GateResult:
    name: str
    verdict: str
    findings: list[CheckFinding] = field(default_factory=list)
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "verdict": self.verdict,
            "findings": [f.to_dict() for f in self.findings],
            "details": self.details,
        }


def _utc_now() -> str:
    return (
        datetime.now(timezone.utc)
        .replace(microsecond=0)
        .isoformat()
        .replace("+00:00", "Z")
    )


def resolve_estate_root(repo_root: Path, estate: Optional[Path] = None) -> Path:
    if estate is not None:
        root = estate.resolve()
        if not root.is_dir():
            raise CodaLibrarianError(f"CODA estate root missing: {root}")
        return root
    repo_root = repo_root.resolve()
    for rel in ESTATE_CANDIDATES:
        candidate = (repo_root / rel).resolve()
        if candidate.is_dir():
            return candidate
    tried = ", ".join(str(repo_root / r) for r in ESTATE_CANDIDATES)
    raise CodaLibrarianError(f"CODA estate root missing; tried: {tried}")


def _rel(path: Path, base: Path) -> str:
    try:
        return path.relative_to(base).as_posix()
    except ValueError:
        return path.as_posix()


def _list_md(dir_path: Path) -> list[str]:
    if not dir_path.is_dir():
        return []
    return sorted(
        p.name for p in dir_path.iterdir() if p.is_file() and p.suffix.lower() == ".md"
    )


def _is_current_discovery_excluded(path: Path) -> bool:
    parts = tuple(part.casefold() for part in path.parts)
    return any(
        parts[index : index + 2] in {("docs", "archive"), ("docs", "support")}
        for index in range(max(0, len(parts) - 1))
    )


def resolve_logical_layer_paper(estate_root: Path, logical_id: str) -> Optional[Path]:
    """Resolve one logical tower id without guessing alternate GTLA carriers."""
    if logical_id == GTLA_LOGICAL_ID:
        paper = estate_root / GTLA_PACKAGE_DIR / GTLA_PAPER_NAME
        return paper if paper.is_file() else None

    flat_paper = estate_root / f"{logical_id}.md"
    if flat_paper.is_file():
        return flat_paper
    nested_paper = estate_root / logical_id / "paper.md"
    return nested_paper if nested_paper.is_file() else None


def census_estate(
    repo_root: Path,
    *,
    estate: Optional[Path] = None,
) -> dict[str, Any]:
    """Return a structural census of the CODA publication estate."""
    estate_root = resolve_estate_root(repo_root, estate)
    findings: list[dict[str, str]] = []
    layers: list[dict[str, Any]] = []

    for name in TOWER_DIRS:
        if name == GTLA_LOGICAL_ID:
            nested_dir = estate_root / GTLA_PACKAGE_DIR
            paper = nested_dir / GTLA_PAPER_NAME
            core_paths = {
                "paper.md": paper,
                "math_spine.md": nested_dir / GTLA_SPINE_PATH,
                "theorem_ledger.md": nested_dir / GTLA_LEDGER_NAME,
            }
            present = nested_dir.is_dir()
            entry = {
                "id": name,
                "kind": "tower_layer",
                "layout_shape": "nested" if present else "absent",
                "present": present,
                "core_files": {
                    core: path.is_file() for core, path in core_paths.items()
                },
                "markdown_files": _list_md(nested_dir),
            }
            if not present:
                findings.append(
                    {
                        "severity": "blocking",
                        "code": "MISSING_LAYER_DIR",
                        "message": (
                            "expected mapped tower layer missing "
                            f"({GTLA_PACKAGE_DIR}/{GTLA_PAPER_NAME}): {name}"
                        ),
                    }
                )
            else:
                for core, path in core_paths.items():
                    if not path.is_file():
                        findings.append(
                            {
                                "severity": "warning",
                                "code": "MISSING_LAYER_CORE",
                                "message": (
                                    f"{name}: {core} missing at "
                                    f"{_rel(path, estate_root)}"
                                ),
                            }
                        )
            layers.append(entry)
            continue

        flat_paper = estate_root / f"{name}.md"
        nested_dir = estate_root / name
        spine_dir = estate_root / SPINES_DIR / name
        is_flat = flat_paper.is_file()
        entry: dict[str, Any] = {
            "id": name,
            "kind": "tower_layer",
            "layout_shape": (
                "flat" if is_flat else ("nested" if nested_dir.is_dir() else "absent")
            ),
            "present": is_flat or nested_dir.is_dir(),
            "core_files": {},
            "markdown_files": [],
        }
        if is_flat:
            # Flat §5c layout: paper at programme root; math spine + theorem
            # ledger live under _spines/{name}/.
            entry["core_files"] = {
                "paper.md": True,
                "math_spine.md": (spine_dir / "math_spine.md").is_file(),
                "theorem_ledger.md": (spine_dir / "theorem_ledger.md").is_file(),
            }
            for core, present in entry["core_files"].items():
                if not present:
                    findings.append(
                        {
                            "severity": "warning",
                            "code": "MISSING_LAYER_CORE",
                            "message": f"{name}: {core} missing (flat layout)",
                        }
                    )
            entry["markdown_files"] = sorted(
                p.name for p in estate_root.glob(f"{name}*.md") if p.is_file()
            )
            layers.append(entry)
            continue
        if not nested_dir.is_dir():
            findings.append(
                {
                    "severity": "blocking",
                    "code": "MISSING_LAYER_DIR",
                    "message": (
                        f"expected tower layer missing (flat {name}.md or "
                        f"nested {name}/): {name}"
                    ),
                }
            )
            layers.append(entry)
            continue
        for core in LAYER_CORE_FILES:
            p = nested_dir / core
            entry["core_files"][core] = p.is_file()
            if not p.is_file():
                findings.append(
                    {
                        "severity": "warning",
                        "code": "MISSING_LAYER_CORE",
                        "message": f"{name}/{core} missing",
                    }
                )
        entry["markdown_files"] = _list_md(nested_dir)
        layers.append(entry)

    gtoc = estate_root / GTOC_DIR
    gtoc_flat = estate_root / f"{GTOC_DIR}.md"
    gtoc_is_flat = gtoc_flat.is_file()
    gtoc_entry: dict[str, Any] = {
        "id": GTOC_DIR,
        "kind": "gtoc_controls",
        "layout_shape": (
            "flat" if gtoc_is_flat else ("nested" if gtoc.is_dir() else "absent")
        ),
        "present": gtoc_is_flat or gtoc.is_dir(),
        "degree_papers": [],
        "control_files": [],
    }
    if gtoc_is_flat:
        gtoc_entry["control_files"] = sorted(
            p.name for p in estate_root.glob(f"{GTOC_DIR}*.md") if p.is_file()
        )
    elif gtoc.is_dir():
        gtoc_entry["control_files"] = _list_md(gtoc)
        for child in sorted(gtoc.iterdir()):
            if child.is_dir() and not child.name.startswith("_"):
                gtoc_entry["degree_papers"].append(
                    {
                        "id": child.name,
                        "markdown_files": _list_md(child),
                        "has_claim_ledger": any(
                            p.name.endswith("_claim_ledger.md")
                            for p in child.glob("*.md")
                        ),
                    }
                )
    else:
        findings.append(
            {
                "severity": "blocking",
                "code": "MISSING_GTOC_DIR",
                "message": f"expected {GTOC_DIR}.md (flat) or {GTOC_DIR}/ (nested) under estate",
            }
        )

    book = estate_root / BOOK_DIR
    book_entry: dict[str, Any] = {
        "id": BOOK_DIR,
        "kind": "principia_book",
        "present": book.is_dir(),
        "control_docs": [],
        "draft_tree_present": False,
        "registry_present": False,
        "claims_jsonl_present": False,
        "generated_ledgers_present": False,
    }
    if book.is_dir():
        book_entry["control_docs"] = _list_md(book)
        draft = book / "principia_anomalonica"
        book_entry["draft_tree_present"] = draft.is_dir()
        reg = draft / "registry"
        book_entry["registry_present"] = reg.is_dir()
        book_entry["claims_jsonl_present"] = (reg / "claims.jsonl").is_file()
        gen = reg / "generated"
        book_entry["generated_ledgers_present"] = gen.is_dir() and any(gen.glob("*.md"))
        if not book_entry["claims_jsonl_present"]:
            findings.append(
                {
                    "severity": "warning",
                    "code": "MISSING_CLAIMS_JSONL",
                    "message": "009_coda/principia_anomalonica/registry/claims.jsonl missing",
                }
            )
    else:
        findings.append(
            {
                "severity": "blocking",
                "code": "MISSING_BOOK_DIR",
                "message": f"expected {BOOK_DIR}/ under estate",
            }
        )

    readme = estate_root / "README.md"
    if not readme.is_file():
        findings.append(
            {
                "severity": "warning",
                "code": "MISSING_ESTATE_README",
                "message": "001_coda/README.md missing",
            }
        )

    blocking = sum(1 for f in findings if f["severity"] == "blocking")
    warnings = sum(1 for f in findings if f["severity"] == "warning")

    return {
        "schema_version": SCHEMA_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "accessed_at": _utc_now(),
        "estate_root": _rel(estate_root, repo_root.resolve()),
        "readme_present": readme.is_file(),
        "layers": layers,
        "gtoc": gtoc_entry,
        "book": book_entry,
        "findings": findings,
        "blocking_count": blocking,
        "warning_count": warnings,
        "disclaimers": [
            "Census is structural only; not claim truth or proof status.",
            "No AuthorityEffect; does not authorize publication or promotion.",
            "Editing and publication still route through GTOC paper pipeline + human promotion.",
        ],
    }


def write_census(path: Path, census: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(census, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )


# ---------------------------------------------------------------------------
# Paper identity / links / primitives
# ---------------------------------------------------------------------------


def normalize_title(text: str) -> str:
    """Trim heading syntax and collapse whitespace; preserve case and punctuation."""
    s = text.strip()
    s = re.sub(r"^#+\s*", "", s)
    s = re.sub(r"\*+", "", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def extract_h1(text: str) -> Optional[str]:
    m = H1_RE.search(text)
    return normalize_title(m.group(1)) if m else None


def extract_frontmatter_title(text: str) -> Optional[str]:
    m = FRONTMATTER_TITLE_RE.match(text)
    if not m:
        return None
    block = m.group(1)
    tm = YAML_TITLE_RE.search(block)
    return normalize_title(tm.group(1)) if tm else None


def extract_dates(text: str) -> list[str]:
    return DATE_RE.findall(text)


def parse_iso_date(value: str) -> Optional[date]:
    try:
        return date.fromisoformat(value)
    except ValueError:
        return None


def _readme_primary_paper_refs(readme_text: str) -> list[str]:
    """Collect primary-paper path or title references from a README."""
    refs: list[str] = []
    for pat in (
        r"(?im)^\s*[-*]\s*primary[- ]paper\s*:\s*`?([^`\n]+)`?",
        r"(?im)^\s*primary[- ]paper\s*:\s*`?([^`\n]+)`?",
        r"(?im)^\s*[-*]\s*paper\s*:\s*`?([^`\n]+\.md)`?",
        r"(?im)primary\s+paper\s+(?:is|at|:)\s*`?([^`\n]+)`?",
    ):
        for m in re.finditer(pat, readme_text):
            refs.append(normalize_title(m.group(1).strip().strip("\"'")))
    # Markdown links to *.md
    for m in MD_LINK_RE.finditer(readme_text):
        target = m.group(1).strip()
        if target.endswith(".md") and not target.startswith("#"):
            refs.append(normalize_title(Path(target).name))
    # Control / non-primary MD (README, workspace, K-convention table) are not
    # primary-paper references, even when linked from a programme README.
    refs = [r for r in refs if Path(r).name.lower() not in FLAT_ROOT_NON_PAPER_NAMES]
    return refs


def _ledger_identity(ledger_text: str) -> list[str]:
    ids: list[str] = []
    h1 = extract_h1(ledger_text)
    if h1:
        ids.append(h1)
    for pat in (
        r"(?im)^\s*paper\s*(?:title|id|name)\s*:\s*(.+)$",
        r"(?im)^\s*[-*]\s*paper\s*:\s*(.+)$",
        r"(?im)^\s*source\s*paper\s*:\s*(.+)$",
    ):
        for m in re.finditer(pat, ledger_text):
            ids.append(normalize_title(m.group(1)))
    return ids


def _companion_paths(paper: Path) -> dict[str, Optional[Path]]:
    parent = paper.parent
    stem = paper.stem
    candidates = {
        "readme": parent / "README.md",
        "ledger": None,
        "math_spine": parent / "math_spine.md",
        "theorem_ledger": parent / "theorem_ledger.md",
    }
    for name in (
        f"{stem}_claim_ledger.md",
        "claim_ledger.md",
        "theorem_ledger.md",
    ):
        p = parent / name
        if p.is_file():
            candidates["ledger"] = p
            break
    # also accept sibling *claim_ledger.md
    if candidates["ledger"] is None:
        for p in sorted(parent.glob("*claim_ledger.md")):
            candidates["ledger"] = p
            break
    return candidates


def is_allowed_link_target(target: str) -> bool:
    """Return True when a publish-facing Markdown link target is allowed."""
    t = target.strip()
    if not t:
        return False
    # strip optional title: url "title"
    if " " in t and not t.startswith("<"):
        t = t.split()[0]
    t = t.strip("<>")
    if t.startswith("#"):
        return True
    lower = t.lower()
    if lower.startswith("https://") or lower.startswith("http://"):
        return True
    if lower.startswith("doi:") or "doi.org/" in lower or "zenodo.org/" in lower:
        return True
    # mailto and pure anchors already handled; block the rest for publish-facing
    return False


def find_forbidden_publish_links(text: str) -> list[tuple[int, str, str]]:
    """Return (line_no, kind, evidence) for blocked local/repo links and paths."""
    hits: list[tuple[int, str, str]] = []
    lines = text.splitlines()
    for i, line in enumerate(lines, 1):
        # skip fenced code for path heuristics? still scan links inside
        for m in MD_LINK_RE.finditer(line):
            target = m.group(1).strip()
            if not is_allowed_link_target(target):
                hits.append((i, "MD_LINK", target[:200]))
        for m in REPO_PATH_RE.finditer(line):
            tok = m.group(1)
            # allow inside backticks for non-link path mentions? Spec says
            # "contains no local or repository links" and "raw .agents/..." paths.
            hits.append((i, "RAW_PATH", tok[:200]))
    return hits


def extract_primitives_table(text: str) -> Optional[dict[str, str]]:
    """Parse the first Mechanism/Primitives markdown table into slot→value."""
    m = PRIMITIVES_HEADING.search(text)
    if not m:
        return None
    rest = text[m.end() :]
    # stop at next ## heading
    next_h = re.search(r"(?m)^##\s+", rest)
    section = rest[: next_h.start()] if next_h else rest
    rows: dict[str, str] = {}
    for line in section.splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) < 2:
            continue
        key, val = cells[0], cells[1]
        if re.match(r"^:?-+:?$", key.replace(" ", "")) or key.lower() in {
            "slot",
            "concept",
            "item",
            "field",
            "primitive",
        }:
            continue
        if re.match(r"^:?-+:?$", val.replace(" ", "")):
            continue
        rows[key] = val
    return rows


def _slot_matches(required: str, present_keys: Iterable[str]) -> bool:
    req = required.lower()
    for key in present_keys:
        k = key.lower()
        if req in k or k in req:
            return True
        # flexible aliases
        aliases = {
            "primitive differences": ("primitive difference", "primdiff"),
            "carriers / structure": ("carrier", "structure"),
            "cochain complex": ("cochain", "c^0", "c0"),
            "coboundary maps": ("coboundary", "d0", "d₁", "d1"),
            "zerorel": ("zero rel", "zero_rel", "zero-rel"),
            "licensed repairs / operator family": (
                "licensed repair",
                "operator family",
                "operad",
            ),
            "quotient / q1": ("quotient", "q1", "q¹"),
            "residuals": ("residual", "phi1", "phi¹", "gamma2", "γ2"),
            "witnesses": ("witness",),
            "observers / profiles": ("observer", "profile"),
            "anomalons": ("anomalon",),
            "completionlaw": ("completion law", "completion_law"),
            "terminal / route": ("terminal", "route"),
            "authorityeffect": ("authority effect", "authority_effect"),
        }
        for a in aliases.get(req, ()):
            if a in k:
                return True
    return False


def _value_ok(val: str) -> bool:
    v = val.strip()
    if not v or v in {"-", "—", "–", "?"}:
        return False
    # forbid invented PROVEN theater without typed absence alternative
    if v.upper() == "PROVEN":
        return False
    return True


def check_primitives_box(text: str) -> GateResult:
    findings: list[CheckFinding] = []
    # placement: after title/date/status, before abstract / first load-bearing
    m = PRIMITIVES_HEADING.search(text)
    if not m:
        findings.append(
            CheckFinding(
                "MISSING_PRIMITIVES_BOX",
                BLOCKED,
                "paper lacks ## Omega Engine Primitives (or Mechanism inventory) section",
            )
        )
        return GateResult("primitives", BLOCKED, findings)

    # crude placement: heading should appear before abstract / first theorem-like H2
    head_pos = m.start()
    abstract = re.search(r"(?im)^##\s+Abstract\b", text)
    if abstract and abstract.start() < head_pos:
        findings.append(
            CheckFinding(
                "PRIMITIVES_AFTER_ABSTRACT",
                REPAIRABLE,
                "Primitives box appears after Abstract; expected before abstract/results",
            )
        )

    table = extract_primitives_table(text)
    if not table:
        findings.append(
            CheckFinding(
                "PRIMITIVES_TABLE_MISSING",
                BLOCKED,
                "Primitives section has no parseable Markdown table with bindings",
            )
        )
        return GateResult("primitives", BLOCKED, findings, {"heading": m.group(1)})

    missing: list[str] = []
    blank: list[str] = []
    for slot in REQUIRED_PRIMITIVE_SLOTS:
        if not _slot_matches(slot, table.keys()):
            missing.append(slot)
            continue
        # find value
        for k, v in table.items():
            if _slot_matches(slot, [k]):
                if not _value_ok(v):
                    blank.append(slot)
                break

    for slot in missing:
        findings.append(
            CheckFinding(
                "MISSING_PRIMITIVE_SLOT",
                BLOCKED,
                f"Primitives table missing required slot: {slot}",
            )
        )
    for slot in blank:
        findings.append(
            CheckFinding(
                "BLANK_OR_INVALID_PRIMITIVE",
                BLOCKED,
                f"Primitives slot has empty/invalid binding (use N/A|OPEN|OracleNeeded if unused): {slot}",
            )
        )

    # Residuals should mention Phi1/Gamma2 distinction somewhere in value
    for k, v in table.items():
        if _slot_matches("Residuals", [k]):
            if not re.search(
                r"(?i)(phi\s*1|phi1|φ\s*1|phi¹|gamma\s*2|gamma2|γ\s*2)", v
            ):
                if v.strip().upper() not in TYPED_ABSENCE:
                    findings.append(
                        CheckFinding(
                            "RESIDUAL_PHI_GAMMA_UNSPLIT",
                            REPAIRABLE,
                            "Residuals binding should distinguish Phi1 from Gamma2 (or typed absence)",
                            evidence=v[:120],
                        )
                    )
            break

    verdict = PASS
    if any(f.severity == BLOCKED for f in findings):
        verdict = BLOCKED
    elif findings:
        verdict = REPAIRABLE
    return GateResult(
        "primitives",
        verdict,
        findings,
        {"slots_present": list(table.keys()), "slot_count": len(table)},
    )


def check_identity_and_path(
    paper: Path,
    repo_root: Path,
    *,
    today: Optional[date] = None,
) -> GateResult:
    findings: list[CheckFinding] = []
    today = today or date.today()
    if not paper.is_file():
        findings.append(
            CheckFinding("PAPER_MISSING", BLOCKED, f"paper path not found: {paper}")
        )
        return GateResult("identity", BLOCKED, findings)

    text = paper.read_text(encoding="utf-8", errors="replace")
    h1 = extract_h1(text)
    fm_title = extract_frontmatter_title(text)
    companions = _companion_paths(paper)
    titles: dict[str, str] = {}
    if h1:
        titles["h1"] = h1
    if fm_title:
        titles["frontmatter"] = fm_title

    readme_path = companions["readme"]
    if readme_path and readme_path.is_file():
        rtext = readme_path.read_text(encoding="utf-8", errors="replace")
        refs = _readme_primary_paper_refs(rtext)
        # title-like refs (not pure filenames) and filename refs
        paper_name = paper.name
        paper_rel = _rel(paper.resolve(), repo_root.resolve())
        path_refs = [r for r in refs if r.endswith(".md") or "/" in r or "\\" in r]
        title_refs = [r for r in refs if r not in path_refs]
        if title_refs:
            titles["readme"] = title_refs[0]
        # path agreement with every present declaration
        if path_refs:
            norm_paths = {normalize_title(p).replace("\\", "/") for p in path_refs}
            if len(norm_paths) > 1:
                findings.append(
                    CheckFinding(
                        "PATH_AMBIGUOUS",
                        REPAIRABLE,
                        "README declares multiple distinct primary-paper paths",
                        evidence="; ".join(sorted(norm_paths))[:300],
                    )
                )
            matches = [
                p
                for p in norm_paths
                if paper_name == Path(p).name
                or paper_rel.endswith(p.replace("\\", "/"))
                or p.replace("\\", "/").endswith(paper_name)
            ]
            if not matches:
                findings.append(
                    CheckFinding(
                        "PATH_CONTRADICTION",
                        BLOCKED,
                        "README primary-paper path contradicts actual paper path",
                        evidence=f"actual={paper_rel}; declared={';'.join(sorted(norm_paths))}",
                    )
                )

    ledger = companions["ledger"]
    if ledger and ledger.is_file():
        ltext = ledger.read_text(encoding="utf-8", errors="replace")
        lids = _ledger_identity(ltext)
        if lids:
            titles["ledger"] = lids[0]

    # Title agreement across present sources
    present = list(titles.items())
    if not h1:
        findings.append(CheckFinding("MISSING_H1", BLOCKED, "paper has no H1 title"))

    def _title_equivalent(a: str, b: str) -> bool:
        if a == b:
            return True

        # ledger titles often append "Claim Ledger" / "— Claim Ledger"
        def norm(s: str) -> str:
            s2 = re.sub(r"(?i)[\s—\-]*claim\s+ledger\s*$", "", s).strip()
            s2 = re.sub(r"(?i)[\s—\-]*change\s+log\s*$", "", s2).strip()
            return s2

        return norm(a) == norm(b) or a in b or b in a

    if len(present) >= 2:
        base_key, base_val = present[0]
        for key, val in present[1:]:
            if _title_equivalent(base_val, val):
                continue
            # filename-only mismatches are path issues
            if val.endswith(".md") or base_val.endswith(".md"):
                continue
            findings.append(
                CheckFinding(
                    "TITLE_MISMATCH",
                    BLOCKED,
                    f"title disagreement between {base_key} and {key}",
                    evidence=f"{base_key}={base_val!r}; {key}={val!r}",
                )
            )

    # Dates
    paper_dates = extract_dates(text[:4000])  # header region bias
    header = "\n".join(text.splitlines()[:80])
    header_dates = extract_dates(header)
    use_dates = header_dates or paper_dates[:3]
    parsed: list[date] = []
    for d in use_dates:
        pd = parse_iso_date(d)
        if pd is None:
            findings.append(
                CheckFinding("DATE_INVALID", BLOCKED, f"invalid date token: {d}")
            )
        else:
            if pd > today:
                findings.append(
                    CheckFinding(
                        "DATE_IN_FUTURE",
                        BLOCKED,
                        f"date {d} is in the future relative to {today.isoformat()}",
                    )
                )
            parsed.append(pd)

    # companion date agreement
    companion_dates: list[str] = []
    for label in ("ledger", "readme"):
        p = companions.get(label)
        if p and isinstance(p, Path) and p.is_file():
            companion_dates.extend(
                extract_dates(p.read_text(encoding="utf-8", errors="replace")[:2000])
            )
    if use_dates and companion_dates:
        paper_set = set(use_dates)
        comp_set = set(companion_dates)
        if (
            paper_set.isdisjoint(comp_set)
            and len(comp_set) == 1
            and len(paper_set) == 1
        ):
            findings.append(
                CheckFinding(
                    "DATE_MISMATCH",
                    REPAIRABLE,
                    "paper header date and companion record dates disagree",
                    evidence=f"paper={sorted(paper_set)}; companions={sorted(comp_set)}",
                )
            )

    if not use_dates:
        findings.append(
            CheckFinding(
                "DATE_MISSING",
                REPAIRABLE,
                "no YYYY-MM-DD date found in paper header region",
            )
        )

    verdict = PASS
    if any(f.severity == BLOCKED for f in findings):
        verdict = BLOCKED
    elif findings:
        verdict = REPAIRABLE
    return GateResult(
        "identity",
        verdict,
        findings,
        {
            "titles": titles,
            "dates": use_dates,
            "paper": _rel(paper.resolve(), repo_root.resolve()),
            "companions": {
                k: (
                    _rel(v.resolve(), repo_root.resolve())
                    if isinstance(v, Path) and v.is_file()
                    else None
                )
                for k, v in companions.items()
            },
        },
    )


def _is_snake_segment(name: str) -> bool:
    return bool(SNAKE_SEGMENT_RE.fullmatch(name))


def _is_snake_md_filename(name: str) -> bool:
    return bool(SNAKE_FILENAME_RE.fullmatch(name))


def _has_forbidden_path_chars(name: str) -> bool:
    # Allowed: a-z, 0-9, underscore (snake). Hyphen is permitted by operator
    # only when still lowercase alphanumeric segments; reject other specials.
    return bool(re.search(r"[^a-z0-9_\-.]", name)) or bool(re.search(r"[A-Z]", name))


def check_research_layout(paper: Path, repo_root: Path) -> GateResult:
    """Enforce Omega research path, companion files, MD header, and min sections.

    AuthorityEffect: None. Diagnostic only.
    """
    findings: list[CheckFinding] = []
    details: dict[str, Any] = {}
    if not paper.is_file():
        return GateResult(
            "research_layout",
            BLOCKED,
            [CheckFinding("PAPER_MISSING", BLOCKED, f"paper not found: {paper}")],
        )

    try:
        rel = paper.resolve().relative_to(repo_root.resolve())
    except ValueError:
        rel = paper
    details["paper"] = rel.as_posix() if isinstance(rel, Path) else str(rel)

    # --- 1. Path naming: dual-accept nested slug dir OR flat programme root ---
    parts = Path(details["paper"]).parts
    # nested needs ≥5 parts; flat is omega_engine/research/published/{program}/{file}.md (5 parts)
    if len(parts) < 5 or parts[0:3] != ("omega_engine", "research", "published"):
        findings.append(
            CheckFinding(
                "LAYOUT_OUTSIDE_PUBLISHED",
                BLOCKED,
                "paper must live under omega_engine/research/published/{program}/ "
                "(flat root or nested {paper_slug}/)",
                evidence=details["paper"],
            )
        )
    else:
        # published/{program}/.../{file}.md
        # program is the first segment under published.
        # Intermediate estate layers (e.g. 001_coda/009_coda/) are allowed path segments.
        program = parts[3]
        paper_dir = paper.parent.name
        filename = paper.name
        parent = paper.parent
        program_root = (repo_root / PUBLISHED_ROOT / program).resolve()
        try:
            is_flat = parent.resolve() == program_root
        except OSError:
            is_flat = parent == (repo_root / PUBLISHED_ROOT / program)
        mid_segments = list(parts[4:-2]) if len(parts) > 5 else []
        details["program"] = program
        details["paper_dir"] = paper_dir
        details["filename"] = filename
        details["mid_segments"] = mid_segments
        details["layout_shape"] = "flat" if is_flat else "nested"

        for label, seg in (
            ("program", program),
            *[("mid", m) for m in mid_segments],
        ):
            if not re.fullmatch(r"[a-z0-9]+(?:_[a-z0-9]+)*", seg):
                findings.append(
                    CheckFinding(
                        "LAYOUT_BAD_PATH_CHARS",
                        BLOCKED,
                        f"{label} segment must be lowercase snake_case [a-z0-9_]: {seg}",
                    )
                )
        if not is_flat and not re.fullmatch(r"[a-z0-9]+(?:_[a-z0-9]+)*", paper_dir):
            findings.append(
                CheckFinding(
                    "LAYOUT_BAD_PATH_CHARS",
                    BLOCKED,
                    f"paper_dir segment must be lowercase snake_case [a-z0-9_]: {paper_dir}",
                )
            )
        if not re.fullmatch(r"[a-z0-9]+(?:_[a-z0-9]+)*\.md", filename):
            findings.append(
                CheckFinding(
                    "LAYOUT_BAD_FILENAME",
                    BLOCKED,
                    f"paper filename must be lowercase snake_case .md: {filename}",
                )
            )

        stem = Path(filename).stem
        details["stem"] = stem

        if is_flat:
            # Flat: companions beside paper; multiple primaries at programme root are expected.
            if filename.lower() in FLAT_ROOT_NON_PAPER_NAMES:
                findings.append(
                    CheckFinding(
                        "LAYOUT_CONTROL_MD_NOT_PAPER",
                        BLOCKED,
                        f"control surface is not a paper under flat layout: {filename}",
                    )
                )
            details["paper_md_files"] = [filename]
        else:
            # Nested: stem must match folder (optional _vN_N); exactly one primary per folder.
            if stem != paper_dir and not re.fullmatch(
                re.escape(paper_dir) + r"(?:_v\d+(?:_\d+)*)?", stem
            ):
                findings.append(
                    CheckFinding(
                        "LAYOUT_SLUG_MISMATCH",
                        BLOCKED,
                        "paper filename slug must match its folder name "
                        f"(folder={paper_dir}, stem={stem}); version suffix _vN_N optional "
                        "only when folder is the unversioned slug",
                    )
                )

            paper_mds = sorted(
                p.name
                for p in parent.glob("*.md")
                if p.is_file()
                and not p.name.endswith("_claim_ledger.md")
                and not p.name.endswith("_change_log.md")
                and not p.name.endswith("_math_spine.md")
                and p.name.lower() != "readme.md"
            )
            details["paper_md_files"] = paper_mds
            if len(paper_mds) != 1:
                findings.append(
                    CheckFinding(
                        "LAYOUT_MULTIPLE_OR_ZERO_PAPERS",
                        BLOCKED,
                        f"nested paper folder must contain exactly one primary paper .md; found {paper_mds}",
                    )
                )

        # --- 2. Claim ledger companion ---
        # Reuse paper filename stem + _claim_ledger.md
        expected_ledger = parent / f"{stem}_claim_ledger.md"
        # also accept unversioned folder-slug ledger when paper has version suffix (nested only)
        alt_ledger = parent / f"{paper_dir}_claim_ledger.md"
        details["expected_claim_ledger"] = expected_ledger.name
        if expected_ledger.is_file():
            details["claim_ledger"] = expected_ledger.name
        elif (not is_flat) and alt_ledger.is_file() and stem != paper_dir:
            findings.append(
                CheckFinding(
                    "LAYOUT_CLAIM_LEDGER_NAME_MISMATCH",
                    BLOCKED,
                    f"claim ledger must reuse the paper filename stem: expected {expected_ledger.name}, found {alt_ledger.name}",
                )
            )
            details["claim_ledger"] = alt_ledger.name
        else:
            findings.append(
                CheckFinding(
                    "LAYOUT_CLAIM_LEDGER_MISSING",
                    BLOCKED,
                    f"missing companion claim ledger: {expected_ledger.name}",
                )
            )

        # --- 3. Dedicated change log (no changelog metadata in paper/ledger) ---
        expected_log = parent / f"{stem}_change_log.md"
        details["expected_change_log"] = expected_log.name
        if not expected_log.is_file():
            findings.append(
                CheckFinding(
                    "LAYOUT_CHANGE_LOG_MISSING",
                    BLOCKED,
                    f"missing dedicated change log: {expected_log.name}",
                )
            )
        else:
            details["change_log"] = expected_log.name

    # --- 4–5. Body rules: no YAML frontmatter; MD header; required sections; no embedded changelog ---
    text = paper.read_text(encoding="utf-8", errors="replace")
    if YAML_FRONTMATTER_RE.match(text):
        findings.append(
            CheckFinding(
                "LAYOUT_YAML_FRONTMATTER_FORBIDDEN",
                BLOCKED,
                "YAML frontmatter is forbidden; use Markdown header only "
                "(Title, Subtitle, Author, Date as last-updated YYYY-MM-DD)",
            )
        )

    # Header: prefer ## Paper MetaData or leading Title/Author/Date fields
    header_region = "\n".join(text.splitlines()[:40])
    if not re.search(r"(?im)^#\s+\S+|^Title\s*:", header_region):
        findings.append(
            CheckFinding(
                "LAYOUT_TITLE_MISSING",
                BLOCKED,
                "paper header must include a Markdown title (# Title or Title:)",
            )
        )
    if not re.search(r"(?im)Author\s*:\s*|^\*\*Author", header_region):
        findings.append(
            CheckFinding(
                "LAYOUT_AUTHOR_MISSING",
                REPAIRABLE,
                f"paper header should declare Author (default expectation: {DEFAULT_AUTHOR})",
            )
        )
    # Date must be YYYY-MM-DD last-updated (not free-form month names alone)
    dates = extract_dates(header_region)
    if not dates:
        findings.append(
            CheckFinding(
                "LAYOUT_DATE_MISSING_OR_NON_ISO",
                BLOCKED,
                "paper header Date must be last-updated YYYY-MM-DD (not free-form month-only)",
            )
        )
    else:
        # future already checked in identity gate; record last date
        details["header_dates"] = dates

    # Changelog must not live inside paper body
    if CHANGELOG_IN_BODY_RE.search(text):
        findings.append(
            CheckFinding(
                "LAYOUT_CHANGELOG_IN_PAPER",
                BLOCKED,
                "changelog metadata is forbidden inside the paper; use companion *_change_log.md only",
            )
        )

    # Required minimum sections
    missing_sections: list[str] = []
    for key, pat in REQUIRED_PAPER_SECTIONS:
        if not pat.search(text):
            missing_sections.append(key)
            findings.append(
                CheckFinding(
                    "LAYOUT_REQUIRED_SECTION_MISSING",
                    BLOCKED,
                    f"required section missing or not recognized: {key}",
                )
            )
    details["missing_sections"] = missing_sections

    # Companion ledger: also forbid embedded changelog if present
    ledger_path = None
    if details.get("claim_ledger"):
        ledger_path = paper.parent / details["claim_ledger"]
    elif details.get("expected_claim_ledger"):
        cand = paper.parent / details["expected_claim_ledger"]
        if cand.is_file():
            ledger_path = cand
    if ledger_path and ledger_path.is_file():
        ltext = ledger_path.read_text(encoding="utf-8", errors="replace")
        if CHANGELOG_IN_BODY_RE.search(ltext) or YAML_FRONTMATTER_RE.match(ltext):
            findings.append(
                CheckFinding(
                    "LAYOUT_CHANGELOG_OR_YAML_IN_LEDGER",
                    BLOCKED,
                    "claim ledger must not contain YAML frontmatter or changelog version history; use *_change_log.md",
                    path=str(ledger_path),
                )
            )

    verdict = PASS
    if any(f.severity == BLOCKED for f in findings):
        verdict = BLOCKED
    elif findings:
        verdict = REPAIRABLE
    return GateResult("research_layout", verdict, findings, details)


def check_publish_links(paper: Path) -> GateResult:
    findings: list[CheckFinding] = []
    if not paper.is_file():
        findings.append(CheckFinding("PAPER_MISSING", BLOCKED, f"missing {paper}"))
        return GateResult("publish_links", BLOCKED, findings)
    text = paper.read_text(encoding="utf-8", errors="replace")
    hits = find_forbidden_publish_links(text)
    for line_no, kind, evidence in hits:
        findings.append(
            CheckFinding(
                "FORBIDDEN_PUBLISH_LINK"
                if kind == "MD_LINK"
                else "FORBIDDEN_REPO_PATH",
                BLOCKED,
                f"publish-facing paper contains blocked {kind} at line {line_no}",
                path=str(paper),
                evidence=evidence,
            )
        )
    verdict = BLOCKED if findings else PASS
    return GateResult("publish_links", verdict, findings, {"hit_count": len(hits)})


def paper_has_mechanization_claim(text: str) -> bool:
    return bool(MECH_CLAIM_RE.search(text))


def collect_lean_refs(text: str) -> list[str]:
    refs: list[str] = []
    for m in re.finditer(r"omega_engine/lean4/[A-Za-z0-9_./\-]+\.lean", text):
        refs.append(m.group(0))
    for m in re.finditer(r"lean4/[A-Za-z0-9_./\-]+\.lean", text):
        refs.append(
            m.group(0)
            if m.group(0).startswith("omega_engine/")
            else f"omega_engine/{m.group(0)}"
        )
    for m in re.finditer(r"`([A-Za-z0-9_./\-]+\.lean)`", text):
        refs.append(m.group(1))
    # de-dupe preserve order
    seen: set[str] = set()
    out: list[str] = []
    for r in refs:
        if r not in seen:
            seen.add(r)
            out.append(r)
    return out


def _skill_script(repo_root: Path, skill: str, script: str) -> Path:
    """Prefer canonical .agents/skills, then other hosts."""
    for host in (".agents/skills", ".claude/skills", ".codex/skills", ".grok/skills"):
        p = repo_root / host / skill / "scripts" / script
        if p.is_file():
            return p
    return repo_root / ".agents/skills" / skill / "scripts" / script


def run_primdiff_gate(repo_root: Path, paper: Path) -> GateResult:
    script = _skill_script(
        repo_root, "auto-prime-diff-carrier-audit", "scan_genesis_lexicon.py"
    )
    if not script.is_file():
        return GateResult(
            "auto-prime-diff-carrier-audit",
            BLOCKED,
            [
                CheckFinding(
                    "GATE_SCRIPT_MISSING",
                    BLOCKED,
                    f"primdiff lexicon scanner missing at {script}",
                )
            ],
        )
    try:
        proc = subprocess.run(
            [sys.executable, str(script), str(paper)],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError as exc:
        return GateResult(
            "auto-prime-diff-carrier-audit",
            BLOCKED,
            [CheckFinding("GATE_EXEC_FAILED", BLOCKED, str(exc))],
        )
    stdout = proc.stdout or ""
    # parse HIGH candidate lines only — not the "## totals" summary line (contains HIGH=N)
    high = [
        ln
        for ln in stdout.splitlines()
        if re.search(r"\[HIGH/", ln)
        or re.search(r"\bHIGH/(OFN|PRIMDIFF|HOST|TIME)\b", ln)
    ]
    findings: list[CheckFinding] = []
    for ln in high[:50]:
        findings.append(
            CheckFinding(
                "PRIMDIFF_LEXICON_HIGH",
                REPAIRABLE,
                "HIGH genesis/observer lexicon candidate (not automatic smuggle)",
                evidence=ln[:240],
            )
        )
    if proc.returncode not in (0, 1):
        findings.append(
            CheckFinding(
                "PRIMDIFF_SCAN_INCONCLUSIVE",
                BLOCKED,
                f"lexicon scanner exit {proc.returncode}; fail closed",
                evidence=(proc.stderr or "")[:300],
            )
        )
        return GateResult(
            "auto-prime-diff-carrier-audit",
            BLOCKED,
            findings,
            {"returncode": proc.returncode},
        )
    verdict = REPAIRABLE if findings else PASS
    return GateResult(
        "auto-prime-diff-carrier-audit",
        verdict,
        findings,
        {
            "returncode": proc.returncode,
            "marker": "PRIMDIFF_OBSERVER_AUDIT",
            "high_hits": len(high),
        },
    )


def run_lean4_gate(repo_root: Path, paper: Path) -> GateResult:
    script = _skill_script(repo_root, "lib-lean4-librarian", "lean4_audit.py")
    text = (
        paper.read_text(encoding="utf-8", errors="replace") if paper.is_file() else ""
    )
    companions = _companion_paths(paper)
    ledger = companions.get("ledger")
    spine = companions.get("math_spine")
    if not script.is_file():
        # Fail closed only if mechanization claimed; else attempt local lightweight path
        refs = collect_lean_refs(text)
        if not refs and not paper_has_mechanization_claim(text):
            return GateResult(
                "lib-lean4-librarian",
                NOT_APPLICABLE,
                [],
                {
                    "reason": "no mechanization claim and no Lean refs; lean4_audit.py absent"
                },
            )
        return GateResult(
            "lib-lean4-librarian",
            BLOCKED,
            [
                CheckFinding(
                    "GATE_SCRIPT_MISSING",
                    BLOCKED,
                    "lean4_audit.py missing but paper claims Lean/mechanization or refs",
                )
            ],
        )
    cmd = [
        sys.executable,
        str(script),
        "--paper",
        str(paper),
        "--repo-root",
        str(repo_root),
    ]
    if ledger and isinstance(ledger, Path) and ledger.is_file():
        cmd += ["--ledger", str(ledger)]
    if spine and isinstance(spine, Path) and spine.is_file():
        cmd += ["--spine", str(spine)]
    try:
        proc = subprocess.run(
            cmd, cwd=str(repo_root), capture_output=True, text=True, check=False
        )
    except OSError as exc:
        return GateResult(
            "lib-lean4-librarian",
            BLOCKED,
            [CheckFinding("GATE_EXEC_FAILED", BLOCKED, str(exc))],
        )
    stdout = proc.stdout or ""
    verdict = NOT_APPLICABLE
    if "LEAN4_LIBRARIAN: PASS" in stdout:
        verdict = PASS
    elif "LEAN4_LIBRARIAN: NOT_APPLICABLE" in stdout:
        verdict = NOT_APPLICABLE
    elif "LEAN4_LIBRARIAN: BLOCKED" in stdout:
        verdict = BLOCKED
    else:
        # map exit codes: 0 pass/na, 1 repairable? lean uses blocked, 2 error
        if proc.returncode == 0:
            # inconclusive marker
            verdict = BLOCKED
            findings = [
                CheckFinding(
                    "LEAN_GATE_INCONCLUSIVE",
                    BLOCKED,
                    "lean4_audit produced no recognized verdict marker; fail closed",
                    evidence=stdout[:300],
                )
            ]
            return GateResult(
                "lib-lean4-librarian",
                BLOCKED,
                findings,
                {"returncode": proc.returncode, "stdout_tail": stdout[-500:]},
            )
        verdict = BLOCKED
    findings = []
    if verdict == BLOCKED:
        findings.append(
            CheckFinding(
                "LEAN4_BLOCKED",
                BLOCKED,
                "lib-lean4-librarian reported BLOCKED",
                evidence=stdout[:400],
            )
        )
    return GateResult(
        "lib-lean4-librarian",
        verdict,
        findings,
        {"returncode": proc.returncode, "stdout_tail": stdout[-800:]},
    )


def run_encyclopedia_gate(
    repo_root: Path, paper: Path, *, refresh: bool = False
) -> GateResult:
    script = _skill_script(
        repo_root, "lib-encyclopedia-librarian", "encyclopedia_audit.py"
    )
    if not script.is_file():
        return GateResult(
            "lib-encyclopedia-librarian",
            BLOCKED,
            [
                CheckFinding(
                    "GATE_SCRIPT_MISSING",
                    BLOCKED,
                    "encyclopedia_audit.py missing",
                )
            ],
        )
    library_root = repo_root / "omega_engine/research/encyclopedia/library"
    if refresh:
        # best-effort regen; failures are findings not silent pass
        regen = None
        for host in (".agents/skills", ".claude/skills", ".codex/skills"):
            cand = (
                repo_root / host / "panepistimion-math-prof" / "regen_encyclopedia.py"
            )
            if cand.is_file():
                regen = cand
                break
        if regen:
            subprocess.run(
                [sys.executable, str(regen)],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                check=False,
            )
    cmd = [
        sys.executable,
        str(script),
        "--paper",
        str(paper),
        "--repo-root",
        str(repo_root),
        "--library-root",
        str(library_root),
    ]
    try:
        proc = subprocess.run(
            cmd, cwd=str(repo_root), capture_output=True, text=True, check=False
        )
    except OSError as exc:
        return GateResult(
            "lib-encyclopedia-librarian",
            BLOCKED,
            [CheckFinding("GATE_EXEC_FAILED", BLOCKED, str(exc))],
        )
    stdout = proc.stdout or ""
    # accept BORGES_* as internal aliases for one cycle
    verdict = BLOCKED
    if "ENCYCLOPEDIA_LIBRARIAN: ACCEPT" in stdout or "BORGES_ACCEPT" in stdout:
        verdict = PASS
    elif (
        "ENCYCLOPEDIA_LIBRARIAN: REPAIRABLE" in stdout or "BORGES_REPAIRABLE" in stdout
    ):
        verdict = REPAIRABLE
    elif "ENCYCLOPEDIA_LIBRARIAN: BLOCKED" in stdout or "BORGES_BLOCKED" in stdout:
        verdict = BLOCKED
    else:
        if proc.returncode == 0:
            verdict = PASS
        elif proc.returncode == 1:
            verdict = REPAIRABLE
        else:
            verdict = BLOCKED
            if "ENCYCLOPEDIA_LIBRARIAN:" not in stdout and "BORGES_" not in stdout:
                return GateResult(
                    "lib-encyclopedia-librarian",
                    BLOCKED,
                    [
                        CheckFinding(
                            "ENC_GATE_INCONCLUSIVE",
                            BLOCKED,
                            "encyclopedia audit produced no recognized verdict; fail closed",
                            evidence=(stdout or proc.stderr or "")[:400],
                        )
                    ],
                    {"returncode": proc.returncode},
                )
    findings: list[CheckFinding] = []
    if verdict == BLOCKED:
        findings.append(
            CheckFinding(
                "ENCYCLOPEDIA_BLOCKED",
                BLOCKED,
                "lib-encyclopedia-librarian reported BLOCKED",
                evidence=stdout[:400],
            )
        )
    elif verdict == REPAIRABLE:
        findings.append(
            CheckFinding(
                "ENCYCLOPEDIA_REPAIRABLE",
                REPAIRABLE,
                "lib-encyclopedia-librarian reported REPAIRABLE",
                evidence=stdout[:400],
            )
        )
    return GateResult(
        "lib-encyclopedia-librarian",
        verdict,
        findings,
        {"returncode": proc.returncode, "stdout_tail": stdout[-800:]},
    )


def aggregate_verdict(gates: Sequence[GateResult]) -> str:
    """Fail closed: missing/unknown gate verdicts → BLOCKED."""
    if not gates:
        return BLOCKED
    order = {BLOCKED: 3, REPAIRABLE: 2, PASS: 1, NOT_APPLICABLE: 0}
    worst = 0
    for g in gates:
        if g.verdict not in order:
            return BLOCKED
        worst = max(worst, order[g.verdict])
    if worst >= 3:
        return BLOCKED
    if worst == 2:
        return REPAIRABLE
    return PASS


def check_paper(
    repo_root: Path,
    paper: Path,
    *,
    json_out: Optional[Path] = None,
    refresh_encyclopedia: bool = False,
    today: Optional[date] = None,
    run_external_gates: bool = True,
) -> dict[str, Any]:
    """Run mandatory CODA paper audit gates; AuthorityEffect None."""
    repo_root = repo_root.resolve()
    paper = paper if paper.is_absolute() else (repo_root / paper)
    paper = paper.resolve()

    gates: list[GateResult] = []

    # 0. Research layout / path / companions / header / min sections
    gates.append(check_research_layout(paper, repo_root))

    # 1. Identity + path + date + primitives + publish links
    gates.append(check_identity_and_path(paper, repo_root, today=today))
    if paper.is_file():
        text = paper.read_text(encoding="utf-8", errors="replace")
        gates.append(check_primitives_box(text))
        gates.append(check_publish_links(paper))
    else:
        gates.append(
            GateResult(
                "primitives",
                BLOCKED,
                [CheckFinding("PAPER_MISSING", BLOCKED, str(paper))],
            )
        )
        gates.append(
            GateResult(
                "publish_links",
                BLOCKED,
                [CheckFinding("PAPER_MISSING", BLOCKED, str(paper))],
            )
        )

    if run_external_gates:
        # 2. primdiff (mandatory)
        gates.append(run_primdiff_gate(repo_root, paper))
        # 3. lean4
        gates.append(run_lean4_gate(repo_root, paper))
        # 4. encyclopedia
        gates.append(
            run_encyclopedia_gate(repo_root, paper, refresh=refresh_encyclopedia)
        )

    overall = aggregate_verdict(gates)
    report = {
        "schema_version": PAPER_CHECK_SCHEMA,
        "authority_effect": AUTHORITY_EFFECT,
        "accessed_at": _utc_now(),
        "paper": _rel(paper, repo_root),
        "verdict": overall,
        "marker": f"CODA_LIBRARIAN: {overall}",
        "gates": [g.to_dict() for g in gates],
        "disclaimers": [
            "Diagnostic only; AuthorityEffect None.",
            "PASS is not promotion, GlobalGreen, or Zenodo authorization.",
            "NOT_APPLICABLE is permitted only for the Lean gate when no mechanization is claimed.",
        ],
    }
    if json_out is not None:
        json_out = Path(json_out)
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    return report


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def iter_estate_papers(estate_root: Path) -> list[Path]:
    """Discover primary paper.md and degree paper markdown surfaces (diagnostic)."""
    papers: list[Path] = []
    for layer in TOWER_DIRS:
        paper = resolve_logical_layer_paper(estate_root, layer)
        if paper is not None:
            papers.append(paper)
    gtoc_flat = estate_root / f"{GTOC_DIR}.md"
    if gtoc_flat.is_file():
        papers.append(gtoc_flat)
    gtoc = estate_root / GTOC_DIR
    if gtoc.is_dir():
        for child in sorted(gtoc.rglob("*.md")):
            if _is_current_discovery_excluded(child):
                continue
            if child.name.startswith("_"):
                continue
            if "claim_ledger" in child.name:
                continue
            if child.name in {"README.md", "math_spine.md", "theorem_ledger.md"}:
                continue
            if (
                "/_archive/" in child.as_posix()
                or "historical_supplement" in child.as_posix()
            ):
                continue
            # degree papers and program notes
            if child.parent == gtoc and child.name.startswith("00_"):
                continue  # control docs
            papers.append(child)
    # unique
    seen: set[Path] = set()
    out: list[Path] = []
    for p in papers:
        rp = p.resolve()
        if rp not in seen:
            seen.add(rp)
            out.append(rp)
    return out


def estate_paper_report(
    repo_root: Path,
    *,
    estate: Optional[Path] = None,
    run_external_gates: bool = False,
    limit: Optional[int] = None,
) -> dict[str, Any]:
    """Diagnostic sweep: do not repair papers; report existing failures."""
    estate_root = resolve_estate_root(repo_root, estate)
    papers = iter_estate_papers(estate_root)
    if limit is not None:
        papers = papers[:limit]
    results = []
    counts = {PASS: 0, REPAIRABLE: 0, BLOCKED: 0}
    for paper in papers:
        report = check_paper(
            repo_root,
            paper,
            run_external_gates=run_external_gates,
        )
        v = report["verdict"]
        counts[v] = counts.get(v, 0) + 1
        results.append(
            {
                "paper": report["paper"],
                "verdict": v,
                "gate_verdicts": {g["name"]: g["verdict"] for g in report["gates"]},
                "finding_codes": [
                    f["code"] for g in report["gates"] for f in g.get("findings", [])
                ],
            }
        )
    return {
        "schema_version": "omega.coda_estate_paper_report.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "accessed_at": _utc_now(),
        "estate_root": _rel(estate_root, repo_root.resolve()),
        "paper_count": len(papers),
        "counts": counts,
        "results": results,
        "disclaimers": [
            "Diagnostic estate report only; papers were not rewritten.",
            "AuthorityEffect None.",
        ],
    }
