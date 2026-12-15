"""Skill packaging scan + admission checklist (diagnostic only).

Schema: omega.skill_admission_report.v1
AuthorityEffect: None

A clean scan is not admission. Human sign-off remains required.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Sequence

SCHEMA_VERSION = "omega.skill_admission_report.v1"
AUTHORITY_EFFECT = "None"

# Frontmatter fields we expect on Anomalon-native skills (soft + hard).
_VERSION_RE = re.compile(r'(?m)^version:\s*["\']?([^\s"\']+)')
_NAME_RE = re.compile(r"(?m)^name:\s*([^\s]+)")
_AUTH_CEILING_RE = re.compile(r"(?m)^authority_effect_ceiling:\s*[\"']?None[\"']?")
_AUTHORITY_EFFECT_NONE = re.compile(r"authority_effect[^\\n]{0,40}None", re.I)
_PROMOTE_LANG = re.compile(
    r"\b(AuthorityEffect::(?:Certify|Promote|GlobalGreen)|APPROVED for release|"
    r"mints? authority|self-certif)\b",
    re.I,
)
_SECRET_RE = re.compile(
    r"(?i)(api[_-]?key\s*=\s*['\"][^'\"]+['\"]|sk-[A-Za-z0-9]{16,})"
)
_CURL_PIPE_RE = re.compile(r"curl[^\n]*\|\s*(?:ba)?sh")
_CONSTRAINTS_LINK_RE = re.compile(r"constraints\.md")


@dataclass
class Finding:
    severity: str  # blocking | warning
    code: str
    message: str
    path: str = ""


@dataclass
class AdmissionReport:
    schema_version: str = SCHEMA_VERSION
    authority_effect: str = AUTHORITY_EFFECT
    skill_dir: str = ""
    skill_name: str = ""
    findings: list[Finding] = field(default_factory=list)
    blocking_count: int = 0
    warning_count: int = 0
    scan_clean: bool = False
    admission: str = "not_admitted"  # scan never admits
    checklist: dict[str, bool] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "authority_effect": self.authority_effect,
            "skill_dir": self.skill_dir,
            "skill_name": self.skill_name,
            "findings": [
                {
                    "severity": f.severity,
                    "code": f.code,
                    "message": f.message,
                    "path": f.path,
                }
                for f in self.findings
            ],
            "blocking_count": self.blocking_count,
            "warning_count": self.warning_count,
            "scan_clean": self.scan_clean,
            "admission": self.admission,
            "checklist": self.checklist,
            "disclaimers": [
                "Clean scan is diagnostic only.",
                "Human admission required before live route.",
                "No AuthorityEffect.",
            ],
        }


def _read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def _iter_skill_files(skill_dir: Path) -> Iterable[Path]:
    for p in skill_dir.rglob("*"):
        if not p.is_file():
            continue
        if "__pycache__" in p.parts or p.suffix in {".pyc", ".pyo"}:
            continue
        if p.suffix.lower() in {
            ".md",
            ".py",
            ".sh",
            ".ts",
            ".js",
            ".ps1",
            ".yaml",
            ".yml",
            ".json",
        }:
            yield p


def scan_skill_directory(skill_dir: Path) -> AdmissionReport:
    skill_dir = skill_dir.resolve()
    report = AdmissionReport(skill_dir=str(skill_dir))
    skill_md = skill_dir / "SKILL.md"
    if not skill_md.is_file():
        report.findings.append(
            Finding("blocking", "MISSING_SKILL_MD", "SKILL.md not found", str(skill_md))
        )
        report.blocking_count = 1
        report.scan_clean = False
        return report

    text = _read_text(skill_md)
    name_m = _NAME_RE.search(text)
    version_m = _VERSION_RE.search(text)
    dir_name = skill_dir.name
    report.skill_name = name_m.group(1) if name_m else ""

    checklist = {
        "has_skill_md": True,
        "name_matches_directory": bool(name_m and name_m.group(1) == dir_name),
        "has_version": bool(version_m),
        "has_authority_ceiling_none": bool(_AUTH_CEILING_RE.search(text)),
        "has_constraints_link": bool(_CONSTRAINTS_LINK_RE.search(text)),
        "no_promotion_language": _PROMOTE_LANG.search(text) is None,
        "has_triggers_language": "when" in text.lower() or "trigger" in text.lower(),
    }
    report.checklist = checklist

    if not name_m:
        report.findings.append(
            Finding(
                "blocking", "MISSING_NAME", "frontmatter name missing", str(skill_md)
            )
        )
    elif name_m.group(1) != dir_name:
        report.findings.append(
            Finding(
                "blocking",
                "NAME_DIR_MISMATCH",
                f"name {name_m.group(1)!r} != directory {dir_name!r}",
                str(skill_md),
            )
        )
    if not version_m:
        report.findings.append(
            Finding(
                "blocking",
                "MISSING_VERSION",
                "frontmatter version missing",
                str(skill_md),
            )
        )
    if not _AUTH_CEILING_RE.search(text) and not _AUTHORITY_EFFECT_NONE.search(text):
        report.findings.append(
            Finding(
                "blocking",
                "MISSING_AUTHORITY_CEILING",
                "authority_effect_ceiling: None (or explicit AuthorityEffect None) required",
                str(skill_md),
            )
        )
    if not _CONSTRAINTS_LINK_RE.search(text):
        report.findings.append(
            Finding(
                "blocking",
                "MISSING_CONSTRAINTS_LINK",
                "must link _shared/constraints.md",
                str(skill_md),
            )
        )
    if _PROMOTE_LANG.search(text):
        report.findings.append(
            Finding(
                "blocking",
                "PROMOTION_LANGUAGE",
                "promotion/self-certification language refused",
                str(skill_md),
            )
        )
    if "inspired" in text.lower() and "inspired_by" not in text and "K-Dense" in text:
        report.findings.append(
            Finding(
                "warning",
                "INSPIRED_WITHOUT_FIELD",
                "external inspiration mentioned without inspired_by field",
                str(skill_md),
            )
        )

    for path in _iter_skill_files(skill_dir):
        body = _read_text(path)
        if _SECRET_RE.search(body):
            report.findings.append(
                Finding(
                    "blocking",
                    "HARDCODED_SECRET_PATTERN",
                    "possible hardcoded secret",
                    str(path),
                )
            )
        # Flag executable scripts only — Markdown may document the ban literally.
        if path.suffix.lower() in {
            ".py",
            ".sh",
            ".ps1",
            ".bash",
            ".zsh",
            ".js",
            ".ts",
        } and _CURL_PIPE_RE.search(body):
            report.findings.append(
                Finding(
                    "blocking",
                    "CURL_PIPE_SHELL",
                    "curl|sh pattern refused",
                    str(path),
                )
            )
        if (
            path.suffix in {".py", ".md"}
            and re.search(r"https?://[^\s)\"']+", body)
            and "User-Agent" not in body
            and "network" not in body.lower()
        ):
            # Soft: network host mentioned without network docs in same file
            if "api." in body or "http" in body:
                if (
                    path.name == "SKILL.md"
                    and "Network" not in body
                    and "http" in body.lower()
                ):
                    # only warn if SKILL lacks a Network section but has URLs in scripts elsewhere
                    pass

    report.blocking_count = sum(1 for f in report.findings if f.severity == "blocking")
    report.warning_count = sum(1 for f in report.findings if f.severity == "warning")
    report.scan_clean = report.blocking_count == 0
    report.admission = "not_admitted"
    return report


def scan_many(skill_dirs: Sequence[Path]) -> list[dict[str, Any]]:
    return [scan_skill_directory(p).to_dict() for p in skill_dirs]


CHECKLIST_MARKDOWN = """# Skill Admission Checklist

## Identity
- [ ] Directory name == frontmatter `name`
- [ ] Description has triggers and anti-triggers
- [ ] `version` present and bumped on behavior change
- [ ] `authority_effect_ceiling: None`

## Governance
- [ ] Constraints section links `_shared/constraints.md`
- [ ] No self-certification / promotion language
- [ ] No git-gate bypass instructions

## Security
- [ ] No hardcoded secrets
- [ ] Network calls documented
- [ ] Untrusted data handling stated if network I/O
- [ ] No silent `curl | sh`

## Quality
- [ ] Related Skills section accurate
- [ ] Output schema / receipt shape documented
- [ ] Minimal tests named

## Provenance
- [ ] External inspiration cited as pattern-only (if any)
- [ ] No bulk third-party skill dump

## Human gate
- [ ] Operator sign-off recorded
- [ ] `admission: admitted` only after sign-off

Clean scan ≠ admitted. AuthorityEffect always None.
"""
