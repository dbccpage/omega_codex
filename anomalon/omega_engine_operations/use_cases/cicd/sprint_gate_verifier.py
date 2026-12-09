#!/usr/bin/env python3
"""Fail-closed sprint artifact and anti-slop gate verifier.

AuthorityEffect: None. Read-only verification gate emitting a typed receipt.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import subprocess
import tempfile
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from decimal import Decimal, InvalidOperation
from pathlib import Path

SCHEMA_VERSION = "omega.sprint.gate_receipt.v1"
AUTHORITY_EFFECT = "None"
STAGES = (
    "planning",
    "review",
    "execution",
    "devops",
    "retrospective",
    "vp-briefing",
    "archive",
)
SPRINT_TYPES = (
    "rust-code",
    "python-code",
    "web-ts",
    "fullstack-prod",
    "doc-no-code",
)
REQUIRED_PLATFORMS = ("Vercel", "Render", "Supabase", "CircleCI")
SCAN_SUFFIXES = frozenset({".py", ".rs", ".ts", ".tsx", ".js", ".mjs", ".sql"})
HYPE_WORDS_RE = re.compile(
    r"\b(?:flawless|perfectly|mathematically\s+verifies|true\s+intelligence)\b",
    re.IGNORECASE,
)
PLACEHOLDER_RE = re.compile(r"(?:\bTBD\b|<paste\b|<commit-hash>|\bTODO:)", re.IGNORECASE)
INLINE_CODE_RE = re.compile(r"`[^`]*`")
STORY_HEADER_RE = re.compile(r"^#{2,3}\s+(?:\[)?(STORY-[A-Za-z0-9-]+)(?:\])?[^\n]*", re.M)
PTS_HEADER_RE = re.compile(r"\((\d+)\s*pts?\b|\bPoints:\s*(\d+)", re.IGNORECASE)
TOTAL_PTS_RE = re.compile(r"\*\*Total\s+Points:\*\*\s*(\d+)|\bTotal\s+Points:\s*(\d+)", re.IGNORECASE)
RISK_SCORE_RE = re.compile(r"\*{0,2}Risk\s+Score:\*{0,2}\s*([0-9]+(?:\.[0-9]+)?)", re.IGNORECASE)
CREATE_TABLE_RE = re.compile(
    r"CREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?(?:public\.)?([\"`\w.]+)",
    re.IGNORECASE,
)
SKIP_DIRS = frozenset({"__pycache__", "node_modules", ".next", "target", ".git", ".venv"})


@dataclass(frozen=True)
class GateFinding:
    """Single structured verification finding."""

    severity: str
    code: str
    locus: str
    message: str


@dataclass(frozen=True)
class CheckedFile:
    """Digest record for an inspected file."""

    path: str
    sha256: str
    bytes: int


def _sha256_file(path: Path) -> CheckedFile:
    raw = path.read_bytes()
    return CheckedFile(
        path=path.as_posix(),
        sha256=hashlib.sha256(raw).hexdigest(),
        bytes=len(raw),
    )


def _read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def _strip_quotes_and_inline_code(text: str) -> str:
    lines: list[str] = []
    in_fence = False
    for raw_line in text.splitlines():
        stripped = raw_line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence or stripped.startswith(">"):
            continue
        lines.append(INLINE_CODE_RE.sub("", raw_line))
    return "\n".join(lines)


def _add(
    findings: list[GateFinding],
    severity: str,
    code: str,
    locus: str,
    message: str,
) -> None:
    findings.append(GateFinding(severity=severity, code=code, locus=locus, message=message))


def _resolve_plan_file(sprint_dir: Path, allow_template: bool) -> Path | None:
    sprint_id = sprint_dir.name
    candidates = [sprint_dir / f"sprint_{sprint_id}_plan.md"]
    if "_" in sprint_id:
        prefix = sprint_id.split("_", 1)[0]
        candidates.append(sprint_dir / f"sprint_{prefix}_plan.md")
    if allow_template:
        candidates.append(sprint_dir / "sprint_NNN_plan.md")
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    return None


def _parse_sprint_type(qg_text: str) -> list[str]:
    selected: list[str] = []
    for stype in SPRINT_TYPES:
        pattern = re.compile(rf"\[\s*[xX]\s*\]\s*\**{re.escape(stype)}\**")
        if pattern.search(qg_text):
            selected.append(stype)
    return selected


def _parse_total_points(plan_text: str) -> int | None:
    match = TOTAL_PTS_RE.search(plan_text)
    if match:
        val = match.group(1) or match.group(2)
        return int(val)
    story_matches = list(STORY_HEADER_RE.finditer(plan_text))
    if not story_matches:
        return None
    total = 0
    found_any = False
    for idx, sm in enumerate(story_matches):
        end = story_matches[idx + 1].start() if idx + 1 < len(story_matches) else len(plan_text)
        block = plan_text[sm.start() : end]
        pm = PTS_HEADER_RE.search(block)
        if pm:
            total += int(pm.group(1) or pm.group(2))
            found_any = True
    return total if found_any else None


def _check_placeholders(path: Path, findings: list[GateFinding]) -> None:
    cleaned = _strip_quotes_and_inline_code(_read_text(path))
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        match = PLACEHOLDER_RE.search(line)
        if match:
            _add(
                findings,
                "ERROR",
                "UNFILLED_PLACEHOLDER",
                f"{path.name}:{lineno}",
                f"unfilled placeholder {match.group(0)!r} found",
            )


def _check_story_test_specs(plan_text: str, plan_name: str, findings: list[GateFinding]) -> None:
    matches = list(STORY_HEADER_RE.finditer(plan_text))
    if not matches:
        _add(findings, "ERROR", "PLAN_NO_STORIES", plan_name, "no STORY-* headings found")
        return
    for idx, sm in enumerate(matches):
        story_id = sm.group(1)
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(plan_text)
        block = plan_text[sm.start() : end]
        tf_match = re.search(r"Test\s+[Ff]ile:\s*([^\n]+)", block)
        tf_val = tf_match.group(1).strip(" `") if tf_match else ""
        if not tf_val or tf_val.lower() in {"tbd", "none", "n/a"}:
            _add(
                findings,
                "ERROR",
                "STORY_MISSING_TEST_FILE",
                f"{plan_name}:{story_id}",
                f"{story_id} must declare a concrete Test file path",
            )
        if not re.search(r"Test\s+[Tt]ier:\s*[^\n]*\b(unit|integration|e2e)\b", block, re.I):
            _add(
                findings,
                "ERROR",
                "STORY_MISSING_TEST_TIER",
                f"{plan_name}:{story_id}",
                f"{story_id} must declare Test tier (unit/integration/e2e)",
            )
        if not re.search(
            r"(negative|failure|refusal|unauthorized|invalid|reject|falsif)",
            block,
            re.I,
        ):
            _add(
                findings,
                "ERROR",
                "STORY_MISSING_NEGATIVE_CONTROL",
                f"{plan_name}:{story_id}",
                f"{story_id} must specify at least one negative/failure-path test criterion",
            )


def _resolve_evidence_path(raw: str, sprint_dir: Path, repo_root: Path) -> Path | None:
    cleaned = raw.strip().strip("`").strip()
    if not cleaned or cleaned.lower() in {"none", "n/a", "tbd", "missing"}:
        return None
    candidate = Path(cleaned)
    if candidate.is_absolute():
        return candidate
    in_sprint = sprint_dir / candidate
    if in_sprint.exists():
        return in_sprint
    return repo_root / candidate


def _check_planning(
    sprint_dir: Path,
    allow_template: bool,
    findings: list[GateFinding],
    checked: list[Path],
) -> str | None:
    plan_file = _resolve_plan_file(sprint_dir, allow_template)
    kickoff = sprint_dir / "kickoff.md"
    qg = sprint_dir / "quality_gates.md"
    if plan_file is None:
        _add(findings, "ERROR", "PLAN_MISSING", str(sprint_dir), "sprint_<id>_plan.md is missing")
    else:
        checked.append(plan_file)
    for req_name, req_path in (("kickoff.md", kickoff), ("quality_gates.md", qg)):
        if not req_path.is_file():
            _add(findings, "ERROR", "REQUIRED_FILE_MISSING", req_name, f"{req_name} is missing")
        else:
            checked.append(req_path)
    for req_dir in ("0_planning_documents", "1_issues", "evidence"):
        if not (sprint_dir / req_dir).is_dir():
            _add(findings, "ERROR", "REQUIRED_DIR_MISSING", req_dir, f"{req_dir}/ directory missing")
    qg_text = _read_text(qg) if qg.is_file() else ""
    empty_ok = "0_PLANNING_DOCUMENTS_EMPTY_OK" in qg_text
    discovery = sprint_dir / "0_planning_documents" / "discovery.md"
    if not empty_ok:
        if not discovery.is_file() or discovery.stat().st_size == 0:
            _add(
                findings,
                "ERROR",
                "DISCOVERY_WITNESS_MISSING",
                "0_planning_documents/discovery.md",
                "discovery witness missing or empty (no 0_PLANNING_DOCUMENTS_EMPTY_OK marker)",
            )
        else:
            checked.append(discovery)
            _check_placeholders(discovery, findings)
    elif discovery.is_file():
        checked.append(discovery)
        _check_placeholders(discovery, findings)

    sprint_type: str | None = None
    if qg.is_file():
        _check_placeholders(qg, findings)
        types = _parse_sprint_type(qg_text)
        if len(types) != 1:
            _add(
                findings,
                "ERROR",
                "PLAN_SPRINT_TYPE_MISSING",
                "quality_gates.md",
                f"must select exactly 1 Sprint Type; found {types}",
            )
        else:
            sprint_type = types[0]

    if plan_file is not None:
        plan_text = _read_text(plan_file)
        _check_placeholders(plan_file, findings)
        total_pts = _parse_total_points(plan_text)
        if total_pts is not None:
            if total_pts > 30:
                _add(
                    findings,
                    "ERROR",
                    "PLAN_CAPACITY_EXCEEDED",
                    plan_file.name,
                    f"committed points {total_pts} > 30 hard maximum",
                )
            elif total_pts > 20:
                _add(
                    findings,
                    "WARN",
                    "PLAN_CAPACITY_OVER_TARGET",
                    plan_file.name,
                    f"committed points {total_pts} exceeds 20-point target",
                )
        if sprint_type != "doc-no-code":
            _check_story_test_specs(plan_text, plan_file.name, findings)
    return sprint_type


def _check_review(sprint_dir: Path, findings: list[GateFinding], checked: list[Path]) -> None:
    review = sprint_dir / "review.md"
    if not review.is_file():
        _add(findings, "ERROR", "REVIEW_MISSING", "review.md", "review.md is missing")
        return
    checked.append(review)
    text = _read_text(review)
    if not re.search(r"\*{0,2}Status:\*{0,2}\s*APPROVED\b", text):
        _add(
            findings,
            "ERROR",
            "REVIEW_NOT_APPROVED",
            "review.md",
            "review.md must declare Status: APPROVED",
        )
    missing_roles = [
        role
        for role in ("Product Owner", "Techne Code Soviet Inspector", "Blackrod")
        if role.lower() not in text.lower()
    ]
    if missing_roles:
        _add(
            findings,
            "ERROR",
            "REVIEW_MISSING_APPROVERS",
            "review.md",
            f"review.md missing required sign-off sections: {missing_roles}",
        )


def _check_execution(
    sprint_dir: Path,
    repo_root: Path,
    check_git: bool,
    findings: list[GateFinding],
    checked: list[Path],
) -> None:
    completion = sprint_dir / "completion.md"
    if not completion.is_file():
        _add(findings, "ERROR", "COMPLETION_MISSING", "completion.md", "completion.md is missing")
        return
    checked.append(completion)
    text = _read_text(completion)
    for heading in ("## Story Completion", "## Quality Gates"):
        if heading not in text:
            _add(
                findings,
                "ERROR",
                "COMPLETION_MISSING_SECTIONS",
                "completion.md",
                f"completion.md missing required section {heading!r}",
            )
    row_re = re.compile(r"^\|\s*(STORY-[A-Za-z0-9-]+)\s*\|\s*([^|]+)\|\s*([^|]+)\|", re.M)
    rows = list(row_re.finditer(text))
    if not rows:
        _add(
            findings,
            "ERROR",
            "COMPLETION_NO_STORY_ROWS",
            "completion.md",
            "completion.md contains no STORY-* disposition rows",
        )
    for m in rows:
        story_id, status_raw, ev_raw = m.group(1), m.group(2).strip(), m.group(3).strip()
        if status_raw.upper() in {"DONE", "DONE_WITH_RECEIPT"}:
            resolved = _resolve_evidence_path(ev_raw, sprint_dir, repo_root)
            if resolved is None or not resolved.is_file() or resolved.stat().st_size == 0:
                _add(
                    findings,
                    "ERROR",
                    "NO_PATH_NO_CREDIT",
                    f"completion.md:{story_id}",
                    f"{story_id} marked {status_raw} without existing non-empty evidence path ({ev_raw!r})",
                )
    if check_git:
        proc = subprocess.run(
            ["git", "rev-parse", "--abbrev-ref", "HEAD"],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        branch = proc.stdout.strip()
        if proc.returncode == 0 and branch in {"main", "master"}:
            _add(
                findings,
                "ERROR",
                "EXECUTION_ON_MAIN_BRANCH",
                "git:HEAD",
                f"sprint execution must not run directly on {branch!r}",
            )


def _check_devops(
    sprint_dir: Path,
    repo_root: Path,
    findings: list[GateFinding],
    checked: list[Path],
) -> None:
    devops = sprint_dir / "devops_review.md"
    if not devops.is_file():
        _add(findings, "ERROR", "DEVOPS_MISSING", "devops_review.md", "devops_review.md is missing")
        return
    checked.append(devops)
    text = _read_text(devops)
    if not re.search(r"\*{0,2}SPRINT_DEVOPS_REVIEW:\*{0,2}\s*PASS\b", text):
        _add(
            findings,
            "ERROR",
            "DEVOPS_NOT_PASSED",
            "devops_review.md",
            "devops_review.md must declare SPRINT_DEVOPS_REVIEW: PASS",
        )
    _check_placeholders(devops, findings)
    for lineno, line in enumerate(text.splitlines(), start=1):
        if line.lstrip().startswith("|") and re.search(r"\b(FAIL|NOT\s+PROVIDED)\b", line):
            _add(
                findings,
                "ERROR",
                "DEVOPS_UNRESOLVED_GATE",
                f"devops_review.md:{lineno}",
                "table row still reports FAIL or NOT PROVIDED",
            )
    for platform in REQUIRED_PLATFORMS:
        plat_re = re.compile(
            rf"^\|\s*\**{platform}\**\s*\|([^|]+)\|([^|]+)\|",
            re.IGNORECASE | re.M,
        )
        pm = plat_re.search(text)
        if not pm:
            _add(
                findings,
                "ERROR",
                "DEVOPS_MISSING_PLATFORM_DISPOSITION",
                "devops_review.md",
                f"missing platform disposition table row for {platform}",
            )
            continue
        status_cell = pm.group(1).strip()
        receipt_cell = pm.group(2).strip()
        is_pass = bool(re.search(r"\bPASS\b", status_cell, re.I)) and bool(receipt_cell)
        is_na = bool(re.search(r"\bN/A\s*(?:--|:)\s*\S+", status_cell + " " + receipt_cell, re.I))
        if not (is_pass or is_na):
            _add(
                findings,
                "ERROR",
                "DEVOPS_MISSING_PLATFORM_DISPOSITION",
                f"devops_review.md:{platform}",
                f"{platform} row must be PASS with receipt or N/A -- <reason>",
            )
        for token in re.findall(r"(?:evidence/[A-Za-z0-9_./-]+)", receipt_cell):
            target = _resolve_evidence_path(token, sprint_dir, repo_root)
            if target is None or not target.is_file() or target.stat().st_size == 0:
                _add(
                    findings,
                    "ERROR",
                    "DEVOPS_MISSING_RECEIPT_FILE",
                    f"devops_review.md:{platform}",
                    f"referenced receipt {token!r} missing or empty",
                )


def _check_retrospective(sprint_dir: Path, findings: list[GateFinding], checked: list[Path]) -> None:
    retro = sprint_dir / "retrospective.md"
    if not retro.is_file():
        _add(findings, "ERROR", "RETRO_MISSING", "retrospective.md", "retrospective.md is missing")
        return
    checked.append(retro)
    text = _read_text(retro)
    for heading in (
        "## Metrics",
        "## Techne Code Soviet Inspector",
        "## Cleanup Disposition",
        "## Meta-Learning",
    ):
        if heading not in text:
            _add(
                findings,
                "ERROR",
                "RETRO_MISSING_SECTIONS",
                "retrospective.md",
                f"retrospective.md missing required section {heading!r}",
            )
    if not re.search(
        r"(?:Autoskill|Host-Parity)\s+Hash\s*(?:\||:)\s*([0-9a-f]{7,40}|none)\b",
        text,
        re.IGNORECASE,
    ):
        _add(
            findings,
            "ERROR",
            "RETRO_MISSING_META_HASH",
            "retrospective.md",
            "retrospective.md must record Autoskill/Host-Parity Hash (<sha> or none)",
        )


def _check_vp_briefing(sprint_dir: Path, findings: list[GateFinding], checked: list[Path]) -> None:
    vp = sprint_dir / "vp_briefing.md"
    if not vp.is_file():
        _add(findings, "ERROR", "VP_BRIEFING_MISSING", "vp_briefing.md", "vp_briefing.md is missing")
        return
    checked.append(vp)
    text = _read_text(vp)
    rm = RISK_SCORE_RE.search(text)
    if not rm:
        _add(
            findings,
            "ERROR",
            "VP_MISSING_RISK_SCORE",
            "vp_briefing.md",
            "vp_briefing.md must declare Risk Score: <0.00-1.00>",
        )
        return
    try:
        score = Decimal(rm.group(1))
    except InvalidOperation:
        _add(findings, "ERROR", "VP_INVALID_RISK_SCORE", "vp_briefing.md", "invalid Risk Score")
        return
    if score < Decimal("0") or score > Decimal("1"):
        _add(
            findings,
            "ERROR",
            "VP_INVALID_RISK_SCORE",
            "vp_briefing.md",
            f"Risk Score {score} outside [0, 1]",
        )
        return
    if score > Decimal("0.7"):
        esc = sprint_dir / "1_issues" / "vp_escalation_to_svp.yaml"
        svp = sprint_dir / "1_issues" / "svp_briefing.md"
        for req_name, req_path in (
            ("1_issues/vp_escalation_to_svp.yaml", esc),
            ("1_issues/svp_briefing.md", svp),
        ):
            if not req_path.is_file() or req_path.stat().st_size == 0:
                _add(
                    findings,
                    "ERROR",
                    "SVP_ESCALATION_REQUIRED",
                    req_name,
                    f"Risk Score {score} > 0.7 requires non-empty {req_name}",
                )
            else:
                checked.append(req_path)


def _is_constant_truthy(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and bool(node.value) is True


def _is_constant_compare(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Compare)
        and isinstance(node.left, ast.Constant)
        and all(isinstance(c, ast.Constant) for c in node.comparators)
    )


def _has_assert_or_raises(node: ast.AST) -> bool:
    for child in ast.walk(node):
        if isinstance(child, (ast.Assert, ast.Raise)):
            return True
        if isinstance(child, ast.Attribute) and child.attr in {"raises", "warns"}:
            return True
    return False


def _scan_python(path: Path, text: str, findings: list[GateFinding]) -> None:
    loc = path.as_posix()
    is_test = path.name.startswith("test_") or path.name.endswith("_test.py") or "tests" in path.parts
    try:
        tree = ast.parse(text, filename=loc)
    except SyntaxError as exc:
        _add(findings, "ERROR", "PY_SYNTAX_ERROR", f"{loc}:{exc.lineno}", exc.msg)
        return

    lines = text.splitlines()
    for node in ast.walk(tree):
        if isinstance(node, ast.ExceptHandler):
            if node.type is None or (len(node.body) == 1 and isinstance(node.body[0], ast.Pass)):
                _add(
                    findings,
                    "ERROR",
                    "PY_SWALLOWED_EXCEPTION",
                    f"{loc}:{node.lineno}",
                    "bare except or silent `except ...: pass` is forbidden",
                )
        elif isinstance(node, ast.Call):
            if (
                isinstance(node.func, ast.Attribute)
                and node.func.attr == "skip"
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id in {"pytest", "unittest"}
            ):
                line_text = lines[node.lineno - 1] if 0 < node.lineno <= len(lines) else ""
                if "# skip-reason:" not in line_text:
                    _add(
                        findings,
                        "ERROR",
                        "PY_UNJUSTIFIED_SKIP",
                        f"{loc}:{node.lineno}",
                        "skip call requires `# skip-reason: ...` annotation",
                    )
            if (
                is_test
                and isinstance(node.func, ast.Attribute)
                and node.func.attr == "insert"
                and isinstance(node.func.value, ast.Attribute)
                and node.func.value.attr == "path"
                and isinstance(node.func.value.value, ast.Name)
                and node.func.value.value.id == "sys"
            ):
                _add(
                    findings,
                    "ERROR",
                    "PY_SYSPATH_HACK",
                    f"{loc}:{node.lineno}",
                    "sys.path.insert in test files is forbidden",
                )

    if not is_test:
        return

    test_fns = [
        n
        for n in ast.walk(tree)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test_")
    ]
    for fn in test_fns:
        if not _has_assert_or_raises(fn):
            _add(
                findings,
                "ERROR",
                "PY_EMPTY_TEST_OR_SILENT_SKIP",
                f"{loc}:{fn.lineno}",
                f"{fn.name} has no assert or raises check",
            )
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Assert) and (
                _is_constant_truthy(sub.test) or _is_constant_compare(sub.test)
            ):
                _add(
                    findings,
                    "ERROR",
                    "PY_TAUTOLOGY_ASSERT",
                    f"{loc}:{sub.lineno}",
                    f"tautological assert in {fn.name}",
                )

    uses_mock = bool(re.search(r"\b(?:MagicMock|patch)\b", text))
    if uses_mock and test_fns:
        has_real_assert = any(
            isinstance(n, ast.Assert)
            or (isinstance(n, ast.Attribute) and n.attr in {"raises", "warns"})
            for fn in test_fns
            for n in ast.walk(fn)
        )
        has_only_mock_asserts = not has_real_assert and bool(
            re.search(r"\.assert_called", text)
        )
        if has_only_mock_asserts:
            _add(
                findings,
                "ERROR",
                "PY_MOCK_ONLY_TEST",
                loc,
                "test uses mocks and .assert_called* with zero real assertions",
            )


def _scan_rust(path: Path, text: str, findings: list[GateFinding]) -> None:
    loc = path.as_posix()
    in_test_path = any(seg in path.parts for seg in ("tests", "benches", "examples")) or path.name.endswith("_test.rs")
    in_cfg_test = False
    test_brace_depth = 0
    pending_cfg_test = False

    for lineno, line in enumerate(text.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith("//"):
            continue
        if re.search(r"#\[\s*cfg\s*\(\s*test\s*\)\s*\]", stripped):
            pending_cfg_test = True
        if pending_cfg_test and "{" in stripped:
            in_cfg_test = True
            test_brace_depth += stripped.count("{") - stripped.count("}")
            pending_cfg_test = False
        elif in_cfg_test:
            test_brace_depth += stripped.count("{") - stripped.count("}")
            if test_brace_depth <= 0:
                in_cfg_test = False
                test_brace_depth = 0

        if re.search(r"assert!\(\s*true\s*\)|assert_eq!\(\s*1\s*,\s*1\s*\)", stripped):
            _add(findings, "ERROR", "RS_TAUTOLOGY_ASSERT", f"{loc}:{lineno}", "tautological Rust assert")
        if re.search(r"#\[\s*ignore\s*\]", stripped):
            _add(
                findings,
                "ERROR",
                "RS_UNJUSTIFIED_IGNORE",
                f"{loc}:{lineno}",
                "#[ignore] requires explicit reason #[ignore = \"...\"]",
            )
        if not (in_test_path or in_cfg_test) and ".unwrap()" in stripped and "// invariant:" not in line:
            _add(
                findings,
                "ERROR",
                "RS_NAKED_UNWRAP",
                f"{loc}:{lineno}",
                "naked .unwrap() in production Rust path without // invariant:",
            )


def _scan_ts_js(path: Path, text: str, findings: list[GateFinding]) -> None:
    loc = path.as_posix()
    is_client = bool(re.match(r"\s*['\"]use client['\"]", text)) or "NEXT_PUBLIC_" in text
    for lineno, line in enumerate(text.splitlines(), start=1):
        if re.search(r"@ts-ignore|@ts-nocheck|\bas\s+any\b", line):
            _add(findings, "ERROR", "TS_TYPE_ESCAPE", f"{loc}:{lineno}", "unsafe TS type escape")
        if re.search(r"\b(?:test|it|describe)\.skip\s*\(", line):
            _add(findings, "ERROR", "TS_SKIPPED_TEST", f"{loc}:{lineno}", "skipped JS/TS test")
        if is_client and re.search(r"\b(?:SUPABASE_SERVICE_ROLE_KEY|CLERK_SECRET_KEY)\b", line):
            _add(
                findings,
                "ERROR",
                "SEC_SERVER_SECRET_IN_CLIENT",
                f"{loc}:{lineno}",
                "server-only secret referenced in client-exposed module",
            )


def _scan_sql(path: Path, text: str, findings: list[GateFinding]) -> None:
    loc = path.as_posix()
    if "-- rls-exempt:" in text.lower():
        return
    for match in CREATE_TABLE_RE.finditer(text):
        raw_name = match.group(1).strip('"`')
        short_name = raw_name.split(".")[-1]
        rls_re = re.compile(
            rf"ALTER\s+TABLE\s+(?:IF\s+EXISTS\s+)?(?:public\.)?[\"`]?{re.escape(short_name)}[\"`]?\s+ENABLE\s+ROW\s+LEVEL\s+SECURITY",
            re.IGNORECASE,
        )
        if not rls_re.search(text):
            _add(
                findings,
                "ERROR",
                "SQL_MISSING_RLS",
                loc,
                f"CREATE TABLE {short_name} missing ENABLE ROW LEVEL SECURITY",
            )


def scan_source_files(files: Sequence[Path], findings: list[GateFinding], checked: list[Path]) -> None:
    """Run static anti-slop checks across supplied source/SQL files."""
    for path in files:
        if not path.is_file():
            continue
        if SKIP_DIRS & set(path.parts):
            continue
        if path.suffix not in SCAN_SUFFIXES:
            continue
        checked.append(path)
        text = _read_text(path)
        if path.suffix == ".py":
            _scan_python(path, text, findings)
        elif path.suffix == ".rs":
            _scan_rust(path, text, findings)
        elif path.suffix in {".ts", ".tsx", ".js", ".mjs"}:
            _scan_ts_js(path, text, findings)
        elif path.suffix == ".sql":
            _scan_sql(path, text, findings)


def _scan_sprint_markdown_hype(sprint_dir: Path, findings: list[GateFinding]) -> None:
    for md in sorted(sprint_dir.rglob("*.md")):
        cleaned = _strip_quotes_and_inline_code(_read_text(md))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            hm = HYPE_WORDS_RE.search(line)
            if hm:
                _add(
                    findings,
                    "ERROR",
                    "DOC_CLAIM_HYGIENE",
                    f"{md.relative_to(sprint_dir).as_posix()}:{lineno}",
                    f"forbidden hype term {hm.group(0)!r}",
                )


def _git_diff_files(repo_root: Path, base: str) -> list[Path]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", "--diff-filter=ACMR", f"{base}...HEAD"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return []
    return [repo_root / p for p in proc.stdout.splitlines() if p.strip()]


def _git_info(repo_root: Path) -> tuple[str, str]:
    head = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=repo_root, capture_output=True, text=True, check=False
    )
    branch = subprocess.run(
        ["git", "rev-parse", "--abbrev-ref", "HEAD"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    return (
        head.stdout.strip() if head.returncode == 0 else "unknown",
        branch.stdout.strip() if branch.returncode == 0 else "unknown",
    )


BLACKROD_BLOCKING_DECISIONS = frozenset({
    "BLOCK_APPROVAL",
    "FORCE_FIXES",
    "STRIP_DONE_CREDIT",
    "QUARANTINE",
    "ROLLBACK",
    "ESCALATE_TO_SVP",
})
BLACKROD_CLEARED_DECISIONS = frozenset({"NO_ACTION", "ARCHITECT_OVERRIDE"})


def _extract_section_body(text: str, heading: str) -> str:
    match = re.search(rf"^##\s+{re.escape(heading)}\s*$", text, re.IGNORECASE | re.M)
    if not match:
        return ""
    rest = text[match.end() :]
    next_heading = re.search(r"^##\s+\S", rest, re.M)
    return rest[: next_heading.start()] if next_heading else rest


def _check_blackrod_enforcement(
    sprint_dir: Path,
    repo_root: Path,
    findings: list[GateFinding],
    checked: list[Path],
) -> None:
    report = sprint_dir / "1_issues" / "blackrod_action_report.md"
    if not report.is_file():
        return
    checked.append(report)
    text = _read_text(report)
    _check_placeholders(report, findings)

    decision_body = _extract_section_body(text, "Enforcement Decision")
    dm = re.search(r"\b([A-Z][A-Z0-9_]+)\b", decision_body)
    valid_decisions = BLACKROD_BLOCKING_DECISIONS | BLACKROD_CLEARED_DECISIONS
    if not dm or dm.group(1) not in valid_decisions:
        _add(
            findings,
            "ERROR",
            "BLACKROD_INVALID_DECISION",
            "1_issues/blackrod_action_report.md",
            "blackrod_action_report.md must declare a valid ## Enforcement Decision",
        )
        return

    decision = dm.group(1)
    if decision in BLACKROD_BLOCKING_DECISIONS:
        _add(
            findings,
            "ERROR",
            "BLACKROD_ENFORCEMENT_BLOCK",
            "1_issues/blackrod_action_report.md",
            f"Blackrod active enforcement decision {decision!r} blocks DevOps/release progression until mitigated",
        )
        return

    if decision == "NO_ACTION":
        ev_body = _extract_section_body(text, "Resolution Evidence")
        ev_tokens = re.findall(r"(?:evidence/[A-Za-z0-9_./-]+)", ev_body)
        valid_ev: list[Path] = []
        for token in ev_tokens:
            resolved = _resolve_evidence_path(token, sprint_dir, repo_root)
            if resolved is not None and resolved.is_file() and resolved.stat().st_size > 0:
                valid_ev.append(resolved)
        if not valid_ev:
            _add(
                findings,
                "ERROR",
                "BLACKROD_MITIGATION_MISSING_EVIDENCE",
                "1_issues/blackrod_action_report.md",
                "clearing a Blackrod report with NO_ACTION requires an existing non-empty file under ## Resolution Evidence",
            )
        else:
            checked.extend(valid_ev)
        return

    rationale_body = _extract_section_body(text, "Architect Override Rationale").strip()
    if len(rationale_body) < 12 or PLACEHOLDER_RE.search(rationale_body):
        _add(
            findings,
            "ERROR",
            "BLACKROD_OVERRIDE_MISSING_RATIONALE",
            "1_issues/blackrod_action_report.md",
            "ARCHITECT_OVERRIDE requires non-empty ## Architect Override Rationale",
        )


def verify_sprint(
    *,
    repo_root: Path,
    sprint_dir: Path | None,
    stage: str,
    allow_template: bool = False,
    diff_base: str | None = None,
    scan_files: Sequence[Path] = (),
    check_git: bool = False,
) -> dict[str, object]:
    """Run requested sprint stage and/or static anti-slop checks and build receipt."""
    findings: list[GateFinding] = []
    checked: list[Path] = []

    if sprint_dir is not None:
        if not sprint_dir.is_dir():
            _add(findings, "ERROR", "SPRINT_DIR_MISSING", str(sprint_dir), "sprint directory missing")
        else:
            stage_idx = STAGES.index(stage)
            _check_planning(sprint_dir, allow_template, findings, checked)
            if stage_idx >= STAGES.index("review"):
                _check_review(sprint_dir, findings, checked)
            if stage_idx >= STAGES.index("execution"):
                _check_execution(sprint_dir, repo_root, check_git, findings, checked)
            if stage_idx >= STAGES.index("devops"):
                _check_blackrod_enforcement(sprint_dir, repo_root, findings, checked)
                _check_devops(sprint_dir, repo_root, findings, checked)
            if stage_idx >= STAGES.index("retrospective"):
                _check_retrospective(sprint_dir, findings, checked)
            if stage_idx >= STAGES.index("vp-briefing"):
                _check_vp_briefing(sprint_dir, findings, checked)
            _scan_sprint_markdown_hype(sprint_dir, findings)

    files_to_scan: list[Path] = list(scan_files)
    if diff_base:
        files_to_scan.extend(_git_diff_files(repo_root, diff_base))
    if files_to_scan:
        deduped = list(dict.fromkeys(p.resolve() for p in files_to_scan))
        scan_source_files(deduped, findings, checked)

    unique_checked = list(dict.fromkeys(p.resolve() for p in checked if p.is_file()))
    head_sha, branch_name = _git_info(repo_root)
    error_count = sum(1 for f in findings if f.severity == "ERROR")
    warn_count = sum(1 for f in findings if f.severity == "WARN")
    return {
        "schema": SCHEMA_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "status": "PASS" if error_count == 0 else "REFUSED",
        "sprint_dir": sprint_dir.as_posix() if sprint_dir else None,
        "stage": stage if sprint_dir else "scan-only",
        "git_head": head_sha,
        "git_branch": branch_name,
        "error_count": error_count,
        "warn_count": warn_count,
        "checked_files": [asdict(_sha256_file(p)) for p in unique_checked],
        "findings": [asdict(f) for f in findings],
    }


def _write_json_atomic(path: Path, payload: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=".tmp_receipt_")
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(raw)
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Fail-closed sprint and anti-slop gate verifier.")
    parser.add_argument("--sprint-dir", type=Path, default=None)
    parser.add_argument("--stage", choices=STAGES, default="planning")
    parser.add_argument("--allow-template", action="store_true")
    parser.add_argument("--diff-base", default=None)
    parser.add_argument("--scan-files", nargs="*", type=Path, default=[])
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument("--check-git", action="store_true")
    parser.add_argument("--receipt-out", type=Path, default=None)
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.sprint_dir is None and args.diff_base is None and not args.scan_files:
        parser.error("provide --sprint-dir, --diff-base, or --scan-files")

    root = args.repo_root.resolve()
    sprint_dir = (
        args.sprint_dir if args.sprint_dir.is_absolute() else (root / args.sprint_dir)
    ).resolve() if args.sprint_dir else None
    scan_paths = [p if p.is_absolute() else (root / p) for p in args.scan_files]

    receipt = verify_sprint(
        repo_root=root,
        sprint_dir=sprint_dir,
        stage=args.stage,
        allow_template=args.allow_template,
        diff_base=args.diff_base,
        scan_files=scan_paths,
        check_git=args.check_git,
    )
    if args.receipt_out is not None:
        out_path = args.receipt_out if args.receipt_out.is_absolute() else (root / args.receipt_out)
        _write_json_atomic(out_path, receipt)

    for finding in receipt["findings"]:  # type: ignore[attr-defined]
        print(
            f"[{finding['severity']}] {finding['code']}: {finding['locus']}: {finding['message']}"
        )
    print(
        f"SPRINT_GATE_VERIFIER: {receipt['status']} "
        f"(stage={receipt['stage']} errors={receipt['error_count']} warnings={receipt['warn_count']})"
    )
    return 0 if receipt["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
