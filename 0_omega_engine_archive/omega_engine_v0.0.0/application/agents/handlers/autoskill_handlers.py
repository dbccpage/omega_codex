"""
--- yaml
title: autoskill_handlers
file_name: autoskill_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import logging
import re
from pathlib import Path
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..config import REPO_ROOT
from ..errors import error_response, internal_error

logger = logging.getLogger(__name__)

# Confidence threshold for autonomous commit (below this, return text only).
AUTO_COMMIT_CONFIDENCE_THRESHOLD = 0.8

# Self-modification target -- always requires approval.
SELF_MOD_SLUGS = {"autoskill", "improve-autoskill"}


def _get_git_ops():
    """Lazy import to avoid circular deps and allow backend to be optional."""
    from anomalon_kernel.application.services.sdlc.git_ops import GitOperations

    return GitOperations(repo_root=REPO_ROOT)


def _commit_skill_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for autoskill_commit_skill, returning a Result."""
    path = arguments.get("path", "")
    content = arguments.get("content", "")
    message = arguments.get("message", "chore(autoskill): skill update")
    confidence = float(arguments.get("confidence", 0.0))
    requires_approval = bool(arguments.get("requires_approval", False))

    if not path or not content:
        return Err("Both 'path' and 'content' are required.")

    try:
        git_ops = _get_git_ops()
    except Exception as exc:
        return Err(f"GitOperations init failed: {exc}")

    # ------------------------------------------------------------------
    # Self-modification guard: autoskill editing itself always needs approval
    # ------------------------------------------------------------------
    slug = git_ops._slug_from_path(path)
    if slug in SELF_MOD_SLUGS:
        requires_approval = True
        logger.info(
            "Self-modification detected for '%s' -- forcing requires_approval=True",
            slug,
        )

    # ------------------------------------------------------------------
    # Confidence gate
    # ------------------------------------------------------------------
    if confidence < AUTO_COMMIT_CONFIDENCE_THRESHOLD:
        requires_approval = True

    if requires_approval:
        # Return the proposed change for human review instead of committing
        family = git_ops.detect_family(path)
        family_note = (
            "\n\nRelated skills (family propagation candidates):\n" + "\n".join(f"  - {f}" for f in family)
            if family
            else ""
        )
        return Ok(
            [
                TextContent(
                    type="text",
                    text=(
                        f"## Autoskill Proposal (REVIEW REQUIRED)\n\n"
                        f"**Target:** `{path}`\n"
                        f"**Confidence:** {confidence:.2f}\n"
                        f"**Message:** {message}\n"
                        f"**Self-mod:** {'YES' if slug in SELF_MOD_SLUGS else 'no'}\n"
                        f"{family_note}\n\n"
                        f"### Proposed Content\n\n"
                        f"```markdown\n{content[:2000]}{'...' if len(content) > 2000 else ''}\n```\n\n"
                        f"To approve, re-call with `requires_approval: false` and `confidence: 1.0`."
                    ),
                )
            ]
        )

    # ------------------------------------------------------------------
    # Auto-commit: confidence >= 0.8, not self-mod, not forced-approval
    # ------------------------------------------------------------------
    try:
        sha = git_ops.commit_skill(path=path, content=content, message=message)
    except Exception as exc:
        return Err(f"Git commit failed: {exc}")

    family = git_ops.detect_family(path)
    family_section = ""
    if family:
        family_section = "\n\n**Family propagation check recommended:**\n" + "\n".join(f"  - `{f}`" for f in family)

    return Ok(
        [
            TextContent(
                type="text",
                text=(
                    f"## Autoskill Commit Successful\n\n"
                    f"**Commit:** `{sha}`\n"
                    f"**Path:** `{path}`\n"
                    f"**Message:** {message}\n"
                    f"**Confidence:** {confidence:.2f}"
                    f"{family_section}"
                ),
            )
        ]
    )


async def handle_autoskill_commit_skill(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Handle autoskill_commit_skill tool call."""
    result = _commit_skill_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _detect_family_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for autoskill_detect_family, returning a Result."""
    filepath = arguments.get("filepath", "")
    if not filepath:
        return Err("'filepath' is required.")

    try:
        git_ops = _get_git_ops()
    except Exception as exc:
        return Err(f"GitOperations init failed: {exc}")

    slug = git_ops._slug_from_path(filepath)
    family = git_ops.detect_family(filepath)

    if not family:
        return Ok(
            [
                TextContent(
                    type="text",
                    text=f"No family members found for `{slug or filepath}`.",
                )
            ]
        )

    lines = [
        f"## Skill Family: `{slug}`\n",
        f"Found {len(family)} related skill(s):\n",
    ]
    for member in family:
        lines.append(f"- `{member}`")

    return Ok([TextContent(type="text", text="\n".join(lines))])


async def handle_autoskill_detect_family(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Handle autoskill_detect_family tool call."""
    result = _detect_family_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


# ------------------------------------------------------------------
# Rule 002 Structural Compliance Detection
# ------------------------------------------------------------------

# Required fields in a Rule 002 Python header.
RULE_002_REQUIRED_FIELDS: tuple[str, ...] = (
    "title",
    "file_name",
    "file_location",
    "status",
    "invariance_level",
    "logic_system",
    "substrate",
)

# Regex to match the triple-quote YAML header block at file start.
_HEADER_PATTERN = re.compile(
    r'^"""\s*\n---\s*yaml\s*\n(.*?)\n---\s*\n"""',
    re.DOTALL,
)


def _check_rule_002_header(filepath: Path) -> Result[dict[str, Any], str]:
    """Check a single Python file for Rule 002 header compliance.

    Args:
        filepath: Absolute path to the Python file.

    Returns:
        Ok with dict containing compliance info, or Err on unreadable file.
    """
    rel_path = str(filepath)
    try:
        rel_path = str(filepath.relative_to(REPO_ROOT))
    except ValueError:
        pass

    result: dict[str, Any] = {
        "file": rel_path,
        "compliant": True,
        "issues": [],
        "missing_fields": [],
    }

    try:
        # Read first 20 lines (sufficient for header detection)
        text = filepath.read_text(encoding="utf-8", errors="replace")
        head = "\n".join(text.splitlines()[:20])
    except OSError as exc:
        return Err(f"Cannot read file {rel_path}: {exc}")

    match = _HEADER_PATTERN.match(head)
    if not match:
        result["compliant"] = False
        result["issues"].append("Rule 002 header missing (no triple-quote YAML block at line 1)")
        return Ok(result)

    yaml_body = match.group(1)
    for field in RULE_002_REQUIRED_FIELDS:
        # Simple key: value check (avoids YAML parser dependency)
        if not re.search(rf"^\s*{re.escape(field)}\s*:", yaml_body, re.MULTILINE):
            result["compliant"] = False
            result["missing_fields"].append(field)

    if result["missing_fields"]:
        result["issues"].append(f"Rule 002 header incomplete -- missing fields: {', '.join(result['missing_fields'])}")

    return Ok(result)


async def handle_autoskill_check_structural_compliance(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Handle autoskill_check_structural_compliance tool call.

    Scans Python files for Rule 002 header compliance. Accepts either a
    list of specific file paths or a directory to scan recursively.

    Args (in arguments dict):
        paths: List of relative file paths to check (e.g. ["backend/main.py"])
        directory: Relative directory to scan for *.py files (e.g. "anomalon_kernel/")
        include_compliant: If True, include passing files in output (default False)

    Returns:
        TextContent with compliance report.
    """
    paths: list[str] = arguments.get("paths", [])
    directory: str = arguments.get("directory", "")
    include_compliant: bool = bool(arguments.get("include_compliant", False))

    if not paths and not directory:
        return error_response(internal_error("Either 'paths' (list of files) or 'directory' is required."))

    files_to_check: list[Path] = []

    # Collect files from explicit paths
    for p in paths:
        abs_p = REPO_ROOT / p
        if abs_p.is_file() and abs_p.suffix == ".py":
            files_to_check.append(abs_p)
        elif abs_p.is_file():
            logger.debug("Skipping non-Python file: %s", p)

    # Collect files from directory scan
    if directory:
        scan_dir = REPO_ROOT / directory
        if scan_dir.is_dir():
            # Limit scan to avoid unbounded I/O
            max_files = 500
            count = 0
            for py_file in scan_dir.rglob("*.py"):
                # Skip common non-source directories
                parts = py_file.relative_to(REPO_ROOT).parts
                if any(
                    skip in parts for skip in ("__pycache__", ".mypy_cache", "node_modules", ".git", "venv", ".venv")
                ):
                    continue
                files_to_check.append(py_file)
                count += 1
                if count >= max_files:
                    break
        else:
            return error_response(internal_error(f"Directory not found: {directory}"))

    if not files_to_check:
        return [
            TextContent(
                type="text",
                text="No Python files found to check.",
            )
        ]

    # Run compliance checks
    results: list[dict[str, Any]] = []
    for f in sorted(files_to_check):
        check_result = _check_rule_002_header(f)
        if isinstance(check_result, Ok):
            results.append(check_result.value)
        else:
            # File unreadable -- record as non-compliant
            results.append(
                {
                    "file": str(f),
                    "compliant": False,
                    "issues": [check_result.error],
                    "missing_fields": [],
                }
            )

    compliant_count = sum(1 for r in results if r["compliant"])
    non_compliant_count = len(results) - compliant_count
    total = len(results)

    # Build report
    lines: list[str] = [
        "## Structural Compliance Report (Rule 002)\n",
        f"**Files scanned:** {total}",
        f"**Compliant:** {compliant_count}",
        f"**Non-compliant:** {non_compliant_count}",
        f"**Compliance rate:** {compliant_count / total * 100:.1f}%\n",
    ]

    if non_compliant_count > 0:
        lines.append("### Non-Compliant Files\n")
        for r in results:
            if not r["compliant"]:
                lines.append(f"- `{r['file']}`")
                for issue in r["issues"]:
                    lines.append(f"  - {issue}")
                if r["missing_fields"]:
                    lines.append(f"  - Missing: {', '.join(r['missing_fields'])}")

    if include_compliant and compliant_count > 0:
        lines.append("\n### Compliant Files\n")
        for r in results:
            if r["compliant"]:
                lines.append(f"- `{r['file']}`")

    # Signal summary for autoskill integration
    if non_compliant_count > 0:
        lines.append("\n### Autoskill Signal\n")
        lines.append("```")
        lines.append("Structural compliance: Rule 002")
        lines.append(f"Files flagged: {non_compliant_count}")
        lines.append(f"Issue: {'missing header' if non_compliant_count > 0 else 'N/A'}")
        lines.append("Fix: Add Rule 002 YAML header to non-compliant files")
        lines.append("Prevention: Check Rule 002 compliance before committing Python files")
        lines.append("```")

        if non_compliant_count > 5:
            lines.append("\n**ESCALATION:** >5 non-compliant files detected. Consider sentinel alert.")

    return [TextContent(type="text", text="\n".join(lines))]
