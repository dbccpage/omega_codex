"""
--- yaml
title: skills
file_name: skills.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skills management module for agents server.

Handles skill package listing, retrieval, template rendering, and scaffolding.

STORY-021-009: Skill Slug Validation Hardening
- Added SAFE_SLUG_PATTERN for strict regex validation
- Prevents path traversal via encoded characters, unicode, etc.
"""

import json
import logging
import re
from dataclasses import dataclass
from datetime import datetime, timezone
from fnmatch import fnmatch
from pathlib import Path
from typing import Any
from urllib.parse import unquote

import yaml  # type: ignore[import-untyped]

from .config import (
    DENIED_WRITE_PATTERNS,
    DOT_SKILLS_ROOT,
    KERNEL_SKILLS_ROOT,
    REPO_ROOT,
    RESULTS_FILE,
    SKILL_ROOTS_ORDERED,
)
from .templating import render_skill_template

# STORY-021-009: Strict regex pattern for skill slugs
# - Must start and end with alphanumeric (lowercase)
# - Middle can include hyphens
# - No uppercase, underscores, or special characters
# - Minimum 2 characters (or exactly 1 alphanumeric)
SAFE_SLUG_PATTERN = re.compile(r"^[a-z0-9]([a-z0-9-]*[a-z0-9])?$")

# Maximum slug length to prevent DoS via long strings
MAX_SLUG_LENGTH = 100


def validate_skill_slug(slug: str | None) -> tuple[bool, str | None]:
    """
    Validate a skill slug against strict security requirements.

    STORY-021-009: Skill Slug Validation Hardening

    Checks:
    - Not None or empty
    - Not too long (DoS prevention)
    - No URL-encoded characters that could bypass validation
    - Matches SAFE_SLUG_PATTERN regex
    - No path traversal sequences

    Args:
        slug: The skill slug to validate

    Returns:
        Tuple of (is_valid, error_message). error_message is None if valid.
    """
    # Check for None or empty
    if not slug:
        return False, "Skill slug cannot be empty"

    # Check length
    if len(slug) > MAX_SLUG_LENGTH:
        return False, f"Skill slug too long (max {MAX_SLUG_LENGTH} characters)"

    # Decode URL-encoded characters to catch bypass attempts
    # e.g., "%2F" -> "/" or "%2e%2e" -> ".."
    decoded = unquote(slug)
    if decoded != slug:
        # Slug contained URL-encoded characters
        return False, "Skill slug contains encoded characters"

    # Check for null bytes (can cause issues in C-based libraries)
    if "\x00" in slug:
        return False, "Skill slug contains null bytes"

    # Check for path traversal sequences (defense in depth)
    if ".." in slug or "/" in slug or "\\" in slug:
        return False, "Skill slug contains path traversal characters"

    # Check against strict regex pattern
    if not SAFE_SLUG_PATTERN.match(slug):
        return False, (
            "Skill slug must contain only lowercase letters, numbers, and hyphens, "
            "and must start and end with an alphanumeric character"
        )

    return True, None


def validate_prefix_filter(prefix: str | None) -> tuple[bool, str | None]:
    """
    Validate a prefix filter for skill listing.

    Less strict than full slug validation since it's a prefix filter,
    but still prevents path traversal.

    Args:
        prefix: The prefix filter to validate

    Returns:
        Tuple of (is_valid, error_message). error_message is None if valid.
    """
    if prefix is None:
        return True, None

    if len(prefix) > MAX_SLUG_LENGTH:
        return False, f"Prefix too long (max {MAX_SLUG_LENGTH} characters)"

    # Decode URL-encoded characters
    decoded = unquote(prefix)
    if decoded != prefix:
        return False, "Prefix contains encoded characters"

    # Check for null bytes
    if "\x00" in prefix:
        return False, "Prefix contains null bytes"

    # Check for path traversal
    if ".." in prefix or "/" in prefix or "\\" in prefix:
        return False, "Prefix contains path traversal characters"

    # Allow partial matches, so just check for obviously invalid characters
    # Must be lowercase alphanumeric or hyphen
    if not re.match(r"^[a-z0-9-]*$", prefix):
        return False, "Prefix must contain only lowercase letters, numbers, and hyphens"

    return True, None


@dataclass
class TemplateValidationResult:
    """Result of validating template inputs before rendering.

    Attributes:
        success: Whether validation passed.
        template_name: The template name (None on failure).
        output_path_str: The output path string (None on failure).
        output_path: The resolved output Path (None on failure).
        error: Error dictionary (None on success).
    """

    success: bool
    template_name: str | None = None
    output_path_str: str | None = None
    output_path: Path | None = None
    error: dict | None = None


logger = logging.getLogger(__name__)


def verify_rule_009_dual_header(skill_md_content: str) -> tuple[bool, str | None]:
    """RULE 009: Verify skill has Anthropic header + Anomalon Sovereign header.

    Returns (True, None) if compliant, (False, error_msg) otherwise.
    """
    if not skill_md_content.startswith("---"):
        return False, "Missing Anthropic header (expected --- at start)"

    # Find first frontmatter block (Anthropic)
    end1 = skill_md_content.find("---", 3)
    if end1 == -1:
        return False, "Anthropic header not closed"

    first_block = skill_md_content[3:end1].strip()
    if "name:" not in first_block or "description:" not in first_block:
        return False, "Anthropic header missing name or description"

    # Look for Anomalon Sovereign header (--- yaml ... anomalon:)
    rest = skill_md_content[end1 + 3 :].lstrip()
    if not rest.startswith("--- yaml"):
        return False, "Missing Anomalon Sovereign header (expected --- yaml after Anthropic)"

    end2 = rest.find("---", 9)
    if end2 == -1:
        return False, "Anomalon Sovereign header not closed"

    second_block = rest[9:end2].strip()
    if "anomalon:" not in second_block:
        return False, "Anomalon Sovereign header missing anomalon: key"

    return True, None


def parse_skill_frontmatter(skill_md_content: str) -> dict:
    """
    Parse YAML frontmatter from SKILL.md content.

    Expects format:
    ---
    name: skill-name
    description: ...
    allowed-tools:
      - Read
      - Write
    ---
    """
    if not skill_md_content.startswith("---"):
        return {}

    try:
        # Find end of frontmatter
        end_idx = skill_md_content.find("---", 3)
        if end_idx == -1:
            return {}

        frontmatter_yaml = skill_md_content[3:end_idx].strip()
        return yaml.safe_load(frontmatter_yaml) or {}
    except Exception:
        return {}


def _resolve_skill_dir(slug: str) -> tuple[Path | None, bool]:
    """Resolve skill directory across SKILL_ROOTS_ORDERED.

    Returns (skill_dir, from_kernel). from_kernel=True if from KERNEL_SKILLS_ROOT or .skills.
    """
    for root in SKILL_ROOTS_ORDERED:
        if not root.exists():
            continue
        skill_dir = root / slug
        if skill_dir.is_dir() and (skill_dir / "SKILL.md").exists():
            from_kernel = root in (KERNEL_SKILLS_ROOT, DOT_SKILLS_ROOT)
            return skill_dir, from_kernel
    return None, False


def _get_file_names(directory: Path) -> list[str]:
    """Get list of file names in a directory."""
    if not directory.exists():
        return []
    return [f.name for f in directory.iterdir() if f.is_file()]


def _build_skill_metadata(skill_dir: Path, frontmatter: dict[str, Any]) -> dict[str, Any]:
    """Build skill metadata dict from directory and frontmatter. Keys match sdlc.agents.skills (slug, name)."""
    slug = skill_dir.name
    templates = _get_file_names(skill_dir / "templates")
    examples = _get_file_names(skill_dir / "examples")

    return {
        "slug": slug,
        "name": frontmatter.get("name", slug),
        "description": frontmatter.get("description", ""),
        "allowed_tools": frontmatter.get("allowed-tools", []),
        "has_templates": len(templates) > 0,
        "template_count": len(templates),
        "has_examples": len(examples) > 0,
        "example_count": len(examples),
    }


def list_skill_packages(prefix: str | None = None) -> list[dict[str, Any]]:
    """
    List all skill packages from SKILL_ROOTS_ORDERED (kernel first).

    Args:
        prefix: Optional prefix filter for skill names.

    Returns:
        List of skill metadata dicts. Returns empty list if prefix is invalid.
    """
    skills: list[dict[str, Any]] = []
    seen_slugs: set[str] = set()

    is_valid, error = validate_prefix_filter(prefix)
    if not is_valid:
        logger.warning("Invalid prefix filter rejected: %s - %s", prefix, error)
        return skills

    for root in SKILL_ROOTS_ORDERED:
        if not root.exists():
            continue
        for skill_dir in sorted(root.iterdir()):
            if not skill_dir.is_dir() or skill_dir.name.startswith("_"):
                continue
            slug = skill_dir.name
            if slug in seen_slugs:
                continue
            if prefix and not slug.startswith(prefix):
                continue
            skill_md = skill_dir / "SKILL.md"
            if not skill_md.exists():
                continue
            try:
                content = skill_md.read_text(encoding="utf-8")
                from_kernel = root in (KERNEL_SKILLS_ROOT, DOT_SKILLS_ROOT)
                if from_kernel:
                    ok, err = verify_rule_009_dual_header(content)
                    if not ok:
                        logger.debug("Skill %s skipped: RULE 009 violation: %s", slug, err)
                        continue
                frontmatter = parse_skill_frontmatter(content)
                skills.append(_build_skill_metadata(skill_dir, frontmatter))
                seen_slugs.add(slug)
            except Exception:
                continue

    return skills


def _get_file_inventory(directory: Path, include_jinja2_flag: bool = False) -> list[dict[str, Any]]:
    """
    Get inventory of files in a directory.

    Args:
        directory: Directory to scan.
        include_jinja2_flag: If True, include 'is_jinja2' flag in results.

    Returns:
        List of file metadata dicts.
    """
    inventory = []
    if directory.exists():
        for f in sorted(directory.iterdir()):
            if f.is_file():
                file_info: dict[str, Any] = {
                    "name": f.name,
                    "size_bytes": f.stat().st_size,
                }
                if include_jinja2_flag:
                    file_info["is_jinja2"] = f.suffix == ".j2"
                inventory.append(file_info)
    return inventory


def get_skill_package(slug: str) -> dict[str, Any] | None:
    """
    Get detailed information about a skill package.

    Resolves across SKILL_ROOTS_ORDERED. RULE 009 enforced for kernel roots.
    """
    is_valid, error = validate_skill_slug(slug)
    if not is_valid:
        logger.warning("Invalid skill slug rejected: %s - %s", slug, error)
        return {"error": f"Invalid skill slug: {error}", "slug": slug}

    skill_dir, from_kernel = _resolve_skill_dir(slug)
    if skill_dir is None:
        return None

    skill_md = skill_dir / "SKILL.md"
    try:
        content = skill_md.read_text(encoding="utf-8")
        if from_kernel:
            ok, err = verify_rule_009_dual_header(content)
            if not ok:
                return {"error": f"RULE 009 violation: {err}", "slug": slug}
        frontmatter = parse_skill_frontmatter(content)
        templates = _get_file_inventory(skill_dir / "templates", include_jinja2_flag=True)
        examples = _get_file_inventory(skill_dir / "examples")
        return {
            "slug": slug,
            "name": frontmatter.get("name", slug),
            "description": frontmatter.get("description", ""),
            "allowed_tools": frontmatter.get("allowed-tools", []),
            "skill_md_content": content,
            "templates": templates,
            "examples": examples,
            "path": str(skill_dir),
        }
    except Exception as e:
        return {"error": str(e), "slug": slug}


class _SkillLoadMorphism:
    """IAnomalon[str, dict|None]: core skill load. Used with dimap for symbolic lift."""

    effect_tag: str = "SKILL_LOAD"

    def __call__(self, slug: str) -> dict[str, Any] | None:
        return get_skill_package(slug)

    def verify(self) -> bool:
        return KERNEL_SKILLS_ROOT.exists() or DOT_SKILLS_ROOT.exists()


def skill_load_with_dimap(raw_request: dict[str, Any]) -> dict[str, Any] | None:
    """Profunctor dimap: lift request into symbolic domain before execution."""
    from anomalon_kernel.domain import dimap

    slug = raw_request.get("slug") or raw_request.get("skill_slug") or raw_request.get("name")
    if not slug:
        return None
    is_valid, _ = validate_skill_slug(slug)
    if not is_valid:
        return None

    loader = _SkillLoadMorphism()
    morphed = dimap(loader, lambda _: slug, lambda x: x)
    return morphed(raw_request)


def _resolve_and_validate_path(path: Path) -> tuple[Path | None, str | None]:
    """
    Resolve path and validate it's within repo root.

    Returns:
        Tuple of (resolved_path, error_message). One will be None.
    """
    try:
        resolved_path = path.resolve()
    except (OSError, ValueError) as e:
        logger.warning("Invalid path resolution for %s: %s", path, e)
        return None, "Invalid path"

    try:
        resolved_path.relative_to(REPO_ROOT)
    except ValueError:
        return None, f"Path '{path}' is outside repository root"

    return resolved_path, None


def _matches_denied_pattern(rel_path_str: str, path_name: str, pattern: str) -> bool:
    """Check if path matches a denied pattern."""
    if pattern.startswith("**/"):
        # Pattern like **/node_modules/** - check if any part of path contains the core
        core_pattern = pattern.replace("**/", "")
        if core_pattern.endswith("/**"):
            core_pattern = core_pattern[:-3]
        # Check if the core pattern appears anywhere in the path
        return core_pattern in rel_path_str or fnmatch(rel_path_str, pattern)

    # Check against both the full path and just the filename
    return fnmatch(rel_path_str, pattern) or fnmatch(path_name, pattern)


def validate_write_path(
    path: Path,
    denied_patterns: list[str] | None = None,
) -> tuple[bool, str]:
    """
    Validate if a path is allowed for writing based on workspace policy.

    Args:
        path: The target path to validate.
        denied_patterns: Optional list of glob patterns to deny. Uses defaults if None.

    Returns:
        Tuple of (is_allowed, reason).
    """
    if denied_patterns is None:
        denied_patterns = DENIED_WRITE_PATTERNS

    # Resolve and validate path
    resolved_path, error = _resolve_and_validate_path(path)
    if error:
        return False, error

    # At this point resolved_path is guaranteed to be Path (not None)
    # because _resolve_and_validate_path returns (None, error) or (path, None)
    assert resolved_path is not None  # STORY-021-006: Type narrowing for mypy

    # Get relative path string for pattern matching
    try:
        rel_path = resolved_path.relative_to(REPO_ROOT)
        rel_path_str = str(rel_path)
    except ValueError:
        rel_path_str = str(path)

    # Check denied patterns (explicit deny wins)
    for pattern in denied_patterns:
        if _matches_denied_pattern(rel_path_str, path.name, pattern):
            return False, f"Path '{path}' matches denied pattern '{pattern}'"

    return True, "Path allowed"


def _create_error_dict(template_name: str, error: str, output_path: str | None = None) -> dict:
    """Create a standardized error dictionary."""
    error_dict: dict[str, Any] = {"template": template_name, "error": error}
    if output_path:
        error_dict["output_path"] = output_path
    return error_dict


def _validate_template_exists(template_name: str, templates_dir: Path) -> tuple[bool, str | None]:
    """Check if template exists and return error message if not."""
    template_path = templates_dir / template_name
    if template_path.exists():
        return True, None

    available = [f.name for f in templates_dir.iterdir() if f.is_file()]
    return False, f"Template not found. Available: {', '.join(available)}"


def _resolve_output_path(output_path_str: str) -> Path:
    """Resolve output path relative to repo root."""
    output_path = Path(output_path_str)
    if not output_path.is_absolute():
        output_path = REPO_ROOT / output_path
    return output_path


def _create_planned_write(
    template_name: str,
    output_path: Path,
    output_path_str: str,
    rendered_content: str,
    preview_chars: int,
) -> dict:
    """Create planned write dictionary."""
    preview = rendered_content[:preview_chars]
    if len(rendered_content) > preview_chars:
        preview += "..."

    return {
        "template_name": template_name,
        "output_path": str(output_path),
        "relative_path": output_path_str,
        "rendered_content": rendered_content,
        "content_length": len(rendered_content),
        "preview": preview,
    }


def _validate_template_inputs(
    item: dict[str, Any],
    templates_dir: Path,
    overwrite: bool,
) -> TemplateValidationResult:
    """
    Validate template item inputs before rendering.

    Returns:
        TemplateValidationResult with success=True and populated fields on success,
        or success=False with error dict on failure.
    """
    template_name = item.get("template_name")
    output_path_str = item.get("output_path")

    if not template_name or not output_path_str:
        return TemplateValidationResult(
            success=False,
            error=_create_error_dict(template_name or "unknown", "Missing template_name or output_path"),
        )

    # Validate template exists
    exists, error_msg = _validate_template_exists(template_name, templates_dir)
    if not exists:
        # When exists=False, error_msg is guaranteed to be str (not None)
        assert error_msg is not None  # STORY-021-006: Type narrowing for mypy
        return TemplateValidationResult(
            success=False,
            error=_create_error_dict(template_name, error_msg),
        )

    # Resolve and validate output path
    output_path = _resolve_output_path(output_path_str)
    is_allowed, reason = validate_write_path(output_path)
    if not is_allowed:
        return TemplateValidationResult(
            success=False,
            error=_create_error_dict(template_name, reason, output_path_str),
        )

    # Check for existing file
    if output_path.exists() and not overwrite:
        return TemplateValidationResult(
            success=False,
            error=_create_error_dict(
                template_name, "File already exists (set overwrite=true to replace)", output_path_str
            ),
        )

    return TemplateValidationResult(
        success=True,
        template_name=template_name,
        output_path_str=output_path_str,
        output_path=output_path,
    )


def _validate_and_render_template(
    slug: str,
    templates_dir: Path,
    item: dict[str, Any],
    params: dict[str, Any],
    overwrite: bool,
    preview_chars: int,
) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    """
    Validate and render a single template.

    Returns:
        Tuple of (planned_write_dict, error_dict). One will be None.
    """
    validation = _validate_template_inputs(item, templates_dir, overwrite)
    if not validation.success:
        return None, validation.error

    # After validation, these are guaranteed to be non-None
    assert validation.template_name is not None
    assert validation.output_path_str is not None
    assert validation.output_path is not None

    # Render template
    render_result = render_skill_template(
        slug=slug,
        template_name=validation.template_name,
        params=params,
        sandboxed=True,
    )

    if not render_result["success"]:
        return None, _create_error_dict(validation.template_name, render_result["error"], validation.output_path_str)

    planned_write = _create_planned_write(
        validation.template_name,
        validation.output_path,
        validation.output_path_str,
        render_result["rendered"],
        preview_chars,
    )

    return planned_write, None


def _write_scaffold_file(write_item: dict) -> tuple[dict | None, dict | None]:
    """
    Write a single scaffolded file.

    Returns:
        Tuple of (written_file_dict, error_dict). One will be None.
    """
    output_path = Path(write_item["output_path"])
    try:
        # Create parent directories if needed
        output_path.parent.mkdir(parents=True, exist_ok=True)

        # Write the file
        output_path.write_text(write_item["rendered_content"], encoding="utf-8")

        written_file = {
            "template_name": write_item["template_name"],
            "output_path": write_item["output_path"],
            "relative_path": write_item["relative_path"],
            "content_length": write_item["content_length"],
        }
        return written_file, None
    except Exception as e:
        error = {
            "template_name": write_item["template_name"],
            "output_path": write_item["output_path"],
            "error": str(e),
        }
        return None, error


def _validate_skill_directories(slug: str) -> tuple[Path | None, str | None]:
    """Validate skill slug and directories exist."""
    is_valid, error = validate_skill_slug(slug)
    if not is_valid:
        logger.warning("Invalid skill slug rejected in scaffold: %s - %s", slug, error)
        return None, f"Invalid skill slug: {error}"

    skill_dir, _ = _resolve_skill_dir(slug)
    if skill_dir is None or not skill_dir.exists():
        return None, f"Skill '{slug}' not found"

    templates_dir = skill_dir / "templates"
    if not templates_dir.exists():
        return None, f"Skill '{slug}' has no templates/ directory"

    return templates_dir, None


def _process_template_validations(
    slug: str,
    templates_dir: Path,
    templates: list[dict],
    params: dict,
    overwrite: bool,
    preview_chars: int,
) -> tuple[list[dict], list[dict]]:
    """Process all template validations and return planned writes and errors."""
    planned_writes = []
    validation_errors = []

    for item in templates:
        planned_write, error = _validate_and_render_template(
            slug, templates_dir, item, params, overwrite, preview_chars
        )
        if error:
            validation_errors.append(error)
        elif planned_write:
            planned_writes.append(planned_write)

    return planned_writes, validation_errors


def _create_dry_run_result(slug: str, planned_writes: list[dict], validation_errors: list[dict]) -> dict:
    """Create dry run result dictionary. Keys match sdlc.agents.skills (slug)."""
    return {
        "success": len(validation_errors) == 0,
        "dry_run": True,
        "slug": slug,
        "planned_writes": planned_writes,
        "validation_errors": validation_errors,
        "total_planned": len(planned_writes),
        "total_errors": len(validation_errors),
    }


def _execute_writes(planned_writes: list[dict]) -> tuple[list[dict], list[dict]]:
    """Execute all planned writes and return written files and errors."""
    written_files = []
    write_errors = []

    for write_item in planned_writes:
        written_file, error = _write_scaffold_file(write_item)
        if error:
            write_errors.append(error)
        elif written_file:
            written_files.append(written_file)

    return written_files, write_errors


def _create_write_result(slug: str, written_files: list[dict], write_errors: list[dict]) -> dict:
    """Create write result dictionary. Keys match sdlc.agents.skills (slug)."""
    return {
        "success": len(write_errors) == 0,
        "dry_run": False,
        "slug": slug,
        "written_files": written_files,
        "write_errors": write_errors,
        "total_written": len(written_files),
        "total_errors": len(write_errors),
    }


def scaffold_skill_files(
    slug: str,
    templates: list[dict],
    params: dict,
    dry_run: bool = True,
    overwrite: bool = False,
    preview_chars: int = 200,
) -> dict:
    """
    Scaffold files from skill templates with workspace policy enforcement.

    Args:
        slug: Skill directory name (matches sdlc.agents.skills.slug).

    Returns dict with success status, written files, and any errors.
    """
    # Validate directories
    templates_dir, error = _validate_skill_directories(slug)
    if error:
        return {"success": False, "error": error}

    assert templates_dir is not None  # Type guard

    # Validate and render all templates
    planned_writes, validation_errors = _process_template_validations(
        slug, templates_dir, templates, params, overwrite, preview_chars
    )

    # Return dry run results
    if dry_run:
        return _create_dry_run_result(slug, planned_writes, validation_errors)

    # Abort if validation errors
    if validation_errors:
        return {
            "success": False,
            "dry_run": False,
            "error": "Validation failed - no files written",
            "validation_errors": validation_errors,
            "total_errors": len(validation_errors),
        }

    # Execute writes
    written_files, write_errors = _execute_writes(planned_writes)
    return _create_write_result(slug, written_files, write_errors)


def _create_scaffold_log_entry(
    slug: str,
    templates: list[dict],
    dry_run: bool,
    success: bool,
    files_written: list[str] | None,
    agent_name: str | None,
) -> dict[str, Any]:
    """Create a scaffold invocation log entry. Keys match sdlc.agents.skills (slug)."""
    return {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "type": "scaffold_invocation",
        "slug": slug,
        "templates": [t.get("template_name") for t in templates],
        "output_paths": [t.get("output_path") for t in templates],
        "dry_run": dry_run,
        "success": success,
        "files_written": files_written or [],
        "agent_name": agent_name,
    }


def _log_to_database(
    agent_name: str,
    slug: str,
    success: bool,
    record_skill_invocation_func,
    log_entry: dict[str, Any],
) -> bool:
    """Try to log scaffold invocation to database. skill_id is sdlc.agents.skills.slug."""
    try:
        db_result = record_skill_invocation_func(
            agent_name=agent_name,
            skill_id=slug,
            success=success,
        )
        db_logged = db_result.get("success", False)
        log_entry["db_result"] = db_result
        return db_logged
    except Exception as e:
        log_entry["db_error"] = str(e)
        return False


def _log_to_file(log_entry: dict[str, Any]) -> tuple[bool, Path]:
    """Log scaffold invocation to JSONL file."""
    scaffold_log_file = RESULTS_FILE.parent / "scaffold_invocations.jsonl"
    try:
        scaffold_log_file.parent.mkdir(parents=True, exist_ok=True)
        with open(scaffold_log_file, "a", encoding="utf-8") as f:
            f.write(json.dumps(log_entry) + "\n")
        return True, scaffold_log_file
    except Exception as e:
        log_entry["file_error"] = str(e)
        return False, scaffold_log_file


def log_scaffold_invocation(
    slug: str,
    templates: list[dict],
    dry_run: bool,
    success: bool,
    files_written: list[str] | None = None,
    agent_name: str | None = None,
    record_skill_invocation_func=None,
) -> dict[str, Any]:
    """
    Log a skills_scaffold invocation for auditing.

    This function logs scaffold operations non-blocking and falls back to
    JSONL file logging if the database is unavailable.

    Args:
        slug: The skill that was used (sdlc.agents.skills.slug).
        templates: List of template mappings.
        dry_run: Whether this was a dry run.
        success: Whether the scaffold operation succeeded.
        files_written: List of files written (empty for dry_run).
        agent_name: Optional agent identifier for tracking.
        record_skill_invocation_func: Optional function to record DB invocation.

    Returns:
        Dict with logging result.
    """
    log_entry = _create_scaffold_log_entry(slug, templates, dry_run, success, files_written, agent_name)

    # Try to record in database if agent_name provided
    db_logged = False
    if agent_name and record_skill_invocation_func:
        db_logged = _log_to_database(agent_name, slug, success, record_skill_invocation_func, log_entry)

    # Always log to JSONL file as backup/audit trail
    file_logged, scaffold_log_file = _log_to_file(log_entry)

    return {
        "success": db_logged or file_logged,
        "db_logged": db_logged,
        "file_logged": file_logged,
        "log_file": str(scaffold_log_file) if file_logged else None,
    }
