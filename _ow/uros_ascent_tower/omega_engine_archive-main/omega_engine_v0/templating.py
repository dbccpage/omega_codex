"""
--- yaml
title: templating
file_name: templating.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Templating utilities for skills rendering.

STORY-021-009: Added strict slug validation for render_skill_template.
"""

import logging
import re
from pathlib import Path
from typing import Any, Iterable, NamedTuple, cast
from urllib.parse import unquote

from jinja2 import Environment, FileSystemLoader, StrictUndefined, TemplateError
from jinja2.sandbox import SandboxedEnvironment

from .config import REPO_ROOT, SKILL_ROOTS_ORDERED

logger = logging.getLogger(__name__)

_JINJA_PATTERNS = ("{{", "}}", "{%", "%}")

# STORY-021-009: Strict slug validation pattern (duplicated from skills.py for encapsulation)
_SAFE_SLUG_PATTERN = re.compile(r"^[a-z0-9]([a-z0-9-]*[a-z0-9])?$")
_MAX_SLUG_LENGTH = 100


class TemplatePaths(NamedTuple):
    skill_dir: Path
    templates_dir: Path
    template_path: Path


def _validate_path_within_root(path: Path, root: Path) -> bool:
    """Validate path is within root directory after symlink resolution."""
    try:
        resolved_path = path.resolve()
        resolved_root = root.resolve()
        resolved_path.relative_to(resolved_root)
        return True
    except (ValueError, OSError):
        return False


def _iter_injection_paths(value: Any, prefix: str = "") -> Iterable[tuple[str, str]]:
    if isinstance(value, str):
        yield prefix, value
        return

    if isinstance(value, dict):
        for child_key, child_value in cast(dict[str, Any], value).items():
            child_prefix = f"{prefix}.{child_key}" if prefix else str(child_key)
            yield from _iter_injection_paths(child_value, child_prefix)
    elif isinstance(value, list):
        for idx, item in enumerate(cast(list[Any], value)):
            child_prefix = f"{prefix}[{idx}]" if prefix else f"[{idx}]"
            yield from _iter_injection_paths(item, child_prefix)


def _find_injection_key(value: Any, key_prefix: str = "") -> str | None:
    """Detect Jinja2 syntax in params to avoid injection."""
    for path, text in _iter_injection_paths(value, key_prefix):
        if any(pattern in text for pattern in _JINJA_PATTERNS):
            return path
    return None


def _validate_template_params(params: dict[str, Any]) -> tuple[bool, str | None]:
    offending = _find_injection_key(params)
    return offending is None, offending


def _validate_slug_strict(slug: str | None) -> tuple[bool, str | None]:
    """
    Validate a slug against strict security requirements.

    STORY-021-009: Skill Slug Validation Hardening
    """
    if not slug:
        return False, "cannot be empty"

    if len(slug) > _MAX_SLUG_LENGTH:
        return False, f"too long (max {_MAX_SLUG_LENGTH} characters)"

    # Check for URL-encoded characters
    decoded = unquote(slug)
    if decoded != slug:
        return False, "contains encoded characters"

    # Check for null bytes
    if "\x00" in slug:
        return False, "contains null bytes"

    # Check for path traversal
    if ".." in slug or "/" in slug or "\\" in slug:
        return False, "contains path traversal characters"

    # Check against strict regex
    if not _SAFE_SLUG_PATTERN.match(slug):
        return False, "must be lowercase alphanumeric with hyphens only"

    return True, None


def _invalid_traversal(name: str) -> bool:
    """Legacy check - replaced by _validate_slug_strict for skill slugs."""
    return ".." in name or "/" in name or "\\" in name


def _traversal_error(name: str, label: str) -> dict[str, Any] | None:
    """Check for traversal and return error dict if invalid."""
    if label in ("skill_slug", "slug"):
        # STORY-021-009: Use strict validation for skill slugs (sdlc.agents.skills.slug)
        is_valid, error = _validate_slug_strict(name)
        if not is_valid:
            logger.warning("Invalid skill slug rejected: %s - %s", name, error)
            return {"success": False, "error": f"Invalid skill slug: {error}"}
        return None

    # For template names, use basic traversal check
    if _invalid_traversal(name):
        logger.warning("Path traversal attempt in %s: %s", label, name)
        return {"success": False, "error": "Invalid template name: path traversal not allowed"}
    return None


def _validate_skill_dir(skill_dir: Path, slug: str) -> dict[str, Any] | None:
    """Validate skill directory exists and is within repo (from _resolve_skill_dir)."""
    if not skill_dir.exists():
        return {"success": False, "error": f"Skill '{slug}' not found"}
    if not _validate_path_within_root(skill_dir, REPO_ROOT):
        return {"success": False, "error": "Invalid skill path"}
    return None


def _validate_templates_dir(templates_dir: Path, slug: str) -> dict[str, Any] | None:
    """Validate templates directory exists."""
    if not templates_dir.exists():
        return {"success": False, "error": f"Skill '{slug}' has no templates/ directory"}
    return None


def _validate_template_path(template_path: Path, templates_dir: Path, template_name: str) -> dict[str, Any] | None:
    """Validate template file exists and is within templates directory."""
    if not _validate_path_within_root(template_path, templates_dir):
        return {"success": False, "error": "Invalid template path"}
    if not template_path.exists():
        available = [f.name for f in templates_dir.iterdir() if f.is_file()]
        return {
            "success": False,
            "error": f"Template '{template_name}' not found",
            "available_templates": available,
        }
    return None


def _resolve_skill_dir_for_template(slug: str) -> Path | None:
    """Resolve skill dir across SKILL_ROOTS_ORDERED (avoids circular import with skills)."""
    for root in SKILL_ROOTS_ORDERED:
        if not root.exists():
            continue
        skill_dir = root / slug
        if skill_dir.is_dir() and (skill_dir / "SKILL.md").exists():
            return skill_dir
    return None


def _prepare_paths(slug: str, template_name: str) -> tuple[TemplatePaths | None, dict[str, Any] | None]:
    """Prepare and validate all paths for template rendering. Resolves across SKILL_ROOTS_ORDERED."""
    traversal_error = _traversal_error(slug, "slug") or _traversal_error(template_name, "template_name")
    if traversal_error:
        return None, traversal_error

    skill_dir = _resolve_skill_dir_for_template(slug)
    if skill_dir is None:
        return None, {"success": False, "error": f"Skill '{slug}' not found"}
    templates_dir = skill_dir / "templates"
    template_path = templates_dir / template_name

    # Validate each path component
    if error := _validate_skill_dir(skill_dir, slug):
        return None, error
    if error := _validate_templates_dir(templates_dir, slug):
        return None, error
    if error := _validate_template_path(template_path, templates_dir, template_name):
        return None, error

    return TemplatePaths(skill_dir, templates_dir, template_path), None


def _should_autoescape(name: str | None) -> bool:
    """
    Determine if template should be autoescaped based on file extension.

    Autoescaping is enabled for HTML/XML templates to prevent XSS attacks.
    For code generation templates (.py, .js, etc.), autoescaping is disabled
    to allow literal code output without HTML entity encoding.

    This is a security-conscious design: we explicitly enable autoescaping
    for web-facing formats while allowing raw output for code generation.
    """
    suffix = Path(name).suffix.lower() if name else ""
    return suffix in {".html", ".htm", ".xml"}


def _build_environment(templates_dir: Path, sandboxed: bool) -> Environment:
    """
    Create a Jinja environment with safe defaults.

    Security features:
    - autoescape=_should_autoescape: Explicit autoescape function that enables
      HTML escaping for .html/.htm/.xml files to prevent XSS attacks
    - undefined=StrictUndefined: Raises errors on undefined variables
    - SandboxedEnvironment: Restricts template capabilities when sandboxed=True

    Note: autoescape is intentionally a function, not False. This allows
    selective escaping based on file type, which is more secure than a blanket
    autoescape=False while still supporting code generation templates.
    """
    env: Environment
    if sandboxed:
        # nosemgrep: python.jinja2.security.audit.autoescape-disabled-false.incorrect-autoescape-disabled
        env = SandboxedEnvironment(
            loader=FileSystemLoader(str(templates_dir)),
            undefined=StrictUndefined,
            autoescape=_should_autoescape,  # Security: selective autoescape by file type
        )
    else:
        # nosec B701 - autoescape is a callable function (_should_autoescape), not False.
        # It returns True for HTML/XML templates (XSS protection) and False only for
        # code generation templates (.py, .js) where escaping would corrupt output.
        # nosemgrep: python.jinja2.security.audit.autoescape-disabled-false.incorrect-autoescape-disabled
        env = Environment(  # nosec B701
            loader=FileSystemLoader(str(templates_dir)),
            undefined=StrictUndefined,
            autoescape=_should_autoescape,  # Security: selective autoescape by file type
        )
    return env


def render_skill_template(
    slug: str,
    template_name: str,
    params: dict[str, Any],
    sandboxed: bool = True,
) -> dict[str, Any]:
    """Render a Jinja2 template from a skill package."""
    paths, error = _prepare_paths(slug, template_name)
    if error:
        return error
    if paths is None:
        return {"success": False, "error": "Template path resolution failed"}

    is_valid, offending_key = _validate_template_params(params)
    if not is_valid:
        logger.warning("Jinja2 injection attempt in parameter: %s", offending_key)
        return {
            "success": False,
            "error": f"Invalid parameter value: template syntax not allowed in '{offending_key}'",
        }

    return _render_template(paths, template_name, params, sandboxed)


def _render_template(
    paths: TemplatePaths,
    template_name: str,
    params: dict[str, Any],
    sandboxed: bool,
) -> dict[str, Any]:
    try:
        env = _build_environment(paths.templates_dir, sandboxed)
        template = env.get_template(template_name)
        rendered = template.render(**params)

        return {
            "success": True,
            "slug": paths.skill_dir.name,
            "template_name": template_name,
            "params": params,
            "rendered": rendered,
            "rendered_length": len(rendered),
        }

    except TemplateError as exc:
        logger.warning("Template error in %s/%s: %s", paths.skill_dir.name, template_name, exc)
        return {
            "success": False,
            "error": "Template rendering failed",
            "slug": paths.skill_dir.name,
            "template_name": template_name,
        }
    except Exception:
        logger.exception("Unexpected error rendering %s/%s", paths.skill_dir.name, template_name)
        return {
            "success": False,
            "error": "Render failed",
            "slug": paths.skill_dir.name,
            "template_name": template_name,
        }
