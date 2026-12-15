"""Content and LLMs documentation validation. AuthorityEffect: None."""

from __future__ import annotations

import posixpath
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .domain import (
    DOC_ROOT,
    MARKDOWN_SUFFIXES,
    DocumentationPaths,
    Findings,
    absolute_repo_path,
    get_documentation_paths,
    repo_relative,
)
from .frontmatter_validation import FrontmatterValidator
from .git_adapter import git_changed_paths
from .markdown_validation import MarkdownValidator

# ---------------------------------------------------------------------------
# Magic Strings & Constants for Review
# ---------------------------------------------------------------------------

LLMS_FILENAME = "llms.txt"
SCOPE_ALL = "all"
SCOPE_GOVERNED = "governed"

ARCHIVE_DIR = "archive"
RECORDS_SUBDIR = "records/"
CATALOGS_SUBDIR = "catalogs/"
META_DIR_SEGMENT = "/_meta/"
SCRIPTS_DIR_SEGMENT = "/scripts/"
ARCHIVE_RECORDS_SEGMENT = "/archive/records/"
ARCHIVE_CATALOGS_SEGMENT = "/archive/catalogs/"
ARCHIVE_SEGMENT = "/archive/"

DISALLOWED_LLMS_SUBSTRINGS = ("_archive/", "llms-full")
ALLOWED_LLMS_ARCHIVES = {"archive/README.md", "archive/readme.md"}
ARCHIVE_CATALOGS_PREFIX = "archive/catalogs/"
ARCHIVE_PREFIX = "archive/"
LLMS_LINK_PATTERN = r"\]\(([^)]+)\)"
MD_EXTENSION = ".md"

KEY_DOCUMENTATION_ROOT = "documentation_root"
KEY_RAW_ARCHIVE_PREFIX = "raw_archive_prefix"
KEY_EDUCATION_COPY_SETS = "education_copy_sets"
KEY_DESTINATION_PREFIX = "destination_prefix"

MSG_UTF8_DECODE_ERROR = "UTF-8 decode error in {path}: {error}"
MSG_LLMS_RAW_ARCHIVE = "llms.txt:{line} exposes raw archive material or a full-corpus bundle"
MSG_LLMS_ONLY_CATALOGS = "llms.txt:{line} may list only archive category catalogues, not archive records"
MSG_LLMS_MISSING_PAGE = "llms.txt:{line} points to a missing page: {target}"
MSG_LLMS_REQUIRED = "llms.txt is required for the final documentation stage"
MSG_LLMS_PENDING = "llms.txt is pending during foundation stage"
MSG_LLMS_NOT_UTF8 = "llms.txt must be UTF-8: {error}"
SUMMARY_CONTENT_CHECK = "content metadata, links, anchors, encoding, visuals, and local lint ({count} Markdown files)"
SUMMARY_LLMS_SCOPE = "llms.txt scope"

CONTENT_CONSTANTS: dict[str, Any] = {
    "llms_filename": LLMS_FILENAME,
    "scope_all": SCOPE_ALL,
    "scope_governed": SCOPE_GOVERNED,
    "archive_dir": ARCHIVE_DIR,
    "records_subdir": RECORDS_SUBDIR,
    "catalogs_subdir": CATALOGS_SUBDIR,
    "meta_dir_segment": META_DIR_SEGMENT,
    "scripts_dir_segment": SCRIPTS_DIR_SEGMENT,
    "archive_records_segment": ARCHIVE_RECORDS_SEGMENT,
    "archive_catalogs_segment": ARCHIVE_CATALOGS_SEGMENT,
    "archive_segment": ARCHIVE_SEGMENT,
    "disallowed_llms_substrings": list(DISALLOWED_LLMS_SUBSTRINGS),
    "allowed_llms_archives": sorted(ALLOWED_LLMS_ARCHIVES),
    "archive_catalogs_prefix": ARCHIVE_CATALOGS_PREFIX,
    "archive_prefix": ARCHIVE_PREFIX,
    "llms_link_pattern": LLMS_LINK_PATTERN,
    "md_extension": MD_EXTENSION,
    "key_documentation_root": KEY_DOCUMENTATION_ROOT,
    "key_raw_archive_prefix": KEY_RAW_ARCHIVE_PREFIX,
    "key_education_copy_sets": KEY_EDUCATION_COPY_SETS,
    "key_destination_prefix": KEY_DESTINATION_PREFIX,
    "msg_utf8_decode_error": MSG_UTF8_DECODE_ERROR,
    "msg_llms_raw_archive": MSG_LLMS_RAW_ARCHIVE,
    "msg_llms_only_catalogs": MSG_LLMS_ONLY_CATALOGS,
    "msg_llms_missing_page": MSG_LLMS_MISSING_PAGE,
    "msg_llms_required": MSG_LLMS_REQUIRED,
    "msg_llms_pending": MSG_LLMS_PENDING,
    "msg_llms_not_utf8": MSG_LLMS_NOT_UTF8,
    "summary_content_check": SUMMARY_CONTENT_CHECK,
    "summary_llms_scope": SUMMARY_LLMS_SCOPE,
}


# ---------------------------------------------------------------------------
# Value Objects & Data Structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ContentSelection:
    scope: str
    changed_base: str | None = None
    include_changed_content: bool = False


# ---------------------------------------------------------------------------
# Content Validator Class
# ---------------------------------------------------------------------------


class ContentValidator:
    """Discovers, selects, and validates canonical documentation files."""

    def __init__(
        self,
        frontmatter_validator: FrontmatterValidator | None = None,
        markdown_validator: MarkdownValidator | None = None,
    ) -> None:
        self.frontmatter = frontmatter_validator or FrontmatterValidator()
        self.markdown = markdown_validator or MarkdownValidator()

    def canonical_markdown_paths(self, repo_root: Path, contract: dict[str, Any]) -> list[str]:
        documentation_root = contract[KEY_DOCUMENTATION_ROOT].rstrip("/")
        raw_prefix = contract[KEY_RAW_ARCHIVE_PREFIX].rstrip("/") + "/"
        copy_prefixes = tuple(
            copy_set[KEY_DESTINATION_PREFIX].rstrip("/") + "/"
            for copy_set in contract[KEY_EDUCATION_COPY_SETS]
        )
        paths: list[str] = []
        for path in absolute_repo_path(repo_root, documentation_root).rglob("*"):
            if not path.is_file() or path.suffix.lower() not in MARKDOWN_SUFFIXES:
                continue
            relative = repo_relative(repo_root, path)
            if (
                relative.startswith(raw_prefix)
                or relative.startswith(copy_prefixes)
                or META_DIR_SEGMENT in relative
                or SCRIPTS_DIR_SEGMENT in relative
            ):
                continue
            paths.append(relative)
        return sorted(paths)

    def is_generated_archive_markdown(self, source_path: str, contract: dict[str, Any]) -> bool:
        """Generated records preserve historical formatting and are not authored lint inputs."""
        prefix = contract[KEY_DOCUMENTATION_ROOT].rstrip("/") + ARCHIVE_SEGMENT
        return source_path.startswith(prefix + RECORDS_SUBDIR) or source_path.startswith(
            prefix + CATALOGS_SUBDIR
        )

    def selected_content_paths(
        self,
        repo_root: Path,
        contract: dict[str, Any],
        scope: str,
        changed_base: str | None,
        include_changed_content: bool,
    ) -> list[str]:
        candidates = self.canonical_markdown_paths(repo_root, contract)
        archive_records_prefix = contract[KEY_DOCUMENTATION_ROOT].rstrip("/") + ARCHIVE_RECORDS_SEGMENT
        selected: set[str] = set()
        if scope == SCOPE_ALL:
            selected.update(candidates)
        else:
            for path in candidates:
                if path.startswith(archive_records_prefix):
                    continue
                try:
                    text = absolute_repo_path(repo_root, path).read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    continue
                if self.frontmatter.is_governed(text, contract):
                    selected.add(path)
        if changed_base and include_changed_content:
            changed = git_changed_paths(repo_root, changed_base)
            selected.update(path for path in candidates if path in changed)
        return sorted(selected)

    def check_content(
        self,
        repo_root: Path,
        contract: dict[str, Any],
        findings: Findings,
        selection: ContentSelection,
    ) -> None:
        paths = self.selected_content_paths(
            repo_root,
            contract,
            selection.scope,
            selection.changed_base,
            selection.include_changed_content,
        )
        for source_path in paths:
            path = absolute_repo_path(repo_root, source_path)
            raw = path.read_bytes()
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError as error:
                findings.error(MSG_UTF8_DECODE_ERROR.format(path=source_path, error=error))
                continue
            self.frontmatter.check_encoding(source_path, raw, text, findings)
            self.frontmatter.check_frontmatter(source_path, text, contract, findings)
            if not self.is_generated_archive_markdown(source_path, contract):
                self.markdown.check_markdown_style(repo_root, source_path, text, findings)
            self.markdown.check_links(repo_root, source_path, text, findings)
            self.markdown.check_visual_descriptions(source_path, text, findings)
        findings.checked(SUMMARY_CONTENT_CHECK.format(count=len(paths)))


# ---------------------------------------------------------------------------
# LLMs Validator Class
# ---------------------------------------------------------------------------


class LlmsValidator:
    """Validates scope and broken target links in llms.txt."""

    def check_llms_target(
        self,
        number: int,
        raw_target: str,
        findings: Findings,
        doc_root: Path | None = None,
    ) -> None:
        effective_doc_root = doc_root if doc_root is not None else DOC_ROOT
        clean = raw_target.strip().strip("<>").split(maxsplit=1)[0]
        if not clean or clean.startswith("#"):
            return
        if clean.startswith(("http://", "https://", "ftp://", "mailto:")):
            return

        normalized = posixpath.normpath(clean.replace("\\", "/"))
        if normalized.startswith("./"):
            normalized = normalized[2:]
        normalized = normalized.lstrip("/")

        if normalized.startswith("..") or "/../" in normalized:
            findings.error(MSG_LLMS_RAW_ARCHIVE.format(line=number))
            return

        if any(token in normalized for token in DISALLOWED_LLMS_SUBSTRINGS):
            findings.error(MSG_LLMS_RAW_ARCHIVE.format(line=number))
        if (
            normalized.startswith(ARCHIVE_PREFIX)
            and normalized not in ALLOWED_LLMS_ARCHIVES
            and not normalized.startswith(ARCHIVE_CATALOGS_PREFIX)
        ):
            findings.error(MSG_LLMS_ONLY_CATALOGS.format(line=number))
        if normalized.endswith(MD_EXTENSION):
            target_path = (effective_doc_root / normalized).resolve()
            try:
                target_path.relative_to(effective_doc_root.resolve())
            except ValueError:
                findings.error(MSG_LLMS_MISSING_PAGE.format(line=number, target=normalized))
                return
            if not target_path.exists():
                findings.error(MSG_LLMS_MISSING_PAGE.format(line=number, target=normalized))

    def check_llms(
        self,
        repo_root: Path,
        contract: dict[str, Any],
        findings: Findings,
        *,
        required: bool,
        paths: DocumentationPaths | None = None,
    ) -> None:
        doc_paths = paths if paths is not None else get_documentation_paths(repo_root)
        doc_root = doc_paths.doc_root
        llms = doc_paths.llms_path
        if not llms.exists():
            if required:
                findings.error(MSG_LLMS_REQUIRED)
            else:
                findings.warning(MSG_LLMS_PENDING)
            return
        try:
            content = llms.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            findings.error(MSG_LLMS_NOT_UTF8.format(error=error))
            return
        for number, line in enumerate(content.splitlines(), start=1):
            item = line.strip()
            if not item or item.startswith("#"):
                continue
            targets = [match.group(1).strip() for match in re.finditer(LLMS_LINK_PATTERN, item)]
            if not targets and item.startswith("- "):
                targets = [item[2:].split(maxsplit=1)[0]]
            for target in targets:
                self.check_llms_target(number, target, findings, doc_root=doc_root)
        findings.checked(SUMMARY_LLMS_SCOPE)


# ---------------------------------------------------------------------------
# Module-level convenience functions
# ---------------------------------------------------------------------------

_DEFAULT_CONTENT_VALIDATOR = ContentValidator()
_DEFAULT_LLMS_VALIDATOR = LlmsValidator()


def canonical_markdown_paths(repo_root: Path, contract: dict[str, Any]) -> list[str]:
    return _DEFAULT_CONTENT_VALIDATOR.canonical_markdown_paths(repo_root, contract)


def selected_content_paths(
    repo_root: Path,
    contract: dict[str, Any],
    scope: str,
    changed_base: str | None,
    include_changed_content: bool,
) -> list[str]:
    return _DEFAULT_CONTENT_VALIDATOR.selected_content_paths(
        repo_root, contract, scope, changed_base, include_changed_content
    )


def is_generated_archive_markdown(source_path: str, contract: dict[str, Any]) -> bool:
    return _DEFAULT_CONTENT_VALIDATOR.is_generated_archive_markdown(source_path, contract)


def check_content(
    repo_root: Path,
    contract: dict[str, Any],
    findings: Findings,
    selection: ContentSelection,
) -> None:
    _DEFAULT_CONTENT_VALIDATOR.check_content(repo_root, contract, findings, selection)


def check_llms(
    repo_root: Path,
    contract: dict[str, Any],
    findings: Findings,
    *,
    required: bool,
    paths: DocumentationPaths | None = None,
) -> None:
    _DEFAULT_LLMS_VALIDATOR.check_llms(
        repo_root, contract, findings, required=required, paths=paths
    )
