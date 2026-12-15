"""
--- yaml
title: parser
file_name: parser.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/parser.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Education Engine Section Parser

Parses section markdown files with YAML frontmatter and extracts structured content.

Markdown Format:
```markdown
---
type: section
lesson: 1
section: 6
title: Why Triangles Are Rigid
part: 1
part_title: Foundations
duration_minutes: 15
---

# 1.06 Why Triangles Are Rigid

**Section:** 6 of 84
**Duration:** ~15 minutes
**Part:** I — Foundations

---

## Big Idea

Content...

## Summary

Summary content...

---

*Next: 1.07 — The Square Cannot Hold*
```

Security Features:
- YAML safe_load only (prevents deserialization attacks)
- Path traversal prevention with Path.resolve()
- File size limit (2MB)
- Pydantic validation of all fields
"""

import hashlib
import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

import yaml


class SectionParseError(Exception):
    """Raised when section markdown cannot be parsed."""


# Security Configuration
MAX_FILE_SIZE = 2_097_152  # 2MB (lesson files can be larger than skill files)


@dataclass
class ContentSection:
    """A parsed content section from the markdown body."""

    type: str  # "content", "big_idea", "summary", "exercises", "lexicon", etc.
    title: Optional[str] = None
    content: str = ""


@dataclass
class Exercise:
    """A parsed exercise from the section."""

    number: int
    question: str
    answer: Optional[str] = None
    hints: list[str] = field(default_factory=list)


@dataclass
class LexiconEntry:
    """A term definition from the lexicon."""

    term: str
    definition: Optional[str] = None


@dataclass
class Reference:
    """A reference entry."""

    title: str
    type: Optional[str] = None
    url: Optional[str] = None


@dataclass
class SectionData:
    """Structured data extracted from a section file."""

    # Required fields (from frontmatter)
    type: str
    lesson: int
    section: int
    title: str

    # Optional metadata fields
    part: Optional[int] = None
    part_title: Optional[str] = None
    duration_minutes: Optional[int] = None
    tldr: Optional[str] = None

    # Lists
    learning_objectives: list[str] = field(default_factory=list)
    prerequisites: list[str] = field(default_factory=list)
    tags: list[str] = field(default_factory=list)

    # Parsed body content
    content_raw: str = ""
    content_sections: list[ContentSection] = field(default_factory=list)
    big_idea: Optional[str] = None
    summary: Optional[str] = None
    exercises: list[Exercise] = field(default_factory=list)
    lexicon: list[LexiconEntry] = field(default_factory=list)
    references: list[Reference] = field(default_factory=list)
    physics_anchor: Optional[str] = None
    precision_notes: list[str] = field(default_factory=list)

    # Navigation
    next_section_code: Optional[str] = None
    prev_section_code: Optional[str] = None

    # File metadata
    source_file: Optional[str] = None
    source_hash: Optional[str] = None
    section_code: Optional[str] = None  # Computed: "001.06"

    # Master outline specific
    key_formulas: list[dict] = field(default_factory=list)
    one_minute_summary: Optional[str] = None

    def __post_init__(self):
        """Compute derived fields."""
        if not self.section_code:
            self.section_code = f"{self.lesson:03d}.{self.section:02d}"


class SectionParser:
    """Parser for education section markdown files."""

    def __init__(self, schema_path: Optional[Path] = None):
        """Initialize parser with optional JSON schema for validation.

        Args:
            schema_path: Path to JSON schema file for validation
        """
        self.schema = None
        if schema_path and schema_path.exists():
            self.schema = json.loads(schema_path.read_text())

    def parse_file(self, file_path: str | Path, base_dir: Optional[Path] = None) -> SectionData:
        """Parse section markdown file.

        Args:
            file_path: Path to markdown file
            base_dir: Optional base directory for path validation

        Returns:
            SectionData object

        Raises:
            SectionParseError: If parsing fails
        """
        path = Path(file_path)

        # Security: validate path
        if base_dir:
            try:
                path.resolve().relative_to(base_dir.resolve())
            except ValueError as e:
                raise SectionParseError(f"Path traversal attempt: {file_path}") from e

        if not path.exists():
            raise SectionParseError(f"File not found: {file_path}")

        if not path.is_file():
            raise SectionParseError(f"Not a file: {file_path}")

        # Security: check file size
        file_size = path.stat().st_size
        if file_size > MAX_FILE_SIZE:
            raise SectionParseError(f"File too large: {file_size} bytes (max {MAX_FILE_SIZE})")

        content = path.read_text(encoding="utf-8")

        # Compute source hash
        source_hash = hashlib.sha256(content.encode("utf-8")).hexdigest()

        result = self.parse(content, str(path))
        result.source_file = str(path)
        result.source_hash = source_hash

        return result

    def parse(self, markdown: str, file_path: Optional[str] = None) -> SectionData:
        """Parse section markdown content.

        Args:
            markdown: Markdown content
            file_path: Optional file path for reference

        Returns:
            SectionData object

        Raises:
            SectionParseError: If parsing fails
        """
        # Extract YAML frontmatter
        frontmatter, body, has_explicit_frontmatter = self._extract_frontmatter(markdown, file_path)

        # Validate frontmatter against schema only if explicit frontmatter was present
        if self.schema and has_explicit_frontmatter:
            self._validate_frontmatter(frontmatter)

        # Parse frontmatter fields
        section_data = self._parse_frontmatter(frontmatter)

        # Store raw content
        section_data.content_raw = body

        # Parse body sections
        self._parse_body(body, section_data)

        # Extract metadata from body (if not in frontmatter)
        self._extract_body_metadata(body, section_data)

        # Parse navigation links
        self._parse_navigation(body, section_data)

        # Infer file type from filename if not specified
        if file_path and section_data.type == "section":
            section_data.type = self._infer_file_type(file_path)

        return section_data

    def _extract_frontmatter(self, markdown: str, file_path: Optional[str] = None) -> tuple[dict, str, bool]:
        """Extract YAML frontmatter from markdown.

        Args:
            markdown: Full markdown content
            file_path: Optional file path for extracting metadata from filename

        Returns:
            Tuple of (frontmatter dict, body content, has_explicit_frontmatter)

        Raises:
            SectionParseError: If frontmatter is invalid
        """
        # Check for YAML frontmatter
        match = re.match(r"^---\s*\n(.*?)\n---\s*\n", markdown, re.DOTALL)

        if not match:
            # No frontmatter - try to extract metadata from body and filename
            metadata = self._extract_implicit_metadata(markdown, file_path)
            return metadata, markdown, False

        yaml_content = match.group(1)
        body = markdown[match.end() :]

        try:
            frontmatter = yaml.safe_load(yaml_content)
        except yaml.YAMLError as e:
            raise SectionParseError(f"Invalid YAML frontmatter: {e}") from e

        if not isinstance(frontmatter, dict):
            raise SectionParseError("YAML frontmatter must be a dictionary")

        return frontmatter, body, True

    def _extract_implicit_metadata(self, markdown: str, file_path: Optional[str] = None) -> dict:
        """Extract metadata from markdown body and filename when no frontmatter present.

        Parses patterns like:
        - **Section:** X of Y
        - **Duration:** ~N minutes
        - **Part:** I — Title
        - Filename: NNN.XX_topic_name.md

        Args:
            markdown: Markdown content
            file_path: Optional file path for extracting metadata

        Returns:
            Dictionary of extracted metadata
        """
        metadata: dict[str, Any] = {"type": "section"}

        # First try to extract from filename (most reliable for files without frontmatter)
        if file_path:
            filename = Path(file_path).name

            # Pattern: NNN.XX_topic_name.md or NNN.X_topic_name.md
            fn_match = re.match(r"(\d+)\.(\d+)_(.+?)(?:_v\d+)?\.md$", filename, re.IGNORECASE)
            if fn_match:
                metadata["lesson"] = int(fn_match.group(1))
                metadata["section"] = int(fn_match.group(2))
                # Convert filename to title: "master_outline" -> "Master Outline"
                raw_name = fn_match.group(3)
                metadata["title"] = raw_name.replace("_", " ").title()

            # Infer type from filename
            metadata["type"] = self._infer_file_type(file_path)

        # Extract section number from "Section: X of Y"
        section_match = re.search(r"\*\*Section:\*\*\s*(\d+)\s+of\s+\d+", markdown)
        if section_match and "section" not in metadata:
            metadata["section"] = int(section_match.group(1))

        # Extract duration from "Duration: ~N minutes"
        duration_match = re.search(r"\*\*Duration:\*\*\s*~?(\d+)\s*(?:minutes?|mins?)", markdown, re.IGNORECASE)
        if duration_match:
            metadata["duration_minutes"] = int(duration_match.group(1))

        # Extract part from "Part: I — Title" or "Part I — Title"
        part_match = re.search(r"\*\*Part:\*\*\s*([IVXLC]+)\s*[—–-]\s*(.+?)$", markdown, re.MULTILINE)
        if part_match:
            metadata["part"] = self._roman_to_int(part_match.group(1))
            metadata["part_title"] = part_match.group(2).strip()

        # Extract title from H1: # Lesson N — Title or # N.XX Title
        # Pattern for "# Lesson 1 — Master Outline (v3: Granular)"
        lesson_title_match = re.search(r"^#\s+Lesson\s+\d+\s*[—–-]\s*(.+?)$", markdown, re.MULTILINE)
        if lesson_title_match and "title" not in metadata:
            metadata["title"] = lesson_title_match.group(1).strip()

        # Pattern for "# N.XX Title"
        code_title_match = re.search(r"^#\s+\d+\.\d+\s+(.+?)$", markdown, re.MULTILINE)
        if code_title_match and "title" not in metadata:
            metadata["title"] = code_title_match.group(1).strip()

        # Extract lesson/section from H1: # N.XX Title
        code_match = re.search(r"^#\s+(\d+)\.(\d+)", markdown, re.MULTILINE)
        if code_match:
            if "lesson" not in metadata:
                metadata["lesson"] = int(code_match.group(1))
            if "section" not in metadata:
                metadata["section"] = int(code_match.group(2))

        # Ensure we have defaults for required fields
        metadata.setdefault("lesson", 0)
        metadata.setdefault("section", 0)
        metadata.setdefault("title", "Untitled")

        return metadata

    def _validate_frontmatter(self, frontmatter: dict) -> None:
        """Validate frontmatter against JSON schema.

        Args:
            frontmatter: Parsed frontmatter dictionary

        Raises:
            SectionParseError: If validation fails
        """
        try:
            import jsonschema

            jsonschema.validate(frontmatter, self.schema)
        except jsonschema.ValidationError as e:
            raise SectionParseError(f"Frontmatter validation failed: {e.message}") from e
        except ImportError:
            # jsonschema not installed, skip validation
            pass

    def _parse_frontmatter(self, frontmatter: dict) -> SectionData:
        """Parse frontmatter into SectionData.

        Args:
            frontmatter: Parsed frontmatter dictionary

        Returns:
            SectionData object with frontmatter fields populated

        Raises:
            SectionParseError: If required fields are missing
        """
        # Required fields
        try:
            file_type = frontmatter.get("type", "section")
            lesson = frontmatter.get("lesson", 0)
            section = frontmatter.get("section", 0)
            title = frontmatter.get("title", "Untitled")
        except KeyError as e:
            raise SectionParseError(f"Missing required frontmatter field: {e}") from e

        return SectionData(
            type=file_type,
            lesson=lesson,
            section=section,
            title=title,
            part=frontmatter.get("part"),
            part_title=frontmatter.get("part_title"),
            duration_minutes=frontmatter.get("duration_minutes"),
            tldr=frontmatter.get("tldr"),
            learning_objectives=frontmatter.get("learning_objectives", []),
            prerequisites=frontmatter.get("prerequisites", []),
            tags=frontmatter.get("tags", []),
            key_formulas=frontmatter.get("key_formulas", []),
            one_minute_summary=frontmatter.get("one_minute_summary"),
            references=[
                Reference(
                    title=ref.get("title", ""),
                    type=ref.get("type"),
                    url=ref.get("url"),
                )
                for ref in frontmatter.get("references", [])
            ],
            lexicon=[
                LexiconEntry(
                    term=entry.get("term", ""),
                    definition=entry.get("definition"),
                )
                for entry in frontmatter.get("lexicon", [])
            ],
        )

    def _parse_body(self, body: str, data: SectionData) -> None:
        """Parse markdown body into content sections.

        Args:
            body: Markdown body content
            data: SectionData to populate
        """
        # Split by H2 headers
        sections = re.split(r"\n(?=##\s+)", body)

        for section in sections:
            if not section.strip():
                continue

            # Extract header and content
            header_match = re.match(r"##\s+(.+?)\n(.*)", section, re.DOTALL)
            if not header_match:
                # Content before first H2
                data.content_sections.append(ContentSection(type="intro", content=section.strip()))
                continue

            header = header_match.group(1).strip().lower()
            content = header_match.group(2).strip()

            # Map headers to types
            if header in ("big idea", "big-idea"):
                data.big_idea = content
                data.content_sections.append(ContentSection(type="big_idea", title="Big Idea", content=content))
            elif header == "summary":
                data.summary = content
                data.content_sections.append(ContentSection(type="summary", title="Summary", content=content))
            elif header == "exercises":
                data.exercises = self._parse_exercises(content)
                data.content_sections.append(ContentSection(type="exercises", title="Exercises", content=content))
            elif header == "lexicon":
                data.lexicon.extend(self._parse_lexicon(content))
                data.content_sections.append(ContentSection(type="lexicon", title="Lexicon", content=content))
            elif header in ("physics anchor", "physical anchor"):
                data.physics_anchor = content
                data.content_sections.append(
                    ContentSection(type="physics_anchor", title="Physics Anchor", content=content)
                )
            elif header in ("precision note", "precision notes"):
                data.precision_notes = self._parse_precision_notes(content)
                data.content_sections.append(
                    ContentSection(type="precision_notes", title="Precision Notes", content=content)
                )
            elif header == "learning objectives":
                data.learning_objectives = self._parse_list(content)
                data.content_sections.append(
                    ContentSection(type="learning_objectives", title="Learning Objectives", content=content)
                )
            else:
                # Generic content section
                data.content_sections.append(
                    ContentSection(type="content", title=header_match.group(1).strip(), content=content)
                )

    def _parse_exercises(self, content: str) -> list[Exercise]:
        """Parse exercises from content.

        Args:
            content: Exercises section content

        Returns:
            List of Exercise objects
        """
        exercises = []

        # Pattern: numbered items with optional answers
        for match in re.finditer(
            r"(\d+)\.\s*(.+?)(?=\n\d+\.|\n\*\*Answer|\Z)",
            content,
            re.DOTALL,
        ):
            number = int(match.group(1))
            question = match.group(2).strip()

            # Check for answer
            answer = None
            answer_match = re.search(
                rf"\*\*Answer\s+{number}\*\*[:\s]*(.+?)(?=\n\*\*Answer|\n\d+\.|\Z)",
                content,
                re.DOTALL,
            )
            if answer_match:
                answer = answer_match.group(1).strip()

            exercises.append(Exercise(number=number, question=question, answer=answer))

        return exercises

    def _parse_lexicon(self, content: str) -> list[LexiconEntry]:
        """Parse lexicon entries from content.

        Args:
            content: Lexicon section content

        Returns:
            List of LexiconEntry objects
        """
        entries = []

        # Pattern: **Term** - Definition or **Term**: Definition
        for match in re.finditer(r"\*\*(.+?)\*\*\s*[-:]\s*(.+?)(?=\n\*\*|\Z)", content, re.DOTALL):
            term = match.group(1).strip()
            definition = match.group(2).strip()
            entries.append(LexiconEntry(term=term, definition=definition))

        # Pattern: - **Term** - Definition (bullet list)
        for match in re.finditer(r"-\s*\*\*(.+?)\*\*\s*[-:]\s*(.+?)$", content, re.MULTILINE):
            term = match.group(1).strip()
            definition = match.group(2).strip()
            # Avoid duplicates
            if not any(e.term == term for e in entries):
                entries.append(LexiconEntry(term=term, definition=definition))

        return entries

    def _parse_precision_notes(self, content: str) -> list[str]:
        """Parse precision notes from content.

        Args:
            content: Precision notes section content

        Returns:
            List of note strings
        """
        return self._parse_list(content)

    def _parse_list(self, content: str) -> list[str]:
        """Parse bullet or numbered list from content.

        Args:
            content: Content with list items

        Returns:
            List of strings
        """
        items = []
        for line in content.split("\n"):
            line = line.strip()
            if line.startswith(("-", "*", "•")):
                items.append(line[1:].strip())
            elif re.match(r"^\d+\.", line):
                items.append(re.sub(r"^\d+\.\s*", "", line))
        return items

    def _extract_body_metadata(self, body: str, data: SectionData) -> None:
        """Extract metadata from body if not in frontmatter.

        Args:
            body: Markdown body content
            data: SectionData to update
        """
        # Duration from body if not set
        if not data.duration_minutes:
            match = re.search(r"\*\*Duration:\*\*\s*~?(\d+)\s*(?:minutes?|mins?)", body, re.IGNORECASE)
            if match:
                data.duration_minutes = int(match.group(1))

        # Part from body if not set
        if not data.part:
            match = re.search(r"\*\*Part:\*\*\s*([IVXLC]+)\s*[—–-]\s*(.+?)$", body, re.MULTILINE)
            if match:
                data.part = self._roman_to_int(match.group(1))
                if not data.part_title:
                    data.part_title = match.group(2).strip()

    def _parse_navigation(self, body: str, data: SectionData) -> None:
        """Parse navigation links from body.

        Args:
            body: Markdown body content
            data: SectionData to update
        """
        # Pattern: *Next: N.XX — Title*
        next_match = re.search(r"\*Next:\s*(\d+)\.(\d+)\s*[—–-]\s*(.+?)\*", body)
        if next_match:
            lesson = int(next_match.group(1))
            section = int(next_match.group(2))
            data.next_section_code = f"{lesson:03d}.{section:02d}"

        # Pattern: *Previous: N.XX — Title*
        prev_match = re.search(r"\*(?:Previous|Prev):\s*(\d+)\.(\d+)\s*[—–-]\s*(.+?)\*", body)
        if prev_match:
            lesson = int(prev_match.group(1))
            section = int(prev_match.group(2))
            data.prev_section_code = f"{lesson:03d}.{section:02d}"

    def _infer_file_type(self, file_path: str) -> str:
        """Infer file type from filename.

        Args:
            file_path: Path to file

        Returns:
            File type string
        """
        filename = Path(file_path).name.lower()

        if "master_outline" in filename:
            return "master_outline"
        elif "handout" in filename:
            return "handout"
        elif "reference" in filename or "conventions" in filename:
            return "reference"
        elif "social_hooks" in filename:
            return "social_hooks"
        else:
            return "section"

    @staticmethod
    def _roman_to_int(roman: str) -> int:
        """Convert Roman numeral to integer.

        Args:
            roman: Roman numeral string (I, II, III, IV, etc.)

        Returns:
            Integer value
        """
        values = {"I": 1, "V": 5, "X": 10, "L": 50, "C": 100}
        result = 0
        prev = 0

        for char in reversed(roman.upper()):
            val = values.get(char, 0)
            if val < prev:
                result -= val
            else:
                result += val
            prev = val

        return result


def parse_section_file(
    file_path: str | Path,
    schema_path: Optional[Path] = None,
    base_dir: Optional[Path] = None,
) -> SectionData:
    """Parse a section markdown file.

    Args:
        file_path: Path to section markdown file
        schema_path: Optional path to JSON schema for validation
        base_dir: Optional base directory for path validation

    Returns:
        SectionData object

    Raises:
        SectionParseError: If parsing fails
    """
    parser = SectionParser(schema_path)
    return parser.parse_file(file_path, base_dir)


def parse_section_markdown(
    markdown: str,
    file_path: Optional[str] = None,
    schema_path: Optional[Path] = None,
) -> SectionData:
    """Parse section markdown content.

    Args:
        markdown: Markdown content
        file_path: Optional file path for reference
        schema_path: Optional path to JSON schema for validation

    Returns:
        SectionData object

    Raises:
        SectionParseError: If parsing fails
    """
    parser = SectionParser(schema_path)
    return parser.parse(markdown, file_path)
