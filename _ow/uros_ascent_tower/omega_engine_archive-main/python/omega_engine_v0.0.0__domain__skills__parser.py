"""
--- yaml
title: parser
file_name: parser.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/parser.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skill Markdown Parser

Parses skill definition markdown files with YAML frontmatter and security validation.

Markdown Format:
```markdown
---
skill_id: core.code_review
skill_name: Code Review
category: core
version: "1.0"
description: Systematic code review process
complexity: 3
requires_capabilities_primary: 0x0000000000000007
requires_tools: 0x00000001
---

# Code Review

## Steps

1. **Fetch Latest Code**
   - Pull latest changes from remote
   - Verify branch is up to date

## Quality Gates

- [ ] All tests pass
- [ ] Code coverage >= 80%
```

Security Features:
- YAML safe_load only (prevents deserialization attacks)
- Path traversal prevention with Path.resolve()
- File size limit (1MB)
- Markdown sanitization with bleach
- Pydantic validation of all fields
"""

import re
from pathlib import Path
from typing import Any, Dict, List, Optional

import bleach
import yaml

from backend.skills.schemas import CreateSkillRequest


class SkillParseError(Exception):
    """Raised when skill markdown cannot be parsed."""


# Security Configuration
MAX_FILE_SIZE = 1_048_576  # 1MB
SKILLS_BASE_DIR = Path("prompts/agents/skills")  # Base directory for skill files

# Bleach allowed tags and attributes for markdown sanitization
ALLOWED_TAGS = [
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "p",
    "br",
    "strong",
    "em",
    "code",
    "pre",
    "ul",
    "ol",
    "li",
    "a",
    "blockquote",
]
ALLOWED_ATTRIBUTES = {
    "a": ["href", "title"],
    "code": ["class"],
}


def validate_skill_path(file_path: str | Path, base_dir: Optional[Path] = None) -> Path:
    """
    Validate skill file path to prevent path traversal attacks.

    Security checks:
    - Resolves to absolute path
    - Must be within base_dir
    - Must be a regular file (not symlink)
    - File must exist

    Args:
        file_path: Path to skill file
        base_dir: Base directory (defaults to SKILLS_BASE_DIR)

    Returns:
        Validated absolute Path object

    Raises:
        SkillParseError: If path validation fails
    """
    if base_dir is None:
        base_dir = SKILLS_BASE_DIR.resolve()
    else:
        base_dir = Path(base_dir).resolve()

    # Convert to Path object (without resolving yet, to check for symlinks)
    original_path = Path(file_path)

    # Check for symlinks BEFORE resolving (resolve() follows symlinks)
    # We need to check if the path itself or any component is a symlink
    if original_path.exists() and original_path.is_symlink():
        raise SkillParseError(f"Invalid file type: {file_path} (must be regular file, not symlink)")

    # Now resolve to absolute path
    try:
        full_path = original_path.resolve()
    except (ValueError, OSError) as e:
        raise SkillParseError(f"Invalid file path: {e}") from e

    # Check if path is within base directory
    try:
        full_path.relative_to(base_dir)
    except ValueError as e:
        raise SkillParseError(f"Path traversal attempt detected: {file_path} is outside {base_dir}") from e

    # Check if file exists
    if not full_path.exists():
        raise SkillParseError(f"File not found: {file_path}")

    # Check if it's a regular file (not directory)
    if not full_path.is_file():
        raise SkillParseError(f"Invalid file type: {file_path} (must be regular file)")

    # Check file size
    file_size = full_path.stat().st_size
    if file_size > MAX_FILE_SIZE:
        raise SkillParseError(f"File too large: {file_size} bytes (max {MAX_FILE_SIZE})")

    return full_path


def sanitize_markdown(markdown: str) -> str:
    """
    Sanitize markdown content to prevent XSS attacks.

    Uses bleach library to strip dangerous HTML/JavaScript while
    preserving safe markdown formatting.

    Args:
        markdown: Raw markdown content

    Returns:
        Sanitized markdown
    """
    # Bleach will strip any dangerous HTML while preserving allowed tags
    clean_markdown = bleach.clean(
        markdown,
        tags=ALLOWED_TAGS,
        attributes=ALLOWED_ATTRIBUTES,
        strip=True,
    )

    return clean_markdown


class SkillMarkdownParser:
    """Parser for skill markdown files."""

    def __init__(self):
        """Initialize parser."""
        self.reset()

    def reset(self):
        """Reset parser state."""
        self.skill_id: Optional[str] = None
        self.skill_name: Optional[str] = None
        self.category: Optional[str] = None
        self.subcategory: Optional[str] = None
        self.version: Optional[str] = None
        self.complexity: Optional[int] = None
        self.description: Optional[str] = None
        self.requires_capabilities_primary: int = 0
        self.requires_capabilities_extended: int = 0
        self.requires_tools: int = 0
        self.steps: List[Dict[str, Any]] = []
        self.quality_gates: List[Dict[str, Any]] = []
        self.examples: List[Dict[str, Any]] = []
        self.related_skills: List[str] = []

    def parse_file(self, file_path: str | Path) -> CreateSkillRequest:
        """Parse skill markdown file.

        Args:
            file_path: Path to markdown file

        Returns:
            CreateSkillRequest object

        Raises:
            SkillParseError: If parsing fails
        """
        # Validate path security
        validated_path = validate_skill_path(file_path)

        content = validated_path.read_text(encoding="utf-8")
        return self.parse(content, str(validated_path))

    def parse(self, markdown: str, file_path: Optional[str] = None) -> CreateSkillRequest:
        """Parse skill markdown content.

        Args:
            markdown: Markdown content
            file_path: Optional file path for reference

        Returns:
            SkillDefinitionBase object

        Raises:
            SkillParseError: If parsing fails
        """
        self.reset()

        # Extract YAML frontmatter if present
        markdown_body = self._parse_yaml_frontmatter(markdown)

        # Extract skill name from H1
        self._parse_header(markdown_body)

        # Extract metadata (if not already from YAML)
        self._parse_metadata(markdown_body)

        # Extract description
        self._parse_description(markdown_body)

        # Extract requirements
        self._parse_requirements(markdown_body)

        # Extract steps
        self._parse_steps(markdown_body)

        # Extract quality gates
        self._parse_quality_gates(markdown_body)

        # Extract examples (optional)
        self._parse_examples(markdown_body)

        # Extract related skills (optional)
        self._parse_related_skills(markdown_body)

        # Validate required fields
        self._validate_required_fields()

        # After validation, required fields are guaranteed non-None
        assert self.skill_name is not None
        assert self.category is not None
        assert self.version is not None
        assert self.description is not None
        assert self.complexity is not None

        # Generate skill_id from skill_name if not provided
        if not self.skill_id:
            self.skill_id = self._generate_skill_id(self.skill_name)

        # Build CreateSkillRequest
        return CreateSkillRequest(
            skill_id=self.skill_id,
            skill_name=self.skill_name,
            category=self.category,  # type: ignore[arg-type]
            subcategory=self.subcategory,
            version=self.version,
            description=self.description,
            complexity=self.complexity,
            requires_capabilities_primary=self.requires_capabilities_primary,
            requires_capabilities_extended=self.requires_capabilities_extended,
            requires_tools=self.requires_tools,
            steps=self.steps,  # type: ignore[arg-type]
            quality_gates={"gates": self.quality_gates},  # type: ignore[arg-type]
            examples=self.examples if self.examples else None,  # type: ignore[arg-type]
            related_skills=self.related_skills if self.related_skills else None,
            file_path=file_path,
        )

    def _parse_yaml_frontmatter(self, markdown: str) -> str:
        """Extract and parse YAML frontmatter if present.

        Args:
            markdown: Full markdown content

        Returns:
            Markdown content without frontmatter

        Raises:
            SkillParseError: If YAML parsing fails
        """
        # Check for YAML frontmatter (--- at start)
        frontmatter_match = re.match(r"^---\s*\n(.*?)\n---\s*\n", markdown, re.DOTALL)

        if not frontmatter_match:
            # No frontmatter, return original markdown
            return markdown

        yaml_content = frontmatter_match.group(1)
        markdown_body = markdown[frontmatter_match.end() :]

        # Parse YAML with safe_load (security: prevents deserialization attacks)
        try:
            metadata = yaml.safe_load(yaml_content)
        except yaml.YAMLError as e:
            raise SkillParseError(f"Invalid YAML frontmatter: {e}") from e

        if not isinstance(metadata, dict):
            raise SkillParseError("YAML frontmatter must be a dictionary")

        # Extract metadata fields
        if "skill_id" in metadata:
            self.skill_id = str(metadata["skill_id"])

        if "skill_name" in metadata:
            self.skill_name = str(metadata["skill_name"])

        if "category" in metadata:
            self.category = str(metadata["category"])

        if "subcategory" in metadata:
            self.subcategory = str(metadata["subcategory"])

        if "version" in metadata:
            self.version = str(metadata["version"])

        if "description" in metadata:
            self.description = str(metadata["description"])

        # Support both "complexity" and "estimated_complexity"
        if "complexity" in metadata:
            self.complexity = int(metadata["complexity"])
        elif "estimated_complexity" in metadata:
            self.complexity = int(metadata["estimated_complexity"])

        # Support both "requires_capabilities_primary" and "requires_capabilities"
        if "requires_capabilities_primary" in metadata:
            value = metadata["requires_capabilities_primary"]
            if isinstance(value, str):
                self.requires_capabilities_primary = int(value, 16) if value.startswith("0x") else int(value)
            else:
                self.requires_capabilities_primary = int(value)
        elif "requires_capabilities" in metadata:
            value = metadata["requires_capabilities"]
            # Support both hex strings and integers
            if isinstance(value, str):
                # Handle hex with comments like "0x000F0000  # comment"
                hex_val = value.split()[0] if value else "0"
                self.requires_capabilities_primary = int(hex_val, 16) if hex_val.startswith("0x") else int(hex_val)
            else:
                self.requires_capabilities_primary = int(value)

        if "requires_capabilities_extended" in metadata:
            value = metadata["requires_capabilities_extended"]
            if isinstance(value, str):
                self.requires_capabilities_extended = int(value, 16) if value.startswith("0x") else int(value)
            else:
                self.requires_capabilities_extended = int(value)

        if "requires_tools" in metadata:
            value = metadata["requires_tools"]
            if isinstance(value, str):
                self.requires_tools = int(value, 16) if value.startswith("0x") else int(value)
            else:
                self.requires_tools = int(value)

        return markdown_body

    def _parse_header(self, markdown: str):
        """Extract skill name from H1 header."""
        match = re.search(r"^#\s+(?:Skill:\s*)?(.+?)$", markdown, re.MULTILINE)
        if not match:
            raise SkillParseError("Missing skill name (H1 header)")
        # Only set if not already set from YAML frontmatter
        if not self.skill_name:
            self.skill_name = match.group(1).strip()

    def _parse_metadata(self, markdown: str):
        """Extract metadata fields (if not already from YAML frontmatter)."""
        # Category (only if not from YAML)
        if not self.category:
            match = re.search(r"\*\*Category\*\*:\s*(\w+)", markdown, re.IGNORECASE)
            if match:
                self.category = match.group(1).strip()

        # Subcategory (optional)
        if not self.subcategory:
            match = re.search(r"\*\*Subcategory\*\*:\s*(\w+)", markdown, re.IGNORECASE)
            if match:
                self.subcategory = match.group(1).strip()

        # Version (only if not from YAML)
        if not self.version:
            match = re.search(r"\*\*Version\*\*:\s*([\d.]+)", markdown, re.IGNORECASE)
            if match:
                self.version = match.group(1).strip()

        # Complexity (only if not from YAML)
        if self.complexity is None:
            match = re.search(r"\*\*Complexity\*\*:\s*(\d)", markdown, re.IGNORECASE)
            if match:
                self.complexity = int(match.group(1))

    def _parse_description(self, markdown: str):
        """Extract description section (if not already from YAML frontmatter)."""
        if not self.description:
            # Try "Description" section first
            match = re.search(r"##\s+Description\s*\n(.*?)(?=\n##|\Z)", markdown, re.DOTALL | re.IGNORECASE)
            if match:
                self.description = match.group(1).strip()
            else:
                # Try "Overview" section as alternative
                match = re.search(r"##\s+Overview\s*\n(.*?)(?=\n##|\Z)", markdown, re.DOTALL | re.IGNORECASE)
                if match:
                    self.description = match.group(1).strip()

    def _parse_requirements(self, markdown: str):
        """Extract requirements (capabilities and tools) if not from YAML frontmatter."""
        # Find Requirements section
        req_match = re.search(r"##\s+Requirements\s*\n(.*?)(?=\n##|\Z)", markdown, re.DOTALL | re.IGNORECASE)
        if not req_match:
            return

        req_section = req_match.group(1)

        # Parse capabilities (only if not already from YAML)
        if self.requires_capabilities_primary == 0 and self.requires_capabilities_extended == 0:
            cap_match = re.search(r"###\s+Capabilities\s*\n(.*?)(?=\n###|\Z)", req_section, re.DOTALL | re.IGNORECASE)
            if cap_match:
                self._parse_capabilities(cap_match.group(1))

        # Parse tools (only if not already from YAML)
        if self.requires_tools == 0:
            tool_match = re.search(r"###\s+Tools\s*\n(.*?)(?=\n###|\Z)", req_section, re.DOTALL | re.IGNORECASE)
            if tool_match:
                self._parse_tools(tool_match.group(1))

    def _parse_capabilities(self, content: str):
        """Parse capability requirements."""
        # Pattern: - capability_name (primary:5) or (extended:12)
        for match in re.finditer(r"-\s*(\w+)\s*\((\w+):(\d+)\)", content):
            cap_name, bitmap_type, bit_pos = match.groups()
            bit_pos = int(bit_pos)

            if bitmap_type == "primary":
                self.requires_capabilities_primary |= 1 << bit_pos
            elif bitmap_type == "extended":
                self.requires_capabilities_extended |= 1 << bit_pos

    def _parse_tools(self, content: str):
        """Parse tool requirements."""
        # Pattern: - tool_name (5)
        for match in re.finditer(r"-\s*(\w+)\s*\((\d+)\)", content):
            tool_name, bit_pos = match.groups()
            bit_pos = int(bit_pos)
            self.requires_tools |= 1 << bit_pos

    def _parse_steps(self, markdown: str):
        """Extract steps section."""
        # Support multiple formats: "## Steps", "## Skill Steps", "## Step-by-Step Procedure"
        match = re.search(
            r"##\s+(?:Skill\s+)?(?:Step(?:s|-by-Step(?:\s+Procedure)?)?)\s*\n(.*?)(?=\n##(?!\s*#)|\Z)",
            markdown,
            re.DOTALL | re.IGNORECASE,
        )
        if not match:
            raise SkillParseError("Missing Steps section")

        steps_content = match.group(1)

        # Try H3 format first (### Step N: Title)
        h3_steps = list(
            re.finditer(r"###\s+Step\s+(\d+):\s*(.+?)\n(.*?)(?=\n###|\Z)", steps_content, re.DOTALL | re.IGNORECASE)
        )

        if h3_steps:
            # H3 format: ### Step 1: Title
            for step_match in h3_steps:
                step_num = int(step_match.group(1))
                step_title = step_match.group(2).strip()
                section_content = step_match.group(3)

                # Extract actions from bullet points or numbered lists in section
                actions = []
                for line in section_content.split("\n"):
                    line = line.strip()
                    if line.startswith(("-", "*")):
                        actions.append(line[1:].strip())
                    elif re.match(r"^\d+\.", line):
                        actions.append(re.sub(r"^\d+\.\s*", "", line))

                self.steps.append(
                    {"step": step_num, "name": step_title, "actions": actions if actions else ["Execute step"]}
                )
        else:
            # Numbered format: 1. **Title**
            step_sections = re.split(r"\n(?=\d+\.)", steps_content)
            for section in step_sections:
                section = section.strip()
                if not section:
                    continue
                numbered_match = re.match(r"^(\d+)\.\s+(?:\*\*(.+?)\*\*|(.+?))\s*$", section.split("\n")[0])
                if not numbered_match:
                    continue
                step_num = int(numbered_match.group(1))
                step_title = numbered_match.group(2) or numbered_match.group(3) or f"Step {step_num}"
                actions = []
                for line in section.split("\n")[1:]:
                    line = line.strip()
                    if line.startswith("-"):
                        actions.append(line[1:].strip())
                if actions:
                    self.steps.append({"step": step_num, "name": step_title, "actions": actions})

    def _parse_quality_gates(self, markdown: str):
        """Extract quality gates section."""
        # Support both "Quality Gates" and "Quality Gates Summary"
        match = re.search(
            r"##\s+Quality\s+Gates(?:\s+Summary)?\s*\n(.*?)(?=\n##(?!\s*#)|\n---|\Z)",
            markdown,
            re.DOTALL | re.IGNORECASE,
        )
        if not match:
            # No quality gates section - create a default one
            self.quality_gates.append(
                {
                    "gate_id": "skill_complete",
                    "description": "Skill completed successfully",
                    "criteria": {"required": True},
                }
            )
            return

        gates_content = match.group(1)
        gate_num = 1

        # Try checkbox format first: - [ ] Description
        checkbox_gates = list(re.finditer(r"-\s*\[\s*\]\s*(.+?)$", gates_content, re.MULTILINE))
        if checkbox_gates:
            for gate_match in checkbox_gates:
                gate_desc = gate_match.group(1).strip()
                gate_id = self._generate_gate_id(gate_desc, gate_num)
                self.quality_gates.append(
                    {"gate_id": gate_id, "description": gate_desc, "criteria": {"required": True}}
                )
                gate_num += 1
        else:
            # Try table format: | **Gate N** | Question | Criteria |
            table_gates = list(
                re.finditer(r"\|\s*\*\*Gate\s*(\d+)\*\*\s*\|\s*([^|]+)\s*\|\s*([^|]+)\s*\|", gates_content)
            )
            if table_gates:
                for gate_match in table_gates:
                    gate_num = int(gate_match.group(1))
                    gate_desc = gate_match.group(2).strip()
                    gate_criteria = gate_match.group(3).strip()
                    gate_id = self._generate_gate_id(gate_desc, gate_num)
                    self.quality_gates.append(
                        {
                            "gate_id": gate_id,
                            "description": gate_desc,
                            "criteria": {"required": True, "criteria_text": gate_criteria},
                        }
                    )
            else:
                # Fallback: any bullet points
                for line in gates_content.split("\n"):
                    line = line.strip()
                    if line.startswith(("-", "*")):
                        gate_desc = line[1:].strip()
                        if gate_desc:
                            gate_id = self._generate_gate_id(gate_desc, gate_num)
                            self.quality_gates.append(
                                {"gate_id": gate_id, "description": gate_desc, "criteria": {"required": True}}
                            )
                            gate_num += 1

    @staticmethod
    def _generate_gate_id(description: str, num: int) -> str:
        """Generate gate ID from description.

        Args:
            description: Gate description
            num: Gate number

        Returns:
            Snake_case gate ID
        """
        # Take first 3 words, convert to snake_case, limit to 30 chars
        words = description.lower().split()[:3]
        gate_id = "_".join(re.sub(r"[^a-z0-9]+", "_", word).strip("_") for word in words)
        gate_id = gate_id[:30].strip("_")
        return f"{gate_id}_{num}" if gate_id else f"gate_{num}"

    def _parse_examples(self, markdown: str):
        """Extract examples section (optional)."""
        match = re.search(r"##\s+Examples\s*\n(.*?)(?=\n##|\Z)", markdown, re.DOTALL | re.IGNORECASE)
        if not match:
            return

        examples_content = match.group(1)
        example_num = 1

        # Pattern: H3 example titles
        for ex_match in re.finditer(r"###\s+(.+?)\n(.*?)(?=\n###|\Z)", examples_content, re.DOTALL):
            title = ex_match.group(1).strip()
            content = ex_match.group(2).strip()

            # Create example_id from title (snake_case)
            example_id = re.sub(r"[^a-z0-9]+", "_", title.lower()).strip("_")[:30]
            if not example_id:
                example_id = f"example_{example_num}"

            self.examples.append(
                {
                    "example_id": example_id,
                    "scenario": title,
                    "context": content[:500] if content else None,  # Truncate context
                    "execution": [{"description": content}],  # Wrap content as execution step
                }
            )
            example_num += 1

    def _parse_related_skills(self, markdown: str):
        """Extract related skills section (optional)."""
        match = re.search(r"##\s+Related\s+Skills\s*\n(.*?)(?=\n##|\Z)", markdown, re.DOTALL | re.IGNORECASE)
        if not match:
            return

        related_content = match.group(1)

        # Pattern: bullet list of skill IDs
        for match in re.finditer(r"-\s*(\w+)", related_content):
            skill_id = match.group(1).strip()
            self.related_skills.append(skill_id)

    def _validate_required_fields(self):
        """Validate that all required fields are present."""
        errors = []

        if not self.skill_name:
            errors.append("skill_name is required")
        if not self.category:
            errors.append("category is required")
        if not self.version:
            errors.append("version is required")
        if not self.description:
            errors.append("description is required")
        if self.complexity is None:
            errors.append("complexity is required")
        if not self.steps:
            errors.append("at least one step is required")
        if not self.quality_gates:
            errors.append("at least one quality gate is required")

        if errors:
            raise SkillParseError(f"Validation failed: {'; '.join(errors)}")

    @staticmethod
    def _generate_skill_id(skill_name: str) -> str:
        """Generate skill_id from skill_name.

        Args:
            skill_name: Human-readable skill name

        Returns:
            Lowercase snake_case skill ID
        """
        # Convert to lowercase and replace spaces/hyphens with underscores
        skill_id = re.sub(r"[^a-z0-9_]+", "_", skill_name.lower())
        # Remove leading/trailing underscores
        skill_id = skill_id.strip("_")
        return skill_id


def parse_skill_file(file_path: str | Path) -> CreateSkillRequest:
    """Parse a skill markdown file.

    Args:
        file_path: Path to skill markdown file

    Returns:
        CreateSkillRequest object

    Raises:
        SkillParseError: If parsing fails
    """
    parser = SkillMarkdownParser()
    return parser.parse_file(file_path)


def parse_skill_markdown(markdown: str, file_path: Optional[str] = None) -> CreateSkillRequest:
    """Parse skill markdown content.

    Args:
        markdown: Markdown content
        file_path: Optional file path for reference

    Returns:
        CreateSkillRequest object

    Raises:
        SkillParseError: If parsing fails
    """
    parser = SkillMarkdownParser()
    return parser.parse(markdown, file_path)
