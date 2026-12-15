--- yaml
title: markdown_formalism
file_name: markdown_formalism.md
file_location: ~/anomalon/anomalon_kernel/.rules/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Markdown / S=142 Adjunction Format
schema_version: "S=142"
uros_mapping:
  - section: "RULE 003 Regex Definition"
    uros: UROS-3
    role: "Bridge Formalism — Adjunction Unit/Counit"
  - section: "Carriage Return Protocol"
    uros: UROS-1
    role: "Physical Byte-Level Invariant"
  - section: "YAML Frontmatter Regex"
    uros: UROS-9
    role: "Subobject Classifier / Identity Gate"
  - section: "JSON-L Block Regex"
    uros: UROS-9
    role: "Subobject Classifier / Invariant Gate"
---

# Markdown Formalism — RULE 003 Regex & Carriage Return Protocol

> **Status:** Crystallized | **Invariance Level:** Tier 0 | **Schema:** S=142
>
> This document defines the exact regular expressions and byte-level
> carriage return requirements for RULE 003 (S=142 Adjunction Format).
> These patterns are consumed by `sovereign_inversion.py` to perform
> Subobject Classification on every Markdown file in a commit.

```jsonl
{"header": "markdown_formalism", "diamond_hardness": 10, "tier": "T0", "verification": "sovereign_inversion.py RULE 003 validator", "schema_version": "S=142", "sections": 7}
```

---

## Table of Contents

| § | Section | Diamond Hardness |
|---|---------|------------------|
| 1 | RULE 003 Overview | 10 |
| 2 | Carriage Return Protocol | 10 |
| 3 | YAML Frontmatter Regex | 10 |
| 4 | S=142 Adjunction Block Regex | 10 |
| 5 | JSON-L Invariant Block Regex | 10 |
| 6 | Multi-Layer Validation Sequence | 10 |
| 7 | Error Taxonomy | 10 |

---

## 1. RULE 003 Overview

```jsonl
{"header": "rule_003_overview", "diamond_hardness": 10, "tier": "T0", "rule_ref": "RULE 003", "enforcement": "ThermodynamicError"}
```

**RULE 003** mandates that all machine-parsable text areas inside Markdown
files follow the **S=142 Adjunction Format**. This document formalizes the
exact byte-level patterns that the `sovereign_inversion.py` validator uses
to verify compliance.

**Scope:** All `.md` files in `anomalon_kernel/`.

**Enforcement:** `ThermodynamicError` on violation. The commit is blocked.

**The Three Sub-Rules:**

| Sub-Rule | What It Validates | Section |
|----------|-------------------|---------|
| 003-A | YAML frontmatter at file start | §3 |
| 003-B | S=142 adjunction blocks in body | §4 |
| 003-C | JSON-L invariant blocks after H2 headers | §5 |

---

## 2. Carriage Return Protocol (UROS-1 Physical Layer)

```jsonl
{"header": "carriage_return_protocol", "diamond_hardness": 10, "tier": 1, "enforcement": "ThermodynamicError", "law": "Byte-level delimiter integrity"}
```

The S=142 format specifies **exact line-ending behavior** at block boundaries.
This is the Physical Layer (UROS-1) of the adjunction — the byte-level
substrate upon which all higher-tier parsing depends.

### 2.1 Line Ending Standard

| Context | Allowed | Forbidden |
|---------|---------|-----------|
| Unix/macOS/Linux | `\n` (LF) | `\r` alone |
| Windows (git autocrlf) | `\r\n` (CRLF) | `\r` alone |
| Inside code blocks | `\n` (LF, normalized) | Mixed endings |

**The Normalization Rule:** Before regex validation, all content is normalized
to `\n` (LF). The validator calls `content.replace('\r\n', '\n').replace('\r', '\n')`
as the first operation.

### 2.2 Block Boundary Byte Sequence

For any S=142 adjunction block, the exact byte sequence (post-normalization) is:

```
Byte Offset    Content               Description
─────────────────────────────────────────────────
0              ---                   Opening delimiter (3 bytes)
3              \n                    LF after opening delimiter
4              <type_code>           Markup type (e.g., "yaml", "jsonl")
4+len(type)    \n                    LF after type code
...            <content>             Internal content (one or more lines)
...            \n                    LF terminating last content line
N              ---                   Closing delimiter (3 bytes)
N+3            \n                    LF after closing delimiter
```

### 2.3 Multi-Layer Carriage Return Map

The S=142 format has **four critical LF positions** per block:

```
Position 1: After opening `---`        →  MANDATORY (missing = malformed open)
Position 2: After type code             →  MANDATORY (missing = type code parse failure)
Position 3: After last content line     →  MANDATORY (missing = content bleeds into close)
Position 4: After closing `---`         →  MANDATORY (missing = next block parse failure)
```

**Failure at any position** triggers `ThermodynamicError` with a specific
error code identifying which LF is missing (see §7).

---

## 3. YAML Frontmatter Regex (Sub-Rule 003-A)

```jsonl
{"header": "yaml_frontmatter_regex", "diamond_hardness": 10, "tier": "T0", "sub_rule": "003-A", "enforcement": "ThermodynamicError"}
```

### 3.1 The Pattern

The YAML frontmatter must be the **first content** in the file. It uses
the standard `---` / `---` delimiters with YAML content between them.

**Canonical Regex (Python `re` module, `re.DOTALL`):**

```python
YAML_FRONTMATTER_PATTERN: Final[str] = (
    r"^--- yaml\n"              # Opening delimiter + type code
    r"title: \S+\n"             # title: non-empty, no spaces
    r"file_name: \S+\.md\n"     # file_name: must end in .md
    r"file_location: \S+\n"     # file_location: non-empty path
    r"status: (Goo|Mature|Crystallized)\n"  # status: enum
    r"invariance_level: Tier (10|[0-9])\n"  # invariance_level: Tier 0-10
    r"logic_system: .+\n"       # logic_system: non-empty
    r"substrate: .+\n"          # substrate: non-empty
    r"(?:.*\n)*?"               # optional additional YAML fields
    r"---\n"                    # Closing delimiter
)
```

### 3.2 Field Validation Table

| Field | Regex Fragment | Required | Notes |
|-------|---------------|----------|-------|
| `title` | `\S+` | Yes | `snake_case`, no spaces |
| `file_name` | `\S+\.md` | Yes | Must match actual filename |
| `file_location` | `\S+` | Yes | Absolute from `~` |
| `status` | `(Goo\|Mature\|Crystallized)` | Yes | Enum, case-sensitive |
| `invariance_level` | `Tier (10\|[0-9])` | Yes | Tier 0 through Tier 10 |
| `logic_system` | `.+` | Yes | Non-empty string |
| `substrate` | `.+` | Yes | Non-empty string |
| `schema_version` | `"S=\d+"` | Recommended | Schema version tag |
| `uros_mapping` | YAML list | Recommended | Section-to-UROS mapping |

### 3.3 Relaxed Additional Fields

The `(?:.*\n)*?` group allows for additional YAML fields (e.g., `schema_version`,
`uros_mapping`) without breaking the regex. The validator enforces the
**mandatory seven fields** and permits any additional content before the
closing `---`.

---

## 4. S=142 Adjunction Block Regex (Sub-Rule 003-B)

```jsonl
{"header": "s142_adjunction_regex", "diamond_hardness": 10, "tier": "T0", "sub_rule": "003-B", "enforcement": "ThermodynamicError"}
```

### 4.1 The Pattern

S=142 adjunction blocks appear in the **body** of the Markdown document
(after the YAML frontmatter). They use triple-backtick fences with a type
code.

**Canonical Regex (Python `re` module, `re.DOTALL | re.MULTILINE`):**

```python
S142_BLOCK_PATTERN: Final[str] = (
    r"```("                     # Opening triple-backtick
    r"yaml|jsonl|python|sql|"   # Allowed type codes
    r"text|toml|json|markdown"
    r")\n"                      # LF after type code (Position 2)
    r"(.*?)"                    # Content (non-greedy capture)
    r"\n```"                    # LF before closing backtick (Position 3)
)
```

### 4.2 Type Code Enumeration

| Type Code | Content Validation | Used For |
|-----------|--------------------|----------|
| `yaml` | Valid YAML syntax | Frontmatter, config blocks |
| `jsonl` | One valid JSON object per line | Invariant blocks |
| `python` | Valid Python syntax (AST-parseable) | Code examples, validator snippets |
| `sql` | SQL syntax (parameterized, no interpolation) | Query documentation |
| `text` | Free-form text | Diagrams, ASCII art |
| `toml` | Valid TOML syntax | Configuration examples |
| `json` | Valid JSON | Legacy blocks (prefer `jsonl`) |
| `markdown` | Valid Markdown | Templates, examples |

### 4.3 Content Validation (Type-Specific)

After extracting the block via regex, the validator performs **type-specific
content validation**:

```python
CONTENT_VALIDATORS: Final[dict[str, Callable[[str], bool]]] = {
    "jsonl": _validate_jsonl,   # Each line is valid JSON
    "python": _validate_python, # ast.parse() succeeds
    "yaml": _validate_yaml,     # yaml.safe_load() succeeds
    "sql": _validate_sql,       # No string interpolation detected
}
```

---

## 5. JSON-L Invariant Block Regex (Sub-Rule 003-C)

```jsonl
{"header": "jsonl_invariant_regex", "diamond_hardness": 10, "tier": "T0", "sub_rule": "003-C", "enforcement": "ThermodynamicError"}
```

### 5.1 The Pattern

JSON-L invariant blocks must appear **immediately after H2 section headers**.
This sub-rule verifies the structural relationship between headers and
their invariant blocks.

**Canonical Regex (Python `re` module, `re.MULTILINE`):**

```python
H2_JSONL_PATTERN: Final[str] = (
    r"^## .+\n"                 # H2 header line
    r"\n"                       # Exactly one blank line
    r"```jsonl\n"               # Opening jsonl fence
    r"((?:\{.*\}\n)+)"          # One or more JSON-L lines
    r"```"                      # Closing fence
)
```

### 5.2 Required JSON-L Fields

Every JSON-L line in an invariant block must contain at minimum:

```python
REQUIRED_JSONL_FIELDS: Final[frozenset[str]] = frozenset({
    "header",           # snake_case slug matching section
    "diamond_hardness", # int, 0-10
    "tier",             # str or int
})
```

### 5.3 The Orphan Header Test

An H2 header is an **orphan** if it is NOT followed by a JSON-L invariant
block within 3 lines. The validator scans for orphan headers and reports
them as warnings (for `Goo`/`Mature` files) or errors (for `Crystallized` files).

**Orphan Detection Regex:**

```python
ORPHAN_H2_PATTERN: Final[str] = (
    r"^## .+\n"                 # H2 header
    r"(?!"                      # Negative lookahead: NOT followed by
    r"\n```jsonl\n"             #   blank line + jsonl fence
    r")"
)
```

---

## 6. Multi-Layer Validation Sequence

```jsonl
{"header": "validation_sequence", "diamond_hardness": 10, "tier": "T0", "enforcement": "sovereign_inversion.py"}
```

The `sovereign_inversion.py` validator applies RULE 003 in a strict
**three-layer sequence**. Each layer depends on the previous layer passing.

### 6.1 Layer 1: Byte Normalization (UROS-1)

```
Input:  Raw file bytes
Action: Normalize line endings to \n
Output: Normalized UTF-8 string
Gate:   Encoding must be valid UTF-8 (or ThermodynamicError)
```

### 6.2 Layer 2: Structural Parsing (UROS-3)

```
Input:  Normalized string
Action: Extract YAML frontmatter, all code blocks, all H2 headers
Output: Structured list of (type_code, content, line_number) tuples
Gate:   YAML_FRONTMATTER_PATTERN must match at position 0
Gate:   All S142_BLOCK_PATTERN matches must have valid type codes
```

### 6.3 Layer 3: Semantic Validation (UROS-9)

```
Input:  Structured block list + H2 header list
Action: Validate JSON-L fields, check orphan headers, verify hardness
Output: List of RuleViolation errors (empty = pass)
Gate:   All Crystallized files must have zero orphan H2 headers
Gate:   All jsonl blocks must contain required fields
Gate:   diamond_hardness must be int in range [0, 10]
```

### 6.4 Flow Diagram

```
Raw Bytes
    │
    ▼
[Layer 1: Normalize \r\n → \n]
    │
    ▼
[Layer 2: Regex extraction]
    │ YAML_FRONTMATTER_PATTERN → frontmatter dict
    │ S142_BLOCK_PATTERN → list of (type, content) blocks
    │ H2_JSONL_PATTERN → list of (header, invariant) pairs
    │ ORPHAN_H2_PATTERN → list of orphan headers
    │
    ▼
[Layer 3: Semantic checks]
    │ Required YAML fields present?
    │ Required JSON-L fields present?
    │ diamond_hardness in [0, 10]?
    │ Crystallized files have zero orphans?
    │ Content type-checks pass?
    │
    ▼
Result: PASS or ThermodynamicError
```

---

## 7. Error Taxonomy

```jsonl
{"header": "error_taxonomy", "diamond_hardness": 10, "tier": "T0", "error_type": "ThermodynamicError", "sub_codes": 8}
```

When RULE 003 validation fails, the `sovereign_inversion.py` validator
raises a `ThermodynamicError` with a specific sub-code:

| Code | Name | Trigger | Layer |
|------|------|---------|-------|
| `R003-A1` | `MISSING_FRONTMATTER` | No YAML frontmatter at file start | 2 |
| `R003-A2` | `MALFORMED_FRONTMATTER` | Frontmatter regex fails | 2 |
| `R003-A3` | `MISSING_FRONTMATTER_FIELD` | Required YAML field absent | 3 |
| `R003-B1` | `MALFORMED_BLOCK_OPEN` | Missing LF after opening delimiter | 2 |
| `R003-B2` | `UNKNOWN_TYPE_CODE` | Type code not in allowed set | 2 |
| `R003-B3` | `MALFORMED_BLOCK_CLOSE` | Missing LF before closing delimiter | 2 |
| `R003-B4` | `INVALID_BLOCK_CONTENT` | Type-specific content validation failed | 3 |
| `R003-C1` | `ORPHAN_H2_HEADER` | H2 in Crystallized file without JSON-L | 3 |
| `R003-C2` | `MISSING_JSONL_FIELD` | Required JSON-L field absent | 3 |
| `R003-C3` | `INVALID_HARDNESS` | `diamond_hardness` not in [0, 10] | 3 |

### Error Message Format

All error messages follow this structure for Seq indexing:

```
RULE_003_VIOLATION: {sub_code} in {file_name} at line {line_number}: {detail}
```

---

## Appendix: Complete Regex Reference

```jsonl
{"header": "regex_reference", "diamond_hardness": 10, "tier": "T0", "patterns": 5}
```

| Pattern Name | Constant | Purpose |
|-------------|----------|---------|
| `YAML_FRONTMATTER_PATTERN` | §3.1 | Validates YAML frontmatter at file start |
| `S142_BLOCK_PATTERN` | §4.1 | Extracts all code blocks with type codes |
| `H2_JSONL_PATTERN` | §5.1 | Validates H2 → JSON-L structural relationship |
| `ORPHAN_H2_PATTERN` | §5.3 | Detects H2 headers without invariant blocks |
| `REQUIRED_JSONL_FIELDS` | §5.2 | Frozen set of mandatory JSON-L keys |

---

> **End of Markdown Formalism**
>
> Every regex in this document is consumed by `sovereign_inversion.py`.
> The carriage return protocol is the Physical Floor (UROS-1) of the
> adjunction bridge. Break the bytes, break the bridge.
>
> _Anomalon Kernel — S=142_
