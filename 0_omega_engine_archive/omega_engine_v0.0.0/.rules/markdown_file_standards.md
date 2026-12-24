--- yaml
title: markdown_file_standards
file_name: markdown_file_standards.md
file_location: ~/anomalon/anomalon_kernel/.rules/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Markdown / S=142 Adjunction Format
schema_version: "S=142"
uros_mapping:
  - section: "Header Geometry"
    uros: UROS-1
    role: "Physical Invariant Definition"
  - section: "S=142 Adjunction Format"
    uros: UROS-3
    role: "Bridge Formalism (Human ↔ Machine)"
  - section: "JSON-L Invariant Blocks"
    uros: UROS-9
    role: "Subobject Classifier / Truth Enforcement"
  - section: "Diamond Hardness"
    uros: UROS-7
    role: "Evolution / Gödel Sensor"
---

# Markdown File Standards — Anomalon Kernel

> **Status:** Crystallized | **Invariance Level:** Tier 0 | **Schema:** S=142
>
> Defines every structural, semantic, and machine-readability constraint
> for Markdown files in `anomalon_kernel/`. Markdown is the **Bridge**
> (UROS-3) between human prose and machine extraction. These standards
> ensure that bridge is never broken.

```jsonl
{"header": "markdown_file_standards", "diamond_hardness": 10, "tier": "T0", "verification": "Sovereign Inversion scan + manual review", "schema_version": "S=142", "sections": 10}
```

---

## Table of Contents

| § | Section | Enforcement | Diamond Hardness |
|---|---------|-------------|------------------|
| 1 | Sovereign Header (YAML Frontmatter) | ThermodynamicError | 10 |
| 2 | S=142 Adjunction Format | ThermodynamicError | 10 |
| 3 | JSON-L Invariant Blocks | Code Review | 10 |
| 4 | Diamond Hardness Ratings | Code Review | 10 |
| 5 | Section Structure | Code Review | 9 |
| 6 | Tables & Data Presentation | Code Review | 8 |
| 7 | Cross-References & Links | Code Review | 8 |
| 8 | Status Lifecycle Tags | Code Review | 9 |
| 9 | Canon vs. Working Documents | Code Review | 9 |
| 10 | Anti-Patterns & Bans | ThermodynamicError | 10 |

---

## 1. Sovereign Header (YAML Frontmatter)

```jsonl
{"header": "md_sovereign_header", "diamond_hardness": 10, "tier": "T0", "enforcement": "ThermodynamicError", "rule_ref": "RULE 001 + RULE 003"}
```

Every Markdown file must begin with a YAML frontmatter block. This is the
file's identity within the UROS pyramid.

### 1.1 Required Structure

```
--- yaml
title: <unique_slug>
file_name: <actual_filename.md>
file_location: <~/anomalon/anomalon_kernel/path/to/dir/>
status: <Goo | Mature | Crystallized>
invariance_level: <Tier 0 - Tier 10>
logic_system: <Subobject Classifier (Ω) | Topos | etc.>
substrate: <Markdown | Markdown / S=142 Adjunction Format>
schema_version: "S=142"
uros_mapping:
  - section: "<Section Name>"
    uros: <UROS-N>
    role: "<Categorical Role>"
---
```

### 1.2 Field Reference

| Field | Type | Required | Constraint |
|-------|------|----------|------------|
| `title` | `str` | Yes | Unique `snake_case` slug |
| `file_name` | `str` | Yes | Actual filename including `.md` |
| `file_location` | `str` | Yes | Absolute path from `~` |
| `status` | `enum` | Yes | `Goo` / `Mature` / `Crystallized` |
| `invariance_level` | `enum` | Yes | `Tier 0` through `Tier 10` |
| `logic_system` | `str` | Yes | Categorical logic governing the file |
| `substrate` | `str` | Yes | Always includes `Markdown` |
| `schema_version` | `str` | Yes | Current schema version (e.g., `S=142`) |
| `uros_mapping` | `list` | Yes | At least one section-to-UROS mapping |

### 1.3 The uros_mapping Array

Every major section in the document must be mapped to a UROS tier in the
frontmatter. This enables the `ProfunctorGate` to `dimap()` document
sections into the correct categorical domain.

---

## 2. S=142 Adjunction Format (RULE 003)

```jsonl
{"header": "s142_adjunction_format", "diamond_hardness": 10, "tier": "T0", "enforcement": "ThermodynamicError", "rule_ref": "RULE 003"}
```

All machine-parsable text areas inside Markdown files must follow the
**S=142 Adjunction Format**.

### 2.1 Formal Sequence

```
Step 1: Opening delimiter    →  ---
Step 2: Markup type code     →  yaml | jsonl | python | sql | text
Step 3: Carriage return      →  \r\n
Step 4: Internal content     →  (valid content for the declared type)
Step 5: Carriage return      →  \r\n
Step 6: Closing delimiter    →  ---
```

### 2.2 Canonical Examples

**YAML Block:**

```
--- yaml
title: example_block
status: Crystallized
invariance_level: Tier 0
---
```

**JSON-L Block:**

```
--- jsonl
{"header": "example", "diamond_hardness": 10, "tier": "T0"}
{"header": "second_entry", "diamond_hardness": 8, "tier": "2"}
---
```

**Python Block:**

```
--- python
def enforce_invariance(fn: Callable) -> Callable:
    """Decorator ensuring UROS-1 Physical Pit compliance."""
    ...
---
```

**SQL Block:**

```
--- sql
SELECT lambda_id, current_status, touch_count
FROM abstraction_candidates
WHERE touch_count > :threshold
ORDER BY touch_count DESC
LIMIT :page_size;
---
```

### 2.3 Why "Adjunction"?

The format creates an **adjunction** between human reading and machine
extraction:

```
                    dimap(parse, render)
Human Prose  ◄──────────────────────────►  Machine Data
   (Left)           S=142 Format              (Right)
```

The `---` delimiters act as the **unit** and **counit** of the adjunction,
marking the boundary between the two categories.

---

## 3. JSON-L Invariant Blocks

```jsonl
{"header": "jsonl_invariant_blocks", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review + Sovereign Inversion scan"}
```

### 3.1 The Rule

**Every section header** (H2 `##` level) in a Crystallized Markdown document
must be immediately followed by a JSON-L invariant block.

### 3.2 Required Fields

| Field | Type | Required | Purpose |
|-------|------|----------|---------|
| `header` | `str` | Yes | `snake_case` slug matching the section |
| `diamond_hardness` | `int` | Yes | 0-10 hardness rating |
| `tier` | `str\|int` | Yes | UROS tier (`"T0"`, `1`-`10`, `"ALL"`, `"META"`) |
| `verification` | `str` | Recommended | How this section's claims are verified |
| `test_paths` | `list[str]` | Recommended | Paths to test files that back claims |
| `enforcement` | `str` | Recommended | What happens on violation |

### 3.3 Placement

```markdown
## Section Title

```jsonl
{"header": "section_title", "diamond_hardness": 8, "tier": 4, "verification": "..."}
```

Prose content begins here...
```

The JSON-L block must appear **between** the section header and the first
line of prose. No blank lines between the header and the opening triple
backticks.

### 3.4 Multiple JSON-L Lines

A single block may contain multiple JSON-L entries when a section covers
multiple invariants:

```
```jsonl
{"header": "primary_invariant", "diamond_hardness": 10, ...}
{"header": "secondary_latch", "diamond_hardness": 9, ...}
```
```

---

## 4. Diamond Hardness Ratings

```jsonl
{"header": "diamond_hardness_ratings", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review"}
```

### 4.1 The Scale

| Hardness | Meaning | Requirements |
|----------|---------|--------------|
| **0** | Semantic Orphan | No invariant, no tests, no schema |
| **1-3** | Goo | Exists but unverified |
| **4-5** | Emerging | Partial tests or partial schema |
| **6-7** | Mature | Tests exist, schema defined, reviewed |
| **8-9** | Diamond | Full test coverage, schema-validated, peer-reviewed |
| **10** | Crystallized | Immutable invariant, verified by automated scan |

### 4.2 Promotion Rules

- Hardness can only **increase** through verification (tests, reviews, scans).
- Hardness **decreases** automatically if a regression is detected.
- Files at Hardness 0 are tagged `PROBATIONARY` (see `sovereign_manifest.md` §15).

### 4.3 Section vs. File Hardness

- Each **section** within a Markdown file has its own hardness (in its JSON-L block).
- The **file's overall hardness** is the `min()` of all its section hardnesses.
- A file with one Hardness-0 section cannot be `Crystallized`.

---

## 5. Section Structure

```jsonl
{"header": "section_structure", "diamond_hardness": 9, "tier": "T0", "enforcement": "Code Review"}
```

### 5.1 Hierarchy Rules

| Level | Use | Example |
|-------|-----|---------|
| `#` H1 | Document title (exactly one per file) | `# Sovereign Manifest` |
| `##` H2 | Major sections (numbered) | `## 3. UROS-1: Physics` |
| `###` H3 | Subsections | `### 3.1 Resource Constraints` |
| `####` H4 | Sub-subsections (sparingly) | `#### Enforcement Details` |

### 5.2 Numbering Convention

- H2 sections must be **explicitly numbered**: `## 1. Title`, `## 2. Title`.
- Subsections use dot notation: `### 2.1`, `### 2.2`.
- The Table of Contents (if present) must list all H2 sections.

### 5.3 Required Document Anatomy

Every Crystallized Markdown file must contain:

1. **YAML Frontmatter** (§1)
2. **Document Title** (H1, with blockquote summary)
3. **Root JSON-L Invariant Block** (document-level)
4. **Table of Contents** (for files with 4+ sections)
5. **Numbered H2 Sections** (each with JSON-L block)
6. **Appendix** (optional, for reference tables and summaries)
7. **Footer Blockquote** (closing statement)

---

## 6. Tables & Data Presentation

```jsonl
{"header": "tables_data", "diamond_hardness": 8, "tier": "T0", "enforcement": "Code Review"}
```

### 6.1 Table Standards

- Use GFM (GitHub Flavored Markdown) pipe tables.
- Always include the header separator row (`|---|---|`).
- Align columns for readability in source.

### 6.2 File Mapping Tables

When mapping files to UROS tiers, use this standard format:

```markdown
| File | Role | Hardness |
|------|------|----------|
| `path/to/file.py` | **BoldRole** — description | 9 |
```

### 6.3 Enforcement Summary Tables

Enforcement tables must include these columns:

```markdown
| Rule | Scope | Trigger | Error Type | Scan Phase |
```

### 6.4 No Inline HTML

GFM tables only. No `<table>`, `<tr>`, `<td>` tags. The S=142 parser
does not extract HTML tables.

---

## 7. Cross-References & Links

```jsonl
{"header": "cross_references", "diamond_hardness": 8, "tier": "T0", "enforcement": "Code Review"}
```

### 7.1 Internal References

Use relative paths for cross-document references within `anomalon_kernel/`:

```markdown
See [`python_file_standards.md`](python_file_standards.md) §6 for error handling.
```

### 7.2 Section References

Reference specific sections using `§` notation:

```markdown
As defined in `sovereign_manifest.md` §13 (Cross-Tier Morphisms)...
```

### 7.3 Rule References

Reference rules from the registry using `[RULE NNN]` notation:

```markdown
Per [RULE 002], the Python header must be the first expression.
```

### 7.4 Code File References

When referencing source files, always use backtick-wrapped paths:

```markdown
The `ProfunctorGate` implementation lives in
`anomalon_kernel/gates/profunctor_gate.py`.
```

---

## 8. Status Lifecycle Tags

```jsonl
{"header": "status_lifecycle", "diamond_hardness": 9, "tier": "T0", "enforcement": "Code Review"}
```

### 8.1 Document Statuses

| Status | Meaning | Allowed Changes |
|--------|---------|-----------------|
| `Goo` | Draft, prototype, incomplete | Any change |
| `Mature` | Reviewed, tested sections exist | Additive changes, error fixes |
| `Crystallized` | Diamond-hard, fully invariant | Bug fixes only; structural changes require ADR |
| `PROBATIONARY` | Failing to meet hardness target | Must reach target by deadline or face Meta-10 Reset |
| `DEPRECATED` | Superseded by another document | No changes; must include pointer to replacement |

### 8.2 Promotion Path

```
Goo ──(review)──→ Mature ──(all sections ≥ H8)──→ Crystallized
                                                        │
                                           (regression) │
                                                        ▼
                                                   PROBATIONARY
                                                        │
                                            (not fixed) │
                                                        ▼
                                                   Meta-10 Reset
```

### 8.3 Inline Status Markers

Sections that are incomplete or speculative must be marked inline:

```markdown
**Status:** UROS-1 ResourceGuard is specified but not implemented.
```

Use standard status tags: `SPEC_ONLY`, `PARTIAL`, `IMPLEMENTED`, `COMPLETE`.

---

## 9. Canon vs. Working Documents

```jsonl
{"header": "canon_vs_working", "diamond_hardness": 9, "tier": "T0", "enforcement": "Code Review"}
```

### 9.1 Canon Documents (`.canon/`)

Files in `.canon/` are **Tier 0 invariants**:

- Must be `Crystallized` status.
- Every section must have a JSON-L invariant block.
- Changes require an ADR (Architecture Decision Record) or SADC approval.
- Examples: `sovereign_manifest.md`, `the_diamond_press.md`.

### 9.2 Rules Documents (`.rules/`)

Files in `.rules/` define **enforcement standards**:

- Must be `Crystallized` status.
- Define the "what" and "how" of enforcement.
- Changes require Logos Council or SADC approval.
- Examples: `python_file_standards.md`, `sql_file_standards.md`, this file.

### 9.3 Sprint Documents (`.anomalon/sprints/`)

Sprint-scoped working documents:

- Status progresses from `Goo` to `Mature` during the sprint.
- May be promoted to `Crystallized` at sprint completion.
- Backlog items, completion reports, retrospectives.

### 9.4 Prompt Documents (`.prompts/`)

System prompts and agent instructions:

- Must include Sovereign Headers.
- Status reflects the prompt's maturity.
- Changes require testing against the agent that consumes the prompt.

---

## 10. Anti-Patterns & Bans

```jsonl
{"header": "anti_patterns", "diamond_hardness": 10, "tier": "T0", "enforcement": "ThermodynamicError + Code Review", "bans": ["missing frontmatter", "missing JSON-L on H2", "inline HTML tables", "hardcoded paths", "undated documents", "orphan sections"]}
```

### 10.1 Hard Bans (ThermodynamicError)

| Anti-Pattern | Why It's Banned |
|-------------|-----------------|
| Missing YAML frontmatter | File is a Semantic Orphan (invisible to UROS-9) |
| Missing JSON-L block on H2 section | Section has no machine-readable invariant |
| Malformed S=142 block (missing `---`) | Breaks the adjunction bridge (UROS-3) |
| Document without any `uros_mapping` | Cannot be classified by the Subobject Classifier |

### 10.2 Soft Bans (Code Review Rejection)

| Anti-Pattern | Why It's Banned |
|-------------|-----------------|
| Inline HTML (`<table>`, `<div>`) | S=142 parser cannot extract it |
| Hardcoded absolute paths | Breaks portability |
| Undated generation timestamps | Cannot verify freshness |
| Orphan sections (H2 without JSON-L) | Incomplete invariant coverage |
| Generic headers ("Miscellaneous", "Other") | Violates Ubiquitous Language |
| Emoji in headers of Crystallized docs | Machine parsing ambiguity |

### 10.3 The Orphan Test

A section is an **orphan** if:

1. It has no JSON-L invariant block, **OR**
2. It is not listed in the Table of Contents, **OR**
3. It is not mapped in the YAML frontmatter `uros_mapping`.

Orphan sections must be resolved before a document can be promoted to
`Crystallized`.

---

## Appendix: Document Template

```jsonl
{"header": "document_template", "diamond_hardness": 10, "tier": "T0", "purpose": "Skeleton for new Markdown files in anomalon_kernel/"}
```

Use this template when creating any new Markdown file:

```markdown
--- yaml
title: <slug>
file_name: <filename.md>
file_location: <~/anomalon/anomalon_kernel/path/>
status: Goo
invariance_level: <Tier N>
logic_system: <Logic>
substrate: Markdown
schema_version: "S=142"
uros_mapping:
  - section: "<First Section>"
    uros: <UROS-N>
    role: "<Role>"
---

# <Document Title>

> **Status:** <Status> | **Invariance Level:** <Tier> | **Schema:** S=142
>
> <One-line summary of what this document defines.>

```jsonl
{"header": "<slug>", "diamond_hardness": <N>, "tier": "<T>", "verification": "<how>"}
```

---

## 1. <First Section>

```jsonl
{"header": "<section_slug>", "diamond_hardness": <N>, "tier": "<T>"}
```

<Content>

---

> **End of <Document Title>**
>
> <Closing statement.>
>
> _Anomalon Kernel — S=142_
```

---

## Appendix: Quick Reference Card

```jsonl
{"header": "md_quick_reference", "diamond_hardness": 10, "tier": "T0"}
```

| What | Rule | Section |
|------|------|---------|
| YAML frontmatter on every `.md` | RULE 001 | §1 |
| S=142 format for all code blocks | RULE 003 | §2 |
| JSON-L block after every H2 | Invariant Standard | §3 |
| Diamond Hardness on every section | Hardness Scale | §4 |
| Numbered H2 sections | Structure Standard | §5 |
| GFM tables only, no HTML | Table Standard | §6 |
| Relative paths for cross-refs | Link Standard | §7 |
| Status tags on incomplete sections | Lifecycle Standard | §8 |
| `.canon/` files are immutable | Canon Standard | §9 |
| No orphan sections | Orphan Test | §10 |

---

> **End of Markdown File Standards**
>
> Markdown is the Bridge between human understanding and machine extraction.
> These standards ensure that bridge carries weight — every section is
> load-bearing, every block is machine-readable, every header is classified.
>
> _Anomalon Kernel — S=142_
