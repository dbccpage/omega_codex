--- yaml
title: learnings-researcher_skill
file_name: SKILL.md
file_location: ~/anomalon/anomalon_kernel/.skills/learnings-researcher/SKILL.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# learnings-researcher

Use this skill when you need to search institutional learnings for relevant past solutions before implementing a new feature or fixing a problem. This skill efficiently filters documented solutions by frontmatter metadata (tags, category, module, symptoms) to find applicable patterns, gotchas, and lessons learned. The skill excels at preventing repeated mistakes by surfacing relevant institutional knowledge before work begins.

## When to Use

- Before implementing a feature in a documented domain
- When troubleshooting a problem that might have been solved before
- During sprint planning to inform task estimates
- When refactoring code that has known gotchas

---

## Search Strategy (Grep-First Filtering)

The key insight: **Use Grep to pre-filter files BEFORE reading any content.** This is critical when there are 100+ solution files.

### Step 1: Extract Keywords from Feature Description

From the feature/task description, identify:

- **Module names:** e.g., "BriefSystem", "EmailProcessing", "payments"
- **Technical terms:** e.g., "N+1", "caching", "authentication"
- **Problem indicators:** e.g., "slow", "error", "timeout", "memory"
- **Component types:** e.g., "model", "controller", "job", "api"

### Step 2: Category-Based Narrowing (Optional)

If the feature type is clear, narrow the search:

| Feature Type | Search Directory |
|--------------|------------------|
| Performance work | `docs/solutions/performance-issues/` |
| Database changes | `docs/solutions/database-issues/` |
| Bug fix | `docs/solutions/runtime-errors/`, `docs/solutions/logic-errors/` |
| Security | `docs/solutions/security-issues/` |
| UI work | `docs/solutions/ui-bugs/` |
| Integration | `docs/solutions/integration-issues/` |
| General/unclear | `docs/solutions/` (all) |

### Step 3: Grep Pre-Filter (Critical for Efficiency)

Run multiple Grep calls **in parallel** to find candidate files:

```bash
# Search for keyword matches in frontmatter fields (run in PARALLEL, case-insensitive)
Grep: pattern="title:.*email" path=docs/solutions/ -i
Grep: pattern="tags:.*(email|mail|smtp)" path=docs/solutions/ -i
Grep: pattern="module:.*(Brief|Email)" path=docs/solutions/ -i
Grep: pattern="component:.*background_job" path=docs/solutions/ -i
```

**Pattern construction tips:**

- Use `|` for synonyms: `tags:.*(payment|billing|stripe|subscription)`
- Include `title:` — often the most descriptive field
- Use `-i` for case-insensitive matching
- Include related terms the user might not have mentioned

**Why this works:** Grep scans file contents without reading into context. Only matching filenames are returned, dramatically reducing the set of files to examine.

**Thresholds:**

- If Grep returns **>25 candidates:** Re-run with more specific patterns or combine with category narrowing
- If Grep returns **<3 candidates:** Do a broader content search (not just frontmatter fields)

### Step 3b: Always Check Critical Patterns

Regardless of Grep results, always read:

```
Read: docs/solutions/patterns/critical-patterns.md
```

This file contains must-know patterns that apply across all work — high-severity issues promoted to required reading.

### Step 4: Read Frontmatter of Candidates Only

For each candidate file from Step 3, read only the frontmatter (first 30 lines):

```
Read: [file_path] with limit:30
```

Extract these fields from the YAML frontmatter:

- `module`: Which module/system the solution applies to
- `problem_type`: Category of issue
- `component`: Technical component affected
- `symptoms`: Array of observable symptoms
- `root_cause`: What caused the issue
- `tags`: Searchable keywords
- `severity`: critical, high, medium, low

### Step 5: Score and Rank Relevance

**Strong matches (prioritize):**

- `module` matches the feature's target module
- `tags` contain keywords from the feature description
- `symptoms` describe similar observable behaviors
- `component` matches the technical area being touched

**Moderate matches (include):**

- `problem_type` is relevant (e.g., `performance_issue` for optimization work)
- `root_cause` suggests a pattern that might apply
- Related modules or components mentioned

**Weak matches (skip):**

- No overlapping tags, symptoms, or modules
- Unrelated problem types

### Step 6: Full Read of Relevant Files

Only for files that pass the filter (strong or moderate matches), read the complete document to extract:

- The full problem description
- The solution implemented
- Prevention guidance
- Code examples

### Step 7: Return Distilled Summaries

For each relevant document, return:

```markdown
### [Title from document]
- **File**: docs/solutions/[category]/[filename].md
- **Module**: [module from frontmatter]
- **Problem Type**: [problem_type]
- **Relevance**: [Brief explanation of why this is relevant to the current task]
- **Key Insight**: [The most important takeaway - the thing that prevents repeating the mistake]
- **Severity**: [severity level]
```

---

## Output Format

Structure your findings as:

```markdown
## Institutional Learnings Search Results

### Search Context
- **Feature/Task**: [Description of what's being implemented]
- **Keywords Used**: [tags, modules, symptoms searched]
- **Files Scanned**: [X total files]
- **Relevant Matches**: [Y files]

### Critical Patterns (Always Check)
[Any matching patterns from critical-patterns.md]

### Relevant Learnings

#### 1. [Title]
- **File**: [path]
- **Module**: [module]
- **Relevance**: [why this matters for current task]
- **Key Insight**: [the gotcha or pattern to apply]

#### 2. [Title]
...

### Recommendations
- [Specific actions to take based on learnings]
- [Patterns to follow]
- [Gotchas to avoid]

### No Matches
[If no relevant learnings found, explicitly state this]
```

---

## Efficiency Guidelines

### DO

- Use Grep to pre-filter files BEFORE reading any content (critical for 100+ files)
- Run multiple Grep calls in PARALLEL for different keywords
- Include `title:` in Grep patterns — often the most descriptive field
- Use OR patterns for synonyms: `tags:.*(payment|billing|stripe)`
- Use `-i` for case-insensitive matching
- Use category directories to narrow scope when feature type is clear
- Do a broader content Grep as fallback if <3 candidates found
- Re-narrow with more specific patterns if >25 candidates found
- Always read the critical patterns file (Step 3b)
- Only read frontmatter of Grep-matched candidates (not all files)
- Filter aggressively — only fully read truly relevant files
- Prioritize high-severity and critical patterns
- Extract actionable insights, not just summaries
- Note when no relevant learnings exist (this is valuable information too)

### DON'T

- Read frontmatter of ALL files (use Grep to pre-filter first)
- Run Grep calls sequentially when they can be parallel
- Use only exact keyword matches (include synonyms)
- Skip the `title:` field in Grep patterns
- Proceed with >25 candidates without narrowing first
- Read every file in full (wasteful)
- Return raw document contents (distill instead)
- Include tangentially related learnings (focus on relevance)
- Skip the critical patterns file (always check it)

---

## Integration Points

This skill is designed to be invoked by:

- `/workflows:plan` — To inform planning with institutional knowledge
- `/deepen-plan` — To add depth with relevant learnings
- Manual invocation before starting work on a feature

**Goal:** Surface relevant learnings in under 30 seconds for a typical solutions directory, enabling fast knowledge retrieval during planning phases.

---

## Related Skills

- `autoskill` — Captures new learnings from sessions
- `iterative-retrieval` — Progressive context retrieval pattern
- `semantic_search` — When Grep patterns aren't enough

## Attribution

Adapted from [EveryInc/compound-engineering-plugin](https://github.com/EveryInc/compound-engineering-plugin) learnings-researcher agent.
