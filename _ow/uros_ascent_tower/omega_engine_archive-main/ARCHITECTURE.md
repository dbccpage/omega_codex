--- yaml
title: architecture
file_name: ARCHITECTURE.md
file_location: ~/anomalon/anomalon_kernel/.skills/_shared/ARCHITECTURE.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Faculty Skills Architecture

## How Claude Code Actually Works

Based on official Claude Code documentation:

1. **Flat namespace**: All `.md` files are independent skills
2. **No imports field**: There is no `imports:` YAML frontmatter
3. **Progressive disclosure**: Claude reads markdown links when needed
4. **Subagent skills field**: Subagents can list skills to load at startup

## Hierarchy Simulation Strategies

### Strategy 1: Progressive Disclosure (Current)

Use markdown links in SKILL.md to reference specialty files:

```
faculty/
├── SKILL.md           # Core with links to specialties
└── specialties/
    ├── theory.md      # Loaded when Claude follows link
    └── systems.md
```

SKILL.md links to `[specialties/theory.md](specialties/theory.md)` and Claude reads on-demand.

**Pros**: Works today, simple
**Cons**: No explicit loading, Claude may not follow links

### Strategy 2: Subagent Composition

Create subagents that compose multiple skills:

```yaml
# .claude/agents/cs_expert.md
---
name: cs-expert
description: Computer science expert with full specialty access
skills: cs-theory, cs-systems, cs-ml, cs-security
---
```

Each specialty is a standalone skill that the subagent loads.

**Pros**: Explicit skill composition, clean separation
**Cons**: Requires subagent invocation, not automatic

### Strategy 3: Meta-Skill Router

Create a meta-skill that tells Claude which other skills to invoke:

```markdown
# CS Faculty Meta

When handling CS questions:
- For complexity/automata → invoke `cs-theory` skill
- For OS/compilers → invoke `cs-systems` skill
- For ML/neural nets → invoke `cs-ml` skill
```

**Pros**: Dynamic routing, single entry point
**Cons**: Relies on Claude following instructions to invoke skills

## Recommended Architecture

### File Structure

```
skills/
├── _shared/                    # Shared components (not skills themselves)
│   ├── output_formats.md       # Reusable templates
│   └── academic_standards.md   # Cross-faculty standards
│
├── cs/                         # CS faculty namespace
│   ├── core.md                 # Main entry point (SKILL.md renamed)
│   ├── meta.md                 # Router/dispatcher skill
│   └── specialties/
│       ├── theory.md           # Each is a standalone skill
│       ├── systems.md
│       └── ml.md
│
└── mathematics/
    ├── core.md
    └── specialties/
        └── ...
```

### Core Skill Pattern

```markdown
---
name: cs-core
description: Computer Science faculty. Use for algorithms, systems, ML, security, databases, networking.
---

# CS Faculty

## Quick Reference
For specialized analysis, Claude may invoke these skills:
- `cs-theory` - Complexity, automata, computability
- `cs-systems` - OS, compilers, architecture
- `cs-ml` - Machine learning, neural networks

## Core Competencies
[Essential content here - under 500 lines]

## Extended Reference
- [Theory Methods](specialties/theory.md)
- [Systems Methods](specialties/systems.md)
```

### Specialty Skill Pattern

Each specialty is a **full skill** with its own frontmatter:

```markdown
---
name: cs-theory
description: Computation theory, complexity, automata. Use for P vs NP, Turing machines, formal proofs.
---

# CS Theory Specialty

[Detailed methods - loaded independently]
```

### Meta-Skill Pattern

```markdown
---
name: cs-meta
description: Routes CS questions to appropriate specialty. Use when unsure which CS area applies.
user-invocable: false
---

# CS Router

Analyze the question and determine specialty:

| Keywords | Invoke Skill |
|----------|--------------|
| complexity, NP, automata, Turing | cs-theory |
| kernel, compiler, memory, CPU | cs-systems |
| neural, training, gradient, loss | cs-ml |
```

## Key Differences from Current Approach

1. **Specialties become standalone skills** with their own frontmatter
2. **Core skill is minimal** - just overview and links
3. **Meta skill provides routing** without bloating core
4. **Naming convention** enables discovery: `cs-*`, `math-*`
5. **Shared files are NOT skills** - they're reference material only

## Migration Path

1. Add frontmatter to all specialty files
2. Rename SKILL.md to core.md (or keep SKILL.md for root)
3. Create meta.md router skills
4. Update descriptions to enable Claude's matching
5. Test that Claude invokes specialties correctly

## Database Schema Implications

The `agents.skills` table should track:

- `name` - Unique skill identifier (e.g., `cs-theory`)
- `path` - File path relative to skills root
- `description` - For searchability
- `parent_skill` - Optional parent reference (e.g., `cs-core`)
- `specialties` - JSONB array of child skill names
- `shared_refs` - Files this skill references (not skills)
