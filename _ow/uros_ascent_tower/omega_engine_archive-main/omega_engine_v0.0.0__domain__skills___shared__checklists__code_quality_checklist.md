--- yaml
title: code_quality_checklist
file_name: code_quality_checklist.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/checklists/code_quality_checklist.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Code Quality Checklist

Shared code quality checklist for reviews, linting, and pre-commit checks.

## Code Review Checklist

### Quality

- [ ] Code follows project patterns and conventions
- [ ] No duplicate code that should be abstracted
- [ ] Functions are focused and not too long
- [ ] Variable names are clear and descriptive
- [ ] Comments explain "why", not "what"

### Error Handling

- [ ] Domain-specific exceptions used (not generic `Exception`)
- [ ] Exceptions include context (available options, current state)
- [ ] Pattern: `raise DomainError(f"X not found. Available: {options}")`
- [ ] Logging added for fallback/error scenarios

### Correctness

- [ ] Logic handles edge cases
- [ ] Error handling is appropriate
- [ ] No obvious bugs or typos
- [ ] Tests cover new functionality

## Pre-commit Checklist

### Python

- [ ] `ruff check --fix && ruff format`
- [ ] `mypy` passes (type checking)
- [ ] Tests pass (`pytest`)
- [ ] No secrets in code

### JavaScript/TypeScript

- [ ] `npm run lint`
- [ ] TypeScript compiles (`npx tsc --noEmit`)
- [ ] Tests pass
- [ ] No secrets in code

### General

- [ ] Markdown linted (`npx markdownlint "**/*.md"`)
- [ ] No large files added accidentally
- [ ] No sensitive data in commits

## Feedback Categories

When providing code review feedback:

| Category | Description | Action |
|----------|-------------|--------|
| **Critical** | Must fix before merge | Blocks PR |
| **Important** | Should fix, may block | Review required |
| **Suggestion** | Nice to have | Won't block |
| **Nitpick** | Style preference | Optional |

## References

- [Project Conventions](../../CLAUDE.md)
- [Security Checklist](./security_checklist.md)
