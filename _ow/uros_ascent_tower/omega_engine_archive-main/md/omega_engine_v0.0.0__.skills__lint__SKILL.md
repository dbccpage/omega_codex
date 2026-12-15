---
name: lint
description: Code linting and formatting for Python, JavaScript, TypeScript, and Markdown. Use for code quality, style enforcement, and pre-commit checks.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: code-quality
  uros_mapping: UROS-9
  families: [code-quality]
  status: Goo
  invariance_level: Tier 8
  codex_ref: tiers/t08_meta_architectural
```

# Linting & Formatting

Unified linting for all code in the project.

## Quick Commands

```bash
# Python
ruff check backend/ tests/           # Check
ruff check --fix backend/ tests/     # Auto-fix
ruff format backend/ tests/          # Format

# JavaScript/TypeScript
npm run lint                         # Full lint (Biome + oxlint + tsgo)
npx eslint frontend/src/             # ESLint only

# Markdown
npx markdownlint "**/*.md"           # Check all markdown
npx markdownlint --fix "**/*.md"     # Auto-fix
```

## Python (Ruff)

| Rule | Description |
|------|-------------|
| E501 | Line too long (>120) |
| F401 | Unused import |
| F841 | Unused variable |
| I001 | Import sorting |

```bash
ruff check --select=E,W,F    # Errors, warnings, pyflakes only
ruff check --ignore=E501     # Skip line length
```

## JavaScript/TypeScript

`npm run lint` runs in sequence:

1. **Biome** - Formatter + linter (auto-fixes)
2. **oxlint** - Fast linter (auto-fixes)
3. **tsgo** - TypeScript type checking (manual fixes)
4. **secretlint** - Detects secrets

Config files: `biome.json`, `.oxlintrc.json`, `.secretlintrc.json`

## ESLint v9 Flat Config

ESLint v9+ requires flat config (`eslint.config.js`), not legacy `.eslintrc.*`:

```javascript
// eslint.config.js
import js from '@eslint/js';
import globals from 'globals';
import reactHooks from 'eslint-plugin-react-hooks';
import reactRefresh from 'eslint-plugin-react-refresh';
import tseslint from 'typescript-eslint';

export default tseslint.config(
  { ignores: ['dist', 'node_modules'] },
  {
    extends: [js.configs.recommended, ...tseslint.configs.recommended],
    files: ['**/*.{ts,tsx}'],
    languageOptions: {
      ecmaVersion: 2020,
      globals: globals.browser,
    },
    plugins: {
      'react-hooks': reactHooks,
      'react-refresh': reactRefresh,
    },
    rules: {
      ...reactHooks.configs.recommended.rules,
      'react-refresh/only-export-components': ['warn', { allowConstantExport: true }],
    },
  },
);
```

**Required devDependencies:** `@eslint/js`, `globals`, `typescript-eslint`

**Source:** Sprint 087 - Copilot PR feedback on missing ESLint config

## Markdown

Common rules:

- MD001: Heading levels increment by 1
- MD013: Line length (disable for prose)
- MD033: No inline HTML
- MD041: First line should be heading

Config: `.markdownlint.json`

## Pre-commit Checklist

- [ ] `ruff check --fix && ruff format`
- [ ] `npm run lint`
- [ ] `npx markdownlint "**/*.md" --fix`
- [ ] No secrets in code (secretlint)

## Example Session

```
User: /lint

Claude: Running lint checks on the codebase.

**Python (ruff):**
[Runs: ruff check backend/ tests/]

Found 3 issues:
- backend/api/sessions.py:45: F401 unused import 'json'
- backend/api/sessions.py:89: E501 line too long (145 > 120)
- tests/test_api.py:12: F841 unused variable 'result'

Auto-fixing...
[Runs: ruff check --fix backend/ tests/]

Fixed 2 issues (F401, F841). E501 requires manual fix.

[Runs: ruff format backend/ tests/]
Formatted 5 files.

**JavaScript/TypeScript:**
[Runs: npm run lint]

Biome: No issues
oxlint: No issues
tsgo: No type errors

**Summary:**
- Python: 2 auto-fixed, 1 manual fix needed (line length)
- JS/TS: Clean

Manual fix needed at backend/api/sessions.py:89
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| code-review | Often run together; lint first, then review |
| run-tests | Pre-commit: lint before testing |
| security-scan | Both are pre-merge quality gates |
| commit | Lint must pass before committing |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED
