---
name: refactor
description: Refactors code for maintainability without changing behavior. Use when improving code structure, reducing duplication, or when asked to refactor. Triggers on "refactor", "clean up", "improve this code", "reduce duplication".
---

# Refactoring

Improve code structure while preserving behavior.

## Before Refactoring

1. Ensure tests exist and pass
2. Understand current behavior
3. Identify specific improvement goal

## Before Deleting Files/Directories

**MANDATORY checklist before any file/directory deletion:**

1. **Search for ALL imports** of the file/directory:
   ```bash
   # Check alias imports
   grep -rn "from.*@/config" src/

   # Check relative imports (often missed!)
   grep -rn "from.*\.\./config" src/
   grep -rn "from.*'\./config" src/
   ```

2. **Check for dynamic imports** that won't show in static search:
   ```bash
   grep -rn "import(" src/  # Dynamic imports
   grep -rn "require(" src/  # CommonJS requires
   ```

3. **Verify bundler can resolve** remaining imports after deletion:
   - Run `npm run build` or `npm run dev`
   - Check for "Failed to load url" or "Module not found" errors

4. **Test app loads after deletion**:
   - Start dev server
   - Navigate to all major routes
   - Check browser console for errors

**Source:** Sprint 058 - config directory deletion broke app due to missed relative imports (`../config/routes`)

## Common Refactoring Patterns

### Extract Method
```python
# Before
def process():
    # 50 lines doing validation
    # 50 lines doing transformation
    # 50 lines doing persistence

# After
def process():
    validate()
    transform()
    persist()
```

### Remove Duplication
```python
# Before: Same logic in 3 places
# After: Single function called from 3 places
```

### Simplify Conditionals
```python
# Before
if x and y and z and (a or b):

# After
def is_valid_state():
    return x and y and z and (a or b)

if is_valid_state():
```

### Rename for Clarity
```python
# Before
def proc(d):

# After
def process_user_data(user_dict):
```

## Refactoring Checklist

- [ ] Tests still pass
- [ ] Behavior unchanged
- [ ] Code is more readable
- [ ] Duplication reduced
- [ ] Single responsibility maintained
- [ ] No new dependencies introduced

## Related Skills

| Skill | Relationship |
|-------|--------------|
| code-review | Reviews may request refactoring |
| run-tests | Tests validate behavior unchanged |
| lint | Lint checks code quality after refactor |
| debug | Debugging may reveal need for refactor |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, NO_DELETE, MAINTAIN_TESTS
