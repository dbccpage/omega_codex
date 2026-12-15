---
name: frontend-code-review
description: Reviews React/TypeScript frontend code for quality, accessibility, and patterns. Use when reviewing frontend PRs or checking React component changes.
---

# Frontend Code Review

Specialized review checklist for React/TypeScript frontend code.

## 1. Understand Context

- What component or feature is being changed?
- Is this a new component, modification, or refactor?
- What user interactions does it handle?

## 2. React-Specific Checks

### Hooks Rules

- [ ] Hooks called at top level (not in conditionals/loops)
- [ ] Hooks only called from React functions
- [ ] `useEffect` dependencies are complete and correct
- [ ] No missing cleanup in `useEffect` (subscriptions, timers)
- [ ] `useMemo`/`useCallback` used appropriately (not premature optimization)

### Component Design

- [ ] Component has single responsibility
- [ ] Props interface is well-typed (no `any`)
- [ ] Default props handled correctly
- [ ] No prop drilling (use context or composition)
- [ ] Controlled vs uncontrolled pattern is consistent

### State Management

- [ ] State is lifted to appropriate level
- [ ] No redundant state (derived values computed, not stored)
- [ ] Server state uses React Query/SWR (not local state)
- [ ] Form state uses React Hook Form (complex forms)

## 3. TypeScript Checks

- [ ] No `any` types (use `unknown` or proper types)
- [ ] Interfaces defined for props and state
- [ ] Event handlers properly typed
- [ ] Generic components use proper constraints
- [ ] No unnecessary type assertions (`as`)

## 4. Accessibility (a11y)

- [ ] Interactive elements are keyboard accessible
- [ ] ARIA labels on icons and non-text buttons
- [ ] Color contrast meets WCAG AA (4.5:1 text, 3:1 large)
- [ ] Focus states visible and logical
- [ ] Form inputs have associated labels
- [ ] Error messages announced to screen readers

## 5. Performance

- [ ] Large lists use virtualization
- [ ] Images have width/height (no layout shift)
- [ ] No unnecessary re-renders (check with React DevTools)
- [ ] Expensive computations memoized
- [ ] Bundle impact considered (lazy loading for large deps)

## 6. Testing

- [ ] Component has test file (`ComponentName.test.tsx`)
- [ ] Renders without crashing
- [ ] User interactions tested (clicks, inputs)
- [ ] Loading and error states tested
- [ ] Accessibility tested (`@testing-library/jest-dom`)

## 7. Code Quality

- [ ] No console.log in production code
- [ ] No commented-out code
- [ ] CSS follows project conventions (Tailwind/CSS modules)
- [ ] File structure follows project patterns
- [ ] No inline styles (unless dynamic)

## Red Flags (Must Fix)

```typescript
// FORBIDDEN patterns

// 1. Missing hook dependencies
useEffect(() => {
  fetchData(userId)  // userId missing from deps
}, [])

// 2. Direct DOM manipulation
document.getElementById('x').click()  // Use refs

// 3. Any types
const handleClick = (e: any) => {}  // Type the event

// 4. Inline object/function props (causes re-renders)
<Child style={{ color: 'red' }} />  // Memoize or extract

// 5. Index as key for dynamic lists
items.map((item, i) => <Item key={i} />)  // Use unique ID
```

## Feedback Format

- **Critical**: Accessibility violations, hooks rule violations, security issues
- **Important**: Performance problems, missing tests, type safety issues
- **Suggestion**: Style improvements, refactoring opportunities

## Example Review

```
Reviewing PR #87: Add ProfileCard component

**Context:**
- Files: frontend/src/components/ProfileCard.tsx, ProfileCard.test.tsx
- Purpose: Display user profile with avatar and stats
- Type: New component

**Findings:**

### Critical
1. **Missing keyboard accessibility** at ProfileCard.tsx:45
   - Clickable div without keyboard handler
   - Fix: Add `onKeyDown` or use `<button>`

### Important
2. **useEffect missing dependency** at ProfileCard.tsx:23
   - `userId` not in dependency array
   - Fix: Add `userId` to deps or use callback

3. **No loading state test** in ProfileCard.test.tsx
   - Loading spinner not tested
   - Fix: Add test for loading={true} case

### Suggestions
4. Extract avatar size to design token
5. Consider `useMemo` for computed stats

**Summary:** 1 critical, 2 important, 2 suggestions
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| code-review | General code review patterns |
| react | React development patterns |
| frontend-testing | Vitest + RTL testing |
| frontend-design | UI/UX patterns |
| tailwind-design-system | CSS/styling patterns |

**Families:** code-quality, frontend (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, PRESERVE_VARIATION
