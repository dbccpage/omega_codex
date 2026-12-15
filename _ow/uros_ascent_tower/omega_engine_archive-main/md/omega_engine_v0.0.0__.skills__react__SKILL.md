---
name: react
description: React development including hooks, state management, and modernization patterns. Use for React components, state management decisions, or upgrading React codebases.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: core-dev
  uros_mapping: UROS-4
  families: [code-generation, frontend]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# React Development

Modern React patterns, state management, and upgrade paths.

## State Management Decision Tree

```
Small app, simple state     → Zustand or useState
Large app, complex state    → Redux Toolkit
Heavy server interaction    → React Query + light client state
Atomic/granular updates     → Jotai
```

| State Type | Solution |
|------------|----------|
| Local/UI | `useState`, `useReducer` |
| Global | Redux Toolkit, Zustand, Jotai |
| Server | React Query, SWR, RTK Query |
| URL | React Router |
| Forms | React Hook Form |

## Quick Patterns

### Zustand Store
```typescript
import { create } from 'zustand'

interface AppState {
  count: number
  increment: () => void
}

const useStore = create<AppState>((set) => ({
  count: 0,
  increment: () => set((state) => ({ count: state.count + 1 }))
}))
```

### React Query
```typescript
const { data, isLoading, error } = useQuery({
  queryKey: ['users', userId],
  queryFn: () => fetchUser(userId)
})
```

### Custom Hook Pattern
```typescript
function useUser(userId: string) {
  const [user, setUser] = useState<User | null>(null)
  const [loading, setLoading] = useState(true)

  useEffect(() => {
    fetchUser(userId).then(setUser).finally(() => setLoading(false))
  }, [userId])

  return { user, loading }
}
```

## React 18 Features

- **Automatic batching**: Multiple setState calls batched
- **Concurrent rendering**: `useTransition`, `useDeferredValue`
- **Suspense**: Data fetching with fallbacks
- **New root API**: `createRoot()` instead of `ReactDOM.render()`

## Class → Hooks Migration

| Class | Hook |
|-------|------|
| `this.state` | `useState()` |
| `componentDidMount` | `useEffect(() => {}, [])` |
| `componentDidUpdate` | `useEffect(() => {}, [deps])` |
| `componentWillUnmount` | `useEffect(() => { return cleanup }, [])` |

## Anomalon Frontend Stack

- React + Vite + TailwindCSS
- TanStack Query for data fetching
- See `frontend-design` skill for UI patterns

## Vite Proxy Configuration

For React + FastAPI development, use Vite proxy to avoid CORS issues:

```typescript
// vite.config.ts
server: {
  proxy: {
    '/api': {
      target: 'http://127.0.0.1:8000',
      changeOrigin: true,
      secure: false,
    },
  },
},
```

Set `API_BASE_URL` to empty string in config.ts for relative URLs.
This avoids IPv4/IPv6 mismatches and CORS configuration complexity.

**Source:** Sprint 058 - Playwright tests failing due to CORS/IPv4/IPv6 issues

## Testing Requirements

When modifying React components or pages:
1. Create or update E2E tests for new UI functionality
2. Run existing tests before committing to catch regressions
3. If tests can't run (dependencies missing), document which tests need to run

**Source:** Sprint 058 session - tier filter and sorting added without test verification

## Related Skills

| Skill | Relationship |
|-------|--------------|
| frontend-design | UI patterns and component design |
| tailwind-design-system | Styling with Tailwind |
| lint | ESLint for React code quality |
| run-tests | Vitest for React component tests |

**Families:** code-generation, frontend (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- Use functional components with hooks (no class components)
- Type all props with TypeScript interfaces
- Test all user-facing components
