---
name: fastapi
description: FastAPI development including endpoints, project structure, and async patterns. Use for API routes, CRUD operations, or new FastAPI projects.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: core-dev
  uros_mapping: UROS-4
  families: [code-generation, database]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# FastAPI Development

Endpoints, project structure, and async patterns.

## Project Structure

```
app/
├── api/v1/endpoints/    # Route handlers
├── core/                # Config, security, database
├── models/              # SQLAlchemy models
├── schemas/             # Pydantic schemas
├── services/            # Business logic
└── main.py              # App entry point
```

## Endpoint Pattern

```python
from fastapi import APIRouter, Depends, HTTPException, status
from sqlalchemy.ext.asyncio import AsyncSession

router = APIRouter(prefix="/items", tags=["items"])

@router.post("/", response_model=Item, status_code=status.HTTP_201_CREATED)
async def create_item(
    item_in: ItemCreate,
    db: AsyncSession = Depends(get_db)
) -> Item:
    return await item_service.create(db, item_in)

@router.get("/{item_id}", response_model=Item)
async def get_item(
    item_id: int,
    db: AsyncSession = Depends(get_db)
) -> Item:
    item = await item_service.get(db, item_id)
    if not item:
        raise HTTPException(status_code=404, detail="Item not found")
    return item
```

## Dependency Injection

```python
# Database session
async def get_db() -> AsyncGenerator[AsyncSession, None]:
    async with async_session() as session:
        yield session

# Current user
async def get_current_user(
    token: str = Depends(oauth2_scheme),
    db: AsyncSession = Depends(get_db)
) -> User:
    # Validate token, return user
```

## Error Handling

```python
@app.exception_handler(ValidationError)
async def validation_exception_handler(request, exc):
    return JSONResponse(
        status_code=422,
        content={"detail": exc.errors()}
    )
```

## Key Patterns

- Use `async def` for all endpoints
- Pydantic schemas for request/response validation
- Dependency injection for DB sessions, auth
- HTTPException for error responses
- Background tasks for async operations

## Related Skills

| Skill | Relationship |
|-------|--------------|
| pydantic-models | Request/response schemas |
| sqlalchemy-orm | Database models for endpoints |
| postgresql | Database backend |
| async-patterns | Async endpoint patterns |
| security-scan | Security validation for APIs |

**Family:** code-generation (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: SECURITY_FIRST, NO_HARDCODED_SECRETS

## Example Session

```
User: Add an endpoint GET /api/items that returns a list from the database

Claude: [Uses fastapi skill] Defines router with get_items dependency, async def, type hints, uses injected repo/session; no raw SQL, no secrets in code.
```
