---
name: sqlalchemy-orm
description: Create SQLAlchemy 2.0 ORM models with Mapped[], relationships, and async repository patterns. Use when defining database models, adding relationships, or creating data access layers.
---

# SQLAlchemy ORM Generator

Generate production-ready SQLAlchemy 2.0 ORM models with modern type annotations, relationships, and async repository patterns.

## When to Use This Skill

Trigger phrases:
- "Create ORM model"
- "Add relationship"
- "Define SQLAlchemy model"
- "Create database model"
- "Add SQLAlchemy table"

## Core Patterns

### Pattern 1: Basic Model with Mapped[]

```python
from datetime import datetime
from typing import Optional
from sqlalchemy import String, Text, Boolean, DateTime, func
from sqlalchemy.orm import DeclarativeBase, Mapped, mapped_column


class Base(DeclarativeBase):
    """Base class for all models."""
    pass


class User(Base):
    """User account model."""

    __tablename__ = "users"
    __table_args__ = {"schema": "app"}  # Optional schema

    # Primary key
    id: Mapped[int] = mapped_column(primary_key=True)

    # Required fields
    email: Mapped[str] = mapped_column(String(255), unique=True, index=True)
    hashed_password: Mapped[str] = mapped_column(String(255))
    name: Mapped[str] = mapped_column(String(100))

    # Optional fields
    bio: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    avatar_url: Mapped[Optional[str]] = mapped_column(String(500), nullable=True)

    # Boolean with default
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)
    is_superuser: Mapped[bool] = mapped_column(Boolean, default=False)

    # Timestamps with server defaults
    created_at: Mapped[datetime] = mapped_column(
        DateTime(timezone=True),
        server_default=func.now()
    )
    updated_at: Mapped[Optional[datetime]] = mapped_column(
        DateTime(timezone=True),
        onupdate=func.now(),
        nullable=True
    )

    def __repr__(self) -> str:
        return f"<User(id={self.id}, email={self.email})>"
```

### Pattern 2: Relationships

```python
from typing import List, Optional
from sqlalchemy import ForeignKey, String, Integer
from sqlalchemy.orm import Mapped, mapped_column, relationship


class Author(Base):
    """Author with one-to-many relationship."""

    __tablename__ = "authors"

    id: Mapped[int] = mapped_column(primary_key=True)
    name: Mapped[str] = mapped_column(String(100))

    # One-to-many: Author has many books
    books: Mapped[List["Book"]] = relationship(
        "Book",
        back_populates="author",
        cascade="all, delete-orphan"
    )


class Book(Base):
    """Book with many-to-one relationship."""

    __tablename__ = "books"

    id: Mapped[int] = mapped_column(primary_key=True)
    title: Mapped[str] = mapped_column(String(200))
    isbn: Mapped[str] = mapped_column(String(13), unique=True)

    # Foreign key
    author_id: Mapped[int] = mapped_column(ForeignKey("authors.id"))

    # Many-to-one: Book belongs to Author
    author: Mapped["Author"] = relationship("Author", back_populates="books")

    # Many-to-many: Book has many tags
    tags: Mapped[List["Tag"]] = relationship(
        "Tag",
        secondary="book_tags",
        back_populates="books"
    )


class Tag(Base):
    """Tag with many-to-many relationship."""

    __tablename__ = "tags"

    id: Mapped[int] = mapped_column(primary_key=True)
    name: Mapped[str] = mapped_column(String(50), unique=True)

    # Many-to-many back reference
    books: Mapped[List["Book"]] = relationship(
        "Book",
        secondary="book_tags",
        back_populates="tags"
    )


# Association table for many-to-many
from sqlalchemy import Table, Column

book_tags = Table(
    "book_tags",
    Base.metadata,
    Column("book_id", ForeignKey("books.id"), primary_key=True),
    Column("tag_id", ForeignKey("tags.id"), primary_key=True),
)
```

### Pattern 3: Mixins for Common Fields

```python
from datetime import datetime
from typing import Optional
from sqlalchemy import DateTime, func
from sqlalchemy.orm import Mapped, mapped_column, declared_attr


class TimestampMixin:
    """Mixin for created_at and updated_at timestamps."""

    created_at: Mapped[datetime] = mapped_column(
        DateTime(timezone=True),
        server_default=func.now()
    )
    updated_at: Mapped[Optional[datetime]] = mapped_column(
        DateTime(timezone=True),
        onupdate=func.now(),
        nullable=True
    )


class SoftDeleteMixin:
    """Mixin for soft delete functionality."""

    deleted_at: Mapped[Optional[datetime]] = mapped_column(
        DateTime(timezone=True),
        nullable=True
    )

    @property
    def is_deleted(self) -> bool:
        return self.deleted_at is not None


class TableNameMixin:
    """Mixin for automatic table naming."""

    @declared_attr.directive
    def __tablename__(cls) -> str:
        # Convert CamelCase to snake_case
        import re
        name = re.sub(r"(?<!^)(?=[A-Z])", "_", cls.__name__).lower()
        return f"{name}s"


class Post(Base, TimestampMixin, SoftDeleteMixin, TableNameMixin):
    """Post model using mixins."""

    id: Mapped[int] = mapped_column(primary_key=True)
    title: Mapped[str] = mapped_column(String(200))
    content: Mapped[str] = mapped_column(Text)
    # Inherits: created_at, updated_at, deleted_at
    # Table name: posts
```

### Pattern 4: Async Repository

```python
from typing import Generic, TypeVar, Type, Optional, List, Sequence
from sqlalchemy import select, delete, update
from sqlalchemy.ext.asyncio import AsyncSession

ModelType = TypeVar("ModelType", bound=Base)


class AsyncRepository(Generic[ModelType]):
    """Generic async repository for CRUD operations."""

    def __init__(self, model: Type[ModelType]):
        self.model = model

    async def get(self, db: AsyncSession, id: int) -> Optional[ModelType]:
        """Get by primary key."""
        result = await db.execute(
            select(self.model).where(self.model.id == id)
        )
        return result.scalars().first()

    async def get_multi(
        self,
        db: AsyncSession,
        *,
        skip: int = 0,
        limit: int = 100
    ) -> Sequence[ModelType]:
        """Get multiple records with pagination."""
        result = await db.execute(
            select(self.model)
            .offset(skip)
            .limit(limit)
            .order_by(self.model.id)
        )
        return result.scalars().all()

    async def create(self, db: AsyncSession, **kwargs) -> ModelType:
        """Create new record."""
        db_obj = self.model(**kwargs)
        db.add(db_obj)
        await db.flush()
        await db.refresh(db_obj)
        return db_obj

    async def update(
        self,
        db: AsyncSession,
        db_obj: ModelType,
        **kwargs
    ) -> ModelType:
        """Update existing record."""
        for field, value in kwargs.items():
            if hasattr(db_obj, field):
                setattr(db_obj, field, value)
        await db.flush()
        await db.refresh(db_obj)
        return db_obj

    async def delete(self, db: AsyncSession, id: int) -> bool:
        """Delete by primary key."""
        result = await db.execute(
            delete(self.model).where(self.model.id == id)
        )
        return result.rowcount > 0

    async def exists(self, db: AsyncSession, id: int) -> bool:
        """Check if record exists."""
        result = await db.execute(
            select(self.model.id).where(self.model.id == id)
        )
        return result.scalar() is not None


# Specific repository with custom methods
class UserRepository(AsyncRepository[User]):
    """User-specific repository."""

    def __init__(self):
        super().__init__(User)

    async def get_by_email(
        self,
        db: AsyncSession,
        email: str
    ) -> Optional[User]:
        """Get user by email."""
        result = await db.execute(
            select(User).where(User.email == email)
        )
        return result.scalars().first()

    async def get_active_users(
        self,
        db: AsyncSession,
        limit: int = 100
    ) -> Sequence[User]:
        """Get active users."""
        result = await db.execute(
            select(User)
            .where(User.is_active == True)
            .limit(limit)
        )
        return result.scalars().all()


user_repository = UserRepository()
```

### Pattern 5: Complex Queries

```python
from sqlalchemy import select, and_, or_, func, case
from sqlalchemy.orm import selectinload, joinedload


async def get_users_with_posts(db: AsyncSession) -> Sequence[User]:
    """Eager load users with their posts."""
    result = await db.execute(
        select(User)
        .options(selectinload(User.posts))
        .where(User.is_active == True)
    )
    return result.scalars().all()


async def get_post_with_author(db: AsyncSession, post_id: int) -> Optional[Post]:
    """Eager load post with author."""
    result = await db.execute(
        select(Post)
        .options(joinedload(Post.author))
        .where(Post.id == post_id)
    )
    return result.scalars().first()


async def search_posts(
    db: AsyncSession,
    query: str,
    author_id: Optional[int] = None
) -> Sequence[Post]:
    """Search posts with filters."""
    stmt = select(Post).where(
        or_(
            Post.title.ilike(f"%{query}%"),
            Post.content.ilike(f"%{query}%")
        )
    )

    if author_id:
        stmt = stmt.where(Post.author_id == author_id)

    result = await db.execute(stmt.order_by(Post.created_at.desc()))
    return result.scalars().all()


async def get_post_stats(db: AsyncSession) -> dict:
    """Get aggregated post statistics."""
    result = await db.execute(
        select(
            func.count(Post.id).label("total"),
            func.count(case((Post.deleted_at.is_(None), 1))).label("active"),
            func.count(case((Post.deleted_at.isnot(None), 1))).label("deleted"),
        )
    )
    row = result.first()
    return {
        "total": row.total,
        "active": row.active,
        "deleted": row.deleted
    }
```

### Pattern 6: Indexes and Constraints

```python
from sqlalchemy import Index, UniqueConstraint, CheckConstraint


class Order(Base):
    """Order model with indexes and constraints."""

    __tablename__ = "orders"
    __table_args__ = (
        # Composite index
        Index("ix_orders_user_status", "user_id", "status"),

        # Unique constraint on multiple columns
        UniqueConstraint("user_id", "order_number", name="uq_user_order"),

        # Check constraint
        CheckConstraint("total >= 0", name="ck_positive_total"),

        # Schema
        {"schema": "sales"}
    )

    id: Mapped[int] = mapped_column(primary_key=True)
    user_id: Mapped[int] = mapped_column(ForeignKey("users.id"), index=True)
    order_number: Mapped[str] = mapped_column(String(20))
    status: Mapped[str] = mapped_column(String(20), index=True)
    total: Mapped[Decimal] = mapped_column(Numeric(10, 2))
```

## Database Session Management

```python
from contextlib import asynccontextmanager
from sqlalchemy.ext.asyncio import create_async_engine, AsyncSession, async_sessionmaker

DATABASE_URL = "postgresql+asyncpg://user:pass@localhost/db"

engine = create_async_engine(DATABASE_URL, echo=True)
async_session_maker = async_sessionmaker(engine, expire_on_commit=False)


async def get_db() -> AsyncSession:
    """Dependency for FastAPI."""
    async with async_session_maker() as session:
        try:
            yield session
            await session.commit()
        except Exception:
            await session.rollback()
            raise


@asynccontextmanager
async def get_session():
    """Context manager for scripts."""
    async with async_session_maker() as session:
        try:
            yield session
            await session.commit()
        except Exception:
            await session.rollback()
            raise
```

## Best Practices

1. **Use Mapped[]**: Always use `Mapped[T]` for type hints in SQLAlchemy 2.0
2. **mapped_column()**: Use instead of `Column()` for better type inference
3. **Async sessions**: Use `AsyncSession` with `async_sessionmaker`
4. **Eager loading**: Use `selectinload`/`joinedload` to prevent N+1 queries
5. **Indexes**: Add indexes for frequently queried columns
6. **Constraints**: Use database-level constraints for data integrity
7. **Schema prefix**: Use `__table_args__` for schema organization

## Related Skills

| Skill | Relationship |
|-------|--------------|
| postgresql | Database backend for ORM |
| alembic-migration | Migrations for model changes |
| pydantic-models | DTOs for API serialization |
| fastapi | Async endpoints using ORM |
| async-patterns | Async session patterns |

**Family:** database, code-generation (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- Schema changes require migration (never modify DB directly)
- Use explicit relationship loading to prevent N+1
- Type hints required on all model attributes
