---
name: pydantic-models
description: Create Pydantic v2 models with proper validation, serialization, and field constraints. Use when defining request/response schemas, DTOs, or data validation models.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: core-dev
  uros_mapping: UROS-4
  families: [code-generation]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# Pydantic Models Generator

Generate production-ready Pydantic v2 models with proper validation, field constraints, custom validators, and serialization patterns.

## When to Activate

Trigger phrases:
- "Create Pydantic models"
- "Add validation"
- "Create schema for"
- "Define request/response model"
- "Add Pydantic schema"

## Core Patterns

### Pattern 1: Base/Create/Update/Response Models

```python
from datetime import datetime
from typing import Optional
from pydantic import BaseModel, ConfigDict, Field, EmailStr


class UserBase(BaseModel):
    """Base user schema with shared fields."""

    email: EmailStr = Field(..., description="User email address")
    name: str = Field(..., min_length=1, max_length=100, description="Full name")
    is_active: bool = Field(default=True, description="Account active status")


class UserCreate(UserBase):
    """Schema for creating a user."""

    password: str = Field(
        ...,
        min_length=8,
        max_length=100,
        description="User password (min 8 chars)"
    )


class UserUpdate(BaseModel):
    """Schema for updating a user (all fields optional)."""

    email: Optional[EmailStr] = Field(None, description="New email address")
    name: Optional[str] = Field(None, min_length=1, max_length=100)
    password: Optional[str] = Field(None, min_length=8, max_length=100)
    is_active: Optional[bool] = None


class User(UserBase):
    """Schema for user responses (from database)."""

    model_config = ConfigDict(from_attributes=True)

    id: int = Field(..., description="User ID")
    created_at: datetime = Field(..., description="Creation timestamp")
    updated_at: Optional[datetime] = Field(None, description="Last update timestamp")
```

### Pattern 2: Field Constraints

```python
from decimal import Decimal
from typing import Annotated
from pydantic import BaseModel, Field, field_validator
from pydantic.functional_validators import AfterValidator


# Custom type with validation
PositiveInt = Annotated[int, Field(gt=0)]
Percentage = Annotated[float, Field(ge=0, le=100)]
Price = Annotated[Decimal, Field(ge=0, decimal_places=2)]


class Product(BaseModel):
    """Product with constrained fields."""

    # String constraints
    name: str = Field(..., min_length=1, max_length=200)
    sku: str = Field(..., pattern=r"^[A-Z]{3}-\d{6}$")  # ABC-123456
    description: Optional[str] = Field(None, max_length=5000)

    # Numeric constraints
    price: Decimal = Field(..., ge=0, decimal_places=2)
    quantity: int = Field(..., ge=0)
    discount_percent: float = Field(default=0, ge=0, le=100)

    # List constraints
    tags: list[str] = Field(default_factory=list, max_length=10)

    # Enum-like constraints
    status: str = Field(..., pattern=r"^(active|inactive|discontinued)$")


class OrderItem(BaseModel):
    """Order item with quantity validation."""

    product_id: int = Field(..., gt=0)
    quantity: int = Field(..., gt=0, le=1000)
    unit_price: Decimal = Field(..., ge=0)

    @property
    def total(self) -> Decimal:
        """Calculate line total."""
        return self.quantity * self.unit_price
```

### Pattern 3: Custom Validators

```python
from typing import Any
from pydantic import BaseModel, Field, field_validator, model_validator


class PasswordReset(BaseModel):
    """Password reset with confirmation validation."""

    password: str = Field(..., min_length=8)
    password_confirm: str = Field(..., min_length=8)

    @field_validator("password")
    @classmethod
    def password_strength(cls, v: str) -> str:
        """Validate password strength."""
        if not any(c.isupper() for c in v):
            raise ValueError("Password must contain uppercase letter")
        if not any(c.islower() for c in v):
            raise ValueError("Password must contain lowercase letter")
        if not any(c.isdigit() for c in v):
            raise ValueError("Password must contain digit")
        return v

    @model_validator(mode="after")
    def passwords_match(self) -> "PasswordReset":
        """Validate passwords match."""
        if self.password != self.password_confirm:
            raise ValueError("Passwords do not match")
        return self


class DateRange(BaseModel):
    """Date range with logical validation."""

    start_date: date
    end_date: date

    @model_validator(mode="after")
    def validate_date_range(self) -> "DateRange":
        """Ensure start_date is before end_date."""
        if self.start_date > self.end_date:
            raise ValueError("start_date must be before end_date")
        return self


class PhoneNumber(BaseModel):
    """Phone number with normalization."""

    number: str

    @field_validator("number", mode="before")
    @classmethod
    def normalize_phone(cls, v: Any) -> str:
        """Strip non-numeric characters and validate."""
        if isinstance(v, str):
            # Remove all non-digit characters
            digits = "".join(c for c in v if c.isdigit())
            if len(digits) < 10 or len(digits) > 15:
                raise ValueError("Phone number must be 10-15 digits")
            return digits
        return v
```

### Pattern 4: Nested Models

```python
from typing import Optional
from pydantic import BaseModel, Field, ConfigDict


class Address(BaseModel):
    """Address schema."""

    street: str = Field(..., min_length=1, max_length=200)
    city: str = Field(..., min_length=1, max_length=100)
    state: str = Field(..., min_length=2, max_length=50)
    postal_code: str = Field(..., pattern=r"^\d{5}(-\d{4})?$")
    country: str = Field(default="US", max_length=2)


class ContactInfo(BaseModel):
    """Contact information schema."""

    email: EmailStr
    phone: Optional[str] = Field(None, pattern=r"^\+?[\d\s-]{10,}$")

    model_config = ConfigDict(str_strip_whitespace=True)


class Company(BaseModel):
    """Company with nested models."""

    model_config = ConfigDict(from_attributes=True)

    id: int
    name: str = Field(..., min_length=1, max_length=200)

    # Nested models
    billing_address: Address
    shipping_address: Optional[Address] = None
    contact: ContactInfo

    # List of nested models
    employees: list["Employee"] = Field(default_factory=list)


class Employee(BaseModel):
    """Employee schema."""

    model_config = ConfigDict(from_attributes=True)

    id: int
    name: str
    email: EmailStr
    department: str
    company_id: int
```

### Pattern 5: Serialization Control

```python
from datetime import datetime
from typing import Optional
from pydantic import BaseModel, Field, ConfigDict, computed_field, field_serializer


class UserProfile(BaseModel):
    """User profile with serialization control."""

    model_config = ConfigDict(
        from_attributes=True,
        populate_by_name=True,  # Allow alias and field name
    )

    id: int
    first_name: str = Field(..., alias="firstName")
    last_name: str = Field(..., alias="lastName")
    email: EmailStr
    created_at: datetime

    # Exclude from serialization
    hashed_password: str = Field(..., exclude=True)

    # Computed field
    @computed_field
    @property
    def full_name(self) -> str:
        """Compute full name from first and last."""
        return f"{self.first_name} {self.last_name}"

    # Custom serializer
    @field_serializer("created_at")
    def serialize_datetime(self, dt: datetime) -> str:
        """Serialize datetime as ISO format."""
        return dt.isoformat()


class ApiResponse(BaseModel):
    """Generic API response wrapper."""

    success: bool = True
    data: Optional[Any] = None
    error: Optional[str] = None
    timestamp: datetime = Field(default_factory=datetime.utcnow)

    model_config = ConfigDict(
        json_schema_extra={
            "example": {
                "success": True,
                "data": {"id": 1, "name": "Example"},
                "error": None,
                "timestamp": "2024-01-15T10:30:00Z"
            }
        }
    )
```

### Pattern 6: Generic Models

```python
from typing import Generic, TypeVar, Optional, List
from pydantic import BaseModel, Field

T = TypeVar("T")


class PaginatedResponse(BaseModel, Generic[T]):
    """Generic paginated response."""

    items: List[T]
    total: int = Field(..., ge=0)
    page: int = Field(..., ge=1)
    page_size: int = Field(..., ge=1, le=100)

    @property
    def total_pages(self) -> int:
        """Calculate total pages."""
        return (self.total + self.page_size - 1) // self.page_size

    @property
    def has_next(self) -> bool:
        """Check if there's a next page."""
        return self.page < self.total_pages

    @property
    def has_prev(self) -> bool:
        """Check if there's a previous page."""
        return self.page > 1


class Result(BaseModel, Generic[T]):
    """Generic result wrapper for operations."""

    success: bool
    data: Optional[T] = None
    error: Optional[str] = None

    @classmethod
    def ok(cls, data: T) -> "Result[T]":
        """Create success result."""
        return cls(success=True, data=data)

    @classmethod
    def fail(cls, error: str) -> "Result[T]":
        """Create failure result."""
        return cls(success=False, error=error)


# Usage
class UserList(PaginatedResponse[User]):
    """Paginated list of users."""
    pass
```

## Best Practices

1. **Pydantic v2**: Use `model_config = ConfigDict(...)` instead of inner `Config` class
2. **Field descriptions**: Always add `description` for API documentation
3. **Validators**: Use `@field_validator` for single field, `@model_validator` for cross-field
4. **Optional fields**: Use `Optional[T] = None` for nullable fields
5. **Immutability**: Use `frozen=True` in ConfigDict for immutable models
6. **Aliases**: Use `Field(alias="...")` for API field name mapping
7. **from_attributes**: Enable for ORM model conversion

## Common Patterns

```python
# Make all fields optional for updates
class UserUpdatePartial(UserBase):
    """All fields optional for PATCH."""

    def __init__(self, **data):
        # Filter out None values
        super().__init__(**{k: v for k, v in data.items() if v is not None})

# Strict mode for external input
class ExternalInput(BaseModel):
    model_config = ConfigDict(strict=True)  # No type coercion

# JSON schema customization
class CustomSchema(BaseModel):
    model_config = ConfigDict(
        json_schema_extra={
            "examples": [
                {"name": "Example 1", "value": 100},
                {"name": "Example 2", "value": 200},
            ]
        }
    )
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| fastapi | Uses Pydantic for request/response |
| sqlalchemy-orm | ORM models with from_attributes |
| postgresql | Data types mapped to Pydantic fields |
| api-design-principles | Schema design patterns |

**Family:** code-generation (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- Use Pydantic v2 patterns (ConfigDict, not Config class)
- Always add `from_attributes=True` for ORM conversion
- Use Field() for validation, not validators when possible
