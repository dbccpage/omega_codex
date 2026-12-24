"""MUB Primitive Map for Python (omega_mub)."""

from typing import List
from pydantic import BaseModel, Field


class MubPrimitiveMap(BaseModel):
    map_id: str
    dimension: int
    primitive_vectors: List[List[complex]] = Field(default_factory=list)
    is_valid_basis: bool = True
