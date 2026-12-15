"""MUB Runtime Adapter for Python (omega_mub)."""

from pydantic import BaseModel


class MubRuntimeAdapter(BaseModel):
    adapter_id: str
    dimension: int
    is_bonded: bool = True
