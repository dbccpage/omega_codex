"""MUB Deep Run Execution Engine for Python (omega_mub)."""

from pydantic import BaseModel


class MubDeepRunResult(BaseModel):
    run_id: str
    dimension: int
    iterations: int
    converged: bool
    best_residual_l1: float
