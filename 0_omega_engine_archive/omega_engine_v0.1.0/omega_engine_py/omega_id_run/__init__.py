"""omega_id_run package root — run identifier and execution context tracking."""

import uuid
import time
from typing import Optional as Optional


class RunId:
    """Unique execution run identifier."""

    def __init__(self, value: Optional[str] = None) -> None:
        self.value = value or str(uuid.uuid4())

    def __str__(self) -> str:
        return self.value

    def __repr__(self) -> str:
        return f"RunId('{self.value}')"


class EpochId:
    """Epoch identifier tracking continuous progress."""

    def __init__(self, epoch_number: int) -> None:
        self.epoch_number = epoch_number

    def __str__(self) -> str:
        return f"epoch-{self.epoch_number}"


class TraceRunContext:
    """Context holding run id, timestamp, and epoch state."""

    def __init__(
        self, run_id: Optional[RunId] = None, epoch: Optional[EpochId] = None
    ) -> None:
        self.run_id = run_id or RunId()
        self.epoch = epoch or EpochId(100)
        self.timestamp = time.time()


__all__ = ["RunId", "EpochId", "TraceRunContext"]
