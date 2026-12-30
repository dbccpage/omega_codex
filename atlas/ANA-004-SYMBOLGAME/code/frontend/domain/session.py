"""A session is the problem and every proposal submitted to it, in order."""
from __future__ import annotations

from dataclasses import dataclass

SESSION_SCHEMA = "sg.session/v1"


@dataclass(frozen=True)
class Session:
    problem: dict
    log: tuple[dict, ...] = ()

    def extended(self, proposal: dict) -> "Session":
        return Session(self.problem, (*self.log, proposal))

    def to_record(self) -> dict:
        return {"schema": SESSION_SCHEMA, "problem": self.problem, "log": list(self.log)}

    @classmethod
    def from_record(cls, record: dict) -> "Session":
        if set(record) != {"schema", "problem", "log"} or record["schema"] != SESSION_SCHEMA:
            raise ValueError("not an sg.session/v1 record")
        return cls(record["problem"], tuple(record["log"]))
