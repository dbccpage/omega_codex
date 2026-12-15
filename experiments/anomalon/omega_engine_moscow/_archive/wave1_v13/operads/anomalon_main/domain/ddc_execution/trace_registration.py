"""Immutable issuance identity retained independently of mutable reports."""

from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class TraceRegistration:
    schema: int
    trace_id: str
    skill_id: str
    signature: str
    source_digest: str
    mode: str
    activated: bool = False

    def to_dict(self) -> dict:
        values = asdict(self)
        values.pop("activated")
        return values
