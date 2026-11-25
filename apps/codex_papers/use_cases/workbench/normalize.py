"""Operation alias normalization for the workbench demos.

AuthorityEffect: None.
"""

from __future__ import annotations

from apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

_OPERATION_ALIASES = {
    "omega": "omega",
    "e": "E",
    "exact-repair": "E",
    "r": "R",
    "residual-projection": "R",
    "c": "C",
    "context-exposure": "C",
    "i": "I",
    "integration-tape": "I",
    "lambda": "Lambda",
    "lift": "Lambda",
    "structural-lift": "Lambda",
    "d": "D",
    "descent": "D",
    "m": "M",
    "typed-refusal": "M",
    "t": "T",
    "terminalization": "T",
}

_ALL_OPERATIONS = (
    "omega",
    "E",
    "R",
    "C",
    "I",
    "Lambda",
    "D",
    "M",
    "T",
)


def available_operations() -> tuple[str, ...]:
    """Return stable operation names accepted by run_operation."""

    return _ALL_OPERATIONS


def normalize_operation(name: str) -> Result[str, Refusal]:
    """Normalize a CLI-friendly operation alias, or refuse an unknown name."""

    if type(name) is not str:
        return Err(
            Refusal(
                code="UNKNOWN_OPERATION",
                message="Unknown operation {0!r}; choose one of: {1}".format(
                    name, ", ".join(available_operations())
                ),
                locus="operation",
            )
        )
    normalized = name.strip().lower()
    if normalized == "all":
        return Ok("all")
    if normalized not in _OPERATION_ALIASES:
        return Err(
            Refusal(
                code="UNKNOWN_OPERATION",
                message="Unknown operation {0!r}; choose one of: {1}".format(
                    name, ", ".join(available_operations())
                ),
                locus="operation",
            )
        )
    return Ok(_OPERATION_ALIASES[normalized])


__all__ = ["available_operations", "normalize_operation"]
