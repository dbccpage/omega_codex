"""Gates plus the injection standard.

A quiet gate is not a certified gate. ``certify`` refuses a FunctionGate
whose injection record does not bite; that refusal is seeded in
``tests/test_injection.py``.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Protocol


@dataclass(frozen=True)
class Injection:
    defect: str
    command: str
    observed_failure: str
    exit_code: int
    recovered: bool

    def bites(self) -> bool:
        if not self.defect:
            return False
        if self.exit_code == 0:
            return False
        if not self.recovered:
            return False
        if self.defect not in self.observed_failure:
            return False
        return True


class Gate(Protocol):
    name: str

    def run(self) -> tuple[bool, str]: ...

    def injection(self) -> Injection: ...


@dataclass
class FunctionGate:
    name: str
    checker: Callable[[], tuple[bool, str]]
    injection_record: Injection

    def run(self) -> tuple[bool, str]:
        return self.checker()

    def injection(self) -> Injection:
        return self.injection_record


def certify(gates: list[Gate]) -> tuple[bool, list[str]]:
    """Every gate must bite on its injection and pass. No gates is not a pass."""
    if not gates:
        return False, ["no gates"]
    reasons: list[str] = []
    ok = True
    for g in gates:
        inj = g.injection()
        if not inj.bites():
            ok = False
            reasons.append(f"{g.name}: injection does not bite")
        try:
            passed, msg = g.run()
        except Exception as exc:  # a crashing gate is a failing gate
            passed, msg = False, f"raised {type(exc).__name__}: {exc}"
        if passed is not True:
            ok = False
            reasons.append(f"{g.name}: {msg}")
    return ok, reasons
