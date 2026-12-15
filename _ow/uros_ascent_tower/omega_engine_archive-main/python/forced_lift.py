"""Forced lift verification (spine §4.3 / §12)."""

from typing import Any, Callable
from omega_types.refusal import Refusal, Result


class ForcedLift:
    """Forced lift validator.

    A forced lift maps a state with an obstruction to a higher representation/layer
    where the obstruction is resolved (lifted).
    """

    def __init__(
        self,
        name: str,
        lift_map: Callable[[Any], Any],
        obstruction_resolver: Callable[[Any], bool],
    ) -> None:
        self.name = name
        self.lift_map = lift_map
        self.obstruction_resolver = obstruction_resolver

    def __repr__(self) -> str:
        return f"ForcedLift(name={self.name!r})"


def verify_forced_lift(lift: ForcedLift, state: Any) -> Result[bool]:
    """Verifies if the forced lift successfully resolves the obstruction."""
    try:
        lifted_state = lift.lift_map(state)
        resolved = lift.obstruction_resolver(lifted_state)
        if not resolved:
            return Refusal(
                "ForcedLiftFailure",
                f"Forced lift {lift.name!r} failed to resolve the obstruction in the lifted state",
            )
        return True
    except Exception as e:
        return Refusal(
            "ForcedLiftException", f"Forced lift validation raised error: {str(e)}"
        )
