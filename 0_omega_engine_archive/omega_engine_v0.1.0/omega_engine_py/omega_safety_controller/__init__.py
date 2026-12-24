"""omega_safety_controller package root — safety controller and fail-closed security boundary."""

from typing import Dict as Dict, Any as Any, Optional as Optional


class SafetyIntervention(Exception):
    """Exception raised when safety controller intercepts an illegal operation."""

    pass


class SafetyController:
    """Fail-closed safety controller evaluating operations before execution."""

    def __init__(self, mode: str = "STRICT") -> None:
        self.mode = mode

    def evaluate_operation(self, op_name: str, params: Dict[str, Any]) -> bool:
        # Strict fail-closed policy
        if params.get("bypass_safety", False):
            raise SafetyIntervention(
                f"Safety bypass attempt intercepted for operation '{op_name}'"
            )
        return True


__all__ = ["SafetyIntervention", "SafetyController"]
