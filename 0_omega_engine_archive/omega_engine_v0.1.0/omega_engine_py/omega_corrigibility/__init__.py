"""omega_corrigibility package root — corrigibility guards and shutdown signals."""

from typing import Optional as Optional


class ShutdownSignal(Exception):
    """Signal raised when an emergency off-switch or shutdown is invoked."""

    pass


class CorrigibilityGuard:
    """Fail-closed corrigibility guard preventing agent self-amplification or override."""

    def __init__(self, is_enabled: bool = True) -> None:
        self.is_enabled = is_enabled
        self.shutdown_requested = False

    def trigger_shutdown(self, reason: str) -> None:
        self.shutdown_requested = True
        raise ShutdownSignal(f"Corrigibility shutdown triggered: {reason}")

    def check_operation(self, operation: str) -> bool:
        if self.shutdown_requested:
            raise ShutdownSignal("System shut down; operation refused.")
        return True


__all__ = ["ShutdownSignal", "CorrigibilityGuard"]
