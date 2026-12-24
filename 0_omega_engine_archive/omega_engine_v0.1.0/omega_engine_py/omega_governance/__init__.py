"""omega_governance package.

Provides formalism firewalls (F25/F28), firewall triad, and SG boundary pipeline.
"""

from typing import Any as Any, List as List
from omega_types.refusal import Refusal as Refusal, Result as Result


class FormalismFirewall:
    """formalism firewalls (F25/F28) preventing uncertified transport between categories (spine §12)."""

    def __init__(self, allowed_formalisms: List[str]) -> None:
        self.allowed_formalisms = allowed_formalisms

    def check_access(self, source: str, target: str) -> Result[bool]:
        if (
            source not in self.allowed_formalisms
            or target not in self.allowed_formalisms
        ):
            return Refusal(
                "FormalismFirewallViolation",
                f"Transport from {source!r} to {target!r} is firewalled.",
            )
        return True


class FirewallTriad:
    """Firewall triad enforcing checks at local, boundary, and global layers."""

    def __init__(self, local_ok: bool, boundary_ok: bool, global_ok: bool) -> None:
        self.local_ok = local_ok
        self.boundary_ok = boundary_ok
        self.global_ok = global_ok

    def check_triad(self) -> Result[bool]:
        if not (self.local_ok and self.boundary_ok and self.global_ok):
            return Refusal(
                "FirewallTriadViolation", "Firewall triad verification failed."
            )
        return True


class SGBoundaryPipeline:
    """Symbol Game boundary pipeline verifying sequence actions."""

    def __init__(self, firewall: FormalismFirewall) -> None:
        self.firewall = firewall

    def process_transition(self, source: str, target: str, action: Any) -> Result[bool]:
        access_res = self.firewall.check_access(source, target)
        if isinstance(access_res, Refusal):
            return access_res
        return True
