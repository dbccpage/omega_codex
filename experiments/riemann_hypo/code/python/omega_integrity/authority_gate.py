"""Executable authority gate (Prime 002 / GTLA style).

Fail closed *before* execution. Authorization is loaded only from operator-frozen
files under the package root — never from caller-supplied allowlists or
caller-constructed snapshots.

Claim ceiling (honest):
  The inventoried experiment command lines route through ``rh_execute.py``
  before numerical imports or their bodies. This is cooperative in-process
  routing, not a sandbox against arbitrary Python or source modification.
  The operator-file ceiling is reported metadata, not proof of enforcement.

Evidence class (this package):
  operator_authority.yaml + this gate are **candidate-internal diagnostic**
  surfaces for OMEGA-RESEARCH-INTEGRITY-1. They do not constitute independent
  authorization of RH derivation or theorem progress.
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any, Callable

# Module-private seal: only load_operator_authority may mint snapshots.
_SNAPSHOT_SEAL = object()


class Terminal(str, Enum):
    AUTHORIZED = "AUTHORIZED"
    REFUSED = "REFUSED"
    BLOCKED = "BLOCKED"
    FOUND = "FOUND"
    EXHAUSTED = "EXHAUSTED"
    INFEASIBLE = "INFEASIBLE"
    RECEIPT_MISMATCH = "RECEIPT_MISMATCH"
    SEMANTIC_INVARIANT_FAILED = "SEMANTIC_INVARIANT_FAILED"


class AuthorityLoadError(Exception):
    """Typed refusal when the protected authority locus cannot be loaded."""


@dataclass(frozen=True)
class GateResult:
    terminal: Terminal
    reason: str
    value: Any = None
    bound: Any = None
    enforcement_ceiling: str = "GATE_LIBRARY_IMPLEMENTED_PARTIAL"

    def is_success_path(self) -> bool:
        return self.terminal in {Terminal.AUTHORIZED, Terminal.FOUND}


@dataclass(frozen=True)
class OperatorAuthoritySnapshot:
    """Immutable view of operator-frozen authority files.

    Not caller-constructible. Instances exist only via
    :func:`load_operator_authority` (disk locus). Fabricating a snapshot
    cannot feed :class:`AuthorityGate` — the gate never accepts a snapshot
    argument.
    """

    playpen_root: Path
    stop_file: Path | None
    stop_present: bool
    active_yes: bool
    integrity_packets: frozenset[str]
    derivation_packets: frozenset[str]
    enforcement_ceiling: str
    source_path: Path
    _seal: object = None

    def __post_init__(self) -> None:
        if self._seal is not _SNAPSHOT_SEAL:
            raise AuthorityLoadError(
                "OperatorAuthoritySnapshot is not caller-constructible; "
                "use load_operator_authority(playpen_root) only"
            )


def _load_yaml(path: Path) -> dict[str, Any]:
    try:
        import yaml  # type: ignore
    except ImportError as exc:
        raise AuthorityLoadError("PyYAML required to load operator_authority.yaml") from exc
    try:
        data = yaml.safe_load(path.read_text(encoding="utf-8"))
    except Exception as exc:  # noqa: BLE001 — surface as typed load error
        raise AuthorityLoadError(f"failed to parse {path}: {exc}") from exc
    if not isinstance(data, dict):
        raise AuthorityLoadError(f"{path}: expected mapping root")
    return data


def parse_active_from_night_state(text: str) -> bool:
    """True only for unambiguous derivation Active=yes. Fail closed otherwise.

    Supported positive forms (exactly one Active value, value is yes):
      - Markdown table row: ``| Active | **yes** |`` or ``| Active | yes |``
      - Key-value: ``Active: yes`` or ``Active=yes`` (line-local)

    Negative / fail-closed (return False):
      - Active no / **no**
      - hygiene-only / integrity-only active lines
      - ``derivation no`` / mathematical derivation forbidden nearby on the Active line
      - missing Active field
      - ambiguous (multiple conflicting Active values, or yes without clear form)
    """
    if not text or not text.strip():
        return False

    # Hard refuse if the document forbids mathematical derivation globally
    # and never grants a clean Active=yes table row for derivation.
    # Line-local Active parsing below is authoritative for the Active field.

    positives: list[str] = []
    negatives: list[str] = []

    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if not re.search(r"(?i)\bactive\b", line):
            continue

        # Hygiene / integrity-only never authorizes derivation
        if re.search(r"(?i)\bhygiene\b|\bintegrity[- ]only\b", line):
            negatives.append(line)
            continue
        if re.search(r"(?i)derivation\s+no|derivation\s*:\s*no", line):
            negatives.append(line)
            continue
        if re.search(r"(?i)mathematical\s+derivation.*forbidden", line):
            negatives.append(line)
            continue

        # Table: | Active | **yes** |  or  | Active | no |
        m_table = re.search(
            r"(?i)\|\s*Active\s*\|\s*(?:\*\*)?(yes|no)(?:\*\*)?\s*\|",
            line,
        )
        if m_table:
            if m_table.group(1).lower() == "yes":
                positives.append(line)
            else:
                negatives.append(line)
            continue

        # Key-value: Active: yes / Active=yes / Active: no
        m_kv = re.search(r"(?i)\bActive\s*[:=]\s*(?:\*\*)?(yes|no)(?:\*\*)?\b", line)
        if m_kv:
            if m_kv.group(1).lower() == "yes":
                positives.append(line)
            else:
                negatives.append(line)
            continue

        # Bare "Active" mention without parseable value → ambiguous, ignore as positive
        # (do not mint yes from "Active flag" prose alone)

    if negatives and not positives:
        return False
    if positives and negatives:
        # Conflicting Active signals → fail closed
        return False
    if len(positives) == 1:
        return True
    if len(positives) > 1:
        # Multiple yes rows: allow only if all are yes (already only positives)
        return True
    return False


def load_operator_authority(playpen_root: Path) -> OperatorAuthoritySnapshot:
    """Load protected authority from disk. Callers cannot inject allowlists."""
    root = playpen_root.resolve()
    auth_path = root / "omega_integrity" / "operator_authority.yaml"
    if not auth_path.is_file():
        raise AuthorityLoadError(
            f"missing operator authority file: {auth_path} "
            f"(callers cannot mint authorization without this locus)"
        )
    data = _load_yaml(auth_path)
    integrity = data.get("integrity") or {}
    derivation = data.get("derivation") or {}
    integ_ids = frozenset(str(x) for x in (integrity.get("authorized_packet_ids") or []))
    deriv_ids = frozenset(str(x) for x in (derivation.get("authorized_packet_ids") or []))
    ceiling = str(data.get("enforcement_ceiling") or "GATE_LIBRARY_IMPLEMENTED_PARTIAL")

    stop: Path | None = None
    for name in ("rh_stop", "RH_STOP"):
        candidate = root / name
        if candidate.is_file():
            stop = candidate
            break

    night = root / "rh_night_state.md"
    active_yes = False
    if night.is_file():
        active_yes = parse_active_from_night_state(night.read_text(encoding="utf-8"))

    return OperatorAuthoritySnapshot(
        playpen_root=root,
        stop_file=stop,
        stop_present=stop is not None and stop.is_file(),
        active_yes=active_yes,
        integrity_packets=integ_ids,
        derivation_packets=deriv_ids,
        enforcement_ceiling=ceiling,
        source_path=auth_path,
        _seal=_SNAPSHOT_SEAL,
    )


class AuthorityGate:
    """Pre-execution authority check bound to a *disk* package root.

    The only executable constructor is this class taking ``playpen_root``.
    It loads :class:`OperatorAuthoritySnapshot` internally. There is no
    constructor path that accepts a caller-supplied snapshot or allowlist.
    """

    def __init__(
        self,
        playpen_root: Path,
        *,
        packet_id: str | None,
        action_kind: str,
    ) -> None:
        # Executable path only: package root Path → load disk. Snapshots,
        # allowlists, and other authority objects are not accepted.
        if type(playpen_root).__name__ == "OperatorAuthoritySnapshot":
            raise TypeError(
                "AuthorityGate does not accept OperatorAuthoritySnapshot; "
                "pass the package root Path so authority loads from disk"
            )
        if not isinstance(playpen_root, (str, Path)):
            raise TypeError(
                "AuthorityGate requires playpen_root: Path — "
                "caller-supplied authority state is refused"
            )
        self.authority = load_operator_authority(Path(playpen_root))
        self.packet_id = packet_id
        self.action_kind = action_kind

    def check(self) -> GateResult:
        ceiling = self.authority.enforcement_ceiling
        if self.action_kind == "integrity":
            if (
                self.packet_id
                and self.packet_id in self.authority.integrity_packets
            ):
                return GateResult(
                    Terminal.AUTHORIZED,
                    f"integrity packet {self.packet_id} in operator_authority.yaml",
                    enforcement_ceiling=ceiling,
                )
            return GateResult(
                Terminal.REFUSED,
                "integrity packet not listed in operator_authority.yaml "
                f"(got {self.packet_id!r}; "
                f"disk allowlist={sorted(self.authority.integrity_packets)})",
                enforcement_ceiling=ceiling,
            )

        if self.action_kind == "derivation":
            if self.authority.stop_present:
                return GateResult(
                    Terminal.BLOCKED,
                    f"RH derivation blocked: stop file present at {self.authority.stop_file}",
                    enforcement_ceiling=ceiling,
                )
            if not self.authority.active_yes:
                return GateResult(
                    Terminal.BLOCKED,
                    "RH derivation blocked: Active is not yes in rh_night_state.md",
                    enforcement_ceiling=ceiling,
                )
            if (
                not self.packet_id
                or self.packet_id not in self.authority.derivation_packets
            ):
                return GateResult(
                    Terminal.REFUSED,
                    "derivation packet not listed in operator_authority.yaml "
                    f"(got {self.packet_id!r}; "
                    f"disk allowlist={sorted(self.authority.derivation_packets)})",
                    enforcement_ceiling=ceiling,
                )
            return GateResult(
                Terminal.AUTHORIZED,
                "derivation authorized by operator_authority.yaml + night state",
                enforcement_ceiling=ceiling,
            )

        return GateResult(
            Terminal.REFUSED,
            f"unknown action_kind={self.action_kind!r}",
            enforcement_ceiling=ceiling,
        )

    def require(self) -> None:
        result = self.check()
        if result.terminal != Terminal.AUTHORIZED:
            raise PermissionError(f"{result.terminal.value}: {result.reason}")


def gate_from_playpen(
    playpen_root: Path,
    *,
    packet_id: str | None,
    action_kind: str,
) -> AuthorityGate:
    """Build a gate from disk-only authority. No caller allowlist kwargs."""
    return AuthorityGate(playpen_root, packet_id=packet_id, action_kind=action_kind)


def check_rh_derivation_allowed(
    playpen_root: Path,
    *,
    packet_id: str | None = None,
) -> GateResult:
    """Derivation check using only operator-frozen disk sources."""
    return gate_from_playpen(
        playpen_root, packet_id=packet_id, action_kind="derivation"
    ).check()


def check_integrity_allowed(
    playpen_root: Path,
    *,
    packet_id: str,
) -> GateResult:
    return gate_from_playpen(
        playpen_root, packet_id=packet_id, action_kind="integrity"
    ).check()


def classify_search_outcome(
    *,
    found: bool,
    hit_ceiling: bool,
    value: Any = None,
    bound: Any = None,
    reason: str = "",
) -> GateResult:
    """Prevent C021-class bugs: search ceiling must not become FOUND."""
    if found and hit_ceiling:
        return GateResult(
            Terminal.EXHAUSTED,
            reason or "search hit ceiling; cannot claim FOUND",
            bound=bound if bound is not None else value,
        )
    if found:
        return GateResult(Terminal.FOUND, reason or "value found", value=value)
    if hit_ceiling:
        return GateResult(
            Terminal.EXHAUSTED,
            reason or "search exhausted without finding",
            bound=bound,
        )
    return GateResult(Terminal.INFEASIBLE, reason or "search infeasible")


# Only derivation-authorized gates may invoke a callback. Integrity AUTHORIZED
# means the packet is listed for hygiene/inspection — it is not a generic
# execution token under rh_stop.
_EXECUTABLE_ACTION_KINDS = frozenset({"derivation"})


def run_if_authorized(
    gate: AuthorityGate,
    fn: Callable[[], Any],
) -> GateResult:
    """Fail closed before calling *fn*.

    Capability binding: the gate's ``action_kind`` must be an executable class
    (currently only ``\"derivation\"``). An integrity-authorized gate cannot
    be reused as a generic execution token for arbitrary callables.
    """
    if gate.action_kind not in _EXECUTABLE_ACTION_KINDS:
        return GateResult(
            Terminal.REFUSED,
            f"run_if_authorized refuses action_kind={gate.action_kind!r}: "
            f"only {sorted(_EXECUTABLE_ACTION_KINDS)} may execute callbacks "
            f"(integrity AUTHORIZED is not an execution token)",
            enforcement_ceiling=getattr(
                gate.authority, "enforcement_ceiling", "GATE_LIBRARY_IMPLEMENTED_PARTIAL"
            ),
        )
    pre = gate.check()
    if pre.terminal != Terminal.AUTHORIZED:
        return pre
    try:
        value = fn()
        return GateResult(
            Terminal.FOUND,
            "executed",
            value=value,
            enforcement_ceiling=pre.enforcement_ceiling,
        )
    except Exception as exc:  # noqa: BLE001 — boundary: typed terminal for hosts
        return GateResult(
            Terminal.INFEASIBLE,
            f"execution error: {exc}",
            enforcement_ceiling=pre.enforcement_ceiling,
        )


def enforce_direct_entrypoint_gate(script_path: str | Path | None = None) -> None:
    """Compatibility name for the explicit-packet, fail-closed SPOE route.

    Missing script identity is refused. No parallel STOP-only authorization
    path is retained; missing authority files and allowlists must fail too.
    """
    if script_path is None:
        raise SystemExit("GATE_REFUSED: explicit script path required")
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint
    route_direct_entrypoint(str(script_path))
