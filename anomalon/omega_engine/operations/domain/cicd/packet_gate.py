#!/usr/bin/env python3
"""GTOC packet-promotion gate (ODP standard section 6, as code).

    "No Omega artifact may be promoted unless it declares its obstruction
    packet."  -- omega_obstruction_packet_standard.md section 6

The wired command is `python -m anomalon.omega_engine.operations.infrastructure.cicd.committed_byte_git_reader`.
Running this module directly calls `main` with no text reader and fails closed.
Deterministic. The domain does not import infrastructure.

Rule: if any STAGED path falls under a prefix in scripts/packet_registry.json,
the commit must satisfy ONE of:
  1. the mapped packet file is also staged (the packet was updated with the
     change -- the normal, expected path); or
  2. the commit message carries a `Packet-Ref: <packet-file>` trailer naming
     the mapped packet (change is packet-consistent; packet needs no edit); or
  3. the commit message carries a `Packet-Waiver: <reason>` trailer
     (HUMAN-ONLY escape hatch; loud, greppable, forbidden to agents by the
     Claude PreToolUse guard and the /github skill).

Otherwise the commit is refused with a typed refusal naming the packet.

Human emergency env hatch: OMEGA_SKIP_PACKET_GATE=1 (loud; forbidden to
agents at the Claude hook layer).

Exit codes: 0 = pass/skip, 1 = typed refusal or infrastructure failure.
Infrastructure errors fail closed: a missing git port, unreadable registry,
or unreadable message file does not admit the commit.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:packet_gate:v1
Scope fence: Pure domain obstruction-packet gate logic over injected git and text ports; creates no execution authority.
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from typing import Optional

from anomalon.omega_engine.operations.domain.cicd.disk_binding import TextReader
from anomalon.omega_engine.operations.domain.cicd.ports import (
    GitStagedPathsPort,
    get_git_staged_paths_port,
)

REGISTRY = os.path.join(os.path.dirname(os.path.abspath(__file__)), "packet_registry.json")


def staged_paths(
    repo_root: str,
    *,
    port: Optional[GitStagedPathsPort] = None,
) -> list[str]:
    """Retrieve staged repository paths via the GitStagedPathsPort."""
    active_port = port if port is not None else get_git_staged_paths_port()
    return active_port.read_staged_paths(Path(repo_root))


def _record_prefix(required: dict[str, list[str]], mapping: dict, staged: list[str]) -> None:
    prefix = mapping["prefix"]
    packet = mapping["packet"]
    for path in staged:
        if path.startswith(prefix):
            required.setdefault(packet, []).append(path)


def _required_packets(registry: dict, staged: list[str]) -> dict[str, list[str]]:
    required: dict[str, list[str]] = {}
    for mapping in registry["mappings"]:
        _record_prefix(required, mapping, staged)
    return required


def _read_commit_message(msg_file: str | None, reader: TextReader) -> str:
    if not msg_file or not reader.exists(msg_file):
        return ""
    return reader.read_text(msg_file, errors="replace")


def _load_packet_gate(msg_file: str | None, reader: TextReader | None):
    port = get_git_staged_paths_port()
    repo_root = port.show_toplevel()
    if reader is None:
        raise RuntimeError("PACKET_TEXT_READER_UNBOUND")
    registry = json.loads(reader.read_text(REGISTRY))
    staged = staged_paths(repo_root, port=port)
    required = _required_packets(registry, staged)
    if not required:
        return None
    return _read_commit_message(msg_file, reader), registry, staged, required


def _packet_is_linked(packet: str, packet_home: str, staged: list[str], msg: str) -> bool:
    packet_path = f"{packet_home}/{packet}"
    packet_staged = any(path == packet_path for path in staged)
    packet_ref = f"Packet-Ref: {packet}" in msg
    return packet_staged or packet_ref


def _unlinked_packets(
    msg: str,
    registry: dict,
    staged: list[str],
    required: dict[str, list[str]],
) -> list[tuple[str, list[str]]]:
    packet_home = registry["packet_home"].rstrip("/")
    failures: list[tuple[str, list[str]]] = []
    for packet, hits in sorted(required.items()):
        if not _packet_is_linked(packet, packet_home, staged, msg):
            failures.append((packet, hits))
    return failures


def _print_packet_failure(packet_home: str, packet: str, hits: list[str]) -> None:
    ellipsis = " ..." if len(hits) > 5 else ""
    print(f"  - staged paths under a governed prefix: {', '.join(hits[:5])}{ellipsis}")
    print(f"    require EITHER staging an update to {packet_home}/{packet}")
    print(f"    OR the commit-message trailer:  Packet-Ref: {packet}")


def _print_packet_refusal(registry: dict, failures: list[tuple[str, list[str]]]) -> None:
    packet_home = registry["packet_home"].rstrip("/")
    print("packet-gate: TYPED REFUSAL (MissingPacketLinkage). ODP standard section 6:")
    print('  "No Omega artifact may be promoted unless it declares its obstruction packet."')
    for packet, hits in failures:
        _print_packet_failure(packet_home, packet, hits)
    print("  (Human-only escapes: 'Packet-Waiver: <reason>' trailer, or OMEGA_SKIP_PACKET_GATE=1.")
    print("   Agents are denied both by the Claude PreToolUse guard and the /github skill.)")


def _finish_packet_gate(
    msg: str,
    registry: dict,
    staged: list[str],
    required: dict[str, list[str]],
) -> int:
    if "Packet-Waiver:" in msg:
        print("packet-gate: PASS via Packet-Waiver trailer (HUMAN-ONLY; loud and greppable).")
        return 0
    failures = _unlinked_packets(msg, registry, staged, required)
    if not failures:
        return 0
    _print_packet_refusal(registry, failures)
    return 1


def main(reader: TextReader | None = None) -> int:
    if os.environ.get("OMEGA_SKIP_PACKET_GATE") == "1":
        print("packet-gate: SKIPPED (OMEGA_SKIP_PACKET_GATE=1) -- human hatch; agents may not set this.")
        return 0

    msg_file = sys.argv[1] if len(sys.argv) > 1 else None

    # The decision pipeline is inside the try. An infrastructure error
    # (git port unbound, registry unreadable, msg file locked, malformed JSON)
    # is returned and does not admit the commit.
    try:
        loaded = _load_packet_gate(msg_file, reader)
    except (OSError, RuntimeError, ValueError, LookupError, TypeError) as exc:
        print(
            f"packet-gate: REFUSED infrastructure error ({exc}); failing CLOSED.",
            file=sys.stderr,
        )
        return 1
    if loaded is None:
        return 0  # no governed path touched
    return _finish_packet_gate(*loaded)


if __name__ == "__main__":
    sys.exit(main())
