#!/usr/bin/env python3
"""RH experiment SPOE — gated derivation entrypoint under OMEGA integrity.

AuthorityEffect: None.

Usage:
  python rh_execute.py experiments/exp_c001_finite_wn.py --packet A3-L2-N5

This runner is deliberately derivation-only. Integrity authorization is a different
action class and cannot be selected here to launch arbitrary Python. Derivation is
fail-closed when rh_stop is present or Active is not yes, using only
operator_authority.yaml + rh_night_state.md (callers cannot mint allowlists).

Only Python files under this package's ``experiments/`` may be executed
(``…/omega_engine_frontier_research/riemann_hypothesis/experiments``).
Resolving the path before the locus check prevents ``..`` and symlink escapes.

Internal names still say ``PLAYPEN`` / ``gate_from_playpen`` for API stability;
they mean this RH package root, not the retired playpen path.

Every inventoried experiment command line routes here before its numerical
imports and body. This is cooperative entrypoint enforcement, not a sandbox
against arbitrary Python execution or modification of the gate. Script-specific
arguments follow ``--``; a packet is never inferred from an experiment filename.
"""

from __future__ import annotations

import argparse
import runpy
import sys
from pathlib import Path

# Package root (historical name PLAYPEN = former playpen root; now frontier RH).
PLAYPEN = Path(__file__).resolve().parent
DERIVATION_ROOT = (PLAYPEN / "experiments").resolve()
if str(PLAYPEN) not in sys.path:
    sys.path.insert(0, str(PLAYPEN))

from omega_integrity.authority_gate import (  # noqa: E402
    AuthorityLoadError,
    Terminal,
    gate_from_playpen,
)
from omega_integrity.experiment_entrypoint import authorized_script_context  # noqa: E402


def resolve_derivation_script(script: Path) -> Path:
    """Resolve *script* and require it to be a Python file under experiments/."""
    candidate = script if script.is_absolute() else PLAYPEN / script
    resolved = candidate.resolve()
    try:
        resolved.relative_to(DERIVATION_ROOT)
    except ValueError as exc:
        raise ValueError(
            f"derivation script must be under {DERIVATION_ROOT}: {resolved}"
        ) from exc
    if resolved.suffix != ".py":
        raise ValueError(f"derivation script must be a .py file: {resolved}")
    if not resolved.is_file():
        raise ValueError(f"derivation script not found: {resolved}")
    return resolved


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="RH gated derivation runner")
    parser.add_argument(
        "script",
        type=Path,
        help="Python experiment under riemann_hypothesis/experiments/",
    )
    parser.add_argument(
        "--packet",
        default=None,
        help="Derivation packet id (must be authorized by operator_authority.yaml)",
    )
    command = list(sys.argv[1:] if argv is None else argv)
    if "--" in command:
        split = command.index("--")
        command, script_args = command[:split], command[split + 1:]
    else:
        script_args = []
    args = parser.parse_args(command)

    # This SPOE is derivation-only. There is intentionally no caller-selectable
    # action_kind: an integrity packet must never become a generic execution token.
    try:
        gate = gate_from_playpen(
            PLAYPEN, packet_id=args.packet, action_kind="derivation"
        )
        result = gate.check()
    except (AuthorityLoadError, OSError, TypeError, AttributeError) as exc:
        print(f"RH_EXECUTE: REFUSED: authority could not be loaded: {exc}", file=sys.stderr)
        return 2
    if result.terminal != Terminal.AUTHORIZED:
        print(
            f"RH_EXECUTE: {result.terminal.value}: {result.reason}",
            file=sys.stderr,
        )
        print(
            f"RH_EXECUTE: enforcement_ceiling={result.enforcement_ceiling}",
            file=sys.stderr,
        )
        return 2

    try:
        script = resolve_derivation_script(args.script)
    except ValueError as exc:
        print(f"RH_EXECUTE: REFUSED: {exc}", file=sys.stderr)
        return 2

    # Fail-closed authorization happened before any experiment body runs.
    original_argv = sys.argv
    try:
        sys.argv = [str(script), *script_args]
        with authorized_script_context(script):
            runpy.run_path(str(script), run_name="__main__")
    finally:
        sys.argv = original_argv
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
