"""Replay the classical-action wave evidence and write verification.json.

AuthorityEffect: None.

The Lean module fm/lean/Math/Analysis/ClassicalActionWave.lean imports nothing (Lean core only), so it is
compiled directly with the toolchain named in lean4/lean-toolchain; no Mathlib build is needed.
--lean-bin may select an installed Lean executable; otherwise the declared toolchain under
ELAN_HOME is used. The exact SymPy check in checks/ imports no repository code. The receipt
records commands and working directories relative to the repository.

Input binding. Every evidence input is read once and hashed before anything runs; the Lean module
and the SymPy check are executed from a private snapshot written from those bytes, never from the
working tree. After execution the snapshot and the working-tree inputs are hashed again. If any
input differs from its first read, verification is refused with SourceChangedDuringVerification
and no success receipt is written.

Toolchain binding. Before anything is compiled, the selected executable's reported version must equal
the version named in lean4/lean-toolchain; otherwise verification is refused with ToolchainMismatch.
The receipt records the executable's file name and SHA-256 next to its reported version.

Current versus retained evidence. Any refusal (changed input, toolchain mismatch, failed compile or
check) withdraws the earlier success: verification.json is replaced by a refusal record and the Lean
replay receipt is removed, so the only success left is the one kept in version history.
`verify.py --check` reports whether the receipts on disk are current, that is, a success whose recorded
input hashes equal the bytes in the working tree now.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
LEAN_SOURCE = ROOT / "fm/lean/Math/Analysis/ClassicalActionWave.lean"
CHECK = HERE / "checks/classical_action_wave_check.py"
THEOREMS = """residual_identity schrodinger_iff_amplitude_flat residual_under_classical_equations
residual_identity3 schrodinger_iff_amplitude_harmonic3 residual_add residual_sum
branch_sum_solves branch_sum_solves_iff""".split()
REPLAY = ROOT / "evidence/lean_receipts/classical_action_wave_lean_replay.json"
RECEIPT = HERE / "verification.json"
VERIFY = Path(__file__).resolve()


class SourceChangedDuringVerification(RuntimeError):
    """An evidence input changed between its first read and the end of verification."""


class ToolchainMismatch(RuntimeError):
    """The selected Lean executable does not report the version declared in lean4/lean-toolchain."""


def declared_version(toolchain: str) -> str:
    """'leanprover/lean4:v4.35.0' -> '4.35.0'."""
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?)", toolchain)
    if not match:
        raise ToolchainMismatch(f"unrecognised toolchain declaration {toolchain!r}")
    return match.group(1)


def require_toolchain(toolchain: str, reported: str) -> None:
    """Refuse unless the executable reports exactly the declared version."""
    match = re.match(r"Lean \(version (\S+?)[,)]", reported)
    found = match.group(1) if match else None
    if found != declared_version(toolchain):
        raise ToolchainMismatch(f"declared {declared_version(toolchain)}, executable reports {found or reported!r}")


def withdraw(reason: dict) -> None:
    """Replace any earlier success receipt by a refusal record and remove the Lean replay receipt."""
    previous = digest(RECEIPT.read_bytes()) if RECEIPT.exists() else None
    record = {"schema": "classical-action-wave-verification/1", "authority_effect": "None",
              "checked_at_utc": datetime.now(timezone.utc).isoformat(), "scope_passed": False,
              "current": False, **reason,
              "withdrawn_receipt_sha256": previous,
              "note": ("A verification run was refused; any earlier success receipt is withdrawn and "
                       "survives only in version history.")}
    RECEIPT.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    REPLAY.unlink(missing_ok=True)
    print(json.dumps(reason))


def check_current() -> int:
    """Exit 0 when the receipts on disk record a success bound to the working-tree bytes now."""
    problems = []
    try:
        receipt = json.loads(RECEIPT.read_text(encoding="utf-8"))
        replay = json.loads(REPLAY.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        print(json.dumps({"current": False, "problems": [f"receipt unreadable: {error}"]}))
        return 1
    if receipt.get("scope_passed") is not True:
        problems.append("verification.json is not a success receipt")
    now = {p.relative_to(ROOT).as_posix(): digest(p.read_bytes()) for p in tracked_inputs()}
    recorded = receipt.get("source_sha256", {})
    problems += [f"{name} changed since verification" for name, h in now.items() if recorded.get(name) != h]
    lean_hash = now[LEAN_SOURCE.relative_to(ROOT).as_posix()]
    rows = replay.get("lean_replay", {}).get("results", [])
    if not rows or any(r.get("sha256") != lean_hash for r in rows):
        problems.append("Lean replay receipt does not bind the current ClassicalActionWave.lean")
    if replay.get("lean_replay", {}).get("toolchain") != receipt.get("toolchain"):
        problems.append("replay and verification receipts name different toolchains")
    print(json.dumps({"current": not problems, "problems": problems}))
    return 0 if not problems else 1


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def tracked_inputs() -> list[Path]:
    return [LEAN_SOURCE, CHECK, VERIFY, ROOT / "lean4/lean-toolchain",
            ROOT / "lean4/lakefile.lean"]


def read_inputs() -> dict[Path, bytes]:
    return {p: p.read_bytes() for p in tracked_inputs()}


def require_unchanged(before: dict[Path, bytes], snapshot: Path) -> None:
    """Refuse when a working-tree input or its snapshot copy differs from the first read."""
    changed = [p.relative_to(ROOT).as_posix() for p, data in before.items()
               if digest(p.read_bytes()) != digest(data)]
    for name, path in (("ClassicalActionWave.lean", LEAN_SOURCE), ("check.py", CHECK)):
        if digest((snapshot / name).read_bytes()) != digest(before[path]):
            changed.append("snapshot:" + name)
    if changed:
        raise SourceChangedDuringVerification(", ".join(changed))


def run(command, cwd=ROOT):
    p = subprocess.run(command, cwd=cwd, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=600)
    shown = [Path(str(command[0])).name, *(str(x) for x in command[1:])]
    cwd = Path(cwd)
    shown_cwd = cwd.relative_to(ROOT).as_posix() if cwd.is_relative_to(ROOT) else "<snapshot>"
    return {"command": shown, "cwd": shown_cwd,
            "exit_code": p.returncode, "stdout": p.stdout, "stderr": p.stderr}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--check", action="store_true",
                        help="only report whether the receipts on disk are current; run nothing")
    args = parser.parse_args()
    if args.check:
        return check_current()
    toolchain = (ROOT / "lean4/lean-toolchain").read_text().strip()
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    binary = args.lean_bin or (elan / "toolchains" /
        toolchain.replace("/", "--").replace(":", "---") / "bin" /
        ("lean.exe" if os.name == "nt" else "lean"))
    if not binary.is_file():
        parser.error("declared Lean binary not found; supply --lean-bin")
    version = run([str(binary), "--version"])
    try:
        require_toolchain(toolchain, version["stdout"].strip())
    except ToolchainMismatch as error:
        withdraw({"refused": "ToolchainMismatch", "detail": str(error)})
        return 3
    executable = {"name": binary.name, "sha256": digest(binary.read_bytes()),
                  "reported_version": version["stdout"].strip()}
    before = read_inputs()
    with tempfile.TemporaryDirectory(prefix="caw_verify_") as directory:
        snapshot = Path(directory)
        (snapshot / "ClassicalActionWave.lean").write_bytes(before[LEAN_SOURCE])
        (snapshot / "check.py").write_bytes(before[CHECK])
        lean = run([str(binary), "ClassicalActionWave.lean"], snapshot)
        sympy = run([sys.executable, "-I", "check.py"], snapshot)
        sympy["command"][-1] = CHECK.relative_to(ROOT).as_posix()
        try:
            require_unchanged(before, snapshot)
        except SourceChangedDuringVerification as error:
            withdraw({"refused": "SourceChangedDuringVerification", "changed": str(error)})
            return 2
    reported = dict(re.findall(
        r"'ClassicalActionWave\.([^']+)' depends on axioms: \[([^\]]*)\]", lean["stdout"]))
    axioms = {k: sorted(filter(None, (s.strip() for s in v.split(","))))
              for k, v in reported.items()}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_ok = set(axioms) == set(THEOREMS) and all(set(a) <= allowed for a in axioms.values())
    source = before[LEAN_SOURCE].decode("utf-8")
    hole_free = not re.search(r"\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b", source, re.M)
    compiler_text = lean["stdout"] + lean["stderr"]
    no_warnings = "warning" not in compiler_text and "error" not in compiler_text
    try:
        sympy_report = json.loads(sympy["stdout"])
    except json.JSONDecodeError:
        sympy_report = {"passed": False}
    passed = (lean["exit_code"] == 0 and axiom_ok and hole_free and no_warnings
              and sympy["exit_code"] == 0 and bool(sympy_report.get("passed")))
    receipt = {
        "schema": "classical-action-wave-verification/1",
        "authority_effect": "None",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "scope": ("Exact residual identity and exactness criterion for the wave sqrt(rho) exp(i phi/hbar) "
                  "in commutative rings with derivations (Lean core), and exact SymPy witnesses on explicit "
                  "real functions. No statement about the finite programme of this repository."),
        "scope_passed": passed,
        "toolchain": toolchain,
        "lean_version": executable["reported_version"],
        "lean_executable": executable,
        "current": True,
        "lean": lean,
        "expected_theorems": THEOREMS,
        "axiom_audit_passed": axiom_ok,
        "axiom_dependencies": axioms,
        "no_source_holes_or_new_axioms": hole_free,
        "no_warnings": no_warnings,
        "sympy_check": {"command": sympy["command"], "cwd": sympy["cwd"], "exit_code": sympy["exit_code"],
                        "report": sympy_report},
        "source_sha256": {p.relative_to(ROOT).as_posix(): digest(data) for p, data in before.items()},
        "input_binding": ("inputs hashed before execution; Lean and SymPy ran on a snapshot of those bytes; "
                          "snapshot and working tree re-hashed after execution and found unchanged"),
        "limitations": [
            "One spatial dimension and three dimensions with constant isotropic mass; no vector potential, no metric M(x).",
            "The phase factor is axiomatized by its derivative law dE = (i/hbar) (d phi) E; exp itself is not constructed.",
            "The concrete counterexamples (Gaussian ensemble, 2D stationary radial ansatz, constant-start classical evolution) and the branch-cancellation example are SymPy witnesses on real functions, not Lean theorems; a Lean witness would need Mathlib's real analysis or a hand-built differential ring.",
            "Relativistic, spinor and quaternion statements of the paper are not formalized in Lean; the quaternion chain-rule failure is a SymPy witness only.",
        ],
    }
    nodes = {"CAW-SCHRODINGER-RESIDUAL-IDENTITY": ["residual_identity", "residual_identity3"],
             "CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE": ["schrodinger_iff_amplitude_flat",
                 "schrodinger_iff_amplitude_harmonic3", "residual_under_classical_equations"],
             "CAW-BRANCH-SUM-OF-EXACT-BRANCHES": ["residual_add", "residual_sum", "branch_sum_solves",
                                                  "branch_sum_solves_iff"]}
    if not passed:
        withdraw({"refused": "VerificationFailed", "lean_exit_code": lean["exit_code"],
                  "axiom_audit_passed": axiom_ok, "no_warnings": no_warnings,
                  "sympy_exit_code": sympy["exit_code"]})
        return 1
    source_hash = digest(before[LEAN_SOURCE])
    replay = {
        "schema_version": "omega.pfp.lean-replay.v1",
        "authority_effect": "None",
        "checked_at": receipt["checked_at_utc"],
        "source": "evidence/classical_action_wave/verify.py (direct lean compilation; the module imports nothing)",
        "lean_replay": {"toolchain": toolchain, "executable": executable, "results": [{
            "module": "ClassicalActionWave", "dag_node": node, "source": "fm/lean/Math/Analysis/ClassicalActionWave.lean",
            "sha256": source_hash, "sha256_after_build": source_hash,
            "source_unchanged_during_build": True, "exit_code": lean["exit_code"],
            "admission_scan_passed": hole_free, "axiom_audit_passed": axiom_ok,
            "anchors": ["ClassicalActionWave." + n for n in names], "anchors_reported": all(n in axioms for n in names),
            "axioms": {"ClassicalActionWave." + n: axioms.get(n, []) for n in names}}
            for node, names in nodes.items()]},
        "limits": "Ring-level identities with supplied derivations and phase-factor law; see evidence/classical_action_wave/README.md.",
    }
    REPLAY.write_text(json.dumps(replay, indent=2) + "\n", encoding="utf-8")
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"scope_passed": passed, "theorems": len(axioms),
                      "sympy_checks": len(sympy_report.get("checks", []))}))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
