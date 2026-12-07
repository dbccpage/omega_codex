"""Check only repository-owned Lean declarations; never compile a supplied packet."""

from pathlib import Path
import hashlib
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.35.0"
NAMES = (
    "witness_states",
    "ambiguity",
    "total_threshold",
    "no_total_readout",
    "bit_suffices",
    "transmission_no_promotion",
    "revision_no_promotion",
    "authorization_requires_both",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_SOURCE_SHA256 = "a69a8eb9caa12a5426d9c1c824d352c1d2c5f663d166cb1bd9796c31fe45f291"
_CACHE = {}


def check_proof(packet, timeout=20):
    if (
        type(packet) is not dict
        or set(packet) != {"theorem", "premises"}
        or packet["theorem"] not in NAMES
        or packet["premises"] != []
    ):
        return {
            "status": "rejected",
            "reason": "unregistered theorem or additional premises",
            "packet": packet,
        }
    source = ROOT / "lean" / "Institution.lean"
    try:
        sha = hashlib.sha256(source.read_bytes()).hexdigest()
    except OSError as e:
        return {"status": "not_evaluated", "reason": type(e).__name__}
    if sha != EXPECTED_SOURCE_SHA256:
        return {
            "status": "rejected",
            "reason": "registered statement source changed; explicit registry update required",
        }
    key = (sha, TOOLCHAIN)
    if key not in _CACHE:
        try:
            run = subprocess.run(
                ["lean", "+" + TOOLCHAIN, str(source)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=timeout,
            )
        except (OSError, subprocess.TimeoutExpired) as e:
            return {"status": "not_evaluated", "reason": type(e).__name__}
        audits = re.findall(
            r"'Institution\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            run.stdout,
        )
        ax = {
            name: sorted(x.strip() for x in text.split(",") if x.strip()) for name, text in audits
        }
        if run.returncode or set(ax) != set(NAMES) or any(set(a) - ALLOWED for a in ax.values()):
            return {
                "status": "rejected",
                "reason": "Lean build or axiom policy",
                "output": run.stdout + run.stderr,
            }
        _CACHE[key] = ax
    return {
        "status": "checked",
        "theorem": packet["theorem"],
        "source_sha256": sha,
        "toolchain": TOOLCHAIN,
        "axioms": list(_CACHE[key][packet["theorem"]]),
        "logical_premises": ["Institution.Domain a b"]
        if packet["theorem"] in ("total_threshold", "bit_suffices")
        else [],
        "scope": "repository declaration only; not evidence for a different predicate",
    }
