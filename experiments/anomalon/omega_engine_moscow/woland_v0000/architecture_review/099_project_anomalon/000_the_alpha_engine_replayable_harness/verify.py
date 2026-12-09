"""Local receipt for 06_alpha_engine. Not a 19L57G1 twelve-gate pass.

A pass attests that these tests ran and that demonstration bytes match
the committed receipt. It is not a proof of an unverified mathematical
payload.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
REPO_ROOT = next((path for path in (ROOT, *ROOT.parents)
                  if (path / "omega_engine/crates_rs/Cargo.toml").is_file()), None)
sys.path.insert(0, str(ROOT))


def run_tests() -> dict[str, object]:
    cmd = [
        sys.executable,
        "-m",
        "pytest",
        str(ROOT / "alpha_engine" / "tests"),
        str(ROOT / "code"),
    ]
    proc = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True, check=False)
    output = proc.stdout + "\n" + proc.stderr
    print(output)
    passed_match = re.search(r"(\d+) passed", output)
    passed_count = int(passed_match.group(1)) if passed_match else 0
    failed_match = re.search(r"(\d+) failed", output)
    failed_count = int(failed_match.group(1)) if failed_match else 0
    return {
        "testsRun": passed_count + failed_count,
        "failures": failed_count,
        "errors": 0,
        "ok": proc.returncode == 0 and (passed_count + failed_count) >= 156,
    }


def demo_text(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def receipt_path() -> Path:
    return ROOT / "evidence" / "alpha_engine_receipt.json"


def compare_or_regen(
    payload: dict[str, Any],
    regen: bool,
    target: Path | None = None,
) -> dict[str, object]:
    text = demo_text(payload)
    path = receipt_path() if target is None else target
    if regen:
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return {"match": True, "wrote": True, "note": "regenerated committed receipt"}
    if not path.is_file():
        return {
            "match": False,
            "wrote": False,
            "note": "missing committed evidence/alpha_engine_receipt.json",
        }
    committed = path.read_text(encoding="utf-8")
    if committed != text:
        return {
            "match": False,
            "wrote": False,
            "note": "demonstration bytes differ from committed evidence/alpha_engine_receipt.json",
        }
    return {"match": True, "wrote": False, "note": "match"}


def clone_candidates() -> list[Path]:
    out: list[Path] = []
    env = os.environ.get("ALPHA_ENGINE_SOURCE_CLONE", "").strip()
    if env:
        out.append(Path(env))
    out.append(ROOT.parent.parent / "19L57G1")
    return out


def check_source_pin() -> dict[str, object]:
    pin_path = ROOT / "SOURCE_PIN.json"
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    wanted = str(pin.get("commit", ""))
    for clone in clone_candidates():
        if not (clone / ".git").exists():
            continue
        head_proc = subprocess.run(
            ["git", "-C", str(clone), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=False,
        )
        if head_proc.returncode != 0:
            return {
                "checked": False,
                "reason": "git rev-parse failed",
                "wanted": wanted,
                "path": str(clone),
            }
        cat_proc = subprocess.run(
            ["git", "-C", str(clone), "cat-file", "-t", wanted],
            capture_output=True,
            text=True,
            check=False,
        )
        head = head_proc.stdout.strip()
        object_ok = cat_proc.returncode == 0 and cat_proc.stdout.strip() == "commit"
        return {
            "checked": True,
            "path": str(clone),
            "wanted": wanted,
            "head": head,
            "head_matches_pin": head == wanted,
            "pin_object_present": object_ok,
        }
    return {"checked": False, "reason": "named clone absent", "wanted": wanted}


def run_lake(lake: str) -> dict[str, object]:
    proc = subprocess.run(
        [lake, "build"],
        cwd=str(ROOT / "lean4"),
        capture_output=True,
        text=True,
        check=False,
    )
    return {
        "returncode": proc.returncode,
        "stdout_tail": proc.stdout[-2000:],
        "stderr_tail": proc.stderr[-2000:],
    }


def check_mypy() -> dict[str, object]:
    """Run strict mypy over the package. The paper calls the code 'typed'; this
    makes that claim enforceable rather than aspirational."""
    proc = subprocess.run(
        [sys.executable, "-m", "mypy"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    return {
        "ran": True,
        "returncode": proc.returncode,
        "ok": proc.returncode == 0,
        "tail": (proc.stdout + proc.stderr).strip()[-800:],
    }


def _source_blob() -> str:
    """Every Python and Lean source line, so a cited name can be resolved by
    presence. Skips build/cache trees."""
    parts: list[str] = []
    for base, ext in (
        (ROOT / "alpha_engine", ".py"),
        (ROOT / "code", ".py"),
        (ROOT / "lean4", ".lean"),
        # The Rust engine lives in the workspace crate, not under ROOT/engine.
        (ROOT.parents[3] / "omega_engine" / "crates_rs" / "alpha_engine" / "src", ".rs"),
        (ROOT.parents[3] / "omega_engine" / "crates_rs" / "alpha_engine" / "tests", ".rs"),
        (ROOT.parents[3] / "omega_engine" / "crates_rs" / "tests" / "alpha_engine", ".rs"),
    ):
        if not base.exists():
            continue
        for path in base.rglob(f"*{ext}"):
            if any(skip in path.parts for skip in ("__pycache__", ".lake", "target")):
                continue
            parts.append(path.read_text(encoding="utf-8", errors="replace"))
    return "\n".join(parts)


def _resolves(token: str, blob: str) -> bool:
    """A ledger evidence name resolves if it is an existing file, or a name that
    occurs (as a whole word) in the package source. Section refs are not names."""
    t = token.strip().strip("`").strip(".,;:()")
    if not t or "§" in t or t.lower().startswith("paper 1"):
        return True
    if "/" in t or t.endswith((".py", ".lean", ".json", ".md", ".rs", ".toml")):
        candidates = [ROOT / t]
        if REPO_ROOT is not None:
            candidates.append(REPO_ROOT / t)
        if t.startswith("tests/"):
            candidates.append(ROOT / "alpha_engine" / t)
        if t.endswith((".rs", ".toml")):
            if REPO_ROOT is None:
                return False
            for candidate in candidates:
                try:
                    resolved = candidate.resolve(strict=True)
                    relative = resolved.relative_to(REPO_ROOT.resolve(strict=True))
                    if not resolved.is_file():
                        continue
                    result = subprocess.run(
                        ["git", "ls-files", "--error-unmatch", "--", relative.as_posix()],
                        cwd=REPO_ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                        check=False, timeout=5,
                    )
                    if result.returncode == 0:
                        return True
                except (OSError, ValueError, subprocess.TimeoutExpired):
                    continue
            return False
        return any(c.exists() for c in candidates)
    for cand in {t, t.rstrip("?"), t.split(".")[-1].rstrip("?")}:
        if cand and re.search(r"(?<!\w)" + re.escape(cand) + r"(?!\w)", blob):
            return True
    return False


def ledger_tokens(line: str) -> list[str]:
    """Extract backtick and file citations from one ledger row, in order."""
    cols = [col.strip() for col in line.split("|")]
    if len(cols) < 6:
        return []
    evidence = cols[4]
    tokens = re.findall(r"`([^`]+)`", evidence)
    tokens += re.findall(r"[A-Za-z0-9_][\w./-]*\.(?:py|lean|json|md|rs|toml)", evidence)
    return [sub for token in tokens for part in token.split()
            if (sub := part.strip(".,;:()"))]


def check_ledger() -> dict[str, object]:
    """Every evidence name in paper_claim_ledger.md must resolve to a file or a
    source name. This is AE-LEDGER enforced on this package: names resolve, not
    prose certified."""
    if REPO_ROOT is None:
        return {"checked": True, "ok": False, "reason": "REPO_ROOT_NOT_FOUND", "citations": 0, "unresolved": []}
    ledger = ROOT / "paper_claim_ledger.md"
    if not ledger.is_file():
        return {"checked": False, "reason": "no ledger"}
    blob = _source_blob()
    unresolved: list[dict[str, str]] = []
    citations = 0
    for line in ledger.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| AE-"):
            continue
        cols = [c.strip() for c in line.split("|")]
        if len(cols) < 6:
            continue
        for sub in ledger_tokens(line):
            citations += 1
            if not _resolves(sub, blob):
                unresolved.append({"id": cols[1], "token": sub})
    return {"checked": True, "citations": citations, "unresolved": unresolved, "ok": not unresolved}


def main() -> int:
    lake = None
    args = sys.argv[1:]
    regen = "--regen" in args
    if "--lake" in args:
        i = args.index("--lake")
        lake = args[i + 1] if i + 1 < len(args) else "lake"
    tests = run_tests()
    from alpha_engine.reasoning import reasoning_demonstration
    from alpha_engine.run import demonstration

    demo = demonstration()
    receipt = compare_or_regen(demo, regen)
    # The reasoning upgrade keeps its own receipt so the Rust-mirrored v0.1
    # receipt (AE-INDEP-RUST) is untouched.
    reasoning = reasoning_demonstration()
    reasoning_receipt = compare_or_regen(
        reasoning, regen, ROOT / "evidence" / "reasoning_receipt.json"
    )
    reasoning_ok = all(
        bool(reasoning.get(key))
        for key in (
            "L_all_expansions_replay_certified",
            "A2_fabricated_branch_refused",
            "A3_forced_wording_refused",
            "A3_grade_inflation_refused",
            "A5_silent_prune_refused",
            "B2_cap_boundary_is_omega",
            "B2_omega_is_boundary_after",
            "B2_omega_was_not_boundary_before",
            "B3_d2_zero_after",
            "B4_after_equals_replay",
            "B5_prior_cells_unchanged",
            "B1_fire_on_exact_refused",
            "B3_noncycle_boundary_refused",
        )
    )
    pin = check_source_pin()
    lean: dict[str, object] = {"ran": False}
    if lake is not None:
        lean = run_lake(lake)
        lean["ran"] = True
    demo_ok = (
        bool(demo.get("inertia_supply_noop"))
        and bool(demo.get("licensed_unary_separates"))
        and bool(demo.get("reading_F_leftover_pairs_need_not_be_empty"))
        and demo.get("claim_gate", {}).get("uncheckable_physical_claim", {}).get("status")
        == "REFUSED"
    )
    pin_ok = True
    if pin.get("checked") is True:
        pin_ok = bool(pin.get("pin_object_present"))
    mypy = check_mypy()
    ledger = check_ledger()
    report = {
        "authority_effect": "None",
        "tests": tests,
        "demo_ok": demo_ok,
        "receipt": receipt,
        "reasoning_receipt": reasoning_receipt,
        "reasoning_ok": reasoning_ok,
        "source_pin": pin,
        "typing": mypy,
        "ledger": ledger,
        "lean": lean,
        "note": "local receipt for this directory; not 19L57G1 twelve-gate CI; not payload proof",
    }
    out = ROOT / "evidence" / "verification.json"
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))
    if not tests["ok"] or not demo_ok or not receipt.get("match") or not pin_ok:
        return 1
    if not reasoning_ok or not reasoning_receipt.get("match"):
        return 1
    if not mypy.get("ok"):
        return 1
    if ledger.get("checked") and not ledger.get("ok"):
        return 1
    if lake is not None and lean.get("returncode") not in (0, None):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
