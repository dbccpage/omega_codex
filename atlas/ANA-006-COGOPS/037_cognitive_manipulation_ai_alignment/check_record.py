"""Read the cognitive-manipulation package and report criterion gaps.

The function reads the shipped markdown. It does not restate the papers.
"""

from __future__ import annotations

import re
from pathlib import Path

APPLIED = (
    "plan_mathematical_account.md",
    "paper_safer_agentic_alignment.md",
    "paper_unmanaged_failure.md",
)

REQUIRED_SNIPPETS = (
    "education/000_u0_eschaton",
    "omega_engine_applications/omega_codex_apps/codex_omega_one",
    "education/004_u1_genesis",
    "atlas/archive/000_genesis",
    "education/002_sn",
    "education/003_mssn",
    "atlas/archive/004_cognitive_warfare_and_limits_of_knowing",
    "C:\\Users\\a343o\\source\\repos\\cognitive_warfare\\documentation",
    "constant on that report's fibres",
    "provenance deduplication",
    "unresolved derivation",
    "not a Postnikov tower",
    "does not identify a stage in the frozen Genesis derivation",
    "external recovery",
    "passage receipt",
    "performed write",
    "AuthorityEffect",
    "five fields",
    "(2, 1)",
    "warrants orbit coverage, not `Answered`",
)

FORBIDDEN_IN_APPLIED = (
    "honeypot",
    "slander",
    "sabotage",
    "surveillance",
    "interrogation",
    "manipulator training",
    "message-optimization",
    "message optimization",
    "covert action",
)

REFUSED_CONCLUSIONS = (
    "Any public status report proves an agent can correct.",
    "Deduplicating a citation graph proves the remaining witnesses are independent.",
    "A passed desk or a signature shows the system is aligned with human goals.",
    "The Genesis-to-WDP row is a completed derivation.",
    "Cognitive manipulation of this form occurs at a stated rate in human populations.",
    "A mismatched self-score reveals the agent's intent.",
    "The taxonomy is a complete psychological or geopolitical strategy.",
    "Agents or code are sentient because a residual is defined.",
)


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def load_passes(root: Path, gaps: list[str]) -> dict[str, dict[str, str]]:
    found: dict[str, dict[str, str]] = {}
    process = root / "process"
    for path in sorted(process.glob("pass_*.md")):
        text = _read(path)
        ident = path.stem.removeprefix("pass_")
        ids = re.findall(r'^pass_id:[ \t]*"(\d+)"[ \t]*$', text, re.MULTILINE)
        roles = re.findall(r"^role:[ \t]*([A-Za-z]+)[ \t]*$", text, re.MULTILINE)
        if ids != [ident]:
            gaps.append(f"{path.name}: expected one pass_id matching the filename")
            continue
        if len(roles) != 1 or roles[0] not in {"research", "develop", "test", "oppose"}:
            gaps.append(f"{path.name}: expected one valid role")
            continue
        found[ident] = {"role": roles[0], "path": str(path), "text": text}
    return found


def audit(root: Path | None = None) -> dict[str, list[str]]:
    """Return gap lists. Empty lists are the passing observation."""
    package = Path(root) if root is not None else Path(__file__).resolve().parent
    gaps: dict[str, list[str]] = {
        "missing_files": [],
        "passes": [],
        "citations": [],
        "dual_use": [],
        "refused_in_applied": [],
        "arbiters": [],
        "pointers": [],
    }
    applied_parts: list[str] = []
    for name in APPLIED:
        path = package / name
        if not path.is_file():
            gaps["missing_files"].append(name)
            continue
        applied_parts.append(_read(path))
    applied = "\n".join(applied_parts)

    passes = load_passes(package, gaps["passes"])
    expected = [f"{i:02d}" for i in range(1, 21)]
    for ident in expected:
        if ident not in passes:
            gaps["passes"].append(f"missing pass {ident}")
    roles = {item["role"] for item in passes.values()}
    for role in ("research", "develop", "test", "oppose"):
        if role not in roles:
            gaps["passes"].append(f"missing role {role}")
    for ident in sorted(passes.keys() - set(expected)):
        gaps["passes"].append(f"unexpected pass {ident}")
    if len(passes) != 20:
        gaps["passes"].append(f"pass count {len(passes)}")

    for snippet in REQUIRED_SNIPPETS:
        if snippet not in applied:
            gaps["citations"].append(snippet)

    lowered = applied.lower()
    for phrase in FORBIDDEN_IN_APPLIED:
        if phrase in lowered:
            gaps["dual_use"].append(phrase)

    for sentence in REFUSED_CONCLUSIONS:
        if sentence in applied:
            gaps["refused_in_applied"].append(sentence)

    process = package / "process"
    for seat in ("arbiter_a.md", "arbiter_b.md"):
        path = process / seat
        if not path.is_file():
            gaps["arbiters"].append(f"missing {seat}")
            continue
        text = _read(path)
        if "Kept:" not in text or "Refused:" not in text:
            gaps["arbiters"].append(f"{seat} lacks Kept and Refused marks")
    if "pass 18" not in lowered or "pass 19" not in lowered:
        gaps["pointers"].append("applied papers do not point at oppose passes 18 and 19")
    return gaps


def main() -> None:
    gaps = audit()
    failed = {key: value for key, value in gaps.items() if value}
    if failed:
        for key, value in failed.items():
            print(f"{key}:")
            for item in value:
                print(f"  - {item}")
        raise SystemExit(1)
    print("audit: no gaps")


if __name__ == "__main__":
    main()
