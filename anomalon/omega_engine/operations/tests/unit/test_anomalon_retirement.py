"""ANOM-INT-051: nothing outside the 099 trees depends on them, except as declared.

AuthorityEffect: None. Scans tracked ``*.py``, ``*.yml``, ``*.yaml``, ``*.json``
and ``*.toml`` files outside the two retiring trees for a line naming either
tree directory (path, dotted module, or one segment of a joined ``Path``). The
atlas keeps its own unrelated ``001_fully_governed...`` directory, so lines that
name ``omega_engine_atlas/`` are not references. A pass says no such reference
text exists outside the allowlists; it does not say the trees are unused at run
time by code that builds the names from smaller pieces.

``DEFERRED_TO_ANOM_INT_054`` lists the files that guard the trees while they
still exist (lake package roots, the shrink-only call-site debt, the harness
ledger and receipt checks, the source provenance pointer, the axiom-policy owner,
live-tree tests and CI source
provisioning). ANOM-INT-054 deletes the trees, then removes each of these
references and empties this set.
"""

from __future__ import annotations

import re
import subprocess
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[3]
RETIRING = "anomalon/omega_engine/ppo/architecture_review/099_project_anomalon/"
REFERENCE = re.compile(
    r"000_the_alpha_engine_replayable_harness|001_fully_governed_and_auditable_agentic_ai_systems"
)
UNRELATED_SAME_NAME = "omega_engine_atlas/"
SUFFIXES = (".py", ".yml", ".yaml", ".json", ".toml")
HISTORICAL_PREFIXES = (
    "anomalon/omega_engine/ppo/architecture_review/review_2026_11_02/",
    "omega_engine_library/coda_library/catalog/",
)
DEFERRED_TO_ANOM_INT_054 = frozenset(
    {
        "lean4/lean_inventory.json",
        "omega_engine/crates_rs/alpha_engine/Cargo.toml",
        "scripts/test_check_lean_toolchain_policy.py",
        "anomalon/omega_engine/operations/use_cases/cicd/pr_fast_gate.py",
        "anomalon/omega_engine/operations/tests/unit/test_lazy_estate_exports.py",
        "anomalon/omega_engine/operations/use_cases/cicd/provider_channel_contract.json",
        "omega_engine_woland/tests/providers/openrouter_call_site_debt.json",
        "anomalon/omega_engine/operations/tests/unit/test_alpha_harness_ledger_resolves.py",
        "anomalon/omega_engine/operations/tests/unit/test_alpha_receipt_twin.py",
        "anomalon/omega_engine/operations/tests/packaging/test_paper_foundational_axiom_policy.py",
        "anomalon/omega_engine/operations/tests/unit/test_anomalon_retirement.py",
    }
)


def tracked_reference_candidates() -> list[str]:
    listing = subprocess.run(
        [
            "git",
            "-C",
            str(REPOSITORY),
            "grep",
            "-a",
            "-l",
            "-z",
            "-E",
            REFERENCE.pattern,
            "--",
            *(f"*{suffix}" for suffix in SUFFIXES),
        ],
        capture_output=True,
        check=False,
    )
    if listing.returncode not in (0, 1):
        listing.check_returncode()
    return [path for path in listing.stdout.decode("utf-8").split("\0") if path]


def in_scope(path: str) -> bool:
    return (
        path.endswith(SUFFIXES)
        and not path.startswith(RETIRING)
        and not path.startswith(HISTORICAL_PREFIXES)
        and "/receipts/" not in f"/{path}"
    )


def referencing_files() -> list[str]:
    hits: list[str] = []
    for path in tracked_reference_candidates():
        if not in_scope(path) or not (REPOSITORY / path).is_file():
            continue
        text = (REPOSITORY / path).read_text(encoding="utf-8", errors="replace")
        if any(
            REFERENCE.search(line) and UNRELATED_SAME_NAME not in line for line in text.splitlines()
        ):
            hits.append(path)
    return sorted(hits)


def test_no_external_references_to_retired_trees() -> None:
    undeclared = [path for path in referencing_files() if path not in DEFERRED_TO_ANOM_INT_054]
    assert undeclared == [], "cut these references (ANOM-INT-051) or move them to 054"


def test_deferred_references_are_live() -> None:
    """A deferred entry that no longer references the trees must leave the set."""
    hits = set(referencing_files())
    stale = sorted(
        path
        for path in DEFERRED_TO_ANOM_INT_054
        if (REPOSITORY / path).is_file() and path not in hits
    )
    assert stale == []


def test_reference_scan_uses_tracked_working_tree_bytes(tmp_path, monkeypatch) -> None:
    reference = "000_the_alpha_engine_replayable_harness"
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    (tmp_path / "tracked.py").write_text("# before the edit\n", encoding="utf-8")
    (tmp_path / "binary.json").write_bytes(b"\0" + reference.encode())
    (tmp_path / "untracked.py").write_text(reference, encoding="utf-8")
    subprocess.run(
        ["git", "-C", str(tmp_path), "add", "--", "tracked.py", "binary.json"],
        check=True,
    )
    (tmp_path / "tracked.py").write_text(reference, encoding="utf-8")
    monkeypatch.setitem(referencing_files.__globals__, "REPOSITORY", tmp_path)
    assert referencing_files() == ["binary.json", "tracked.py"]
