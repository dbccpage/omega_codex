"""ANOM-INT-050: the 099 Lean sources moved into lean4/ are byte copies.

AuthorityEffect: None. The pins are the sha256 digests of the ten source files
at commit 5b2555d81, under
anomalon/omega_engine/ppo/architecture_review/099_project_anomalon/{000,001}_*/lean4.
A pass shows the moved bytes equal those blobs; it does not show that Lean
elaborates them (that is the `lake build` receipt in the pull request).
"""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

import pytest

REPOSITORY = Path(__file__).resolve().parents[3]
LEAN = REPOSITORY / "lean4" / "research_programs"
SOURCE_COMMIT = "5b2555d81"
# Whole-word escapes, a leading `axiom` declaration, or an unsafe/partial def.
# Prose such as "the unsafe trace" in a docstring is not an escape.
ESCAPE = re.compile(r"\b(?:sorry|admit)\b|^\s*axiom\s|\b(?:unsafe|partial)\s+def\b")

PINS = {
    "alpha_engine/AlphaEngine/Kernel.lean": "7157ee011c1b92f173feb68dd7e85ac7aa4688d2dd9f2fad14c1c1ecd5d0250f",
    "alpha_engine/AlphaEngine/Grades.lean": "b9020f0c359ce51473e841b6fe8f0514e2bddb577c47276d182db127e944efea",
    "alpha_engine/AlphaEngine/Phases.lean": "5fc542e29a6f2b92589d7be58d1e7c357aab976c0d88a0826a285f81edd55bf8",
    "alpha_engine/AlphaEngine/Branch.lean": "b60070dd9b0a0ae764b644c63e543bf741cc8a92c687dc141334916eb526a354",
    "alpha_engine/AlphaEngine/Lift.lean": "cc34f351614394a5edee2316be58111f35ad445e8f390fcd864144eb34dd7ff3",
    "compositional_assurance/CompositionalAssurance/Basic.lean": "e7a7c0441d1ddce8d7aca74c02bde349a659cfbdd041b48882e62955be3e4380",
    "compositional_assurance/CompositionalAssurance/EvaluatedPathKernel.lean": "a28cd15b5fbbea13f650613f1f208b325fd8cd8d7aa5aa2bd2c12101021d8a22",
    "compositional_assurance/CompositionalAssurance/CarrierCollision.lean": "3f4ba6a97fb7ee6d64b278fa09716420e429721b170e4bca806b403f6a51603a",
    "compositional_assurance/CompositionalAssurance/MasterSoundness.lean": "46cf78b76b1cd5963679001e0c88e6ff8f2b94028aed68541b191840c73bc3c2",
    "compositional_assurance/CompositionalAssurance/AgentComposition.lean": "63bd70c18e92094c1717bd2ce787fb8852cc55f00876d2ccd75ced2e9bbe7535",
}


@pytest.mark.parametrize("relative", sorted(PINS))
def test_moved_lean_sources_match_retained_digests(relative: str) -> None:
    path = LEAN / relative
    assert path.is_file(), f"{relative} missing (moved from the 099 tree at {SOURCE_COMMIT})"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == PINS[relative]


def test_lakefile_declares_both_moved_libraries_off_the_default_target() -> None:
    lakefile = (REPOSITORY / "lean4" / "lakefile.lean").read_text(encoding="utf-8")
    for library, src_dir in (
        ("AlphaEngineFormal", "research_programs/alpha_engine"),
        ("CompositionalAssurance", "research_programs/compositional_assurance"),
    ):
        header = f"lean_lib «{library}» where\n  srcDir := \"{src_dir}\""
        start = lakefile.index(header)
        preceding = lakefile[:start].rstrip().splitlines()[-1]
        assert preceding != "@[default_target]", library


def test_moved_trees_hold_no_escape_hatch_tokens() -> None:
    offenders = [
        f"{path.relative_to(REPOSITORY).as_posix()}:{number}"
        for root in ("alpha_engine", "compositional_assurance")
        for path in sorted((LEAN / root).rglob("*.lean"))
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1)
        if ESCAPE.search(line)
    ]
    assert offenders == []
