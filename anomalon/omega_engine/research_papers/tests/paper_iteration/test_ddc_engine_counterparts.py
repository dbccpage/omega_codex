"""Every engine counterpart named by the DDC deposit exists in the Rust crate.

The deposit under ``research/omega_engine_discrete_deformation_calculus`` is
hermetic, so it cannot check the engine itself. This test reads its
``docs/claim_code_map.yaml`` and requires each ``module::Name[::Member]`` to be
declared in ``omega_engine/crates_rs/omega_wdp/src/ddc`` (the archived claim map still names
the former crate ``omega_discrete_deformation_calculus``).
A renamed engine symbol then fails here instead of leaving a dead reference in
the paper. AuthorityEffect: None.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest
import yaml

REPO_ROOT = Path(__file__).resolve().parents[3]
CLAIM_MAP = (
    REPO_ROOT
    / "anomalon/omega_engine/research_papers/infrastructure/workbench/reference_sources"
    / "discrete_deformation_calculus_package/docs/claim_code_map.yaml"
)
CRATE_SRC = REPO_ROOT / "omega_engine" / "crates_rs" / "omega_wdp" / "src" / "ddc"
DECLARATION = r"\b(?:pub\s+)?(?:fn|struct|enum|const|trait|type|static)\s+{name}\b"


def _counterparts() -> list[tuple[str, str]]:
    if not CLAIM_MAP.is_file():
        pytest.skip(f"Claim map {CLAIM_MAP} not found")
    data = yaml.safe_load(CLAIM_MAP.read_text(encoding="utf-8"))
    assert data["engine_crate"] == "omega_discrete_deformation_calculus"
    return [(claim["id"], ref) for claim in data["claims"] for ref in claim["engine"]]


def _declared(source: str, name: str) -> bool:
    return re.search(DECLARATION.format(name=re.escape(name)), source) is not None


def _member(source: str, member: str) -> bool:
    # An enum variant (``Name {``, ``Name(`` or ``Name,``) or a method (``fn name``).
    return (
        re.search(rf"^\s*{re.escape(member)}\b\s*[{{(,]", source, re.MULTILINE) is not None
        or _declared(source, member)
    )


def test_the_claim_map_names_engine_counterparts() -> None:
    assert len(_counterparts()) >= 10, "an empty counterpart list would pass while checking nothing"


def test_every_named_engine_counterpart_exists() -> None:
    missing = []
    for claim_id, ref in _counterparts():
        module, *path = ref.split("::")
        source_file = CRATE_SRC / f"{module}.rs"
        if not source_file.is_file():
            missing.append(f"{claim_id}: {ref} (no module {module}.rs)")
            continue
        source = source_file.read_text(encoding="utf-8")
        name, *member = path
        if not _declared(source, name):
            missing.append(f"{claim_id}: {ref} ({name} not declared)")
        elif member and not _member(source, member[0]):
            missing.append(f"{claim_id}: {ref} ({member[0]} not found)")
    assert not missing, "dead engine references in the DDC deposit: " + "; ".join(missing)


def test_a_renamed_symbol_would_be_caught() -> None:
    source = (CRATE_SRC / "op_verification.rs").read_text(encoding="utf-8")
    assert _declared(source, "verify_step")
    assert not _declared(source, "verify_step_renamed")
    assert _member(source, "TerminalizedOpenResidual")
    assert not _member(source, "TerminalizedClosedResidual")
