import ast
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import PharmacyCatalogRepository
from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import (
    LearningEvidencePreimageV1,
    record_reproduced_failure,
)
from omega_engine_epistemic_immune_system.domain import thymus
from omega_engine_epistemic_immune_system.domain.value_objects import Signal1Match
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_byte_writer,
    filesystem_catalog_bytes,
)


class ProvisionalRegistry:
    def observe(self, pattern, occurrence_id, *, model_id, scaffold_digest, precedent_digest, lineage_root):
        return None

    def status(self, pattern):
        return {"pattern": pattern, "support": 3, "custody": "Provisional"}


@pytest.mark.parametrize(
    ("panel", "expected"),
    [
        (None, "candidate"),
        ((), "candidate"),
        (("result = 1",), "provisional"),
        (("return Fraction(1, 2)",), "retired"),
    ],
)
def test_promotion_requires_a_clean_panel(tmp_path, panel, expected):
    repo = PharmacyCatalogRepository(
        tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes,
    )
    preimage = LearningEvidencePreimageV1(
        prompt_id="test-prompt",
        prompt_utf8_bytes=b"Compute exactly",
        candidate_reply_bytes=b"return Fraction(1, 2)",
        failure_class="OverbroadDetector",
        failed_predicates=("false_alarm",),
        checker_id="host.public_smoke",
        checker_output_bytes=b'{"passed":false}',
    )
    antibody = record_reproduced_failure(
        prompt_id=preimage.prompt_id, preimage=preimage, target_pattern="Fraction",
        positive_fixture="result = 1", repository=repo, registry=ProvisionalRegistry(),
        self_panel=panel,
    )
    assert antibody.pharmacy_status == expected
    row = repo.load_catalog()["antibodies"][antibody.antibody_id]
    assert row["pharmacy_status"] == expected
    assert row.get("has_admission_record", False) is False


@pytest.mark.parametrize(
    ("kwargs", "code"),
    [
        ({"self_panel_id": "unknown"}, "SELF_PANEL_UNRESOLVED"),
        ({}, "SELF_PANEL_REQUIRED"),
        ({"self_panel": ()}, "SELF_PANEL_EMPTY"),
    ],
)
def test_thymus_refuses_missing_panel(kwargs, code):
    with pytest.raises(ValueError, match=f"^{code}:") as failure:
        thymus.ThymusGate(**kwargs)
    assert isinstance(failure.value, thymus.ThymusPanelRefusal)
    assert failure.value.code == code


def test_explicit_panel_is_screened_and_id_is_a_label():
    gate = thymus.ThymusGate(self_panel=("clean text",), self_panel_id="nonexistent-panel")
    assert gate.self_panel_id == "nonexistent-panel"
    assert gate.evaluate_candidate(thymus.CandidateDetector("clean")).self_tolerant is False
    assert gate.evaluate_candidate(thymus.CandidateDetector("absent")).self_tolerant is True


def test_confidence_preserves_exact_value_and_hash():
    third = Signal1Match(confidence=Fraction(1, 3))
    same = Signal1Match(confidence=Fraction(2, 6))
    near = Signal1Match(confidence=Fraction(333333333, 10**9))
    assert type(third.confidence) is Fraction
    assert third == same
    assert hash(third) == hash(same)
    assert third != near
    assert type(Signal1Match(confidence=1).confidence) is Fraction
    with pytest.raises(ValueError, match="confidence must be in"):
        Signal1Match(confidence=Fraction(1) + Fraction(1, 10**20))


@pytest.mark.parametrize("value", [0.5, 1.0, True])
def test_inexact_confidence_is_refused(value):
    with pytest.raises(TypeError, match="^EXACT_CONFIDENCE_REQUIRED:"):
        Signal1Match(confidence=value)


def test_screened_seeder_is_the_only_provisional_status_assignment():
    root = Path(__file__).resolve().parents[3]
    writers = []
    for package in (
        "omega_engine_epistemic_immune_system",
        "omega_engine_prompt_civilization",
        "omega_engine_pfp",
    ):
        for path in sorted((root / package).rglob("*.py")):
            rel = path.relative_to(root)
            if "tests" in rel.parts:
                continue
            for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
                if not isinstance(node, (ast.Assign, ast.AnnAssign)):
                    continue
                if node.value is None or ast.unparse(node.value) not in {"PharmacyStatus.PROVISIONAL.value", "'provisional'"}:
                    continue
                targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                if any(isinstance(target, ast.Subscript)
                       and isinstance(target.slice, ast.Constant)
                       and target.slice.value == "pharmacy_status" for target in targets):
                    writers.append(rel.as_posix())
    assert writers == ["omega_engine_epistemic_immune_system/domain/pharmacy_seeder.py"]
