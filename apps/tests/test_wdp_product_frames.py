"""Drift checks for the WDP product frames.

Each frame cites manuscript ids, headings and reference code; these tests fail
when any of them stops existing. AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import re
from collections.abc import Iterator
from fractions import Fraction
from pathlib import Path
from typing import get_args

import pytest
import yaml
from pydantic import ValidationError

from omega_engine_applications.wdp_products import frame_schema
from omega_engine_applications.wdp_products.frame_schema import ProductFrame
from omega_engine_applications.wdp_products.kernel.contracts import CheckReceipt, ReceiptRecord
from omega_engine_applications.wdp_products.p1_abstention_governor.contracts import (
    D03_TABLE_LABELS,
    GovernorReport,
    TerminationLabel,
    derive_label,
)
from omega_engine_applications.wdp_products.p2_provenance_gate.contracts import (
    G5Step,
    ValidationFailure,
    ValidationReport,
)
from omega_engine_applications.wdp_products.p3_guard_transfer.contracts import BreakEven
from omega_engine_applications.wdp_products.p4_observation_budget.contracts import SuiteVerdict
from omega_engine_applications.wdp_products.p5_claim_certification.contracts import (
    EvidencePointers,
    Status,
)

PRODUCT_IDS = frame_schema.PRODUCT_IDS
DIGEST = "0" * 64
WDP_ID = re.compile(r"\b(?:WDP-[A-Z0-9]+-[A-Z]*[0-9]+|GEN-WDP-[A-Z]*[0-9]+)\b")


def _repo_root() -> Path:
    here = Path(__file__).resolve()
    for candidate in (here, *here.parents):
        if (candidate / ".git").exists():
            return candidate
    raise FileNotFoundError("repository root not found")


ROOT = _repo_root()
PACKAGE = ROOT / "omega_engine_applications" / "wdp_products"


def _read(relative: Path) -> str:
    path = ROOT / relative
    assert path.is_file(), f"Preserved WDP source file missing: {path}"
    return path.read_text(encoding="utf-8")


def _headings_outside_fences(text: str) -> frozenset[str]:
    headings: set[str] = set()
    in_fence = False
    for line in text.splitlines():
        if line.startswith("```"):
            in_fence = not in_fence
        elif not in_fence and line.startswith("#"):
            headings.add(line.strip())
    return frozenset(headings)


def _strings(value: object) -> Iterator[str]:
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for item in value.values():
            yield from _strings(item)
    elif isinstance(value, (list, tuple)):
        for item in value:
            yield from _strings(item)


def _ids_in(frame: ProductFrame) -> set[str]:
    return {m for text in _strings(frame.model_dump()) for m in WDP_ID.findall(text)}


def _cited(text: str, wdp_id: str) -> bool:
    return re.search(rf"\b{re.escape(wdp_id)}\b", text) is not None


@pytest.fixture(scope="session")
def manuscript() -> str:
    return _read(frame_schema.WDP_SOURCE_EXCERPTS)


@pytest.fixture(scope="session")
def headings(manuscript: str) -> frozenset[str]:
    return _headings_outside_fences(manuscript)


@pytest.fixture(scope="session")
def frames() -> dict[str, ProductFrame]:
    return dict(frame_schema.load_all_frames(PACKAGE))


@pytest.fixture(scope="session")
def reporter_source() -> str:
    return _read(frame_schema.WDP_REFERENCE / "certified_progress/reporting.py")


# --- frames -------------------------------------------------------------------


def test_product_ids_and_folders_agree() -> None:
    assert set(get_args(frame_schema.ProductId)) == set(frame_schema.PRODUCT_FOLDERS)
    assert PRODUCT_IDS == tuple(frame_schema.PRODUCT_FOLDERS)


def test_withdrawn_frames_are_not_offered(frames: dict[str, ProductFrame]) -> None:
    offered = frame_schema.load_offered_frames(PACKAGE)
    assert tuple(offered) == frame_schema.OFFERED_PRODUCT_IDS
    assert set(offered) == {"KERNEL", "P1"}
    for pid in ("P2", "P3", "P4", "P5"):
        assert frames[pid].stage == "withdrawn"
        assert frames[pid].one_line.startswith("Withdrawn.")
    for frame in offered.values():
        assert frame.stage == "frame"


def test_every_product_has_a_frame(frames: dict[str, ProductFrame]) -> None:
    assert sorted(frames) == sorted(PRODUCT_IDS)
    for pid, frame in frames.items():
        assert frame.product_id == pid
        assert set(frame.depends_on) <= set(frames) - {pid}


@pytest.mark.parametrize("pid", PRODUCT_IDS)
def test_structured_ids_exist_in_manuscript(
    pid: str, frames: dict[str, ProductFrame], manuscript: str
) -> None:
    frame = frames[pid]
    ids = [item.wdp_id for item in frame.mechanisms]
    ids += [item.wdp_id for item in frame.fences if item.wdp_id is not None]
    ids += [item.wdp_id for item in frame.open_obligations if item.wdp_id is not None]
    missing = [wdp_id for wdp_id in ids if not _cited(manuscript, wdp_id)]
    assert missing == []


@pytest.mark.parametrize("pid", PRODUCT_IDS)
def test_every_id_in_frame_text_exists_in_manuscript(
    pid: str, frames: dict[str, ProductFrame], manuscript: str
) -> None:
    cited = _ids_in(frames[pid])
    assert cited, "a frame cites at least one WDP id"
    missing = sorted(wdp_id for wdp_id in cited if not _cited(manuscript, wdp_id))
    assert missing == []


def test_id_sweep_sees_a_retired_id_in_free_text(
    frames: dict[str, ProductFrame], manuscript: str
) -> None:
    mutated = frames["KERNEL"].model_copy(
        update={"review_corrections": ("The review cites WDP-CHS-O99, which is gone.",)}
    )
    assert "WDP-CHS-O99" in _ids_in(mutated)
    assert "WDP-CHS-O99" not in _ids_in(frames["KERNEL"])
    assert not _cited(manuscript, "WDP-CHS-O99")


@pytest.mark.parametrize("pid", PRODUCT_IDS)
def test_cited_headings_exist(
    pid: str, frames: dict[str, ProductFrame], headings: frozenset[str]
) -> None:
    missing = [ref.heading for ref in frames[pid].wdp_sections if ref.heading not in headings]
    assert missing == []


def test_headings_inside_code_fences_are_not_headings() -> None:
    text = "# Real\n```python\n# comment\n```\n## Also real\n"
    assert _headings_outside_fences(text) == {"# Real", "## Also real"}


@pytest.mark.parametrize("pid", PRODUCT_IDS)
def test_reference_code_symbols_exist(pid: str, frames: dict[str, ProductFrame]) -> None:
    for ref in frames[pid].reference_code:
        path = ROOT / frame_schema.WDP_REFERENCE / ref.path
        assert path.is_file(), ref.path
        if ref.symbol is None:
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"))
        names = {
            node.name
            for node in tree.body
            if isinstance(node, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef))
        }
        assert ref.symbol in names, f"{ref.path}::{ref.symbol}"


@pytest.mark.parametrize("pid", PRODUCT_IDS)
def test_contracts_module_is_the_folder_module(pid: str, frames: dict[str, ProductFrame]) -> None:
    folder = frame_schema.PRODUCT_FOLDERS[pid]
    assert (
        frames[pid].contracts_module == f"omega_engine_applications.wdp_products.{folder}.contracts"
    )


def test_frame_rejects_unknown_field(tmp_path: Path) -> None:
    text = (PACKAGE / "kernel" / "frame.yaml").read_text(encoding="utf-8") + "extra: 1\n"
    bad = tmp_path / "frame.yaml"
    bad.write_text(text, encoding="utf-8")
    with pytest.raises(ValidationError):
        frame_schema.load_frame(bad)


def test_frame_rejects_untyped_obligation() -> None:
    data = yaml.safe_load((PACKAGE / "kernel" / "frame.yaml").read_text(encoding="utf-8"))
    data["open_obligations"] = ["WDP-CH04-O01: free text is not an obligation record"]
    with pytest.raises(ValidationError):
        ProductFrame.model_validate(data, strict=False)


# --- kernel -------------------------------------------------------------------


def _rejected() -> CheckReceipt:
    return CheckReceipt(
        accepted=False,
        model_digest=DIGEST,
        certificate_digest=DIGEST,
        failures=("initial belief mismatch",),
    )


def _loss(*, stalled: bool) -> CheckReceipt:
    return CheckReceipt(
        accepted=True,
        model_digest=DIGEST,
        certificate_digest=DIGEST,
        claim="LOSS",
        initial_stalled=stalled,
    )


def _win(value: str, *, optimal: bool) -> CheckReceipt:
    return CheckReceipt(
        accepted=True,
        model_digest=DIGEST,
        certificate_digest=DIGEST,
        claim="WIN_OPTIMAL" if optimal else "WIN_FEASIBLE",
        initial_value=value,
    )


def test_kernel_check_receipt_shape_follows_the_reference_checker() -> None:
    base = {"model_digest": DIGEST, "certificate_digest": DIGEST}
    rejected_without_failure = {"accepted": False}
    rejected_with_claim = {"accepted": False, "failures": ("x",), "claim": "LOSS"}
    accepted_without_claim = {"accepted": True}
    accepted_with_failures = {"accepted": True, "claim": "LOSS", "initial_stalled": False}
    loss_with_value = {"accepted": True, "claim": "LOSS", "initial_stalled": False}
    loss_without_stall = {"accepted": True, "claim": "LOSS"}
    win_without_value = {"accepted": True, "claim": "WIN_OPTIMAL"}
    win_with_float = {"accepted": True, "claim": "WIN_OPTIMAL", "initial_value": "0.5"}
    win_with_stall = {"accepted": True, "claim": "WIN_FEASIBLE", "initial_value": "1"}
    bad_cases = (
        rejected_without_failure,
        rejected_with_claim,
        accepted_without_claim,
        {**accepted_with_failures, "failures": ("x",)},
        {**loss_with_value, "initial_value": "1"},
        loss_without_stall,
        win_without_value,
        win_with_float,
        {**win_with_stall, "initial_stalled": False},
    )
    for case in bad_cases:
        with pytest.raises(ValidationError):
            CheckReceipt(**base, **case)  # type: ignore[arg-type]
    assert _rejected().claim is None
    assert _loss(stalled=True).initial_stalled is True
    assert _win("7/2", optimal=False).claim == "WIN_FEASIBLE"


def test_kernel_receipt_claims_sorted_and_digests_hex() -> None:
    ReceiptRecord(
        subject="s",
        input_digest=DIGEST,
        output_digest=DIGEST,
        claim_ids=("A", "B"),
        implementation_version="0.1.0",
        receipt_digest=DIGEST,
    )
    with pytest.raises(ValidationError):
        ReceiptRecord(
            subject="s",
            input_digest=DIGEST,
            output_digest=DIGEST,
            claim_ids=("B", "A"),
            implementation_version="0.1.0",
            receipt_digest=DIGEST,
        )
    with pytest.raises(ValidationError):
        ReceiptRecord(
            subject="s",
            input_digest="ABC",
            output_digest=DIGEST,
            claim_ids=("A",),
            implementation_version="0.1.0",
            receipt_digest=DIGEST,
        )


# --- P1 -----------------------------------------------------------------------


def _report(
    label: TerminationLabel,
    check: CheckReceipt | None,
    *,
    budget: str = "5",
    policy: bool = False,
    refs: tuple[str, ...] = (),
) -> GovernorReport:
    return GovernorReport(
        label=label,
        task_admits_impossibility=policy,
        budget=budget,
        check=check,
        evidence_refs=refs,
    )


def test_p1_labels_match_the_d03_table(manuscript: str, reporter_source: str) -> None:
    section = manuscript.split("**WDP-CHS-D03.**", 1)[1].split("**WDP-CHS-N01.**", 1)[0]
    rows = re.findall(r"^\| (\w+) \| .+ \|$", section, flags=re.MULTILINE)
    table = [row for row in rows if row != "Report"]
    assert len(table) == len(D03_TABLE_LABELS)
    assert set(table) == {label.value for label in D03_TABLE_LABELS}
    assert "An invalid certificate yields RefusedCertificate" in section
    assert '"ResolvedWithinBudget"' in reporter_source
    assert set(TerminationLabel) - D03_TABLE_LABELS == {
        TerminationLabel.REFUSED_CERTIFICATE,
        TerminationLabel.RESOLVED_WITHIN_BUDGET,
    }


@pytest.mark.parametrize(
    ("check", "budget", "policy", "expected"),
    [
        (_rejected(), "5", False, TerminationLabel.REFUSED_CERTIFICATE),
        (_rejected(), "5", True, TerminationLabel.REFUSED_CERTIFICATE),
        (_loss(stalled=True), "5", True, TerminationLabel.STALLED),
        (_loss(stalled=True), "5", False, TerminationLabel.STALLED),
        (_loss(stalled=False), "5", True, TerminationLabel.IMPOSSIBLE),
        (_loss(stalled=False), "5", False, TerminationLabel.LOSING_IN_DECLARED_ARENA),
        (_win("5", optimal=True), "5", False, TerminationLabel.RESOLVED_WITHIN_BUDGET),
        (_win("11/2", optimal=True), "5", False, TerminationLabel.EXHAUSTED),
        (_win("11/2", optimal=False), "5", False, TerminationLabel.UNDETERMINED_BUDGET),
        (_win("11/2", optimal=False), "6", False, TerminationLabel.RESOLVED_WITHIN_BUDGET),
    ],
)
def test_p1_report_admits_only_the_label_d03_derives(
    check: CheckReceipt, budget: str, policy: bool, expected: TerminationLabel
) -> None:
    assert derive_label(check, budget, task_admits_impossibility=policy) is expected
    assert _report(expected, check, budget=budget, policy=policy).label is expected
    for other in TerminationLabel:
        if other in (expected, TerminationLabel.REFUSED):
            continue
        with pytest.raises(ValidationError):
            _report(other, check, budget=budget, policy=policy)


def test_p1_impossible_needs_task_policy() -> None:
    with pytest.raises(ValidationError):
        _report(TerminationLabel.IMPOSSIBLE, _loss(stalled=False), policy=False)
    _report(TerminationLabel.IMPOSSIBLE, _loss(stalled=False), policy=True)
    with pytest.raises(ValidationError):
        _report(TerminationLabel.LOSING_IN_DECLARED_ARENA, _loss(stalled=False), policy=True)
    with pytest.raises(ValidationError):  # a win is never Impossible, whatever the policy
        _report(TerminationLabel.IMPOSSIBLE, _win("1", optimal=True), policy=True)


def test_p1_refused_is_a_controller_action_not_a_certificate_verdict() -> None:
    _report(TerminationLabel.REFUSED, None, refs=("refusal_action:abort",))
    with pytest.raises(ValidationError):  # no declared refusal action
        _report(TerminationLabel.REFUSED, None)
    with pytest.raises(ValidationError):  # a rejected certificate is RefusedCertificate
        _report(TerminationLabel.REFUSED, _rejected(), refs=("refusal_action:abort",))
    with pytest.raises(ValidationError):  # every other label needs a receipt
        _report(TerminationLabel.STALLED, None)
    with pytest.raises(ValidationError):  # budget is exact rational text
        _report(TerminationLabel.STALLED, _loss(stalled=True), budget="0.5")


# --- P2 -----------------------------------------------------------------------


def _receipt(*claims: str) -> ReceiptRecord:
    return ReceiptRecord(
        subject="s",
        input_digest=DIGEST,
        output_digest=DIGEST,
        claim_ids=tuple(sorted(claims)),
        implementation_version="0.1.0",
        receipt_digest=DIGEST,
    )


def test_p2_has_twelve_g5_steps() -> None:
    assert len(G5Step) == 12


def test_p2_report_is_a_pass_with_receipt_or_a_fail_with_list() -> None:
    failure = ValidationFailure(step=G5Step.UNIT_SCALE, detail="no unit")
    assert ValidationReport(claim_id="c", receipt=_receipt("c")).emitted
    assert not ValidationReport(claim_id="c", failures=(failure,)).emitted
    with pytest.raises(ValidationError):  # neither a pass nor a fail
        ValidationReport(claim_id="c")
    with pytest.raises(ValidationError):  # both
        ValidationReport(claim_id="c", failures=(failure,), receipt=_receipt("c"))
    with pytest.raises(ValidationError):  # receipt for another claim
        ValidationReport(claim_id="c", receipt=_receipt("d"))


# --- P3 -----------------------------------------------------------------------


def test_p3_reproduces_q4_worked_example() -> None:
    def ledger(hits: int) -> BreakEven:
        return BreakEven(
            candidates=10000, hits=hits, verify_cost="1", guard_cost="1/1000", setup_cost="2"
        )

    assert ledger(12).saving() == 0
    assert not ledger(12).strict_benefit()
    assert ledger(13).saving() == Fraction(1)
    assert ledger(13).strict_benefit()
    no_gain = BreakEven(candidates=100, hits=100, verify_cost="1", guard_cost="1", setup_cost="0")
    assert not no_gain.strict_benefit()


# --- P4 -----------------------------------------------------------------------


def test_p4_feasible_verdict_names_instruments_and_a_nonnegative_cost() -> None:
    SuiteVerdict(feasible=True, suite=("i1",), cost="0")
    SuiteVerdict(feasible=False, unresolved_pairs=(("a", "b"),))
    with pytest.raises(ValidationError):  # empty suite
        SuiteVerdict(feasible=True, suite=(), cost="1")
    with pytest.raises(ValidationError):  # negative cost
        SuiteVerdict(feasible=True, suite=("i1",), cost="-3")
    with pytest.raises(ValidationError):  # float cost
        SuiteVerdict(feasible=True, suite=("i1",), cost="0.5")
    with pytest.raises(ValidationError):  # feasible yet unresolved
        SuiteVerdict(feasible=True, suite=("i1",), cost="1", unresolved_pairs=(("a", "b"),))
    with pytest.raises(ValidationError):  # infeasible without a witness
        SuiteVerdict(feasible=False)
    with pytest.raises(ValidationError):  # infeasible with a suite
        SuiteVerdict(feasible=False, suite=("i1",), unresolved_pairs=(("a", "b"),))


# --- P5 -----------------------------------------------------------------------


def test_p5_statuses_and_pointers_match_manuscript(manuscript: str) -> None:
    for status in Status:
        assert f"\\mathsf{{{status.value}}}" in manuscript
    assert len(EvidencePointers.model_fields) == 8
    assert len(EvidencePointers().missing()) == 8
