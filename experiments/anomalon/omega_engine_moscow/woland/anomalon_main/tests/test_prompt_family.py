"""Prompt family types, validator, and ledger replay. Pure; no network."""

from __future__ import annotations

from dataclasses import replace

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.prompt_family import (
    CallRecordV1,
    DomainLabelV1,
    FitnessV1,
    OperadOpRefV1,
    PromptFamilyV1,
    PromptNodeV1,
    ReaderV1,
    RepairStepV1,
    ShapeV1,
    TerminalV1,
    family_links,
    text_digest,
    validate_family,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.prompt_family_replay import family_from_ledger

READER_A = ReaderV1("a/x", "openrouter", "Koroviev", "strong", "sha256:cfg")
READER_B = replace(READER_A, model="b/y")
ROOT = PromptNodeV1(text_digest("fix this"), "root", ShapeV1.from_text("fix this", native_support=DefaultNativeOperationPort()))


def _call(reader: ReaderV1 = READER_A, outcome: str = "OK") -> CallRecordV1:
    return CallRecordV1("b1", "sha256:req", reader.digest(), 0, outcome, 10)


def _child(reader: ReaderV1 = READER_A, digest: str = "sha256:reply") -> PromptNodeV1:
    return PromptNodeV1(digest, "repaired_from", None, ROOT.node_id, reader.digest())


def _step(child: PromptNodeV1, call: CallRecordV1, **fit) -> RepairStepV1:
    return RepairStepV1(ROOT.node_id, child.node_id, "R", "Open", "Exact", (call.call_id,), FitnessV1(10, 1, 1, **fit))


def _family(**over) -> PromptFamilyV1:
    call, child = _call(), _child()
    base = dict(
        readers=(READER_A,),
        nodes=(ROOT, child),
        calls=(call,),
        steps=(_step(child, call),),
        terminal=TerminalV1("TypedResidual", "NO_EXTERNAL_CHECKER_RUN"),
    )
    base.update(over)
    return PromptFamilyV1(**base)


def _code(family: PromptFamilyV1) -> str:
    result = validate_family(family, native_support=DefaultNativeOperationPort())
    return result.error.code if isinstance(result, Err) else "OK"


def test_valid_family_and_reader_dependent_identity():
    assert _code(_family()) == "OK"
    assert _child(READER_A).node_id != _child(READER_B).node_id
    assert READER_A.digest() != READER_B.digest()
    assert ShapeV1.from_text("a?\n```x```", native_support=DefaultNativeOperationPort()).question_count == 1
    assert _call().truncated is None and replace(_call(), finish_reason="length").truncated is True
    assert replace(_call(), finish_reason="stop").truncated is False
    assert _call().defect is None and _call(outcome="MALFORMED").defect == "MALFORMED"


def test_structure_refusals():
    child = _child()
    bad_root = replace(ROOT, parent_id="x")
    orphan = replace(child, parent_id="missing")
    cases = {
        "FAMILY_RELATION": _family(nodes=(ROOT, replace(child, relation="weird"))),
        "FAMILY_NODE_DUPLICATE": _family(nodes=(ROOT, child, child)),
        "FAMILY_ROOT_PARENT": _family(nodes=(bad_root, child)),
        "FAMILY_UNKNOWN_READER": _family(readers=()),
        "FAMILY_ROOT_COUNT": _family(nodes=(child,)),
        "FAMILY_PARENT_MISSING": _family(nodes=(ROOT, orphan)),
        "FAMILY_STEP_NODE_MISSING": _family(steps=(replace(_family().steps[0], output_node_id="nope"),)),
        "FAMILY_STEP_CALL_MISSING": _family(steps=(replace(_family().steps[0], call_ids=("nope",)),)),
        "FAMILY_DDC_LETTER": _family(steps=(replace(_family().steps[0], ddc_letter="Z"),)),
        "FAMILY_RESIDUAL_COLOUR": _family(steps=(replace(_family().steps[0], residual_after="Teal"),)),
        "FAMILY_CALL_DUPLICATE": _family(calls=(_call(), _call())),
        "FAMILY_COST": _family(calls=(replace(_call(), cost_microusd=-1),)),
    }
    for code, family in cases.items():
        assert _code(family) == code, code


def test_cycle_is_refused():
    a = PromptNodeV1("sha256:a", "contains", None, "placeholder")
    b = PromptNodeV1("sha256:b", "contains", None, a.node_id)
    a2 = replace(a, parent_id=b.node_id)
    assert _code(_family(nodes=(ROOT, a2, b), steps=(), calls=())) == "FAMILY_CYCLE" or _code(
        _family(nodes=(ROOT, a2, b), steps=(), calls=())
    ) == "FAMILY_PARENT_MISSING"


def test_labels_are_proposals_until_checked():
    child = _child()
    for label, code in [
        (DomainLabelV1("oncology", READER_A.digest(), "checked"), "FAMILY_LABEL_UNCHECKED"),
        (DomainLabelV1("oncology", READER_A.digest(), "proposed", "rcpt"), "FAMILY_LABEL_STATUS"),
        (DomainLabelV1("oncology", READER_A.digest(), "weird"), "FAMILY_LABEL_STATUS"),
        (DomainLabelV1("oncology", "sha256:ghost"), "FAMILY_UNKNOWN_READER"),
    ]:
        labelled = replace(child, domain_labels=(label,))
        step = replace(_family().steps[0], output_node_id=labelled.node_id)
        assert _code(_family(nodes=(ROOT, labelled), steps=(step,))) == code
    good = replace(child, domain_labels=(DomainLabelV1("physics", READER_A.digest(), "checked", "rcpt"),))
    step = replace(_family().steps[0], output_node_id=good.node_id)
    assert _code(_family(nodes=(ROOT, good), steps=(step,))) == "OK"


def test_fitness_needs_an_external_checker():
    child, call = _child(), _call()

    def with_fit(**fit):
        return _family(steps=(_step(child, call, **fit),))

    assert _code(with_fit(checker_verdict="ACCEPT")) == "FAMILY_CHECKER_MISSING"
    assert _code(with_fit(checker_verdict="ACCEPT", checker_id=READER_A.digest())) == "FAMILY_FITNESS_CIRCULAR"
    assert _code(with_fit(checker_verdict="ACCEPT", checker_id="pytest:t1")) == "OK"
    assert _code(with_fit(checker_verdict="MAYBE")) == "FAMILY_VERDICT"
    assert _code(with_fit(checker_id="pytest:t1")) == "FAMILY_VERDICT"


def test_terminal_rules():
    accepted = _family(steps=(_step(_child(), _call(), checker_verdict="ACCEPT", checker_id="pytest:t1"),))
    # Repaired also needs a receipt on the final step (slice 4b).
    assert _code(replace(accepted, terminal=TerminalV1("Repaired", "ok"))) == "FAMILY_REPAIRED_UNEVIDENCED"
    evidenced = replace(accepted, steps=(replace(accepted.steps[0], evidence=(RECEIPT,)),))
    assert _code(replace(evidenced, terminal=TerminalV1("Repaired", "ok"))) == "OK"
    assert _code(_family(terminal=TerminalV1("Repaired", "ok"))) == "FAMILY_REPAIRED_UNSUPPORTED"
    assert _code(_family(terminal=TerminalV1("Repaired", "ok"), steps=())) == "FAMILY_REPAIRED_UNSUPPORTED"
    assert _code(_family(terminal=None)) == "FAMILY_NO_TERMINAL"
    assert _code(_family(terminal=TerminalV1("Won", "x"))) == "FAMILY_TERMINAL_KIND"
    assert _code(_family(terminal=TerminalV1("TypedResidual", " "))) == "FAMILY_TERMINAL_DETAIL"
    assert _code(_family(terminal=TerminalV1("BudgetExhausted", "money"))) == "FAMILY_TERMINAL_DETAIL"
    assert _code(_family(terminal=TerminalV1("BudgetExhausted", "BUDGET_BOUT_EXCEEDED"))) == "OK"


def _row(**over):
    row = {
        "bout_id": "b1", "seat_id": "Koroviev", "tier": "strong", "model": "a/x", "router": "openrouter",
        "config_digest": "sha256:cfg", "request_digest": "sha256:req", "leg_index": 0, "outcome": "OK",
        "cost_microusd": 120, "cost_source": "provider_receipt", "input_tokens": 100, "output_tokens": 50,
        "max_tokens": 1024, "finish_reason": "stop", "ddc_letter": "R", "residual_colour": "Open",
        "reply_digest": "sha256:reply1",
    }
    row.update(over)
    return row


def test_replay_builds_nodes_steps_and_keeps_failures_as_data():
    rows = [
        _row(),
        _row(leg_index=1, outcome="MALFORMED", ddc_letter=None, residual_colour=None, reply_digest="sha256:reply2"),
        _row(leg_index=2, outcome="TRANSPORT_ERROR", cost_microusd=0, reply_digest=None),
        _row(leg_index=3, outcome="INPUT_TOO_LARGE", model=None, router=None, cost_microusd=0, reply_digest=None),
        _row(bout_id="other"),
    ]
    facts = {"a/x": {"params_billion": 70, "open_weights": True}}
    result = family_from_ledger(bout_id="b1", prompt_text="fix this?", rows=rows, model_facts=facts, native_support=DefaultNativeOperationPort())
    assert isinstance(result, Ok), result
    fam = result.value
    assert len(fam.calls) == 4 and len(fam.steps) == 2 and len(fam.nodes) == 3
    assert {c.outcome for c in fam.calls} == {"OK", "MALFORMED", "TRANSPORT_ERROR", "INPUT_TOO_LARGE"}
    assert all(s.fitness.checker_verdict == "NOT_MEASURED" for s in fam.steps)
    assert fam.terminal == TerminalV1("TypedResidual", "NO_EXTERNAL_CHECKER_RUN")
    reader = next(r for r in fam.readers if r.model == "a/x")
    assert reader.params_billion == 70 and reader.open_weights is True and reader.temperature is None
    assert any(r.model == "unrouted" for r in fam.readers)


def test_replay_old_ledger_rows_without_reply_digest_yield_calls_only():
    row = _row(reply_digest=None, finish_reason=None, ddc_letter=None, residual_colour=None)
    row.pop("reply_digest")
    fam = family_from_ledger(bout_id="b1", prompt_text="p", rows=[row], native_support=DefaultNativeOperationPort()).value
    assert len(fam.calls) == 1 and fam.steps == () and len(fam.nodes) == 1
    assert fam.readers[0].params_billion is None


def test_replay_same_reply_twice_reuses_node_and_empty_bout_refuses():
    rows = [_row(), _row(leg_index=1)]
    fam = family_from_ledger(bout_id="b1", prompt_text="p", rows=rows, native_support=DefaultNativeOperationPort()).value
    assert len(fam.nodes) == 2 and len(fam.steps) == 2
    refused = family_from_ledger(bout_id="none", prompt_text="p", rows=rows, native_support=DefaultNativeOperationPort())
    assert isinstance(refused, Err) and refused.error.code == "FAMILY_NO_CALLS"


def test_replay_custom_terminal_is_validated():
    result = family_from_ledger(
        bout_id="b1", prompt_text="p", rows=[_row()], terminal=TerminalV1("Repaired", "claimed")
    , native_support=DefaultNativeOperationPort())
    assert isinstance(result, Err) and result.error.code == "FAMILY_REPAIRED_UNSUPPORTED"


@pytest.mark.parametrize("cost", [None, True, "0", 0.5, -1])
def test_replay_does_not_fabricate_or_coerce_billing(cost):
    result = family_from_ledger(bout_id="b1", prompt_text="p", rows=[_row(cost_microusd=cost)], native_support=DefaultNativeOperationPort())
    assert isinstance(result, Err)
    assert result.error.code == ("FAMILY_COST_UNOBSERVED" if cost is None else "FAMILY_COST")


def test_replay_missing_billing_is_not_a_free_call():
    row = _row()
    del row["cost_microusd"]
    result = family_from_ledger(bout_id="b1", prompt_text="p", rows=[row], native_support=DefaultNativeOperationPort())
    assert isinstance(result, Err) and result.error.code == "FAMILY_COST_UNOBSERVED"


@pytest.mark.parametrize("text", ["", "x" * 1000, "a\nb\nc?"])
def test_shape_is_deterministic(text):
    assert ShapeV1.from_text(text, native_support=DefaultNativeOperationPort()) == ShapeV1.from_text(text, native_support=DefaultNativeOperationPort())
    assert ShapeV1.from_text(text, native_support=DefaultNativeOperationPort()).digest() == ShapeV1.from_text(text, native_support=DefaultNativeOperationPort()).digest()


RECEIPT = "sha256:" + "1" * 64
CATALOG = "sha256:" + "2" * 64


def test_links_resolve_each_step_and_refuse_malformed_receipts():
    linked_step = replace(
        _step(_child(), _call(), checker_verdict="ACCEPT", checker_id="pytest:t1"),
        operad_op=OperadOpRefV1(CATALOG, "AP_PROMPT_001"),
        evidence=(RECEIPT,),
    )
    family = _family(steps=(linked_step,), terminal=TerminalV1("Repaired", "ok"))
    links = family_links(family, native_support=DefaultNativeOperationPort())
    assert isinstance(links, Ok), links
    assert links.value["status"] == "LINKED"
    assert links.value["steps"][0]["operad_op"] == {"catalog_sha256": CATALOG, "op_id": "AP_PROMPT_001"}
    bare = family_links(_family(), native_support=DefaultNativeOperationPort())
    assert isinstance(bare, Ok), bare
    assert bare.value["status"] == "UNLINKED"
    assert "operad_op" in bare.value["steps"][0]["missing"]
    bad = replace(family, steps=(replace(linked_step, evidence=("sha256:short",)),))
    assert _code(bad) == "FAMILY_EVIDENCE"
