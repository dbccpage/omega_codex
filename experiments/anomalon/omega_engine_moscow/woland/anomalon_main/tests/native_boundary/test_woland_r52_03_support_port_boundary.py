"""Literal transport controls; no native/provider work during collection."""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path

import pytest


def test_domain_native_has_no_concrete_os_import_or_construction():
    root = next(parent for parent in Path(__file__).resolve().parents if (parent / 'pyproject.toml').is_file())
    tree = ast.parse((root / 'omega_engine_woland/domain/native.py').read_bytes())
    imports = [node.module or '' for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)]
    assert not any((name.startswith('omega_engine_operating_system') for name in imports))
    assert not any((isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and (node.func.id == 'RustSymbolGameHost') for node in ast.walk(tree)))

class LiteralPort:

    def __init__(self, response):
        self.response = response
        self.calls = []

    def invoke_runtime_with_file(self, action, payload, *, file_action):
        self.calls.append((action, payload, file_action))
        return self.response

def test_supplied_transport_receives_exact_wire_arguments():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain import native
    port = LiteralPort(Ok({'success': True, 'result': {'refusal': None, 'outcome': {'literal': 7}}}))
    result = native.invoke(port, 'literal_operation', source='exact')
    assert result.value == {'literal': 7}
    assert port.calls == [('woland_support', {'operation': 'literal_operation', 'source': 'exact'}, 'woland_support_file')]

def test_transport_err_identity_is_preserved():
    from omega_engine_operations.domain.rop.result import Err, Refusal
    from omega_engine_woland.domain import native
    refusal = Err(Refusal('HOST_LITERAL', 'unchanged', 'fixture'))
    port = LiteralPort(refusal)
    assert native.invoke(port, 'literal_operation') is refusal

def test_unsuccessful_envelope_keeps_typed_dispatch_refusal():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain import native
    port = LiteralPort(Ok({'success': False, 'error': 'literal failure'}))
    result = native.invoke(port, 'literal_operation')
    assert (result.error.code, result.error.message, result.error.locus) == ('WOLAND_NATIVE_DISPATCH_FAILED', 'literal failure', 'omega_engine_woland.domain.native')

@pytest.mark.parametrize('include,locus,expected', ((False,None,'omega_engine_woland.domain.native'),(True,'',''),(True,None,None),(True,'fixture.locus','fixture.locus')), ids=('omitted-locus','empty-locus','none-locus','explicit-locus'))
def test_nested_refusal_fields_are_preserved(include, locus, expected):
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain import native
    error = {'code': 'LITERAL_REFUSAL', 'message': 'exact text'}
    if include:
        error['locus'] = locus
    port = LiteralPort(Ok({'success': True, 'result': {'refusal': error}}))
    result = native.invoke(port, 'literal_operation')
    assert (result.error.code, result.error.message, result.error.locus) == ('LITERAL_REFUSAL', 'exact text', expected)

@pytest.mark.parametrize('code,expected', (('WOLAND_EVIDENCE_TYPE_ERROR', TypeError), ('OTHER', ValueError)), ids=('type-refusal', 'value-refusal'))
def test_value_preserves_exception_translation(code, expected):
    from omega_engine_operations.domain.rop.result import Err, Refusal
    from omega_engine_woland.domain import native
    with pytest.raises(expected, match='^literal message$'):
        native.value(LiteralPort(Err(Refusal(code, 'literal message', 'fixture'))), 'literal_operation')

def test_value_returns_literal_success_and_requires_explicit_port():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain import native
    port = LiteralPort(Ok({'success': True, 'result': {'refusal': None, 'outcome': [1, 'two']}}))
    assert native.value(port, 'literal_operation') == [1, 'two']
    with pytest.raises(TypeError, match='native_port'):
        native.invoke(operation='literal_operation')

def test_pure_wire_json_fraction_tuple_unicode_literal():
    from omega_engine_woland.domain.native import wire_json
    assert wire_json({'x': (Fraction(2, 3), 'λ')}) == '{"x": ["2/3", "λ"]}'

def test_each_outer_invoke_acquires_one_host(monkeypatch):
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.infrastructure import native
    made = []

    class Host:

        def __init__(self):
            made.append(self)

        def invoke_runtime_with_file(self, action, payload, *, file_action):
            return Ok({'success': True, 'result': {'refusal': None, 'outcome': payload['operation']}})
    monkeypatch.setattr(native, 'RustSymbolGameHost', Host)
    assert native.invoke('first').value == 'first'
    assert native.value('second') == 'second'
    assert len(made) == 2 and made[0] is not made[1]


@pytest.mark.parametrize("key", ("native", "native_port"), ids=("native-wire-key", "native-port-wire-key"))
def test_positional_port_does_not_capture_wire_payload_keys(key):
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain import native
    port = LiteralPort(Ok({"success": True, "result": {"refusal": None, "outcome": 7}}))
    assert native.invoke(port, "literal", **{key: "wire-data"}).value == 7
    assert port.calls == [("woland_support", {"operation": "literal", key: "wire-data"}, "woland_support_file")]


def test_operation_keyword_collision_remains_a_call_type_error():
    from omega_engine_woland.domain import native
    with pytest.raises(TypeError, match="operation"):
        native.invoke(object(), "literal", **{"operation": "second"})


def test_wire_json_dataclass_has_only_its_original_data_fields():
    from dataclasses import dataclass

    from omega_engine_woland.domain.native import wire_json
    @dataclass(frozen=True)
    class Literal:
        amount: Fraction
    assert wire_json(Literal(Fraction(2, 3))) == '{"amount": "2/3"}'


def test_operation_keyword_success_remains_accepted():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain import native
    port = LiteralPort(Ok({"success": True, "result": {"refusal": None, "outcome": 7}}))
    assert native.invoke(port, operation="literal").value == 7
    assert port.calls == [("woland_support", {"operation": "literal"}, "woland_support_file")]


def test_journal_helper_forwards_the_supplied_port():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain.bout_journal import unterminated_bouts
    port = LiteralPort(Ok({"success": True, "result": {"refusal": None, "outcome": []}}))
    assert unterminated_bouts((), native_support=port) == ()
    assert port.calls == [("woland_support", {"operation": "unterminated", "entries": []}, "woland_support_file")]


def test_evidence_helpers_forward_exact_literal_inputs():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain.evidence import parse_checker_receipt, parse_structured_critique
    port = LiteralPort(Ok({"success": True, "result": {"refusal": None, "outcome": {
        "verdict": "ACCEPTED", "candidate_content_sha256": "sha256:" + "a" * 64,
        "checker_id": "literal-checker", "candidate_id": "literal-candidate"}}}))
    assert parse_checker_receipt(b"literal", native_support=port).checker_id == "literal-checker"
    assert port.calls == [("woland_support", {"operation": "checker_receipt", "receipt_hex": "6c69746572616c"}, "woland_support_file")]
    port.response = Ok({"success": True, "result": {"refusal": None, "outcome": {
        "status": "STRUCTURED", "blocking": False, "counterexample": "", "challenge_kind": "COUNTERMODEL", "parse_error": ""}}})
    assert parse_structured_critique("literal critique", native_support=port).blocking is False
    assert port.calls[-1] == ("woland_support", {"operation": "critique", "reply": "literal critique"}, "woland_support_file")


def test_prompt_family_helpers_forward_port_without_serializing_it():
    import json
    from dataclasses import asdict

    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain.prompt_family import PromptFamilyV1, ShapeV1, validate_family
    port = LiteralPort(Ok({"success": True, "result": {"refusal": None, "outcome": {
        "byte_bucket": 1, "line_bucket": 2, "fence_count": 0, "question_count": 1}}}))
    shape = ShapeV1.from_text("literal?", native_support=port)
    assert asdict(shape) == {"byte_bucket": 1, "line_bucket": 2, "fence_count": 0, "question_count": 1}
    family = PromptFamilyV1((), (), (), (), None)
    port.response = Ok({"success": True, "result": {"refusal": None, "outcome": None}})
    assert validate_family(family, native_support=port).value is family
    assert port.calls[0] == ("woland_support", {"operation": "family_shape", "text": "literal?"}, "woland_support_file")
    assert json.loads(port.calls[1][1]["family_json"]) == {"readers": [], "nodes": [], "calls": [], "steps": [], "terminal": None}
    assert port.calls[1][0] == "woland_support" and port.calls[1][2] == "woland_support_file"


def test_intergate_pure_path_keeps_optional_support_and_separate_gate_callable():
    from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator
    def gate(*args):
        return {"literal": True}
    owner = IntergateEvaluator(specs={}, native_evaluator=gate)
    assert owner._native_evaluator is gate and owner._native_support is None
    result = owner.evaluate_transition("unknown", {})
    assert result.status == "BLOCKED"


def test_intergate_terminal_support_refuses_missing_port_without_fallback():
    from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator
    payload = {"checker_receipt_hex": "7b7d", "candidate_content": "literal", "checker_receipt_verdict": "ACCEPTED"}
    result = IntergateEvaluator().evaluate_transition("PFP-IG-10-TERMINAL-REALITY-TETHER", payload)
    assert (result.status, result.refusal_code) == ("BLOCKED", "INTERGATE_NATIVE_UNAVAILABLE")


def test_intergate_malformed_raw_receipt_is_refused_by_the_native_owner():
    from omega_engine_woland.domain.intergates.cogwar_shield import FOUR_PART_SUMMARY_HEADERS
    from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator
    from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
    summary = "\n".join(f"{header}\nliteral" for header in FOUR_PART_SUMMARY_HEADERS)
    payload = {"checker_receipt_hex": "6e6f742d6a736f6e", "candidate_content": "literal",
               "checker_receipt_verdict": "ACCEPTED", "candidate_summary_text": summary}
    result = IntergateEvaluator(native_support=DefaultNativeOperationPort()).evaluate_transition(
        "PFP-IG-10-TERMINAL-REALITY-TETHER", payload)
    assert result.refusal_code in ("CHECKER_RECEIPT_MALFORMED", "INTERGATE_PAYLOAD_INVALID"), result


def test_journal_usecase_reuses_injected_port():
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.use_cases.bout_recovery import inspect_bout_journal
    class Journal:
        def read_all(self):
            return Ok(())
    port = LiteralPort(Ok({"success": True, "result": {"refusal": None, "outcome": []}}))
    result = inspect_bout_journal(Journal(), native_support=port)
    assert result.value.total_entries == 0 and result.value.unfinished_bouts == ()
    assert port.calls == [("woland_support", {"operation": "unterminated", "entries": []}, "woland_support_file")]


@pytest.mark.parametrize(
    "candidate,declared_verdict,expected",
    (
        ("literal", "ACCEPTED", "PASS"),
        ("changed literal", "ACCEPTED", "CHECKER_RECEIPT_CANDIDATE_MISMATCH"),
        ("literal", "REJECTED", "RECEIPT_NOT_ACCEPTED"),
    ),
    ids=("bound", "candidate-mismatch", "verdict-mismatch"),
)
def test_intergate_literal_port_preserves_terminal_binding(candidate, declared_verdict, expected):
    from omega_engine_woland.domain.intergates.cogwar_shield import FOUR_PART_SUMMARY_HEADERS
    from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator
    from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort

    raw = b'{"verdict":"ACCEPTED","candidate_content_sha256":"sha256:829f8d848b44fa3098194754af5b60e2fb1517b0195956841beb6cac9bc68067","checker_id":"literal-checker"}'
    summary = "\n".join(f"{header}\nliteral" for header in FOUR_PART_SUMMARY_HEADERS)
    payload = {"checker_receipt_hex": raw.hex(), "candidate_content": candidate,
               "checker_receipt_verdict": declared_verdict, "candidate_summary_text": summary}
    result = IntergateEvaluator(native_support=DefaultNativeOperationPort()).evaluate_transition(
        "PFP-IG-10-TERMINAL-REALITY-TETHER", payload)
    assert (result.refusal_code or result.status) == expected, result
