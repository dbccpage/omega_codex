"""Axiom census refusal controls. AuthorityEffect: None."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import shutil

PKG = Path(__file__).resolve().parents[2]


def _verify():
    spec = importlib.util.spec_from_file_location('governed_ai_verify', PKG / 'verify.py')
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_axiom_allowlist_is_exactly_two() -> None:
    assert _verify().ALLOWED_AXIOMS == {'propext', 'Quot.sound'}


def test_axiom_committed_report_passes(capsys) -> None:
    assert _verify().check_axiom_report(PKG) is True
    assert 'axioms outside' not in capsys.readouterr().out


def test_axiom_report_naming_classical_choice_is_refused(tmp_path, capsys) -> None:
    lean = tmp_path / 'lean4'
    shutil.copytree(PKG / 'lean4' / 'CompositionalAssurance', lean / 'CompositionalAssurance')
    report = (PKG / 'lean4' / 'AXIOM_REPORT_CompositionalAssurance.txt').read_text(encoding='utf-8')
    assert report.count('[propext, Quot.sound]') == 3
    (lean / 'AXIOM_REPORT_CompositionalAssurance.txt').write_text(
        report.replace('[propext, Quot.sound]', '[propext, Classical.choice]', 1), encoding='utf-8')
    assert _verify().check_axiom_report(tmp_path) is False
    assert 'Classical.choice' in capsys.readouterr().out


def test_axiom_report_requires_source_tree(tmp_path) -> None:
    lean = tmp_path / 'lean4'
    lean.mkdir()
    shutil.copyfile(PKG / 'lean4' / 'AXIOM_REPORT_CompositionalAssurance.txt',
                    lean / 'AXIOM_REPORT_CompositionalAssurance.txt')
    assert _verify().check_axiom_report(tmp_path) is False


def test_axiom_report_rejects_empty_theorem_census(tmp_path) -> None:
    lean = tmp_path / 'lean4'
    source = lean / 'CompositionalAssurance'
    source.mkdir(parents=True)
    (source / 'Empty.lean').write_text('-- no theorem declarations\n', encoding='utf-8')
    shutil.copyfile(PKG / 'lean4' / 'AXIOM_REPORT_CompositionalAssurance.txt',
                    lean / 'AXIOM_REPORT_CompositionalAssurance.txt')
    assert _verify().check_axiom_report(tmp_path) is False


GOV = tuple(f'GOV-{n:02d}' for n in range(1, 9))


def test_gov_missing_ids_are_listed_exactly() -> None:
    v = _verify()
    assert v.gov_ids_missing_from_ledger('see GOV-01 and GOV-03', ['GOV-01'], GOV) == list(GOV[1:])


def test_gov_live_ledger_has_all_eight_rows() -> None:
    import yaml
    data = yaml.safe_load((PKG / 'claim_ledger.yaml').read_text(encoding='utf-8'))
    ids = [str(c['claim_id']) for c in data['claims']]
    assert [item for item in GOV if item not in ids] == []
    assert len(ids) == 18
    assert len(set(ids)) == 18


def test_gov_live_ledger_evidence_resolves(capsys) -> None:
    assert _verify().check_claim_ledger_yaml(PKG) is True
    assert 'not found' not in capsys.readouterr().out


def test_gov_duplicate_claim_id_is_refused(tmp_path) -> None:
    import yaml
    path = tmp_path / 'claim_ledger.yaml'
    path.write_text(yaml.safe_dump({'claims': [{'claim_id': 'GOV-01'}, {'claim_id': 'GOV-01'}]}), encoding='utf-8')
    assert _verify().duplicate_claim_ids(path) == ['GOV-01']


def test_gov_duplicate_yaml_mapping_key_is_refused(tmp_path, capsys) -> None:
    (tmp_path / 'claim_ledger.yaml').write_text('claims:\n  - claim_id: GOV-01\n    claim_id: GOV-02\n', encoding='utf-8')
    assert _verify().check_gov_rows(tmp_path) is False
    assert 'duplicate' in capsys.readouterr().out.lower()


def test_gov_python_evidence_name_must_belong_to_cited_module(tmp_path, capsys) -> None:
    import yaml
    v = _verify()
    (tmp_path / v.LEDGER_MD).write_text('GOV-01…08\n', encoding='utf-8')
    code = tmp_path / 'code'
    code.mkdir()
    (code / 'a.py').write_text('def unrelated(): pass\n', encoding='utf-8')
    (code / 'b.py').write_text('def cited_name(): pass\n', encoding='utf-8')
    claim = {'claim_id': 'GOV-01', 'evidence': [{'kind': 'python', 'module_path': 'a', 'function_name': 'cited_name'}]}
    (tmp_path / 'claim_ledger.yaml').write_text(yaml.safe_dump({'claims': [claim]}), encoding='utf-8')
    assert v.check_claim_ledger_yaml(tmp_path) is False
    assert 'cited_name' in capsys.readouterr().out


def test_gov_lean_declaration_must_belong_to_cited_module(tmp_path, capsys) -> None:
    import yaml
    v = _verify()
    (tmp_path / v.LEDGER_MD).write_text('GOV-01…08\n', encoding='utf-8')
    lean = tmp_path / 'lean4'
    lean.mkdir()
    (lean / 'A.lean').write_text('theorem other : True := by trivial\n', encoding='utf-8')
    (lean / 'B.lean').write_text('theorem cited_name : True := by trivial\n', encoding='utf-8')
    claim = {'claim_id': 'GOV-01', 'evidence': [{'kind': 'lean4', 'module_path': 'A', 'declaration_name': 'cited_name'}]}
    (tmp_path / 'claim_ledger.yaml').write_text(yaml.safe_dump({'claims': [claim]}), encoding='utf-8')
    assert v.check_claim_ledger_yaml(tmp_path) is False
    assert 'cited_name' in capsys.readouterr().out


def test_gov_malformed_evidence_is_refused_without_exception(tmp_path, capsys) -> None:
    import yaml
    v = _verify()
    (tmp_path / v.LEDGER_MD).write_text('GOV-01…08\n', encoding='utf-8')
    claim = {'claim_id': 'GOV-01', 'evidence': 'not-a-list'}
    (tmp_path / 'claim_ledger.yaml').write_text(yaml.safe_dump({'claims': [claim]}), encoding='utf-8')
    assert v.check_claim_ledger_yaml(tmp_path) is False
    assert 'evidence' in capsys.readouterr().out.lower()


def test_gov_unsupported_evidence_kind_is_refused(tmp_path, capsys) -> None:
    import yaml
    v = _verify()
    (tmp_path / v.LEDGER_MD).write_text('GOV-01…08\n', encoding='utf-8')
    claim = {'claim_id': 'GOV-01', 'evidence': [{'kind': 'imaginary'}]}
    (tmp_path / 'claim_ledger.yaml').write_text(yaml.safe_dump({'claims': [claim]}), encoding='utf-8')
    assert v.check_claim_ledger_yaml(tmp_path) is False
    assert 'unsupported' in capsys.readouterr().out.lower()


def test_gov_constant_cannot_be_cited_as_python_function(tmp_path, capsys) -> None:
    import yaml
    v = _verify()
    (tmp_path / v.LEDGER_MD).write_text('GOV-01…08\n', encoding='utf-8')
    code = tmp_path / 'code'
    code.mkdir()
    (code / 'a.py').write_text('VALUE = 1\n', encoding='utf-8')
    claim = {'claim_id': 'GOV-01', 'evidence': [{'kind': 'python', 'module_path': 'a', 'function_name': 'VALUE'}]}
    (tmp_path / 'claim_ledger.yaml').write_text(yaml.safe_dump({'claims': [claim]}), encoding='utf-8')
    assert v.check_claim_ledger_yaml(tmp_path) is False
    assert 'VALUE' in capsys.readouterr().out
