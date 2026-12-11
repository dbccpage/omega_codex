"""Tracked-estate AST controls; no estate imports, provider calls or mutations."""

from __future__ import annotations

import subprocess
import textwrap
from pathlib import Path
from types import SimpleNamespace

import pytest

from ._script_mutation_ast import audit_sources, collect_estate

VALIDATOR = """
def validate_apply(apply):
    if type(apply) is not bool:
        raise TypeError("apply must be bool")
"""


def audit(source: str):
    return audit_sources({"scripts/candidate.py": textwrap.dedent(source)})


def codes(report):
    return [finding.code for finding in report.findings]


def test_tracked_scripts_and_tools_have_no_unproved_destructive_operations(record_property):
    root = next(parent for parent in Path(__file__).resolve().parents if (parent / "scripts").is_dir() and (parent / "tools").is_dir())
    report = collect_estate(root)
    record_property("python_estate", report.python_files)
    record_property("non_python_executable_inventory_not_ast_verified", report.non_python_executables)
    record_property("operation_classifications", [vars(operation) for operation in report.operations])
    assert report.python_files, report
    assert not report.findings, "\n".join(f"{f.path}:{f.line}: {f.code}: {f.detail}" for f in report.findings)
    assert not report.unsupported_executables


@pytest.mark.parametrize("statement", [
    'shutil.rmtree(root)', 'shutil.move(root, destination)',
    'root.unlink()', 'root.rename(destination)', 'root.rmdir()',
    'os.remove(root)', 'os.replace(root, destination)',
])
def test_unguarded_destructive_seams_refuse(statement):
    report = audit("import shutil, os\nfrom pathlib import Path\nroot = Path('reports/retained')\n" + statement)
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


@pytest.mark.parametrize("source", [
    "import shutil as fs\nerase = fs.rmtree\nerase(target)",
    "from shutil import rmtree as erase\nerase(target)",
    "from os import unlink as erase\nerase(target)",
    "import shutil as fs\nerase = getattr(fs, 'rmtree')\nerase(target)",
    "from pathlib import Path as P\nerase = P.unlink\nerase(target)",
    "from pathlib import Path\nroot = Path('reports')\nerase = root.unlink\nerase()",
    "from pathlib import Path\nroot = Path('reports')\nerase = getattr(root, 'unlink')\nerase()",
])
def test_import_and_simple_callable_aliases_cannot_hide_deletion(source):
    assert codes(audit(source)) == ["UNGUARDED_DESTRUCTIVE_CALL"]


@pytest.mark.parametrize("literal", ["C:/Users/alice/source/repos/checkout", "\\\\server\\share\\checkout", "/home/alice/checkout"])
def test_absolute_checkout_roots_refuse_host_independently(literal):
    report = audit(f"from pathlib import Path as P\nROOT: P = P({literal!r})")
    assert codes(report) == ["ABSOLUTE_FILESYSTEM_ROOT"]


def test_constant_concatenation_cannot_hide_a_root():
    report = audit("from pathlib import Path\ndrive = 'C:'\nROOT = Path(drive + '/Users/alice/source/repos/project')")
    assert codes(report) == ["ABSOLUTE_FILESYSTEM_ROOT"]


def test_docstrings_source_fixtures_and_slash_tokens_are_not_live_paths():
    report = audit('''
        """Historical C:/Users/alice/source/repos/checkout"""
        fixture = "from pathlib import Path; ROOT = Path('/home/alice/checkout'); ROOT.unlink()"
        tokens = ["/tests/", "///", "/-", "/5 (100% refusal emission)"]
        text = "a/b".replace("/", "_")
    ''')
    assert report.findings == () and report.operations == ()


@pytest.mark.parametrize("body", [
    "if apply:\n        shutil.rmtree(target)",
    "if not apply:\n        return {'status': 'PLAN_ONLY'}\n    shutil.rmtree(target)",
    "if not apply:\n        return\n    shutil.rmtree(target)",
])
def test_positive_apply_and_early_plan_witnesses_pass(body):
    source = "import shutil\n" + VALIDATOR + "\ndef clean(target, *, apply=False):\n    validate_apply(apply)\n    " + body
    report = audit(source)
    assert report.findings == ()
    assert [op.code for op in report.operations] == ["APPLY_GUARDED_MUTATION"]


@pytest.mark.parametrize("signature, validation, body", [
    ("apply=False", "validate_apply(apply)", "if not apply:\n        shutil.rmtree(target)"),
    ("apply=False", "validate_apply(apply)", "if apply:\n        return\n    shutil.rmtree(target)"),
    ("apply=True", "validate_apply(apply)", "if apply:\n        shutil.rmtree(target)"),
    ("apply=False", "apply = True", "if apply:\n        shutil.rmtree(target)"),
    ("apply=False", "pass", "if apply:\n        shutil.rmtree(target)"),
    ("apply=False", "validate_apply(apply)", "if apply and target.exists():\n        shutil.rmtree(target)"),
])
def test_wrong_or_unsupported_apply_guards_refuse(signature, validation, body):
    report = audit("import shutil\n" + VALIDATOR + f"\ndef clean(target, *, {signature}):\n    {validation}\n    {body}")
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_fake_validator_is_not_a_bool_witness():
    report = audit("import shutil\ndef validate_apply(apply):\n    pass\ndef clean(target, *, apply=False):\n    validate_apply(apply)\n    if apply:\n        shutil.rmtree(target)")
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_inline_strict_bool_witness_passes():
    report = audit("import shutil\ndef clean(target, *, apply=False):\n    if type(apply) is not bool:\n        raise TypeError('bool required')\n    if apply:\n        shutil.rmtree(target)")
    assert report.findings == ()
    assert [op.code for op in report.operations] == ["APPLY_GUARDED_MUTATION"]


@pytest.mark.parametrize("validation", ["validate_apply(apply)", "checked = validate_apply(apply)"], ids=("direct", "assigned"))
def test_helper_validation_summary_through_assignment_passes(validation):
    source = VALIDATOR + f"\ndef select_root(root, apply):\n    {validation}\n    return root\ndef execute(root, *, apply=False):\n    selected = select_root(root, apply)\n    if not apply:\n        return\n    selected.unlink()\n    remove_tree(selected, root, apply=True)"
    report = audit(source)
    assert report.findings == ()
    assert [op.code for op in report.operations] == ["APPLY_GUARDED_MUTATION"]


def test_imported_aliased_strict_validator_can_back_a_helper_summary():
    report = audit_sources({
        "tools/validators.py": VALIDATOR,
        "scripts/candidate.py": "from tools.validators import validate_apply as strict\ndef select_root(root, apply):\n    strict(apply)\n    return root\ndef execute(root, *, apply=False):\n    selected = select_root(root, apply=apply)\n    if not apply:\n        return\n    selected.unlink()",
    })
    assert report.findings == ()
    assert [op.code for op in report.operations] == ["APPLY_GUARDED_MUTATION"]


@pytest.mark.parametrize("helper", [
    "def select_root(root, apply):\n    try:\n        validate_apply(apply)\n    except TypeError:\n        pass\n    return root",
    "def select_root(root, apply):\n    if root is not None:\n        validate_apply(apply)\n    return root",
    "def select_root(root, apply):\n    if apply is None:\n        return root\n    validate_apply(apply)\n    return root",
    "async def select_root(root, apply):\n    validate_apply(apply)\n    return root",
    "def select_root(root, apply, validate_apply=None):\n    validate_apply(apply)\n    return root",
], ids=("swallowed", "conditional", "early-return", "unawaited-async", "shadowed-validator"))
def test_swallowed_or_conditional_helper_validation_is_not_a_witness(helper):
    source = VALIDATOR + "\n" + helper + "\ndef execute(root, *, apply=False):\n    selected = select_root(root, apply)\n    if not apply:\n        return\n    selected.unlink()\n    remove_tree(selected, root, apply=True)"
    assert codes(audit(source)) == ["UNGUARDED_DESTRUCTIVE_CALL", "UNCONDITIONAL_APPLY_FORWARDING"]


def test_unconditional_apply_forwarding_cannot_bypass_the_gate():
    assert codes(audit("def main():\n    remove_tree(target, root, apply=True)")) == ["UNCONDITIONAL_APPLY_FORWARDING"]
    report = audit(VALIDATOR + "\ndef main(*, apply=False):\n    validate_apply(apply)\n    if not apply:\n        return\n    remove_tree(target, root, apply=True)")
    assert report.findings == ()


def test_positional_apply_true_to_a_known_function_is_not_a_bypass():
    report = audit("def clean(target, apply=False):\n    return\ndef main():\n    clean(target, True)")
    assert codes(report) == ["UNCONDITIONAL_APPLY_FORWARDING"]


@pytest.mark.parametrize("target, expected", [
    ("estate / 'synthetic/file'", "TEMP_FIXTURE_CLEANUP"),
    ("ROOT / 'retained/file'", "UNGUARDED_DESTRUCTIVE_CALL"),
    ("estate / '../outside'", "UNGUARDED_DESTRUCTIVE_CALL"),
    ("estate / child", "UNGUARDED_DESTRUCTIVE_CALL"),
])
def test_fixture_provenance_not_test_filename_controls_cleanup(target, expected):
    source = f"""
import pytest
from pathlib import Path
ROOT = Path('reports')
@pytest.fixture
def estate(tmp_path):
    return tmp_path
def test_candidate(estate, child):
    ({target}).unlink()
"""
    report = audit_sources({"scripts/test_candidate.py": source})
    observed = [entry.code for entry in report.operations + report.findings]
    assert observed == [expected]


def test_fixture_that_rebinds_tmp_path_does_not_exempt_checkout_deletion():
    report = audit_sources({"scripts/test_candidate.py": "import pytest\nfrom pathlib import Path\n@pytest.fixture\ndef estate(tmp_path):\n    tmp_path = Path('reports')\n    return tmp_path\ndef test_candidate(estate):\n    estate.unlink()"})
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


@pytest.mark.parametrize("body", [
    "if True:\n        return ROOT\n    return tmp_path",
    "yield ROOT\n    return tmp_path",
], ids=("non-temp-return", "non-temp-yield"))
def test_fixture_requires_all_return_provenance_not_one_temp_return(body):
    source = "import pytest\nfrom pathlib import Path\nROOT = Path('reports')\n@pytest.fixture\ndef estate(tmp_path):\n    " + body + "\ndef test_cleanup(estate):\n    estate.unlink()"
    report = audit_sources({"scripts/test_candidate.py": source})
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]
    assert all(operation.code != "TEMP_FIXTURE_CLEANUP" for operation in report.operations)


@pytest.mark.parametrize("preamble, fixture, parameter", [
    ("", "@pytest.fixture\ndef estate(tmp_path=ROOT):\n    return tmp_path", "estate"),
    ("tmp_path = ROOT\n", "@pytest.fixture\ndef estate():\n    return tmp_path", "estate"),
    ("", "@pytest.fixture\ndef tmp_path():\n    return ROOT", "tmp_path"),
    ("", "@pytest.fixture(name='tmp_path')\ndef other_name():\n    return ROOT", "tmp_path"),
    ("", "@pytest.fixture\ndef estate(tmp_path):\n    return tmp_path", "estate=ROOT"),
], ids=("defaulted-fixture-parameter", "global-not-parameter", "local-tmp-override", "named-tmp-override", "defaulted-test-parameter"))
def test_temporary_fixture_requires_proven_injection_binding(preamble, fixture, parameter):
    source = "import pytest\nfrom pathlib import Path\nROOT = Path('reports')\n" + preamble + fixture + f"\ndef test_cleanup({parameter}):\n    " + parameter.split("=", 1)[0] + ".unlink()"
    report = audit_sources({"scripts/test_candidate.py": source})
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]
    assert all(operation.code != "TEMP_FIXTURE_CLEANUP" for operation in report.operations)


def test_all_fixture_returns_can_prove_the_same_injected_temporary_root():
    source = "import pytest\n@pytest.fixture\ndef estate(tmp_path):\n    if condition:\n        return tmp_path\n    return tmp_path\ndef test_cleanup(estate):\n    estate.unlink()"
    report = audit_sources({"scripts/test_candidate.py": source})
    assert report.findings == ()
    assert [operation.code for operation in report.operations] == ["TEMP_FIXTURE_CLEANUP"]


@pytest.mark.parametrize("parameter", ["tmp_path", "estate"], ids=("builtin", "proven-fixture"))
def test_parametrized_test_values_are_not_fixture_injection_witnesses(parameter):
    source = "import pytest\nfrom pathlib import Path\nROOT = Path('reports')\n@pytest.fixture\ndef estate(tmp_path):\n    return tmp_path\n" + f"@pytest.mark.parametrize('{parameter}', [ROOT])\ndef test_cleanup({parameter}):\n    {parameter}.unlink()"
    report = audit_sources({"scripts/test_candidate.py": source})
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]
    assert all(operation.code != "TEMP_FIXTURE_CLEANUP" for operation in report.operations)


@pytest.mark.parametrize("reverse", [False, True], ids=("temp-first", "override-first"))
@pytest.mark.parametrize("other_return", ["ROOT", "tmp_path"], ids=("retained", "both-proven"))
def test_duplicate_fixture_registration_cannot_certify_temporary_provenance(reverse, other_return):
    original = "@pytest.fixture\ndef estate(tmp_path):\n    return tmp_path\n"
    parameter = "tmp_path" if other_return == "tmp_path" else ""
    override = f"@pytest.fixture(name='estate')\ndef zz_retained({parameter}):\n    return {other_return}\n"
    definitions = override + original if reverse else original + override
    source = "import pytest\nfrom pathlib import Path\nROOT = Path('reports')\n" + definitions + "def test_cleanup(estate):\n    estate.unlink()"
    report = audit_sources({"scripts/test_candidate.py": source})
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]
    assert all(operation.code != "TEMP_FIXTURE_CLEANUP" for operation in report.operations)


PACKET_MIGRATOR = "scripts/migrate_markdown_packets_to_asi_regime.py"


def test_unguarded_packet_migrator_text_write_is_refused():
    source = "def main(apply=False):\n    open('packet.contract.yaml', 'w').write('x')\n"
    report = audit_sources({PACKET_MIGRATOR: source})
    assert "UNGUARDED_TEXT_WRITE" in codes(report)


def test_guarded_packet_migrator_text_write_is_quiet():
    source = VALIDATOR + """
        def main(apply: bool = False):
            if type(apply) is not bool:
                raise TypeError("apply must be bool")
            if not apply:
                return
            with open("packet.contract.yaml", "w", encoding="utf-8") as handle:
                handle.write("x")
    """
    report = audit_sources({PACKET_MIGRATOR: textwrap.dedent(source)})
    assert "UNGUARDED_TEXT_WRITE" not in codes(report)


def test_same_text_write_outside_the_packet_migrator_is_not_this_finding():
    source = "def main(apply=False):\n    open('packet.contract.yaml', 'w').write('x')\n"
    report = audit_sources({"scripts/other.py": source})
    assert "UNGUARDED_TEXT_WRITE" not in codes(report)


@pytest.mark.parametrize("nested", [
    "def unused():\n    import math as fs",
    "class Unused:\n    import math as fs",
], ids=("function-import", "class-import"))
def test_nested_import_cannot_rebind_the_module_mutator_alias(nested):
    report = audit("import shutil as fs\n" + nested + "\nerase = fs.rmtree\nerase(target)")
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_function_local_mutator_import_remains_in_its_own_scope():
    report = audit("def clean(target):\n    import shutil as fs\n    erase = fs.rmtree\n    erase(target)")
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


@pytest.mark.parametrize("shadow", [
    "type = lambda value: bool",
    "bool = str",
    "TypeError = ValueError",
], ids=("type", "bool", "type-error"))
def test_shadowed_module_builtins_cannot_certify_a_strict_validator(shadow):
    source = "import shutil\n" + shadow + "\n" + VALIDATOR + "\ndef clean(target, *, apply=False):\n    validate_apply(apply)\n    if apply:\n        shutil.rmtree(target)"
    assert codes(audit(source)) == ["UNGUARDED_DESTRUCTIVE_CALL"]


@pytest.mark.parametrize("name", ["type", "bool", "TypeError"], ids=("type", "bool", "type-error"))
def test_parameter_shadowed_builtins_cannot_certify_an_inline_check(name):
    source = f"import shutil\ndef clean(target, {name}, *, apply=False):\n    if type(apply) is not bool:\n        raise TypeError('bool required')\n    if apply:\n        shutil.rmtree(target)"
    assert codes(audit(source)) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_staged_publication_is_reported_without_nonclobber_claim():
    report = audit("from pathlib import Path\ndef publish(path: Path, text):\n    temporary = path.with_name(path.name + '.tmp')\n    temporary.write_text(text)\n    temporary.replace(path)")
    assert report.findings == ()
    assert [op.code for op in report.operations] == ["STAGED_PUBLICATION"]
    assert "NOT verified" in report.operations[0].detail


@pytest.mark.parametrize("body", [
    "temporary = path.with_name(path.name + '.tmp')\n    temporary.replace(path)",
    "temporary = path.with_name(path.name + '.tmp')\n    temporary.write_text(text)\n    temporary.replace(other)",
])
def test_unwritten_or_wrong_destination_replace_is_not_publication(body):
    report = audit("from pathlib import Path\ndef publish(path: Path, other: Path, text):\n    " + body)
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_historical_comment_does_not_exempt_live_database_deletion():
    report = audit("# Historical provisioning snapshot\nfrom pathlib import Path\nDB_PATH = Path('reports/argon_audit.sqlite3')\ndef provision_database(db_path=DB_PATH):\n    if db_path.exists():\n        db_path.unlink()\nif __name__ == '__main__':\n    provision_database()")
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_dynamic_filesystem_dispatch_diagnoses_unsupported_semantics():
    report = audit("import shutil\ngetattr(shutil, operation)(target)")
    assert codes(report) == ["UNSUPPORTED_MUTATOR_DISPATCH"]


@pytest.mark.parametrize("header", [
    "def run(value=shutil.rmtree(target)):\n    return value",
    "@decorate(shutil.rmtree(target))\ndef run():\n    return",
])
def test_definition_time_effects_are_not_hidden_by_function_bodies(header):
    assert codes(audit("import shutil\n" + header)) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_conditional_mutator_alias_requires_explicit_diagnosis():
    report = audit("import shutil\nif condition:\n    erase = shutil.rmtree\nerase(target)")
    assert codes(report) == ["UNSUPPORTED_CONDITIONAL_MUTATOR_ALIAS"]


def test_unknown_receiver_cannot_hide_a_bound_mutator_alias():
    report = audit("def clean(target):\n    erase = target.unlink\n    erase()")
    assert codes(report) == ["UNGUARDED_DESTRUCTIVE_CALL"]


def test_census_collects_new_nested_scripts_not_a_fixed_owner_list(tmp_path):
    target = tmp_path / "tools/nested/fourth.py"
    target.parent.mkdir(parents=True)
    target.write_text("from pathlib import Path\nROOT = Path('C:/checkout')\nROOT.unlink()", encoding="utf-8")
    report = collect_estate(tmp_path, run=lambda *a, **kw: subprocess.CompletedProcess(a[0], 0, "tools/nested/fourth.py\0", ""))
    assert report.python_files == ("tools/nested/fourth.py",)
    assert codes(report) == ["ABSOLUTE_FILESYSTEM_ROOT", "UNGUARDED_DESTRUCTIVE_CALL"]


@pytest.mark.parametrize("stdout, source, expected", [
    ("", None, "EMPTY_PYTHON_ESTATE"),
    ("scripts/missing.py\0", None, "SOURCE_READ_FAILURE"),
    ("scripts/broken.py\0", "def broken(:", "SOURCE_PARSE_ERROR"),
    ("../outside.py\0", None, "INVALID_TRACKED_PATH"),
])
def test_collection_and_parse_failure_are_findings_not_skips(tmp_path, stdout, source, expected):
    if source is not None:
        target = tmp_path / "scripts/broken.py"
        target.parent.mkdir()
        target.write_text(source, encoding="utf-8")
    report = collect_estate(tmp_path, run=lambda *a, **kw: subprocess.CompletedProcess(a[0], 0, stdout, ""))
    assert expected in codes(report)


def test_git_inventory_failure_is_not_an_empty_success(tmp_path):
    report = collect_estate(tmp_path, run=lambda *a, **kw: subprocess.CompletedProcess(a[0], 128, "", "not a repository"))
    assert codes(report) == ["GIT_INVENTORY_FAILURE"]
    assert report.findings[0].detail == "not a repository"


def test_missing_git_executable_is_a_finding(tmp_path):
    def missing_git(*args, **kwargs):
        raise FileNotFoundError("git unavailable")
    report = collect_estate(tmp_path, run=missing_git)
    assert codes(report) == ["GIT_INVENTORY_FAILURE"]


@pytest.mark.parametrize("raw, detail", [
    (b"\xef\xbb\xbfvalue = 1", "BOM refused"),
    (b"value = '\xff'", "utf-8"),
    (b"#" * (1024 * 1024 + 1), "exceeds 1 MiB"),
], ids=("bom", "invalid-utf8", "oversized"))
def test_oversized_or_noncanonical_encoding_refuses_instead_of_skipping(tmp_path, raw, detail):
    target = tmp_path / "scripts/input.py"
    target.parent.mkdir()
    target.write_bytes(raw)
    report = collect_estate(tmp_path, run=lambda *a, **kw: subprocess.CompletedProcess(a[0], 0, "scripts/input.py\0", ""))
    assert "SOURCE_READ_FAILURE" in codes(report)
    assert detail in report.findings[0].detail


def test_directory_reparse_component_refuses_before_source_read(tmp_path, monkeypatch):
    target = tmp_path / "tools/nested/input.py"
    target.parent.mkdir(parents=True)
    target.write_text("value = 1", encoding="utf-8")
    original = Path.lstat
    def reparse_stat(path, *args, **kwargs):
        result = original(path, *args, **kwargs)
        return SimpleNamespace(st_mode=result.st_mode, st_size=result.st_size, st_file_attributes=0x400) if path == target.parent else result
    monkeypatch.setattr(Path, "lstat", reparse_stat)
    report = collect_estate(tmp_path, run=lambda *a, **kw: subprocess.CompletedProcess(a[0], 0, "tools/nested/input.py\0", ""))
    assert "SOURCE_READ_FAILURE" in codes(report)
    assert "Linked/reparse path component refused" in report.findings[0].detail


def test_git_environment_cannot_redirect_the_census(tmp_path, monkeypatch):
    monkeypatch.setenv("GIT_INDEX_FILE", "alternate-index")
    monkeypatch.setenv("GIT_DIR", "foreign-git")
    observed = {}
    def inventory(*args, **kwargs):
        observed.update(kwargs)
        return subprocess.CompletedProcess(args[0], 0, "", "")
    report = collect_estate(tmp_path, run=inventory)
    assert codes(report) == ["EMPTY_PYTHON_ESTATE"]
    assert "GIT_DIR" not in observed["env"] and "GIT_INDEX_FILE" not in observed["env"]


def test_non_python_executable_inventory_is_explicit_and_unknown_languages_fail():
    report = audit_sources({"scripts/a.py": "value = 1", "scripts/bootstrap.sh": "#!/bin/sh\necho ready", "scripts/setup.ps1": "Write-Host ready", "tools/new.rb": "puts 'ready'", "tools/new.custom": "#!/usr/bin/custom\nrun"})
    assert report.non_python_executables == (("scripts/bootstrap.sh", "shell"), ("scripts/setup.ps1", "powershell"), ("tools/new.custom", "unsupported"), ("tools/new.rb", "unsupported"))
    assert report.unsupported_executables == ("tools/new.custom", "tools/new.rb")
    assert codes(report) == ["UNSUPPORTED_EXECUTABLE_LANGUAGE", "UNSUPPORTED_EXECUTABLE_LANGUAGE"]
