from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path

import pytest

from omega_engine_governance.infrastructure.contract_enforcement.import_boundary import (
    abstract_values,
    filesystem,
    scanner,
)
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.filesystem import (
    audit_contract_import_boundary,
)
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.reports import (
    ImportBoundaryViolation,
)
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.scanner import (
    scan_forbidden_contract_imports,
    validate_lazy_export_targets,
)


def _codes(source: str) -> set[str]:
    return {item.code for item in scan_forbidden_contract_imports(source)}


def test_scanner_accepts_canonical_import() -> None:
    source = (
        "from omega_engine_governance.contracts.swarm import (\n    BootstrapDeviationSpecV1,\n)\n"
    )

    assert scan_forbidden_contract_imports(source) == ()


def test_scanner_rejects_legacy_import() -> None:
    findings = scan_forbidden_contract_imports(
        "import omega_contracts.binding as binding\n",
        source_path="legacy.py",
    )

    assert len(findings) == 1
    assert isinstance(findings[0], ImportBoundaryViolation)
    assert findings[0].code == "FORBIDDEN_IMPORT"
    assert findings[0].target == "omega_contracts.binding"
    assert (findings[0].line, findings[0].column) == (1, 1)
    assert findings[0].authority_effect is None
    assert findings[0].creates_execution_authority is False


def test_scanner_rejects_legacy_from_import() -> None:
    findings = scan_forbidden_contract_imports(
        "from omega_contracts.binding import BoundContract\n"
    )

    assert {item.code for item in findings} == {"FORBIDDEN_FROM_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        'import importlib\nimportlib.import_module("omega_contracts.binding")\n',
        ('import importlib as loader\nloader.import_module("omega_contracts.binding")\n'),
        ('from importlib import import_module as load\nload("omega_contracts.binding")\n'),
        '__import__("omega_contracts.binding")\n',
        'import builtins as builtins_api\nbuiltins_api.__import__("omega_contracts.binding")\n',
        (
            "import importlib as loader\n"
            "loader.import_module(\n"
            '    "omega_" + "contracts.binding",\n'
            ")\n"
        ),
    ],
)
def test_scanner_rejects_dynamic_legacy_import(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "first = importlib.import_module\n"
            "second = first\n"
            'root = "omega_"\n'
            'leaf = "contracts.binding"\n'
            "second(root + leaf)\n"
        ),
        (
            "import builtins as builtins_api\n"
            "first = builtins_api.__import__\n"
            "second = first\n"
            'module_name = "omega_contracts.binding"\n'
            "second(module_name)\n"
        ),
        (
            "import importlib as loader_module\n"
            'attribute = "import_" + "module"\n'
            "load = getattr(loader_module, attribute)\n"
            'namespace = "omega_contracts"\n'
            "load(namespace)\n"
        ),
        (
            "import importlib as loader_module\n"
            "lookup = getattr\n"
            'attribute = "import_module"\n'
            "load = lookup(loader_module, attribute)\n"
            'namespace = "omega_" + "contracts.binding"\n'
            "load(namespace)\n"
        ),
        (
            "from builtins import __import__ as builtin_import\n"
            "load = builtin_import\n"
            'old_name = "omega_contracts.binding"\n'
            "module_name = old_name\n"
            'old_name = "canonical.binding"\n'
            "load(module_name)\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            'module_name = "omega_contracts.binding"\n'
            "def run():\n"
            "    return load(module_name)\n"
        ),
    ],
)
def test_scanner_rejects_fixed_point_dynamic_alias_repros(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_scanner_does_not_cross_contaminate_function_scopes() -> None:
    source = """def producer_only():
    import importlib
    load = importlib.import_module
    return load

def prose_only():
    load = print
    load("omega_contracts.binding")
"""

    assert scan_forbidden_contract_imports(source) == ()


@pytest.mark.parametrize(
    "source",
    [
        "import sys\nsys.modules['omega_contracts'] = object()\n",
        ("import sys as runtime\nruntime.modules['omega_contracts.binding'] = object()\n"),
        (
            "from sys import modules as loaded_modules\n"
            "value = loaded_modules['omega_contracts.binding']\n"
        ),
    ],
)
def test_scanner_rejects_legacy_sys_modules_alias(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_SYS_MODULES_ALIAS"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import sys\n"
            "loaded = sys.modules\n"
            "aliases = loaded\n"
            'root = "omega_"\n'
            'leaf = "contracts.binding"\n'
            "aliases[root + leaf] = object()\n"
        ),
        (
            "import sys\n"
            "loaded = getattr(sys, 'modules')\n"
            "aliases = loaded\n"
            "setter = aliases.setdefault\n"
            'module_name = "omega_contracts"\n'
            "setter(module_name, object())\n"
        ),
        (
            "import sys\n"
            "loaded = sys.modules\n"
            'method_name = "set" + "default"\n'
            "setter = getattr(loaded, method_name)\n"
            'module_name = "omega_contracts"\n'
            "setter(module_name, object())\n"
        ),
        (
            "from sys import modules as loaded\n"
            "setter = loaded.__setitem__\n"
            'module_name = "omega_" + "contracts.binding"\n'
            "setter(module_name, object())\n"
        ),
        (
            "import sys\n"
            "loaded = sys.modules\n"
            "update = loaded.update\n"
            'module_name = "omega_contracts.binding"\n'
            "records = [(module_name, object())]\n"
            "make_mapping = dict\n"
            "updates = make_mapping(records)\n"
            "alias = updates\n"
            "update(alias)\n"
        ),
        (
            "import sys\n"
            "loaded = sys.modules\n"
            "updates = {'omega_contracts': object()}\n"
            "loaded.update(**updates)\n"
        ),
        (
            "import sys\n"
            "loaded = sys.modules\n"
            "updates = {'omega_contracts': object()}\n"
            "loaded |= updates\n"
        ),
    ],
)
def test_scanner_rejects_fixed_point_sys_modules_repros(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_SYS_MODULES_ALIAS"}


def test_scanner_ignores_docstrings_and_historical_prose() -> None:
    source = '''"""Historical note: import omega_contracts.binding."""

# from omega_contracts import AuthorityEffect
EXAMPLE = "importlib.import_module('omega_contracts.binding')"
'''

    assert scan_forbidden_contract_imports(source) == ()


def test_lazy_export_validator_rejects_deleted_namespace() -> None:
    findings = validate_lazy_export_targets(
        {
            "Canonical": "omega_engine_governance.contracts.binding",
            "Legacy": "omega_contracts.binding",
        }
    )

    assert len(findings) == 1
    assert findings[0].code == "FORBIDDEN_LAZY_EXPORT_TARGET"
    assert findings[0].target == "omega_contracts.binding"


def test_scanner_rejects_deleted_literal_lazy_export_assignment() -> None:
    source = """_LAZY_EXPORTS = {
    "Legacy": "omega_contracts.binding",
}
"""

    assert _codes(source) == {"FORBIDDEN_LAZY_EXPORT_TARGET"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "_LAZY_EXPORTS = {}\n"
            "exports = _LAZY_EXPORTS\n"
            "alias = exports\n"
            'target = "omega_" + "contracts.binding"\n'
            "alias['Legacy'] = target\n"
        ),
        (
            "make_mapping = dict\n"
            'target = "omega_contracts.binding"\n'
            "_RUST_SURFACE_EXPORTS = make_mapping(Legacy=target)\n"
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "alias = _LAZY_EXPORTS\n"
            "setter = alias.setdefault\n"
            'target = "omega_contracts.binding"\n'
            "setter('Legacy', target)\n"
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "alias = _LAZY_EXPORTS\n"
            'method_name = "set" + "default"\n'
            "setter = getattr(alias, method_name)\n"
            'target = "omega_contracts.binding"\n'
            "setter('Legacy', target)\n"
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "alias = _LAZY_EXPORTS\n"
            "setter = alias.__setitem__\n"
            'target = "omega_contracts.binding"\n'
            "setter('Legacy', target)\n"
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "exports = _LAZY_EXPORTS\n"
            "alias = exports\n"
            "exports = {}\n"
            "updater = alias.update\n"
            'target = "omega_contracts.binding"\n'
            "updates = {'Legacy': target}\n"
            "updates_alias = updates\n"
            "updater(updates_alias)\n"
        ),
        (
            'target = "omega_contracts.binding"\n'
            "entries = [('Legacy', target)]\n"
            "mapping_factory = dict\n"
            "_LAZY_EXPORTS = mapping_factory(entries)\n"
        ),
        (
            'target = "omega_contracts.binding"\n'
            "updates = {'Legacy': target}\n"
            "alias = updates\n"
            "_LAZY_EXPORTS = dict(**alias)\n"
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            'target = "omega_contracts.binding"\n'
            "updates = {'Legacy': target}\n"
            "_LAZY_EXPORTS.update(**updates)\n"
        ),
        (
            'target = "omega_contracts.binding"\n'
            "updates = {'Legacy': target}\n"
            "_LAZY_EXPORTS = {**updates}\n"
        ),
    ],
)
def test_scanner_rejects_fixed_point_lazy_export_repros(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_LAZY_EXPORT_TARGET"}


def test_scanner_reports_syntax_errors_as_typed_violation() -> None:
    findings = scan_forbidden_contract_imports("def broken(:\n", source_path="bad.py")

    assert len(findings) == 1
    assert findings[0].code == "PYTHON_SYNTAX_ERROR"
    assert findings[0].path == "bad.py"
    assert findings[0].line == 1


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "def run(value=load(name)):\n"
            "    return value\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "async def run(*, value=load(name)):\n"
            "    return value\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "@load(name)\n"
            "def run(value: load(name)) -> load(name):\n"
            "    return value\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "factory = lambda value=load(name): value\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "@load(name)\n"
            "class Child(load(name), metaclass=load(name)):\n"
            "    pass\n"
        ),
    ],
)
def test_definition_time_expressions_use_parent_scope(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "load(name='omega_contracts.binding')\n"
        ),
        "__import__(name='omega_contracts.binding')\n",
    ],
)
def test_dynamic_import_accepts_constant_name_keyword(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "pair = [importlib.import_module, 'omega_contracts.binding']\n"
            "load, name = pair\n"
            "load(name)\n"
        ),
        (
            "import importlib\n"
            "record = (importlib.import_module, ('omega_contracts.binding',))\n"
            "load, (name,) = record\n"
            "load(name)\n"
        ),
        (
            "import importlib\n"
            "for load, name in "
            "[(importlib.import_module, 'omega_contracts.binding')]:\n"
            "    load(name)\n"
        ),
        (
            "import importlib\n"
            "pairs = [(importlib.import_module, 'omega_contracts.binding')]\n"
            "results = [load(name) for load, name in pairs]\n"
        ),
    ],
)
def test_recursive_unpacking_and_bound_aliases_are_tracked(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "def run(load):\n"
            "    load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "def run(name):\n"
            "    load(name)\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "def run():\n"
            "    load('omega_contracts.binding')\n"
            "    load = print\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "load = print\n"
            "load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "for load in [print]:\n"
            "    load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "values = [load('omega_contracts.binding') for load in [print]]\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "name = 'omega_contracts.binding'\n"
            "values = [load(name) for name in ['canonical.binding']]\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "def outer():\n"
            "    def inner(load):\n"
            "        load('omega_contracts.binding')\n"
        ),
    ],
)
def test_flow_sensitive_shadowing_kills_stale_importer_facts(source: str) -> None:
    assert scan_forbidden_contract_imports(source) == ()


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "if flag:\n"
            "    load = importlib.import_module\n"
            "else:\n"
            "    load = print\n"
            "load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "if flag:\n"
            "    load = print\n"
            "load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "for load in []:\n"
            "    pass\n"
            "load('omega_contracts.binding')\n"
        ),
    ],
)
def test_control_flow_joins_preserve_possible_importer_facts(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_control_flow_join_accepts_importer_killed_on_every_branch() -> None:
    source = (
        "import importlib\n"
        "load = importlib.import_module\n"
        "if flag:\n"
        "    load = print\n"
        "else:\n"
        "    load = len\n"
        "load('omega_contracts.binding')\n"
    )

    assert scan_forbidden_contract_imports(source) == ()


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "def run():\n"
            "    global load\n"
            "    load('omega_contracts.binding')\n"
        ),
        (
            "def outer():\n"
            "    import importlib\n"
            "    load = importlib.import_module\n"
            "    name = 'omega_contracts.binding'\n"
            "    def inner():\n"
            "        nonlocal load, name\n"
            "        load(name)\n"
        ),
    ],
)
def test_global_and_nonlocal_aliases_are_conservatively_tracked(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = print\n"
            "class Container:\n"
            "    load = importlib.import_module\n"
            "    def run(self):\n"
            "        load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = print\n"
            "class Container:\n"
            "    load = importlib.import_module\n"
            "    run = lambda: load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = print\n"
            "class Container:\n"
            "    load = importlib.import_module\n"
            "    values = [load('omega_contracts.binding') for _ in [0]]\n"
        ),
    ],
)
def test_class_children_do_not_inherit_class_local_aliases(source: str) -> None:
    assert scan_forbidden_contract_imports(source) == ()


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "class Container:\n"
            "    load = print\n"
            "    def run(self):\n"
            "        load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "class Container:\n"
            "    load = print\n"
            "    run = lambda: load('omega_contracts.binding')\n"
        ),
        (
            "import importlib\n"
            "class Container:\n"
            "    pairs = [(importlib.import_module, 'omega_contracts.binding')]\n"
            "    values = [load(name) for load, name in pairs]\n"
        ),
        (
            "def outer():\n"
            "    import importlib\n"
            "    load = importlib.import_module\n"
            "    return lambda: load('omega_contracts.binding')\n"
        ),
    ],
)
def test_class_children_use_lexical_parent_and_comprehension_ingress(
    source: str,
) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "args = ('omega_contracts.binding',)\n"
            "load(*args)\n"
        ),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "kwargs = {'name': 'omega_contracts.binding'}\n"
            "load(**kwargs)\n"
        ),
        ("args = ('omega_contracts.binding',)\n__import__(*args)\n"),
        (
            "import importlib\n"
            "load = importlib.import_module\n"
            "prefix = ()\n"
            "suffix = ('omega_contracts.binding',)\n"
            "load(*(prefix + suffix))\n"
        ),
    ],
)
def test_sensitive_calls_expand_static_star_arguments(source: str) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "from importlib import import_module\n"
            "target = ('omega_contracts.binding',)\n"
            "args = (*target,)\n"
            "import_module(*args)\n"
        ),
        (
            "from importlib import import_module\n"
            "target = ['omega_contracts.binding']\n"
            "inner = [*target]\n"
            "outer = (*inner,)\n"
            "import_module(*outer)\n"
        ),
    ],
)
def test_sensitive_calls_recursively_flatten_static_starred_literals(
    source: str,
) -> None:
    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


@pytest.mark.parametrize(
    "source",
    [
        ("import importlib\ndef run(args):\n    importlib.import_module(*args)\n"),
        ("import importlib\ndef run(kwargs):\n    importlib.import_module(**kwargs)\n"),
        ("import importlib\ndef run(attributes):\n    getattr(importlib, *attributes)\n"),
    ],
)
def test_sensitive_unknown_star_carriers_refuse_indeterminate(source: str) -> None:
    assert _codes(source) == {"ANALYSIS_INDETERMINATE"}


def test_unknown_star_carrier_is_allowed_for_nonsensitive_call() -> None:
    source = "def run(args):\n    print(*args)\n"

    assert scan_forbidden_contract_imports(source) == ()


def test_unknown_import_tail_is_allowed_after_target_is_bound() -> None:
    source = (
        "original_import = __import__\n"
        "def wrapper(name, *args, **kwargs):\n"
        "    return original_import(name, *args, **kwargs)\n"
    )

    assert scan_forbidden_contract_imports(source) == ()


def test_unknown_import_tail_preserves_fixed_forbidden_target() -> None:
    source = (
        "def run(args, kwargs):\n"
        "    return __import__('omega_contracts.binding', *args, **kwargs)\n"
    )

    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_structural_match_binds_known_importer_and_target() -> None:
    source = (
        "import importlib\n"
        "subject = (importlib.import_module, 'omega_contracts.binding')\n"
        "match subject:\n"
        "    case (load, name):\n"
        "        load(name)\n"
    )

    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_structural_match_capture_shadows_importer_inside_case() -> None:
    source = (
        "import importlib\n"
        "load = importlib.import_module\n"
        "match ('canonical.binding',):\n"
        "    case (load,):\n"
        "        load('omega_contracts.binding')\n"
    )

    assert scan_forbidden_contract_imports(source) == ()


def test_structural_match_branch_join_preserves_unmatched_importer_path() -> None:
    source = (
        "import importlib\n"
        "load = importlib.import_module\n"
        "match subject:\n"
        "    case {'loader': load}:\n"
        "        pass\n"
        "load('omega_contracts.binding')\n"
    )

    assert _codes(source) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_structural_match_capture_is_a_function_local_shadow() -> None:
    source = (
        "import importlib\n"
        "load = importlib.import_module\n"
        "def run(subject):\n"
        "    load('omega_contracts.binding')\n"
        "    match subject:\n"
        "        case load:\n"
        "            pass\n"
    )

    assert scan_forbidden_contract_imports(source) == ()


@pytest.mark.parametrize(
    "source, expected_code",
    [
        (
            "import sys\ndict.__setitem__(sys.modules, 'omega_contracts.binding', object())\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "import sys\n"
            "setter = dict.__setitem__\n"
            "setter(sys.modules, 'omega_contracts.binding', object())\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "import sys\ndict.__ior__(sys.modules, {'omega_contracts.binding': object()})\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "import sys\nsys.modules.__ior__({'omega_contracts.binding': object()})\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "dict.__setitem__(_LAZY_EXPORTS, 'Legacy', "
            "'omega_contracts.binding')\n",
            "FORBIDDEN_LAZY_EXPORT_TARGET",
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "merge = dict.__ior__\n"
            "merge(_LAZY_EXPORTS, {'Legacy': 'omega_contracts.binding'})\n",
            "FORBIDDEN_LAZY_EXPORT_TARGET",
        ),
        (
            "_LAZY_EXPORTS = {}\n_LAZY_EXPORTS.__ior__({'Legacy': 'omega_contracts.binding'})\n",
            "FORBIDDEN_LAZY_EXPORT_TARGET",
        ),
    ],
)
def test_direct_and_bound_dict_mutations_are_classified(source: str, expected_code: str) -> None:
    assert _codes(source) == {expected_code}


@pytest.mark.parametrize(
    "source, expected_code",
    [
        (
            "import sys\ndict.update(sys.modules, {'omega_contracts.binding': object()})\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "import sys\nupdate = dict.update\nupdate(sys.modules, omega_contracts=object())\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "import sys\ndict.setdefault(sys.modules, 'omega_contracts.binding', object())\n",
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "dict.update(_LAZY_EXPORTS, {'Legacy': 'omega_contracts.binding'})\n",
            "FORBIDDEN_LAZY_EXPORT_TARGET",
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "update = dict.update\n"
            "update(_LAZY_EXPORTS, Legacy='omega_contracts.binding')\n",
            "FORBIDDEN_LAZY_EXPORT_TARGET",
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "default = dict.setdefault\n"
            "default(_LAZY_EXPORTS, 'Legacy', 'omega_contracts.binding')\n",
            "FORBIDDEN_LAZY_EXPORT_TARGET",
        ),
    ],
)
def test_unbound_and_aliased_dict_update_setdefault_are_classified(
    source: str, expected_code: str
) -> None:
    assert _codes(source) == {expected_code}


@pytest.mark.parametrize(
    "source",
    [
        (
            "def run(receiver):\n"
            "    dict.__setitem__(receiver, 'omega_contracts.binding', object())\n"
        ),
        ("def run(receiver, arguments):\n    dict.__setitem__(receiver, *arguments)\n"),
    ],
)
def test_unsupported_sensitive_dict_mutation_refuses_indeterminate(
    source: str,
) -> None:
    assert _codes(source) == {"ANALYSIS_INDETERMINATE"}


@pytest.mark.parametrize(
    "source",
    [
        "import sys\ndef run(callback):\n    callback(sys.modules)\n",
        ("_LAZY_EXPORTS = {}\ndef run(callback):\n    callback(_LAZY_EXPORTS)\n"),
        "import sys\nsys.modules.clear()\n",
        ("def run(receiver):\n    dict.update(receiver, {'omega_contracts.binding': object()})\n"),
    ],
)
def test_sensitive_mapping_crossing_unsupported_call_refuses(source: str) -> None:
    assert _codes(source) == {"ANALYSIS_INDETERMINATE"}


@pytest.mark.parametrize(
    "source",
    [
        (
            "import sys\n"
            "size = len(sys.modules)\n"
            "names = list(sys.modules)\n"
            "module = sys.modules.get('canonical.module')\n"
            "pairs = sys.modules.items()\n"
        ),
        (
            "_LAZY_EXPORTS = {}\n"
            "names = set(_LAZY_EXPORTS)\n"
            "target = _LAZY_EXPORTS.get('Canonical')\n"
            "values = _LAZY_EXPORTS.values()\n"
        ),
        "import sys\nsys.modules.pop('canonical.module', None)\n",
    ],
)
def test_explicit_sensitive_mapping_read_only_and_supported_calls_are_clean(
    source: str,
) -> None:
    assert scan_forbidden_contract_imports(source) == ()


def test_bound_sensitive_mapping_pop_rejects_deleted_key() -> None:
    source = "import sys\nsys.modules.pop('omega_contracts.binding', None)\n"

    assert _codes(source) == {"FORBIDDEN_SYS_MODULES_ALIAS"}


def test_unrelated_growing_loop_widens_and_terminates_clean() -> None:
    source = (
        "items = ()\n"
        "for name in ('alpha', 'beta'):\n"
        "    items = (*items, name)\n"
        "count = len(items)\n"
    )

    assert scan_forbidden_contract_imports(source) == ()


def test_loop_carried_forbidden_target_is_detected_and_refused() -> None:
    source = (
        "from importlib import import_module\n"
        "arguments = ()\n"
        "for target in ('omega_contracts.binding',):\n"
        "    arguments = (*arguments, target)\n"
        "import_module(*arguments)\n"
    )

    assert _codes(source) == {
        "ANALYSIS_INDETERMINATE",
        "FORBIDDEN_DYNAMIC_IMPORT",
    }


def test_unknown_loop_carrier_into_dynamic_import_refuses_indeterminate() -> None:
    source = (
        "from importlib import import_module\n"
        "def run(values):\n"
        "    arguments = ()\n"
        "    for value in values:\n"
        "        arguments = (*arguments, value)\n"
        "    import_module(*arguments)\n"
    )

    assert _codes(source) == {"ANALYSIS_INDETERMINATE"}


def test_value_hash_collision_does_not_coalesce_distinct_facts() -> None:
    left = abstract_values._Value(strings=frozenset({"left"}))
    right = abstract_values._Value(strings=frozenset({"right"}))
    object.__setattr__(right, "_cached_hash", hash(left))

    assert left != right
    assert len({left, right}) == 2


def test_scanner_self_scan_completes_under_ten_seconds() -> None:
    scanner_path = Path(scanner.__file__).resolve()
    started = time.perf_counter()

    findings = scan_forbidden_contract_imports(
        scanner_path.read_text(encoding="utf-8"),
        source_path=scanner_path.as_posix(),
    )
    elapsed = time.perf_counter() - started

    assert findings == ()
    assert elapsed < 10.0, f"scanner self-scan took {elapsed:.3f}s"


def test_long_importer_alias_chain_is_iterative() -> None:
    assignments = ["import importlib", "load_0 = importlib.import_module"]
    assignments.extend(f"load_{index} = load_{index - 1}" for index in range(1, 1101))
    assignments.append("load_1100('omega_contracts.binding')")

    assert _codes("\n".join(assignments)) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_long_constant_alias_chain_is_iterative() -> None:
    assignments = ["import importlib", "load = importlib.import_module"]
    assignments.append("name_0 = 'omega_contracts.binding'")
    assignments.extend(f"name_{index} = name_{index - 1}" for index in range(1, 2501))
    assignments.append("load(name_2500)")

    assert _codes("\n".join(assignments)) == {"FORBIDDEN_DYNAMIC_IMPORT"}


def test_alternative_growth_returns_typed_analysis_limit() -> None:
    term = "('left' if flag else 'right')"
    source = (
        "import importlib\n"
        "load = importlib.import_module\n"
        "name = " + " + ".join([term] * 16) + "\nload(name)\n"
    )

    findings = scan_forbidden_contract_imports(source, source_path="growth.py")

    assert {item.code for item in findings} == {"ANALYSIS_LIMIT_EXCEEDED"}
    assert findings[0].path == "growth.py"
    assert findings[0].authority_effect is None
    assert findings[0].creates_execution_authority is False


def test_deep_valid_expression_returns_typed_nesting_limit() -> None:
    source = "result = base" + ".attribute" * 600 + "\n"

    findings = scan_forbidden_contract_imports(source, source_path="deep.py")

    assert {item.code for item in findings} == {"ANALYSIS_LIMIT_EXCEEDED"}
    assert findings[0].detail == "AST nesting budget exceeded"


def test_parser_recursion_error_is_converted_to_typed_limit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def refuse_recursion(*args: object, **kwargs: object) -> None:
        del args, kwargs
        raise RecursionError

    monkeypatch.setattr(scanner.ast, "parse", refuse_recursion)

    findings = scan_forbidden_contract_imports("pass\n", source_path="recursive.py")

    assert {item.code for item in findings} == {"ANALYSIS_LIMIT_EXCEEDED"}
    assert findings[0].detail == "parser recursion limit exceeded"


def test_scanner_digest_is_deterministic_over_twenty_runs() -> None:
    source = (
        "import importlib\nload = importlib.import_module\nload(name='omega_contracts.binding')\n"
    )
    digests = {
        hashlib.sha256(
            json.dumps(
                [finding.to_dict() for finding in scan_forbidden_contract_imports(source)],
                sort_keys=True,
                separators=(",", ":"),
            ).encode("utf-8")
        ).hexdigest()
        for _ in range(20)
    }

    assert len(digests) == 1


def test_audit_refuses_explicit_path_escape(tmp_path: Path) -> None:
    root = tmp_path / "root"
    root.mkdir()
    outside = tmp_path / "outside.py"
    outside.write_text("pass\n", encoding="utf-8", newline="\n")

    report = audit_contract_import_boundary(root, paths=(outside,))

    assert report.scanned_files == 0
    assert {item.code for item in report.violations} == {"PATH_ESCAPE"}
    assert report.authority_effect is None
    assert report.creates_execution_authority is False


def test_audit_refuses_root_discovery_and_explicit_symlinks(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "legacy.py").write_text("pass\n", encoding="utf-8", newline="\n")
    alias = tmp_path / "alias"
    try:
        alias.symlink_to(outside, target_is_directory=True)
    except OSError:
        alias.mkdir()
        original = filesystem._filesystem_alias_kind

        def fake_alias_kind(path: Path) -> str | None:
            if path == alias:
                return "SYMLINK"
            return original(path)

        monkeypatch.setattr(filesystem, "_filesystem_alias_kind", fake_alias_kind)

    root_report = audit_contract_import_boundary(alias)
    assert {item.code for item in root_report.violations} == {"ROOT_SYMLINK_REFUSED"}

    discovery_root = tmp_path / "discovery"
    discovery_root.mkdir()
    nested_alias = discovery_root / "nested"
    try:
        nested_alias.symlink_to(outside, target_is_directory=True)
    except OSError:
        nested_alias.mkdir()
        current = filesystem._filesystem_alias_kind

        def fake_nested_alias(path: Path) -> str | None:
            if path == nested_alias:
                return "SYMLINK"
            return current(path)

        monkeypatch.setattr(filesystem, "_filesystem_alias_kind", fake_nested_alias)

    discovery_report = audit_contract_import_boundary(discovery_root)
    assert {item.code for item in discovery_report.violations} == {"SYMLINK_REFUSED"}

    explicit_report = audit_contract_import_boundary(
        discovery_root,
        paths=(nested_alias / "legacy.py",),
    )
    assert {item.code for item in explicit_report.violations} == {"SYMLINK_REFUSED"}

    dotdot_report = audit_contract_import_boundary(
        discovery_root,
        paths=(nested_alias / ".." / "legacy.py",),
    )
    assert {item.code for item in dotdot_report.violations} == {"SYMLINK_REFUSED"}


def test_audit_refuses_intermediate_windows_junction(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = tmp_path / "root"
    root.mkdir()
    junction = root / "junction"
    junction.mkdir()
    original = filesystem._filesystem_alias_kind

    def fake_alias_kind(path: Path) -> str | None:
        if path == junction:
            return "JUNCTION"
        return original(path)

    monkeypatch.setattr(filesystem, "_filesystem_alias_kind", fake_alias_kind)

    report = audit_contract_import_boundary(
        root,
        paths=(junction / "nested" / "source.py",),
    )

    assert {item.code for item in report.violations} == {"JUNCTION_REFUSED"}


def test_ar010_no_exported_trait_accepts_everything() -> None:
    from collections.abc import Mapping
    import omega_engine_governance.contracts as contracts
    accepts = []
    for name in contracts.__all__:
        value = getattr(contracts, name)
        for group in value.values() if isinstance(value, Mapping) else ():
            for trait in group if isinstance(group, tuple) else ():
                if isinstance(trait, contracts.ContractTrait) and trait.validate(object()) is True:
                    accepts.append(f"{name}:{trait.name}")
    assert accepts == []
    assert "LAYER_OBLIGATIONS" not in contracts.__all__
    assert not hasattr(contracts, "LAYER_OBLIGATIONS")


def test_ar010_layer_obligations_not_bound_in_production() -> None:
    import ast
    import omega_engine_governance
    root = Path(omega_engine_governance.__file__).resolve().parent
    bound = []
    for path in sorted(root.rglob("*.py")):
        if "tests" in path.relative_to(root).parts:
            continue
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"), filename=str(path))):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target] if isinstance(node, (ast.AnnAssign, ast.AugAssign)) else []
            names = [target.id for target in targets if isinstance(target, ast.Name)]
            imported = [item.asname or item.name for item in node.names] if isinstance(node, (ast.Import, ast.ImportFrom)) else []
            if "LAYER_OBLIGATIONS" in names + imported:
                bound.append(f"{path.relative_to(root).as_posix()}:{node.lineno}")
    assert bound == []


def test_ar010_no_authority_exports_only_guard() -> None:
    from omega_engine_governance.contracts import no_authority
    assert not hasattr(no_authority, "validate")
    assert callable(no_authority.NoAuthorityGuard.validate)
