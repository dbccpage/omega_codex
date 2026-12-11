"""Inspect Woland V1 source bindings without asserting operational readiness.

A matching declaration or test name is source evidence only. This checker does
not execute acceptance tests, verify their results, or promote a deployment.
AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
import tomllib
from pathlib import Path, PurePosixPath

import yaml

PROFILE = Path("omega_engine_woland/program_profiles/operating/woland_v1.yaml")
_ADAPTER = "omega_engine_woland/infrastructure/research/checker_adapter.py"
_CUSTODY = "omega_engine_woland/infrastructure/researcher/run_custody_store.py"
_MODE_CEILINGS = {
    "diagnostic_exploration": "record_only",
    "protected_execution": "run_selected_work",
    "experimental_selection": "change_experimental_incumbent",
    "production_promotion": "scoped_promotion_with_rollback_parent",
}
_SCHEMAS = {
    "omega.antiskill.danger-signal-receipt.v1": (
        "omega_engine_epistemic_immune_system/domain/guard_activation.py",
        "DANGER_SIGNAL_SCHEMA_V1",
    ),
    "omega.antiskill.guard-activation-receipt.v1": (
        "omega_engine_epistemic_immune_system/domain/guard_activation.py",
        "GUARD_ACTIVATION_SCHEMA_V1",
    ),
    "omega.woland.thymus_check.v2": (
        "omega_engine_woland/infrastructure/estates/oeeis_immune.py",
        "schema_field",
    ),
    "omega.woland.critique-loop-layout.v2": (
        "omega_engine_woland/replay.py",
        "output_layout_comparison",
    ),
    "pfp.wf11.dual_certificate_checkers.v1": (_ADAPTER, "ADAPTER_VERSION"),
}
_BLOCKERS = {
    "reply_validation",
    "replay_receipts",
    "run_custody",
    "guard_independence",
    "harness_checkers",
    "lineage_taint",
}


class _UniqueProfileLoader(yaml.SafeLoader):
    pass


def _unique_mapping(loader, node, deep=False):
    result = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        if type(key) is not str or key in result:
            raise ValueError("profile mappings require unique string keys")
        result[key] = loader.construct_object(value_node, deep=deep)
    return result


_UniqueProfileLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _unique_mapping
)


def _require(condition, label):
    if not condition:
        raise ValueError(label)


def _fields(value, keys, label):
    _require(type(value) is dict and set(value) == set(keys), f"{label}: invalid fields")


def _text(value, label):
    _require(type(value) is str and bool(value.strip()), f"{label}: nonempty string required")


def _items(value, label, *, nonempty=True):
    _require(type(value) is list and (value or not nonempty), f"{label}: array required")
    return value


def _relative(value, label):
    _text(value, label)
    path = PurePosixPath(value)
    _require(
        not path.is_absolute()
        and ".." not in path.parts
        and str(path) == value
        and "\\" not in value
        and "\x00" not in value,
        f"{label}: normalized relative path required",
    )


def _path(repo, relative):
    _relative(relative, "source path")
    path = (repo / relative).resolve()
    _require(path.is_relative_to(repo.resolve()), "source path escapes the requested tree")
    return path


def _profile_shape(profile):
    _fields(
        profile,
        {
            "profile_id",
            "profile_version",
            "authority_effect",
            "status_rule",
            "native",
            "schemas",
            "modes",
            "required_checkers",
            "budget_and_recovery",
            "blockers",
            "open_items",
            "vectors",
        },
        "profile",
    )
    _require(profile["profile_id"] == "woland.v1", "profile_id: unsupported profile")
    _require(
        type(profile["profile_version"]) is int and profile["profile_version"] == 1,
        "profile_version: expected integer 1",
    )
    _require(profile["authority_effect"] == "None", "authority_effect must be None")
    _text(profile["status_rule"], "status_rule")
    native = profile["native"]
    _fields(native, {"binary", "workspace_manifest", "workspace_version"}, "native")
    _require(native["binary"] == "omega_symbol_game", "native.binary: unexpected host")
    _require(
        native["workspace_manifest"] == "omega_engine/crates_rs/Cargo.toml",
        "native.workspace_manifest: unexpected source",
    )
    _text(native["workspace_version"], "native.workspace_version")
    names = []
    for schema in _items(profile["schemas"], "schemas"):
        _fields(schema, {"name", "file"}, "schema")
        _require(
            type(schema["name"]) is str and schema["name"] in _SCHEMAS,
            "schema: unknown declaration",
        )
        _require(schema["file"] == _SCHEMAS[schema["name"]][0], "schema: unexpected source")
        names.append(schema["name"])
    _require(
        len(names) == len(_SCHEMAS) and set(names) == set(_SCHEMAS),
        "schemas: missing or duplicate declaration",
    )
    _fields(profile["modes"], _MODE_CEILINGS, "modes")
    for name, ceiling in _MODE_CEILINGS.items():
        mode = profile["modes"][name]
        _fields(mode, {"effect_ceiling", "gates"}, f"modes.{name}")
        _require(mode["effect_ceiling"] == ceiling, f"modes.{name}.effect_ceiling differs")
        _text(mode["gates"], f"modes.{name}.gates")
    _fields(profile["required_checkers"], {"research_harness"}, "required_checkers")
    harness = profile["required_checkers"]["research_harness"]
    _fields(harness, {"adapter_version", "adapter_digest", "corpus", "rule"}, "research_harness")
    for key, value in harness.items():
        _text(value, f"required_checkers.research_harness.{key}")
    _require(
        re.fullmatch(r"[0-9a-f]{64}", harness["adapter_digest"]) is not None,
        "required_checkers.research_harness.adapter_digest: exact SHA-256 required",
    )
    budget = profile["budget_and_recovery"]
    _fields(budget, {"run_custody_lease_ns", "rule"}, "budget_and_recovery")
    _require(
        type(budget["run_custody_lease_ns"]) is int and budget["run_custody_lease_ns"] > 0,
        "run_custody_lease_ns: positive integer required",
    )
    _text(budget["rule"], "budget_and_recovery.rule")
    ids = []
    for blocker in _items(profile["blockers"], "blockers"):
        _fields(blocker, {"id", "review_section", "fix", "tests"}, "blocker")
        _text(blocker["id"], "blocker.id")
        _text(blocker["fix"], "blocker.fix")
        _require(type(blocker["review_section"]) is int, "blocker.review_section: integer required")
        ids.append(blocker["id"])
        for test in _items(blocker["tests"], "blocker.tests"):
            _fields(test, {"file", "functions"}, "blocker.test")
            _relative(test["file"], "blocker.test.file")
            functions = _items(test["functions"], "blocker.test.functions")
            for name in functions:
                _text(name, "blocker.test.function")
            _require(
                len(set(functions)) == len(functions), "blocker.test.functions: duplicate name"
            )
    _require(
        len(ids) == len(_BLOCKERS) and set(ids) == _BLOCKERS,
        "blockers: missing or duplicate blocker",
    )
    open_ids = []
    for item in _items(profile["open_items"], "open_items", nonempty=False):
        _fields(item, {"id", "note"}, "open_item")
        _text(item["id"], "open_item.id")
        _text(item["note"], "open_item.note")
        open_ids.append(item["id"])
    _require(len(set(open_ids)) == len(open_ids), "open_items: duplicate id")
    vectors = profile["vectors"]
    _fields(vectors, {"directory", "files"}, "vectors")
    _require(
        vectors["directory"] == (PROFILE.parent / "vectors").as_posix(),
        "vectors.directory: unexpected source",
    )
    _require(type(vectors["files"]) is dict and bool(vectors["files"]), "vectors.files required")
    for name, pin in vectors["files"].items():
        _relative(name, "vectors.files path")
        _require(
            type(pin) is str and re.fullmatch(r"[0-9a-f]{64}", pin) is not None,
            "vectors.files: exact SHA-256 required",
        )


def _source_tree(path):
    return ast.parse(path.read_text(encoding="utf-8"))


def _literals(tree, names):
    found = {}
    for node in tree.body:
        targets = (
            node.targets
            if isinstance(node, ast.Assign)
            else ([node.target] if isinstance(node, ast.AnnAssign) else [])
        )
        for target in targets:
            if isinstance(target, ast.Name) and target.id in names:
                _require(target.id not in found, f"duplicate declaration: {target.id}")
                found[target.id] = ast.literal_eval(node.value)
    _require(set(found) == set(names), "missing literal declarations: " + ", ".join(sorted(names)))
    return found


def _binding_nodes(node):
    for child in ast.iter_child_nodes(node):
        if isinstance(child, ast.Expr):
            continue  # Comments, docstrings and bare expressions are not declarations.
        yield child
        yield from _binding_nodes(child)


def _schema_present(repo, name):
    filename, binding = _SCHEMAS[name]
    tree = _source_tree(_path(repo, filename))
    if binding not in {"schema_field", "output_layout_comparison"}:
        return _literals(tree, {binding})[binding] == name
    for node in _binding_nodes(tree):
        if binding == "schema_field" and isinstance(node, ast.Dict):
            if any(
                isinstance(key, ast.Constant)
                and key.value == "schema"
                and isinstance(value, ast.Constant)
                and value.value == name
                for key, value in zip(node.keys, node.values)
            ):
                return True
        if binding == "output_layout_comparison" and isinstance(node, ast.Compare):
            left = node.left
            if (
                len(node.ops) == 1
                and isinstance(node.ops[0], ast.Eq)
                and isinstance(left, ast.Call)
                and isinstance(left.func, ast.Attribute)
                and left.func.attr == "get"
                and len(left.args) == 1
                and isinstance(left.args[0], ast.Constant)
                and left.args[0].value == "output_layout"
                and isinstance(node.comparators[0], ast.Constant)
                and node.comparators[0].value == name
            ):
                return True
    return False


def _adapter_record(repo):
    values = _literals(
        _source_tree(_path(repo, _ADAPTER)), {"ADAPTER_VERSION", "CORPUS_LAYOUT", "PINNED_FILES"}
    )
    _text(values["ADAPTER_VERSION"], "adapter_version declaration")
    _relative(values["CORPUS_LAYOUT"], "adapter corpus layout")
    pins = values["PINNED_FILES"]
    _require(type(pins) is dict and bool(pins), "adapter PINNED_FILES required")
    for path, pin in pins.items():
        _relative(path, "adapter file")
        _require(
            type(pin) is str and re.fullmatch(r"[0-9a-f]{64}", pin) is not None,
            "adapter file digest invalid",
        )
    return {
        "adapter_version": values["ADAPTER_VERSION"],
        "corpus_layout": values["CORPUS_LAYOUT"],
        "files": dict(sorted(pins.items())),
    }


def vector_digests(repo: Path, directory: str) -> dict[str, str]:
    root = _path(Path(repo), directory)
    result = {}
    for path in sorted(root.rglob("*")):
        if path.is_file() and "__pycache__" not in path.parts:
            _require(path.resolve().is_relative_to(root), "vector path escapes its directory")
            result[path.relative_to(root).as_posix()] = hashlib.sha256(
                path.read_bytes()
            ).hexdigest()
    return result


def _check_bindings(repo, profile):
    defects = []
    native = profile["native"]
    manifest = tomllib.loads(_path(repo, native["workspace_manifest"]).read_text(encoding="utf-8"))
    workspace = manifest.get("workspace")
    _require(type(workspace) is dict, "native.workspace_manifest: workspace table required")
    package = workspace.get("package")
    _require(type(package) is dict, "native.workspace_manifest: workspace.package table required")
    observed = package.get("version")
    if observed != native["workspace_version"]:
        defects.append(
            f"native.workspace_version: profile {native['workspace_version']}, tree {observed}"
        )
    for schema in profile["schemas"]:
        if not _schema_present(repo, schema["name"]):
            defects.append(
                f"schema {schema['name']} has no matching declaration in {schema['file']}"
            )
    harness = profile["required_checkers"]["research_harness"]
    record = _adapter_record(repo)
    if harness["adapter_version"] != record["adapter_version"]:
        defects.append("required_checkers.research_harness.adapter_version differs from the tree")
    expected = hashlib.sha256(
        json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    ).hexdigest()
    if harness["adapter_digest"] != expected:
        defects.append("required_checkers.research_harness.adapter_digest differs from the tree")
    if harness["corpus"] != "proposal_fidelity_protocol_pfp " + record["corpus_layout"]:
        defects.append("required_checkers.research_harness.corpus differs from the tree")
    vectors = profile["vectors"]
    if vector_digests(repo, vectors["directory"]) != vectors["files"]:
        defects.append("vectors.files differ from the vector directory")
    return defects


def _custody_lease(repo):
    path = _path(repo, _CUSTODY)
    if not path.is_file():
        return None
    found = re.search(r"^DEFAULT_LEASE_NS\s*=\s*(.+)$", path.read_text(encoding="utf-8"), re.M)
    if not found:
        return None
    expression = ast.parse(found.group(1).strip(), mode="eval").body
    if isinstance(expression, ast.Constant) and type(expression.value) is int:
        return expression.value
    if (
        isinstance(expression, ast.BinOp)
        and isinstance(expression.op, ast.Mult)
        and all(
            isinstance(side, ast.Constant) and type(side.value) is int
            for side in (expression.left, expression.right)
        )
    ):
        return expression.left.value * expression.right.value
    return None


def _functions(path):
    if path.suffix == ".py":
        return {
            node.name
            for node in _source_tree(path).body
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
        }
    return set(re.findall(r"^\s*fn\s+([a-z0-9_]+)\s*\(", path.read_text(encoding="utf-8"), re.M))


def check_operating_profile(repo: Path, profile_path: Path | None = None) -> dict:
    """Return source findings; test presence never establishes acceptance or READY."""
    repo = Path(repo)
    raw = None
    profile = {}
    defects, pending, blockers, open_items = [], [], {}, []
    try:
        raw = (repo / (profile_path or PROFILE)).read_bytes()
        loader = _UniqueProfileLoader(raw)
        try:
            profile = loader.get_single_data()
        finally:
            loader.dispose()
        _profile_shape(profile)
        defects.extend(_check_bindings(repo, profile))
        lease = _custody_lease(repo)
        if lease is None:
            pending.append(
                "budget_and_recovery.run_custody_lease_ns: no owned-lock lease on this tree"
            )
        elif lease != profile["budget_and_recovery"]["run_custody_lease_ns"]:
            defects.append("run_custody_lease_ns differs from the tree")
        for blocker in profile["blockers"]:
            missing = []
            for test in blocker["tests"]:
                path = _path(repo, test["file"])
                present = _functions(path) if path.is_file() else set()
                missing.extend(
                    f"{test['file']}::{name}" for name in test["functions"] if name not in present
                )
            blockers[blocker["id"]] = {
                "state": "PENDING" if missing else "SOURCE_PRESENT",
                "missing": missing,
                "fix": blocker["fix"],
                "acceptance_verified": False,
            }
        open_items = [item["id"] for item in profile["open_items"]]
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        SyntaxError,
        RecursionError,
        RuntimeError,
        yaml.YAMLError,
    ) as exc:
        defects.append(f"operating profile: {exc}")
    source_complete = (
        bool(blockers)
        and not pending
        and all(blocker["state"] == "SOURCE_PRESENT" for blocker in blockers.values())
    )
    pending.append(
        "acceptance_results: this source inspection does not verify executed test results"
    )
    return {
        "profile_id": profile.get("profile_id") if type(profile) is dict else None,
        "profile_version": profile.get("profile_version") if type(profile) is dict else None,
        "profile_sha256": hashlib.sha256(raw).hexdigest() if raw is not None else None,
        "status": "DEFECT" if defects else "NOT_READY",
        "source_bindings_status": "DEFECT"
        if defects
        else ("MATCH" if source_complete else "INCOMPLETE"),
        "acceptance_verified": False,
        "readiness_scope": "source_bindings_only",
        "defects": defects,
        "pending": pending,
        "blockers": blockers,
        "open_items": open_items,
        "authority_effect": "None",
    }


__all__ = ["PROFILE", "check_operating_profile", "vector_digests"]
