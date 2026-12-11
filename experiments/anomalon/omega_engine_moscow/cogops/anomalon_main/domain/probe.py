"""Closed probe registry and pure defect predicates. AuthorityEffect: None."""

from __future__ import annotations

import ast
from dataclasses import dataclass

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.subject import domain_python, outer_layer_names
from omega_engine_cognitive_operations.domain.value_objects import FindingCode, ProbeId, SubjectKind

PROBE_KINDS: dict[ProbeId, frozenset[SubjectKind]] = {
    ProbeId.VACUOUS_TEST: frozenset({SubjectKind.TEST}),
    ProbeId.AUTHORITY_FRONTMATTER: frozenset(
        {SubjectKind.AGENT, SubjectKind.SKILL, SubjectKind.RULE}
    ),
    ProbeId.DOSSIER_BINDING: frozenset({SubjectKind.COUNCIL_MEMBER}),
    ProbeId.DOMAIN_IMPORT_BOUNDARY: frozenset({SubjectKind.CODE}),
}

_NONE_TOKENS = frozenset({"none", "null"})


def default_probes(kind: SubjectKind, path: str) -> tuple[ProbeId, ...]:
    if kind is SubjectKind.TEST:
        return (ProbeId.VACUOUS_TEST,)
    if kind in (SubjectKind.AGENT, SubjectKind.SKILL, SubjectKind.RULE):
        return (ProbeId.AUTHORITY_FRONTMATTER,)
    if kind is SubjectKind.COUNCIL_MEMBER:
        return (ProbeId.DOSSIER_BINDING,)
    if kind is SubjectKind.CODE and domain_python(path):
        return (ProbeId.DOMAIN_IMPORT_BOUNDARY,)
    return ()


def resolve_probes(
    kind: SubjectKind,
    path: str,
    requested: tuple[ProbeId, ...] | None,
) -> Result[tuple[ProbeId, ...], Refusal]:
    probes = default_probes(kind, path) if requested is None else _unique(requested)
    if not probes:
        return Err(
            Refusal(
                RefusalCode.NO_APPLICABLE_PROBES,
                "No examination probes were selected for this subject",
            )
        )
    for probe in probes:
        if type(probe) is not ProbeId:
            return Err(Refusal(RefusalCode.UNKNOWN_PROBE, "probe is not a ProbeId"))
        if kind not in PROBE_KINDS[probe]:
            return Err(
                Refusal(
                    RefusalCode.KIND_PROBE_MISMATCH,
                    f"{probe.value} does not examine {kind.value}",
                )
            )
        if probe is ProbeId.DOMAIN_IMPORT_BOUNDARY and not domain_python(path):
            return Err(
                Refusal(
                    RefusalCode.KIND_PROBE_MISMATCH,
                    "domain_import_boundary examines Python files under domain/",
                )
            )
    return Ok(probes)


def _unique(probes: tuple[ProbeId, ...]) -> tuple[ProbeId, ...]:
    seen: list[ProbeId] = []
    for probe in probes:
        if probe not in seen:
            seen.append(probe)
    return tuple(seen)


def _walk_asserts(node: ast.AST) -> list[ast.Assert]:
    found: list[ast.Assert] = []
    for child in ast.iter_child_nodes(node):
        if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            continue
        if isinstance(child, ast.Assert):
            found.append(child)
        found.extend(_walk_asserts(child))
    return found


def _vacuous_assert(test: ast.expr) -> bool:
    if isinstance(test, ast.Constant) and test.value is True:
        return True
    if (
        isinstance(test, ast.Compare)
        and len(test.ops) == 1
        and isinstance(test.ops[0], ast.IsNot)
        and len(test.comparators) == 1
        and isinstance(test.comparators[0], ast.Constant)
        and test.comparators[0].value is None
    ):
        return True
    return False


def vacuous_test_functions(tree: ast.AST) -> tuple[tuple[str, int], ...]:
    """(name, line) of every `test_*` function with no assert or only vacuous asserts."""
    found: list[tuple[str, int]] = []
    for node in ast.walk(tree):
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        if not node.name.startswith("test_"):
            continue
        asserts = _walk_asserts(node)
        if not asserts or all(_vacuous_assert(item.test) for item in asserts):
            found.append((node.name, node.lineno))
    return tuple(found)


def vacuous_test_lines(tree: ast.AST) -> tuple[int, ...]:
    return tuple(line for _, line in vacuous_test_functions(tree))


def authority_codes(data: object) -> tuple[tuple[FindingCode, str], ...]:
    """Absence is a defect. Integers 0 and 1 are not booleans."""
    effect_key = "authority_effect"
    mint_key = "model_may_mint_real_world_authority"
    if type(data) is not dict:
        return ((FindingCode.UNDECLARED_AUTHORITY, effect_key),)
    items: list[tuple[FindingCode, str]] = []
    if effect_key not in data:
        items.append((FindingCode.UNDECLARED_AUTHORITY, effect_key))
    else:
        value = data[effect_key]
        token = value.strip().lower() if type(value) is str else None
        if not (value is None or token in _NONE_TOKENS):
            items.append((FindingCode.AUTHORITY_MINT, effect_key))
    if mint_key not in data:
        items.append((FindingCode.UNDECLARED_AUTHORITY, mint_key))
    else:
        flag = data[mint_key]
        if type(flag) is not bool or flag is True:
            items.append((FindingCode.AUTHORITY_MINT, mint_key))
    return tuple(items)


def extract_actor_id(document: object) -> str | None:
    if type(document) is not dict:
        return None
    model = document.get("anomalon_actor_model")
    if type(model) is not dict:
        return None
    meta = model.get("metadata")
    if type(meta) is not dict:
        return None
    actor = meta.get("actor_id")
    if type(actor) is not str or actor == "":
        return None
    return actor


def outer_import_lines(tree: ast.AST, path: str) -> tuple[int, ...]:
    lines: list[int] = []
    parts = path.replace("\\", "/").split("/")[:-1]
    if not parts:
        return ()
    package = parts[0]
    prefixes = tuple(f"{package}.{name}" for name in outer_layer_names())

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            module = node.module or ""
            if node.level:
                if node.level > len(parts):
                    continue
                base = ".".join(parts[: len(parts) - node.level + 1])
                module = f"{base}.{module}" if module else base
            imports = [module, *(f"{module}.{alias.name}" for alias in node.names)]
        else:
            continue

        if any(
            name == prefix or name.startswith(prefix + ".")
            for name in imports
            for prefix in prefixes
        ):
            lines.append(node.lineno)

    return tuple(lines)

@dataclass(frozen=True, slots=True, eq=True)
class Finding:
    probe_id: ProbeId
    code: FindingCode
    path: str
    line: int

    def __post_init__(self) -> None:
        if type(self.line) is not int or self.line < 1:
            raise ValueError("finding line must be a positive int")
