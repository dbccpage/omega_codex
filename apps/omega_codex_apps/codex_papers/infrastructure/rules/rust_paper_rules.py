"""Native paper-rules adapter over the Rust host. AuthorityEffect: None.

Shapes requests for the host actions `paper_rules_catalog`,
`paper_rules_evaluate`, `paper_text_probe` and `paper_review_adjudicate`
(large requests travel through their digest-bound `_file` twins) and returns
the decoded answers. It decides nothing: a missing host, a transport failure
or a refused request is ``PaperRulesUnavailableError``, never a Python
fallback.

Two rules judge Python syntax. The host has no Python parser, so this adapter
reports what ``ast`` sees in ``test_*.py`` and ``verify*.py`` files as syntax
facts; the host applies the rules to those facts.
"""

from __future__ import annotations

import ast
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence

from ...domain.rules.base_rule import PaperContext
from ...domain.rules.ports import (
    PaperRulesUnavailableError,
    register_paper_rules_port,
)
from .filesystem_package_reader import (
    FilesystemPackageReader,
)

SYNTAX_RULE_IDS = frozenset({"R_NO_FLOOR_ASSERTIONS_ON_CUSTODY_COUNTS", "R_VERIFIER_NO_FAIL_OPEN"})
_SYNTAX_FILE = re.compile(r"(^|/)(test_|verify)[^/]*\.py$")


def _operand(node: ast.AST) -> Dict[str, Any]:
    names: List[str] = []
    attrs: List[str] = []
    calls: List[str] = []
    for sub in ast.walk(node):
        if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
            calls.append(sub.func.id)
        if isinstance(sub, ast.Name):
            names.append(sub.id)
        if isinstance(sub, ast.Attribute):
            attrs.append(sub.attr)
    literal = None
    if isinstance(node, ast.Constant) and type(node.value) is int:
        literal = str(node.value)
    return {"int": literal, "names": names, "attrs": attrs, "calls": calls}


def _statement_kind(stmt: ast.stmt) -> str:
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
        return "Expr:Constant"
    return type(stmt).__name__


def _handler_types(handler: ast.ExceptHandler) -> Optional[List[str]]:
    if handler.type is None:
        return None
    nodes = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
    return [n.id if isinstance(n, ast.Name) else n.attr if isinstance(n, ast.Attribute) else "?" for n in nodes]


def python_syntax_facts(source: str) -> Dict[str, Any]:
    """What ``ast`` reports about one file, in ``ast.walk`` order."""
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError):
        return {"syntax_error": True}
    asserts: List[Dict[str, Any]] = []
    handlers: List[Dict[str, Any]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert) and isinstance(node.test, ast.Compare):
            test = node.test
            asserts.append({
                "line": node.lineno,
                "text": ast.unparse(test),
                "ops": [type(op).__name__ for op in test.ops],
                "left": _operand(test.left),
                "right": _operand(test.comparators[0]),
            })
        elif isinstance(node, ast.ExceptHandler):
            handlers.append({
                "line": node.lineno,
                "types": _handler_types(node),
                "body": [_statement_kind(stmt) for stmt in node.body],
            })
    return {"syntax_error": False, "asserts": asserts, "handlers": handlers}


def package_wire(ctx: PaperContext) -> Dict[str, Any]:
    """The host's package form: a directory it walks, or the files themselves."""
    if ctx.package_dir is not None and isinstance(ctx.reader, FilesystemPackageReader):
        return {"directory": str(ctx.package_dir)}
    files: List[Dict[str, str]] = []
    for path, data in sorted(ctx.get_all_files().items()):
        try:
            files.append({"path": path, "text": data.decode("utf-8")})
        except UnicodeDecodeError:
            files.append({"path": path, "hex": data.hex()})
    wire: Dict[str, Any] = {"files": files}
    if ctx.package_dir is not None:
        wire["package_dir"] = str(ctx.package_dir)
    return wire


def _split_error(error: str) -> tuple[str, str]:
    head, _, rest = error.partition(":")
    if rest and head.isupper() and " " not in head:
        return head, rest.strip()
    return "PAPER_RULES_HOST_REFUSED", error


class RustPaperRules:
    """``PaperRulesPort`` over ``RustSymbolGameHost``."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host
        self._catalog: Optional[Mapping[str, Any]] = None

    def _resolved_host(self) -> Any:
        if self._host is None:
            from .symbol_game_host import SymbolGameHost

            self._host = SymbolGameHost()
        return self._host

    def _call(self, action: str, payload: Mapping[str, Any]) -> Any:
        try:
            response = self._resolved_host().invoke_runtime_with_file(
                action, dict(payload), file_action=f"{action}_file"
            )
        except Exception as error:  # the host could not be started at all
            raise PaperRulesUnavailableError("PAPER_RULES_HOST_UNAVAILABLE", type(error).__name__) from error
        value = getattr(response, "value", None)
        if not isinstance(value, Mapping):
            refusal = getattr(response, "error", response)
            code = getattr(refusal, "code", "PAPER_RULES_HOST_UNAVAILABLE")
            raise PaperRulesUnavailableError(str(code), str(getattr(refusal, "message", refusal)))
        if not value.get("success"):
            raise PaperRulesUnavailableError(*_split_error(str(value.get("error"))))
        return value.get("result")

    def catalog(self) -> Mapping[str, Any]:
        if self._catalog is None:
            try:
                response = self._resolved_host().invoke_runtime("paper_rules_catalog", {})
            except Exception as error:
                raise PaperRulesUnavailableError("PAPER_RULES_HOST_UNAVAILABLE", type(error).__name__) from error
            value = getattr(response, "value", None)
            if not isinstance(value, Mapping) or not value.get("success"):
                detail = value.get("error") if isinstance(value, Mapping) else getattr(response, "error", response)
                raise PaperRulesUnavailableError("PAPER_RULES_HOST_UNAVAILABLE", str(detail))
            self._catalog = value["result"]
        return self._catalog

    def evaluate(self, ctx: PaperContext, rule_ids: Sequence[str]) -> Sequence[Mapping[str, Any]]:
        payload: Dict[str, Any] = {"package": package_wire(ctx), "rule_ids": list(rule_ids)}
        if SYNTAX_RULE_IDS.intersection(rule_ids):
            payload["python_syntax"] = {
                path: python_syntax_facts(ctx.read_text(path))
                for path in ctx.list_paths()
                if _SYNTAX_FILE.search(path)
            }
        result = self._call("paper_rules_evaluate", payload)
        records = result.get("results") if isinstance(result, Mapping) else None
        if (
            not isinstance(records, list)
            or not all(isinstance(record, Mapping) for record in records)
            or [record.get("rule_id") for record in records] != list(rule_ids)
        ):
            raise PaperRulesUnavailableError("HOST_RUNTIME_OUTCOME_INVALID", "Rules differ from the request.")
        return records

    def probe(self, payload: Mapping[str, Any]) -> Any:
        return self._call("paper_text_probe", payload)["output"]

    def adjudicate(self, bundle: Mapping[str, Any], custody_errors: Sequence[str]) -> dict[str, Any]:
        result = self._call("paper_review_adjudicate", {"bundle": dict(bundle), "custody_errors": list(custody_errors)})
        return dict(result)


register_paper_rules_port(RustPaperRules())

__all__ = ["RustPaperRules", "package_wire", "python_syntax_facts"]
