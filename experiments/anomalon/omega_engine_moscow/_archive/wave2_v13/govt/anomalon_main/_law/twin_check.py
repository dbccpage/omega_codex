"""Sibling YAML body check for generated contract twins.

The in-file ``expected_id`` string is not evidence. The id and the rest of
the body are the sibling ``*.contract.yaml`` beside the twin.
``validate_contract`` compares that YAML body with the embedded contract
body. A same-id edit of any other field returns false. An id mismatch is
a ``ValueError``.

AuthorityEffect: None.
"""

from __future__ import annotations

import datetime
import json
from pathlib import Path
from typing import Any, Mapping


def sibling_contract_yaml(twin_path: Path) -> Path:
    name = Path(twin_path).name
    suffix = "_contract.py"
    if not name.endswith(suffix):
        raise ValueError(f"twin name must end with {suffix}: {name}")
    return Path(twin_path).with_name(name[: -len(suffix)] + ".contract.yaml")


def _document_id(document: Mapping[str, Any], label: str) -> str:
    for key in ("contract_id", "packet_id"):
        value = document.get(key)
        if type(value) is str and value != "":
            return value
    raise ValueError(f"{label} has no contract_id or packet_id")


def _strict_json_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key: {key!r}")
        out[key] = val
    return out


def body_id(raw_json: str) -> str:
    loaded = json.loads(raw_json, object_pairs_hook=_strict_json_pairs)
    if not isinstance(loaded, dict):
        raise ValueError("RAW_CONTRACT_JSON root must be an object")
    return _document_id(loaded, "RAW_CONTRACT_JSON")


def _yaml_load(text: str) -> Any:
    try:
        import yaml
    except ImportError as exc:  # pragma: no cover
        raise RuntimeError("PyYAML is required to read the sibling contract") from exc

    class _StrictYamlLoader(yaml.SafeLoader):
        pass

    def _construct_mapping(loader: yaml.SafeLoader, node: Any, deep: bool = False) -> dict[Any, Any]:
        loader.flatten_mapping(node)
        mapping: dict[Any, Any] = {}
        seen: set[tuple[type, Any]] = set()
        for key_node, value_node in node.value:
            key = loader.construct_object(key_node, deep=deep)
            if isinstance(key, (datetime.datetime, datetime.date)):
                key = key.isoformat()
            try:
                typed_key = (type(key), key)
                is_dup = typed_key in seen or key in mapping
            except TypeError as exc:
                raise ValueError(f"unhashable YAML key: {key!r}") from exc
            if is_dup:
                raise ValueError(f"duplicate YAML key: {key!r}")
            seen.add(typed_key)
            mapping[key] = loader.construct_object(value_node, deep=deep)
        return mapping

    _StrictYamlLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _construct_mapping)
    return yaml.load(text, Loader=_StrictYamlLoader)  # noqa: S506


def _plain(value: Any) -> Any:
    """Compare documents, not PyYAML date objects."""
    if isinstance(value, dict):
        return {key: _plain(item) for key, item in value.items()}
    if isinstance(value, list):
        return [_plain(item) for item in value]
    if isinstance(value, (datetime.datetime, datetime.date)):
        return value.isoformat()
    return value


def _exact_equal(left: Any, right: Any) -> bool:
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        if len(left) != len(right):
            return False
        left_typed = {(type(k), k): v for k, v in left.items()}
        right_typed = {(type(k), k): v for k, v in right.items()}
        return left_typed.keys() == right_typed.keys() and all(
            _exact_equal(v, right_typed[tk]) for tk, v in left_typed.items()
        )
    if isinstance(left, list):
        return len(left) == len(right) and all(_exact_equal(x, y) for x, y in zip(left, right))
    return left == right


def _load_body(text: str, label: str) -> dict[str, Any]:
    stripped = text.lstrip()
    if stripped.startswith("{") or stripped.startswith("["):
        try:
            loaded: Any = json.loads(text, object_pairs_hook=_strict_json_pairs)
        except json.JSONDecodeError:
            loaded = _yaml_load(text)
    else:
        loaded = _yaml_load(text)
    loaded = _plain(loaded)
    if not isinstance(loaded, dict):
        raise ValueError(f"{label} root must be a mapping")
    if type(loaded.get("layer")) is bool:
        raise ValueError(f"{label} layer must be str or int, not bool")
    return loaded


def validate_contract(embedded_body: str, sibling_yaml: str) -> bool:
    """Return whether the sibling YAML body matches the embedded contract body."""
    embedded = _load_body(embedded_body, "embedded body")
    sibling = _load_body(sibling_yaml, "sibling yaml")
    embedded_id = _document_id(embedded, "embedded body")
    sibling_id = _document_id(sibling, "sibling yaml")
    if embedded_id != sibling_id:
        raise ValueError(f"sibling yaml id mismatch: sibling {sibling_id}, in-file {embedded_id}")
    return _exact_equal(embedded, sibling)


def assert_sibling_yaml_id(twin_path: Path, raw_json: str) -> None:
    """Refuse when the sibling YAML id or body differs from the embedded contract."""
    yaml_path = sibling_contract_yaml(twin_path)
    if not yaml_path.is_file():
        raise ValueError(f"sibling contract yaml missing: {yaml_path}")
    sibling_yaml = yaml_path.read_text(encoding="utf-8")
    if not validate_contract(raw_json, sibling_yaml):
        raise ValueError(f"sibling yaml body mismatch: {yaml_path.name}")
