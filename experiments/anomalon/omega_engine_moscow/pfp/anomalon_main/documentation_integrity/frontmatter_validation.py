"""Frontmatter and encoding validation. AuthorityEffect: None."""

from __future__ import annotations

import re
from typing import Any

from .domain import MOJIBAKE_MARKERS, Findings, yaml

# ==============================================================================
# Frontmatter Constants (review table: FRONTMATTER_CONSTANTS)
# ==============================================================================

FRONTMATTER_DELIMITER = "---"
FRONTMATTER_CLOSING_DELIMITERS = frozenset({"---", "..."})
UTF8_BOM = b"\xef\xbb\xbf"
AUTHORITY_EFFECT_NONE = "None"

FIELD_ALIASES = "aliases"
FIELD_RELATED = "related"
FIELD_PREREQUISITES = "prerequisites"
FIELD_AUDIENCE = "audience"
FIELD_SOURCE_PATHS = "source_paths"
FIELD_AUTHORITY_EFFECT = "authority_effect"
FIELD_VERIFICATION = "verification"

STRING_LIST_FIELDS = frozenset({FIELD_ALIASES, FIELD_RELATED, FIELD_PREREQUISITES})

KEY_CANONICAL_FRONTMATTER = "canonical_frontmatter"
KEY_CONTRACT_KEY = "contract_key"
KEY_CONTRACT_VALUE = "contract_value"
KEY_REQUIRED = "required"

MSG_PYYAML_REQUIRED = "PyYAML is required to validate frontmatter"
MSG_FRONTMATTER_NOT_OBJECT = "frontmatter must be a YAML object"
MSG_FRONTMATTER_NO_CLOSING = "frontmatter opening delimiter has no closing delimiter"
MSG_MISSING_FRONTMATTER = "Missing frontmatter in {path}"
MSG_CONTRACT_MARKER_INVALID = "Frontmatter contract marker missing or invalid in {path}"
MSG_FIELD_MISSING = "Frontmatter field {field} missing in {path}"
MSG_BOM_NOT_ALLOWED = "UTF-8 BOM is not allowed in {path}"
MSG_POSSIBLE_MOJIBAKE = "Possible mojibake ({marker!r}) in {path}"

ERR_STRING_LIST = "must be a string list"
ERR_NONEMPTY_STRING_OR_LIST = "must be a non-empty string or string list"
ERR_NONEMPTY_STRING_LIST = "must be a non-empty string list"
ERR_QUOTED_NONE = "must be quoted None"
ERR_NONEMPTY = "must be non-empty"
ERR_NONEMPTY_STRING = "must be a non-empty string"

FRONTMATTER_CONSTANTS: dict[str, Any] = {
    "frontmatter_delimiter": FRONTMATTER_DELIMITER,
    "frontmatter_closing_delimiters": sorted(FRONTMATTER_CLOSING_DELIMITERS),
    "authority_effect_none": AUTHORITY_EFFECT_NONE,
    "field_aliases": FIELD_ALIASES,
    "field_related": FIELD_RELATED,
    "field_prerequisites": FIELD_PREREQUISITES,
    "field_audience": FIELD_AUDIENCE,
    "field_source_paths": FIELD_SOURCE_PATHS,
    "field_authority_effect": FIELD_AUTHORITY_EFFECT,
    "field_verification": FIELD_VERIFICATION,
    "string_list_fields": sorted(STRING_LIST_FIELDS),
    "key_canonical_frontmatter": KEY_CANONICAL_FRONTMATTER,
    "key_contract_key": KEY_CONTRACT_KEY,
    "key_contract_value": KEY_CONTRACT_VALUE,
    "key_required": KEY_REQUIRED,
    "msg_pyyaml_required": MSG_PYYAML_REQUIRED,
    "msg_frontmatter_not_object": MSG_FRONTMATTER_NOT_OBJECT,
    "msg_frontmatter_no_closing": MSG_FRONTMATTER_NO_CLOSING,
    "msg_missing_frontmatter": MSG_MISSING_FRONTMATTER,
    "msg_contract_marker_invalid": MSG_CONTRACT_MARKER_INVALID,
    "msg_field_missing": MSG_FIELD_MISSING,
    "msg_bom_not_allowed": MSG_BOM_NOT_ALLOWED,
    "msg_possible_mojibake": MSG_POSSIBLE_MOJIBAKE,
    "err_string_list": ERR_STRING_LIST,
    "err_nonempty_string_or_list": ERR_NONEMPTY_STRING_OR_LIST,
    "err_nonempty_string_list": ERR_NONEMPTY_STRING_LIST,
    "err_quoted_none": ERR_QUOTED_NONE,
    "err_nonempty": ERR_NONEMPTY,
    "err_nonempty_string": ERR_NONEMPTY_STRING,
}


# ---------------------------------------------------------------------------
# Frontmatter Validator Class
# ---------------------------------------------------------------------------


class FrontmatterValidator:
    """Validates Markdown frontmatter structure, fields, and text encoding."""

    def parse_frontmatter(self, text: str) -> tuple[dict[str, Any] | None, int, str | None]:
        lines = text.splitlines()
        if not lines or lines[0].strip() != FRONTMATTER_DELIMITER:
            return None, 0, None
        for index in range(1, len(lines)):
            if lines[index].strip() in FRONTMATTER_CLOSING_DELIMITERS:
                payload = "\n".join(lines[1:index])
                if yaml is None:
                    return None, index + 1, MSG_PYYAML_REQUIRED
                try:
                    value = yaml.safe_load(payload)
                except Exception as error:
                    return None, index + 1, f"invalid YAML frontmatter: {error}"
                if not isinstance(value, dict):
                    return None, index + 1, MSG_FRONTMATTER_NOT_OBJECT
                return value, index + 1, None
        return None, 0, MSG_FRONTMATTER_NO_CLOSING

    def is_governed(self, text: str, contract: dict[str, Any]) -> bool:
        if not text.startswith(FRONTMATTER_DELIMITER):
            return False
        key = contract[KEY_CANONICAL_FRONTMATTER][KEY_CONTRACT_KEY]
        return re.search(rf"(?m)^{re.escape(key)}\s*:", text) is not None

    def validate_field(self, field: str, value: Any) -> str | None:
        if field in STRING_LIST_FIELDS:
            valid = isinstance(value, list) and all(isinstance(item, str) for item in value)
            return None if valid else ERR_STRING_LIST
        if field == FIELD_AUDIENCE:
            valid_string = isinstance(value, str) and bool(value.strip())
            valid_list = (
                isinstance(value, list)
                and bool(value)
                and all(isinstance(item, str) and item.strip() for item in value)
            )
            return None if valid_string or valid_list else ERR_NONEMPTY_STRING_OR_LIST
        if field == FIELD_SOURCE_PATHS:
            valid = (
                isinstance(value, list)
                and bool(value)
                and all(isinstance(item, str) and item for item in value)
            )
            return None if valid else ERR_NONEMPTY_STRING_LIST
        if field == FIELD_AUTHORITY_EFFECT:
            return None if value == AUTHORITY_EFFECT_NONE else ERR_QUOTED_NONE
        if field == FIELD_VERIFICATION:
            return None if isinstance(value, (str, list)) and bool(value) else ERR_NONEMPTY
        return None if isinstance(value, str) and bool(value.strip()) else ERR_NONEMPTY_STRING

    def check_frontmatter(
        self, source_path: str, text: str, contract: dict[str, Any], findings: Findings
    ) -> None:
        value, _, error = self.parse_frontmatter(text)
        if error:
            findings.error(f"Frontmatter error in {source_path}: {error}")
            return
        if value is None:
            findings.error(MSG_MISSING_FRONTMATTER.format(path=source_path))
            return
        schema = contract[KEY_CANONICAL_FRONTMATTER]
        contract_key = schema[KEY_CONTRACT_KEY]
        if value.get(contract_key) != schema[KEY_CONTRACT_VALUE]:
            findings.error(MSG_CONTRACT_MARKER_INVALID.format(path=source_path))
        for field in schema[KEY_REQUIRED]:
            if field not in value:
                findings.error(MSG_FIELD_MISSING.format(field=field, path=source_path))
                continue
            if message := self.validate_field(field, value[field]):
                findings.error(f"Frontmatter field {field} {message} in {source_path}")

    def check_encoding(self, source_path: str, raw: bytes, text: str, findings: Findings) -> None:
        if raw.startswith(UTF8_BOM):
            findings.error(MSG_BOM_NOT_ALLOWED.format(path=source_path))
        for marker in MOJIBAKE_MARKERS:
            if marker in text:
                findings.error(MSG_POSSIBLE_MOJIBAKE.format(marker=marker, path=source_path))
                break


# ---------------------------------------------------------------------------
# Module-level convenience functions
# ---------------------------------------------------------------------------

_DEFAULT_FRONTMATTER_VALIDATOR = FrontmatterValidator()


def parse_frontmatter(text: str) -> tuple[dict[str, Any] | None, int, str | None]:
    return _DEFAULT_FRONTMATTER_VALIDATOR.parse_frontmatter(text)


def frontmatter_is_governed(text: str, contract: dict[str, Any]) -> bool:
    return _DEFAULT_FRONTMATTER_VALIDATOR.is_governed(text, contract)


def check_frontmatter(
    source_path: str, text: str, contract: dict[str, Any], findings: Findings
) -> None:
    _DEFAULT_FRONTMATTER_VALIDATOR.check_frontmatter(source_path, text, contract, findings)


def check_encoding(source_path: str, raw: bytes, text: str, findings: Findings) -> None:
    _DEFAULT_FRONTMATTER_VALIDATOR.check_encoding(source_path, raw, text, findings)
