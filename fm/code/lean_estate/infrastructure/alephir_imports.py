"""Adapter over AlephIR's module identity (implements the ``ImportParser`` port).

Reuses ``omega_engine/alephir/aleph_ir/domain/module_identity.py``, the same parser
``fm/lean/Aleph/build_aleph_tree.py`` uses, so this inventory and ``_aleph_tree.json``
agree on header imports and module names. Source level only: no elaboration.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]
_ALEPHIR_ROOT = REPO / "omega_engine" / "alephir"
if str(_ALEPHIR_ROOT) not in sys.path:
    sys.path.insert(0, str(_ALEPHIR_ROOT))

from aleph_ir.domain.module_identity import (
    IMPORT_PARSER_VERSION,
    components_from_relpath,
    display_module,
    parse_import_facts,
)


class AlephIRImportParser:
    version = IMPORT_PARSER_VERSION

    def parse(self, text: str) -> tuple[list[str], int]:
        targets, _modifiers, anomalies = parse_import_facts(text, lean_header_only=True)
        return list(targets), int(anomalies)

    def module_name(self, relpath_from_module_root: str) -> str:
        return display_module(components_from_relpath(relpath_from_module_root))
