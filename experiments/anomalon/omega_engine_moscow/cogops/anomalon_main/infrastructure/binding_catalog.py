"""Read bound actor ids from the actor-skill binding file. AuthorityEffect: None."""

from __future__ import annotations

from pathlib import Path

import yaml

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.infrastructure.corpus_paths import BINDING_SUBPATH


class FilesystemBindingCatalog:
    def __init__(self, root: Path, relative: Path = BINDING_SUBPATH) -> None:
        self.path = root / relative

    def bound_ids(self) -> Result[frozenset[str], Refusal]:
        if not self.path.is_file():
            return Err(Refusal(RefusalCode.SUBJECT_MISSING, str(self.path)))
        try:
            document = yaml.safe_load(self.path.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError) as exc:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))
        if type(document) is not dict:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "binding file is not a mapping"))
        rows = document.get("bindings")
        if type(rows) is not list:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "bindings is not a list"))
        ids: set[str] = set()
        for row in rows:
            if type(row) is not dict:
                return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "binding row is not a mapping"))
            actor = row.get("actor_id")
            if type(actor) is str and actor:
                ids.add(actor)
        return Ok(frozenset(ids))
