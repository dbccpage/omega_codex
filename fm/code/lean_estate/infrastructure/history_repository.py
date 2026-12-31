"""JSON-shard persistence for the Math history entity (repository pattern).

One shard per top directory of fm/lean/Math (``_root`` for root files, ``<ns>/<dir>``
for namespaced sources). Writes are deterministic: sorted keys, LF, one row per line.
"""
from __future__ import annotations

import json
from pathlib import Path

from lean_estate.domain.math_sync import History, shard_name


class JsonShardHistory(History):
    @classmethod
    def load(cls, root, namespaces=()):
        history = cls(root, namespaces)
        if history.root.is_dir():
            for path in sorted(history.root.rglob("*.json")):
                data = json.loads(path.read_text(encoding="utf-8"))
                history.files.update(data.get("files", {}))
        return history

    def save(self, everything=False):
        shards = {}
        for key, entry in self.files.items():
            shards.setdefault(shard_name(key, self.namespaces), {})[key] = entry
        targets = set(shards) if everything else self.dirty
        for name in sorted(targets):
            path = self.root / (name + ".json")
            path.parent.mkdir(parents=True, exist_ok=True)
            rows = shards.get(name, {})
            body = ",\n".join(
                "    " + json.dumps(key, ensure_ascii=False) + ": " + json.dumps(rows[key], ensure_ascii=False, sort_keys=True)
                for key in sorted(rows)
            )
            text = '{\n  "files": {\n' + body + ("\n" if body else "") + "  }\n}\n"
            path.write_text(text, encoding="utf-8", newline="\n")
        self.dirty.clear()


def load_history_shard(history_root: Path, shard: str) -> dict:
    """Rows of one history shard (``Algebra``, ``Gln/AbcConjecture``, ``_root``), or {} if absent."""
    path = history_root / (shard + ".json")
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding="utf-8")).get("files", {})
