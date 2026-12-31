"""Math sync domain: upstream sources, the per-path history entity, and import translation.

Pure: no file or process I/O. Loading and saving the history lives in
``lean_estate.infrastructure.history_repository``.
"""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from pathlib import Path

LOCAL_SOURCE = "omega_codex"
HISTORY_DIRNAME = "history"
SYNC_STATES = {"cloned", "fast-forwarded", "current"}
COUNT_NAMES = ("added", "updated", "unchanged", "conflicts", "unreadable")


@dataclass(frozen=True)
class SourceRoot:
    """Lean tree inside a checkout and the directory that receives it under Math."""

    path: str
    dest: str


@dataclass(frozen=True)
class Repo:
    name: str
    url: str
    checkout: str
    sources: tuple[SourceRoot, ...]
    strip_import_prefix: str
    namespace: str = ""


REPOS = (
    Repo(
        "math-anthropic",
        "https://github.com/anthropics/formal-math.git",
        "math-anthropic",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-constantterm",
        "https://github.com/constantterm/gln.git",
        "math-constantterm/gln",
        (SourceRoot(".", ""),),
        "",
        "Gln",
    ),
    Repo(
        "math-deepmind-non-qm",
        "https://github.com/google-deepmind/formal-conjectures.git",
        "math-deepmind-non-qm/formal-conjectures",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-deepmind-qm",
        "https://github.com/google-deepmind/formal-quantum-computation.git",
        "math-deepmind-qm/formal-quantum-computation",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-openai",
        "https://github.com/openai/math.git",
        "math-openai/math",
        (
            SourceRoot("lean/OAI", ""),
            SourceRoot("lean/ComparatorChallenges", "ComparatorChallenges"),
        ),
        "OAI.",
    ),
    Repo(
        "math-todd866",
        "https://github.com/todd866/nine-fourths.git",
        "math-todd866/nine-fourths",
        (SourceRoot(".", ""),),
        "",
    ),
)


def blob_id(text):
    """Git blob hash of the UTF-8 bytes, the same hash ``git hash-object`` prints."""
    data = text.encode("utf-8")
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def shard_name(key, namespaces=()):
    """Shard for a Math-relative path: its top directory, or namespace/second directory."""
    parts = key.split("/")
    if len(parts) == 1:
        return "_root"
    if parts[0] in namespaces:
        return parts[0] + "/" + (parts[1] if len(parts) > 2 else "_root")
    return parts[0]


class History:
    """Per-path record of Math's Lean files (entity). Persistence: ``JsonShardHistory``."""

    def __init__(self, root, namespaces=()):
        self.root = Path(root)
        self.namespaces = tuple(namespaces)
        self.files = {}
        self.dirty = set()

    def _touch(self, key):
        self.dirty.add(shard_name(key, self.namespaces))

    def record(self, key, blob, source, commit, today):
        """Upsert one path. Return added, updated or unchanged."""
        entry = self.files.get(key)
        if entry is None:
            self.files[key] = {
                "blob": blob,
                "source": source,
                "upstream_commit": commit,
                "first_seen_date": today,
                "last_updated_date": today,
            }
            self._touch(key)
            return "added"
        changed = False
        if entry.get("upstream_removed_date"):
            del entry["upstream_removed_date"]
            changed = True
        if entry.get("blob") != blob:
            entry.update(blob=blob, source=source, upstream_commit=commit, last_updated_date=today)
            changed = True
            state = "updated"
        else:
            state = "unchanged"
            if entry.get("source") == LOCAL_SOURCE and source != LOCAL_SOURCE:
                entry.update(source=source, upstream_commit=commit)
                changed = True
        if changed:
            self._touch(key)
        return state

    def mark_removed(self, source, seen, today):
        """Mark paths of a source that its checkout no longer ships. Return how many."""
        count = 0
        for key, entry in self.files.items():
            if entry.get("source") == source and key not in seen and not entry.get("upstream_removed_date"):
                entry["upstream_removed_date"] = today
                self._touch(key)
                count += 1
        return count

    def changed_since(self, date):
        return sorted(key for key, entry in self.files.items() if entry.get("last_updated_date", "") >= date)


# --- Text translation --------------------------------------------------------------------

IMPORT_LINE = re.compile(r"^(\s*(?:(?:public|private|meta)\s+)*import\s+)(.*)$")


def translate(text, prefix, namespace="", local_roots=frozenset()):
    """Normalize newlines, drop an import prefix such as ``OAI.``, and namespace local imports."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    if not prefix and not namespace:
        return text
    lines = text.split("\n")
    needle = "import " + prefix
    for index, line in enumerate(lines):
        if prefix and line.startswith(needle):
            line = "import " + line[len(needle):]
        if namespace:
            match = IMPORT_LINE.match(line)
            if match:
                head, rest = match.groups()
                code, sep, comment = rest.partition("--")
                tokens = re.split(r"(\s+)", code)
                tokens = [
                    namespace + "." + token if token and token.split(".", 1)[0] in local_roots else token
                    for token in tokens
                ]
                line = head + "".join(tokens) + sep + comment
        lines[index] = line
    return "\n".join(lines)
