"""Print a small work packet for DAG claims: python3 _kits/muse/packet.py DER-36 [ID ...]

Reads dag/v2 and git's file list only. No database, no model.
"""

import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
BUDGET = 12000  # characters, about 3,000 tokens
MAX_HASH_BYTES = 64 * 1024 * 1024


def node(node_id, root=ROOT):
    shard = hashlib.sha256(node_id.encode()).hexdigest()[:2]
    path = root / "dag/v2/nodes" / shard / f"{node_id.lower()}.json"
    if not path.is_file():
        raise SystemExit(f"no node file for {node_id}: {path}")
    return json.loads(path.read_text(encoding="utf-8"))


def tracked(root=ROOT):
    out = subprocess.run(["git", "ls-files", "-z"], cwd=root, capture_output=True, check=True).stdout
    index = {}
    for path in out.decode("utf-8", "replace").split("\0"):
        index.setdefault(path.rsplit("/", 1)[-1], []).append(path)
    return index


def _sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def locate(artifact, index, root=ROOT):
    path = artifact.get("file") or artifact.get("path")
    if not path:
        return None
    if (root / path).is_file():
        return f"{path} (present)"
    want = artifact.get("source_sha256") or artifact.get("content_sha256")
    found = index.get(path.rsplit("/", 1)[-1], [])
    for other in found:
        target = root / other
        if want and target.is_file() and target.stat().st_size <= MAX_HASH_BYTES and _sha256(target) == want:
            return f"{path} (moved, same bytes: {other})"
    if found:
        return f"{path} (missing; same name, different or unchecked bytes: {', '.join(found[:3])})"
    return f"{path} (missing)"


def packet(node_id, index, root=ROOT):
    n = node(node_id, root)
    lines = [
        f"## {n['id']} [{n['bucket']}, {n.get('status_detail')}, gate {n.get('gate_status')}]",
        n.get("title", ""),
        f"holds_on: {', '.join(n.get('holds_on', [])) or 'none recorded'}",
        "",
        n.get("statement", "")[:4000],
        "",
        "Depends on:",
    ]
    for edge in n.get("incoming_edge_ids", [])[:12]:
        parts = edge.split("::")
        if len(parts) != 4:
            lines.append(f"- (unreadable edge id: {edge[:80]})")
            continue
        _, source, kind, _ = parts
        try:
            parent = node(source, root)
        except SystemExit:
            lines.append(f"- {source} ({kind}): node file missing")
            continue
        lines.append(f"- {source} ({kind}, {parent['bucket']}): {parent.get('title', '')[:160]}")
    extra = len(n.get("incoming_edge_ids", [])) - 12
    if extra > 0:
        lines.append(f"- {extra} more not shown")
    lines += ["", "Evidence:"]
    for artifact in n.get("artifacts", []):
        where = locate(artifact, index, root)
        if where:
            theorems = artifact.get("theorems")
            lines.append(f"- {artifact.get('kind')}: {where}" + (f"; theorems: {', '.join(theorems[:20])}" if theorems else ""))
    return "\n".join(lines)


def _cut(text, share):
    if len(text) <= share:
        return text
    cut = text.rfind("\n", 0, share)
    return text[: cut if cut > 0 else share] + "\n[packet cut at budget]"


def build(ids, root=ROOT):
    index = tracked(root)
    share = BUDGET // max(len(ids), 1)
    return "\n\n".join(_cut(packet(node_id, index, root), share) for node_id in ids)


def digest(text):
    """Short hash naming exactly what the model was shown; receipts carry it."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    sys.stdout.reconfigure(encoding="utf-8")
    print(build(sys.argv[1:]))
