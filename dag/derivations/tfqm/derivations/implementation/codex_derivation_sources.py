"""Resolve TFQM's retired derivation paths to byte-verified Codex blobs."""

from __future__ import annotations

from functools import cache
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
from urllib.parse import quote, urlsplit


MANIFEST = "dag/derivations/integration/tfqm_genesis_migration/manifest.json"
TIERS = ("dag/derivations/01_pregenesis", "dag/derivations/02_genesis")
REPOSITORY = "dbccpage/omega_codex"


@cache
def manifest(root: Path) -> tuple[str, dict[str, dict]]:
    file = root / MANIFEST
    if not file.exists():
        return "", {}
    data = json.loads(file.read_text(encoding="utf-8"))
    commit = data["destination_commit"]
    if (data.get("schema_version") != 1 or data.get("destination_repository") != REPOSITORY
            or not re.fullmatch(r"[a-f0-9]{40}", commit)):
        raise ValueError(f"Invalid Codex migration manifest at {file}")
    indexed = {}
    for row in data["files"]:
        src, dst = row["source_path"], row["destination_path"]
        if (not any(src.startswith(tier + "/") for tier in TIERS)
                or not re.fullmatch(r"[A-Za-z0-9_./-]+", src)
                or any(piece in ("", ".", "..") for piece in src.split("/"))
                or dst != (src + ".txt" if src.endswith(".py") else src)
                or not re.fullmatch(r"[a-f0-9]{40}", row["blob_sha1"])
                or not re.fullmatch(r"[a-f0-9]{64}", row["sha256"])
                or src in indexed):
            raise ValueError(f"Invalid Codex migration row for {src!r}")
        indexed[src] = row
    return commit, indexed



@cache
def _blobs(checkout: str, root: Path) -> dict[str, bytes]:
    commit, rows = manifest(root)
    requests = "".join(f"{commit}:{row['destination_path']}\n" for row in rows.values())
    result = subprocess.run(
        ["git", "-C", checkout, "cat-file", "--batch"],
        input=requests.encode("ascii"), capture_output=True, check=False, timeout=30,
    )
    if result.returncode:
        raise RuntimeError(f"Cannot read pinned Codex blobs from TFQM_CODEX_REPO={checkout}")
    stream = BytesIO(result.stdout)
    contents = {}
    for path, row in rows.items():
        header = stream.readline().split()
        ref = f"{commit}:{row['destination_path']}"
        if len(header) != 3 or header[1] != b"blob" or not header[2].isdigit():
            raise RuntimeError(f"TFQM_CODEX_REPO is missing pinned Codex blob {ref}")
        length = int(header[2])
        content = stream.read(length)
        if (len(content) != length or stream.read(1) != b"\n"
                or header[0] != row["blob_sha1"].encode("ascii")
                or hashlib.sha256(content).hexdigest() != row["sha256"]):
            raise RuntimeError(f"Codex blob hash mismatch at {ref}")
        contents[path] = content
    return contents

def read_source(root: Path, path: str) -> bytes | None:
    commit, rows = manifest(root)
    if path not in rows:
        file = root / path
        return file.read_bytes() if file.is_file() else None
    checkout = os.environ.get("TFQM_CODEX_REPO")
    if not checkout:
        raise RuntimeError(
            f"Set TFQM_CODEX_REPO to a local Omega Codex checkout containing {commit} to read {path}"
        )
    return _blobs(checkout, root)[path]


def verify_migration(root: Path) -> None:
    for path in manifest(root)[1]:
        read_source(root, path)


def moved_url(root: Path, path: str, anchor: str = "") -> str | None:
    commit, rows = manifest(root)
    if path in rows:
        url = f"https://github.com/{REPOSITORY}/blob/{commit}/{quote(rows[path]['destination_path'])}"
        return f"{url}#{quote(anchor, safe='-_.')}" if anchor else url
    if rows and path.rstrip("/") in TIERS:
        return f"https://github.com/{REPOSITORY}/tree/{commit}/{quote(path.rstrip('/'))}"
    return None


_LINK = re.compile(r"(?<=\]\()([^)\s]+)(?=\))")


def link_moved_sources(root: Path, document: str, text: str) -> str:
    """Translate local Markdown links for moved files and the two tier indexes."""
    if not manifest(root)[1]:
        return text
    parent = PurePosixPath(document).parent.as_posix()

    def replace(match: re.Match) -> str:
        target = match[1]
        parts = urlsplit(target)
        if parts.scheme or parts.netloc or not parts.path or parts.path.startswith("/"):
            return target
        path = posixpath.normpath(posixpath.join(parent, parts.path))
        return moved_url(root, path, parts.fragment) or target

    return _LINK.sub(replace, text)


def derivation_papers(root: Path) -> list[str]:
    local = (root / "dag/derivations").rglob("tfq_*.md")
    paths = dict.fromkeys(p.relative_to(root).as_posix() for p in local)
    paths.update(dict.fromkeys(path for path in manifest(root)[1] if PurePosixPath(path).match("tfq_*.md")))
    return list(paths)


def rewrite_generated_links(root: Path, outputs: dict[Path, bytes]) -> dict[Path, bytes]:
    if not manifest(root)[1]:
        return outputs
    current = {}
    for path, data in outputs.items():
        relative = path.relative_to(root).as_posix()
        if any(relative.startswith(tier + "/") for tier in TIERS):
            raise RuntimeError(f"Generate {relative} in Omega Codex. TFQM has retired this tier.")
        if path.suffix == ".md":
            data = link_moved_sources(root, relative, data.decode("utf-8")).encode("utf-8")
        current[path] = data
    return current


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[3]
    verify_migration(root)
    print(f"verified {len(manifest(root)[1])} pinned Codex blobs")
