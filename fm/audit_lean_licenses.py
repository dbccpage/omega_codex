"""Check retained notice bytes and the local source lines that carry attribution."""
import csv
from hashlib import sha1
from pathlib import Path
import subprocess
import sys

LEAN = Path(__file__).resolve().parent / "lean"
LICENSES = LEAN / "licenses"


def rows(name):
    with (LICENSES / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def verify():
    notices = rows("upstream_notices.tsv")
    for row in notices:
        path = LICENSES / row["retained_file"]
        data = path.read_bytes()
        digest = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if digest != row["git_blob"]:
            raise ValueError(f"{path}: contents differ from {row['pinned_source']}")

    sources = rows("source_notices.tsv")
    paths = {row["source_relative_to_fm_lean"] for row in sources}
    # Sparse checkout omits some tracked files. A deletion in a populated
    # directory must still fail, even if the index has its previous content.
    entries = subprocess.check_output(["git", "ls-files", "-t", "-z"], cwd=LEAN)
    sparse = {item[2:].decode() for item in entries.split(b"\0") if item.startswith(b"S ")}
    lines = {}
    missing = []
    for name in paths:
        path = LEAN / name
        if path.is_file():
            lines[name] = path.read_bytes().splitlines()
        elif name in sparse:
            missing.append(name)
        else:
            raise ValueError(f"Missing credited source: {name}")
    if missing:
        objects = "".join(f":fm/lean/{name}\n" for name in missing).encode()
        data = subprocess.check_output(["git", "cat-file", "--batch"], cwd=LEAN, input=objects)
        offset = 0
        for name in missing:
            header = data.index(b"\n", offset)
            _, kind, size = data[offset:header].split()
            if kind != b"blob":
                raise ValueError(f"Expected a tracked source file: {name}")
            end = header + 1 + int(size)
            lines[name] = data[header + 1:end].splitlines()
            offset = end + 1

    registered = set()
    for row in sources:
        provider, name = row["provider"], row["source_relative_to_fm_lean"]
        key = (provider, name)
        if key in registered or not (LICENSES / provider / "README.md").is_file():
            raise ValueError(f"Duplicate entry or missing provider record: {provider} {name}")
        registered.add(key)
        n = int(row["notice_line"])
        if not 1 <= n <= len(lines[name]) or lines[name][n - 1].decode().strip() != row["notice_excerpt"]:
            raise ValueError(f"{name}:{n}: the registered attribution line has changed")
    print(f"Verified {len(notices)} upstream notice records and {len(sources)} credits in {len(paths)} files.")


if __name__ == "__main__":
    try:
        verify()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
