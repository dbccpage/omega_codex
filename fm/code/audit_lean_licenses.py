"""Check retained notice bytes and the local source lines that carry attribution."""
import csv
from hashlib import sha1, sha256
from io import StringIO
from os.path import lexists
from pathlib import Path
import subprocess
import sys

LEAN = Path(__file__).resolve().parents[1] / "lean"
LICENSES = LEAN / "_licenses"


# These fingerprints cover the reviewed provider assignments, locator/blob pairs,
# scope and row membership. See fm/lean/_licenses/README.md for their source evidence.
REVIEWED_TABLES = {
    "source_notices.tsv": "e41f5d3a914fe7d0f19fe71910f4b3cfa635e9f520cff2e02eef28d4acf66034",
    "upstream_notices.tsv": "e69d312742e3b74eaf1ee35a4ba83a00d21c003bba38bf1b437a5f5c67fcb804",
    "patch_headers.tsv": "c75450350c5600b2530d82e34c7f296dcf3d3efdba114b0e42d09c415aebc7fc",
}


def rows(name):
    data = (LICENSES / name).read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != REVIEWED_TABLES[name]:
        raise ValueError(f"{name}: contents differ from the reviewed attribution register")
    return list(csv.DictReader(StringIO(data.decode("utf-8")), delimiter="\t"))


def check_source_passage(row, lines):
    numbers = [int(part) for part in row["notice_line"].split(",")]
    name = row["source_relative_to_fm_lean"]
    if any(number < 1 or number > len(lines) for number in numbers):
        raise ValueError(f"{name}:{row['notice_line']}: a registered attribution line is missing")
    excerpts = [lines[number - 1].decode("utf-8").strip() for number in numbers]
    if " | ".join(excerpts) != row["notice_excerpt"]:
        raise ValueError(f"{name}:{row['notice_line']}: the registered attribution passage has changed")


def is_regular_file(path):
    return path.is_file() and path.resolve() == LEAN.resolve() / path.relative_to(LEAN)


def verify():
    headers = rows("patch_headers.tsv")
    notices = rows("upstream_notices.tsv")
    for row in notices:
        path = LICENSES / row["retained_file"]
        if not is_regular_file(path):
            raise ValueError(f"Expected a regular retained notice: {row['retained_file']}")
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
        if is_regular_file(path):
            lines[name] = path.read_bytes().splitlines()
        elif lexists(path):
            raise ValueError(f"Expected a regular credited source: {name}")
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
        check_source_passage(row, lines[name])
    print(
        f"Matched {len(notices)} retained notice records and {len(sources)} attribution passages "
        f"in {len(paths)} local files. Checked the reviewed register of {len(headers)} upstream patch headers."
    )


if __name__ == "__main__":
    try:
        verify()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
