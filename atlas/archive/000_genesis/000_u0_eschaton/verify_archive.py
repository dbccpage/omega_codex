"""Verify the U0 source register and recovered ZIP members. Uses the standard library."""
import csv
import hashlib
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def rows(filename):
    with (ROOT / filename).open(encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def check_digest(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {name}")


def verify():
    register = rows("source-register.tsv")
    round_paths = {f"prompt_{n}.md" for n in (*range(1, 66), "9a")}
    recorded = {row["archive_path"] for row in register}
    if {p.name for p in ROOT.glob("prompt_*.md")} != round_paths or not round_paths <= recorded:
        raise ValueError("Numbered round inventory differs from the source edition")
    for row in register:
        name = row["archive_path"]
        path, member_separator, member = name.partition("!/")
        if member_separator:
            with ZipFile(ROOT / path) as archive:
                data = archive.read(member)
        else:
            data = (ROOT / path).read_bytes()
        check_digest(data, row["sha256"], name)

    inventory = rows("genesis/retired-lab-inventory.tsv")
    for name in sorted({row["archive"] for row in inventory}):
        members = [row for row in inventory if row["archive"] == name]
        with ZipFile(ROOT / name) as archive:
            if sorted(archive.namelist()) != sorted(row["original_member"] for row in members):
                raise ValueError(f"Member inventory differs for {name}")
            for row in members:
                member = row["original_member"]
                data = archive.read(member)
                if len(data) != int(row["bytes"]):
                    raise ValueError(f"Size mismatch for {member}")
                check_digest(data, row["sha256"], member)
    return len(round_paths), len(register), len(inventory)


if __name__ == "__main__":
    rounds, sources, members = verify()
    print(f"Verified {rounds} round files, {sources} source-register entries, and {members} lab archive members.")
