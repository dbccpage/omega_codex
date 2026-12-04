"""Check RH source provenance, published artifacts and the finite Schoenfeld certificate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import Request, urlopen


LAB = Path(__file__).resolve().parents[2]
LEDGER = LAB / "docs/grh-sources.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify_blob(data, entry, source):
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if (len(data), digest(data), oid) != (entry["bytes"], entry["sha256"], entry["git_blob"]):
        raise ValueError(f"source identity mismatch: {source}")


def verify_file(path, entry):
    verify_blob(path.read_bytes(), entry, path)


def verify_sources(ledger):
    snapshot = ledger["community_snapshot"]
    manifest_bytes = (LAB / snapshot["manifest"]).read_bytes()
    if digest(manifest_bytes) != snapshot["manifest_sha256"]:
        raise ValueError("historical manifest digest mismatch")
    manifest = json.loads(manifest_bytes)
    if manifest["commit"] != snapshot["commit"] or len(manifest["files"]) != snapshot["count"]:
        raise ValueError("unexpected historical snapshot")
    sources = []
    for entry in manifest["files"]:
        name = entry["path"]
        tree = snapshot["python_tree"] if name.endswith(".py") else snapshot["original_tree"]
        verify_file(LAB / tree / name, entry)
        sources.append((entry, LAB / tree / name))
    for project in ledger["imports"]:
        for entry in project["files"]:
            verify_file(LAB / entry["local"], entry)
    print(f"Verified {len(manifest['files'])} snapshot files and "
          f"{sum(len(p['files']) for p in ledger['imports'])} additional source records.")
    return sources


def export_community(sources, destination):
    """Reassemble the hash-checked manifest under its original upstream names."""
    destination.mkdir(exist_ok=False)
    for entry, source in sources:
        target = destination / entry["path"]
        if not target.resolve().is_relative_to(destination.resolve()):
            raise ValueError(f"invalid upstream path: {entry['path']}")
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(source, target)
        target.chmod(int(entry["git_mode"], 8) & 0o777)
    print(f"Exported {len(sources)} files to {destination}.")


def verify_certificate():
    generator = LAB / "code/python/schoenfeld/gen.py"
    expected = LAB / "lean4/schoenfeld-finite/SchoenfeldRH/Small/Data.lean"
    generated = subprocess.check_output(
        [sys.executable, "-B", str(generator), "30000"],
        env={**os.environ, "PYTHONIOENCODING": "utf-8"},
    )
    if os.linesep == "\r\n":
        generated = generated.replace(b"\r\n", b"\n")
    if generated != expected.read_bytes():
        raise ValueError(f"regenerated certificate differs from {expected}")
    print(f"Regenerated the 139-interval certificate: SHA-256 {digest(generated)}.")


def open_source(url):
    request = Request(url, headers={"User-Agent": "omega-codex-grh-source-check/1.0"})
    return urlopen(request, timeout=60)


def download(url, limit):
    with open_source(url) as response:
        data = response.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"response exceeds expected size: {url}")
    return data


def verify_lean_walk():
    """Replay the upstream integer definitions with Lean core and the pinned toolchain."""
    project = LAB / "lean4/schoenfeld-finite"
    small = project / "SchoenfeldRH/Small"
    checker = (small / "Check.lean").read_text(encoding="utf-8")

    def section(start, end):
        first = checker.index(start)
        return checker[first:checker.index(end, first)]

    program = "\n".join([
        (small / "Data.lean").read_text(encoding="utf-8"),
        "namespace SchoenfeldRH.Small",
        'local notation "ℕ" => Nat',
        "set_option autoImplicit false",
        section("noncomputable def forceNat", "theorem incStep_eq"),
        section("def checkIv", "theorem checkIv_iff"),
        section("noncomputable def walk", "/-- Soundness of "),
        "theorem checked_walk : walk dataEnd data 73 (lcmRun 73 73 1) = true := by decide +kernel",
        "#print axioms checked_walk",
        "example : walk dataEnd data.tail 73 (lcmRun 73 73 1) = false := by decide +kernel",
        "end SchoenfeldRH.Small",
    ])
    subprocess.run(["lean", "-s", "65536", "--stdin"], input=program.encode(), cwd=project, check=True)


def verify_original_archive(archive):
    """Hash the 14 original parts in order without storing or unpacking the author's archive."""
    total = archive["parts"]
    prefix = archive["first_part"].removesuffix("01")
    if prefix + "01" != archive["first_part"] or prefix + f"{total:02d}" != archive["last_part"]:
        raise ValueError("inconsistent original archive part names")
    checksum = hashlib.sha256()
    size = 0
    for part in range(1, total + 1):
        with open_source(prefix + f"{part:02d}") as response:
            for block in iter(lambda: response.read(1024 * 1024), b""):
                size += len(block)
                if size > archive["joined_bytes"]:
                    raise ValueError("original archive exceeds the published size")
                checksum.update(block)
    if size != archive["joined_bytes"] or checksum.hexdigest() != archive["joined_sha256"]:
        raise ValueError("joined original archive digest mismatch")
    print(f"Verified all {total} original archive parts, {size} bytes, SHA-256 {checksum.hexdigest()}.")


def verify_original_release(original):
    note = original["note"]
    data = download(note["url"], note["bytes"])
    if len(data) != note["bytes"] or digest(data) != note["sha256"]:
        raise ValueError("original announcement digest mismatch")
    repo = original["repository"].removeprefix("https://github.com/")
    for entry in original["public_sources"]:
        url = f"https://raw.githubusercontent.com/{repo}/{original['commit']}/{entry['source']}"
        verify_blob(download(url, entry["bytes"]), entry, url)
    print("Verified the original announcement and both public Lean source files.")


def verify_published_checks(ledger):
    proof_files = {e["source"]: e["sha256"] for p in ledger["imports"]
                   if p["repository"].endswith("/schoenfeld-rh-lean")
                   for e in p["files"] if e["source"].endswith(".lean")}
    for edition in ledger["published_checks"]:
        base = edition["page"]
        index = download(base + "SHA256SUMS", 64 * 1024)
        if digest(index) != edition["checksums_sha256"]:
            raise ValueError(f"published checksum list changed: {base}")
        published = parse_checksums(index)
        for entry in edition["artifacts"]:
            name = entry["file"]
            data = download(base + name, entry["bytes"])
            if (len(data) != entry["bytes"] or
                    digest(data) != entry["sha256"] or published.get(name) != entry["sha256"]):
                raise ValueError(f"published artifact mismatch: {base}{name}")
            if name == "schoenfeld-source-files.sha256":
                source_hashes = parse_checksums(data)
                for path, expected in proof_files.items():
                    if source_hashes.get("./" + path) != expected:
                        raise ValueError(f"MIT source digest mismatch: {path}")
        print(f"Verified {len(edition['artifacts'])} artifacts at {base}")


def parse_checksums(data):
    result = {}
    for line in data.decode().splitlines():
        checksum, name = line.split(maxsplit=1)
        if name in result:
            raise ValueError(f"duplicate checksum entry: {name}")
        result[name] = checksum
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", action="store_true", help="regenerate the finite certificate")
    parser.add_argument("--online", action="store_true", help="authenticate the original note, the theorem files and MIT's published checksums")
    parser.add_argument("--original-archive", action="store_true", help="stream and hash the 239 MB original release")
    parser.add_argument("--lean-walk", action="store_true", help="kernel-check the integer walk and a missing interval")
    parser.add_argument("--export-community", metavar="NEW_DIR", type=Path, help="recreate the upstream layout")
    args = parser.parse_args()
    ledger = json.loads(LEDGER.read_bytes())
    sources = verify_sources(ledger)
    if args.certificate:
        verify_certificate()
    if args.online:
        verify_original_release(ledger["original_release"])
        verify_published_checks(ledger)
    if args.original_archive:
        verify_original_archive(ledger["original_release"]["archive"])
    if args.lean_walk:
        verify_lean_walk()
    if args.export_community:
        export_community(sources, args.export_community)


if __name__ == "__main__":
    main()
