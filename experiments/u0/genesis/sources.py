"""Read the retired Genesis research sources and their existing local catalog."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
RECEIPT = json.loads((HERE / "source_receipt.json").read_bytes())


def archive_path(override, ideas_only=False):
    expected = RECEIPT['archive_sha256']
    if override:
        path = Path(override)
    elif ideas_only:
        path = HERE / RECEIPT["portable_ideas"]["file"]
        expected = RECEIPT["portable_ideas"]["sha256"]
    else:
        path = Path.home() / "source/omega_codex_archives/u0" / RECEIPT["archive"]
    with path.open("rb") as file:
        actual = hashlib.file_digest(file, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"Unexpected archive checksum for {path}")
    return path


def show_idea(archive, key):
    for member in ("ideas/ideas.json", "ideas/ideas_next.json"):
        graph = json.loads(archive.read(member))
        if key not in graph["nodes"]:
            continue
        node = graph["nodes"][key]
        print(json.dumps({"graph": member, "id": key, **node}, indent=2, ensure_ascii=False))
        span = node.get("source")
        if isinstance(span, dict):
            record = graph["sources"].get(span.get("source"), {})
            if "text" in record and "start_line" in span and "end_line" in span:
                lines = record["text"].splitlines()
                print(record["original_path"], f"lines {span['start_line']}-{span['end_line']}")
                print("\n".join(lines[span["start_line"] - 1:span["end_line"]]))
        return
    raise ValueError(f"No idea with ID {key!r} in either graph")


def lookup(archive, args):
    # Run the original search functions with the current Omega checkout as their host.
    # Only the three named modules from the hash-verified archive are materialized.
    with TemporaryDirectory(prefix="u0-search-") as directory:
        modules = Path(directory)
        for filename in ("lean_release.py", "lean_catalog.py", "lean_retrieval.py"):
            (modules / filename).write_bytes(archive.read("code/" + filename))
        sys.path.insert(0, directory)
        import lean_catalog
        lean_catalog.HOST = REPO
        if args.command == "catalog":
            lean_catalog.search(args.query, args.limit)
            return
        import lean_retrieval
        with lean_catalog.connect() as db:
            db.execute("SET TRANSACTION READ ONLY")
            rows = db.execute("SELECT model, count(*) FROM eschaton_lean.retrieval_sample "
                              "GROUP BY model ORDER BY model").fetchall()
            if lean_retrieval.MODEL not in dict(rows):
                stored = ", ".join(f"{model} ({count} rows)" for model, count in rows) or "none"
                raise ValueError(f"No sample for {lean_retrieval.MODEL}. Stored models: {stored}")
            encoder = lean_retrieval.Encoder()
            vector = encoder.encode(["Represent this sentence for searching relevant passages: " + args.query])[0]
            for row in lean_retrieval.retrieval(db, args.query, vector)[:args.limit]:
                print(row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", help="path to an exact copy of the source ZIP")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify", help="verify the complete archive checksum")
    commands.add_parser("idea", help="read a historical or queued idea").add_argument("id")
    for name in ("catalog", "vector"):
        sub = commands.add_parser(name, help=f"read-only {name} search")
        sub.add_argument("query")
        sub.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    if hasattr(args, "limit") and args.limit < 1:
        parser.error("the result limit must be positive")
    try:
        path = archive_path(args.archive, ideas_only=args.command == 'idea')
        if args.command == "verify":
            print(f"{path}  SHA-256 {RECEIPT['archive_sha256']}")
            return
        with ZipFile(path) as archive:
            if args.command == "idea":
                show_idea(archive, args.id)
            else:
                lookup(archive, args)
    except (FileNotFoundError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
