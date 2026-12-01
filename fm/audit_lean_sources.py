"""Check the flat Cosmos Lean package and report repeated source passages."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import tomllib
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from urllib.parse import unquote

PACKAGE = Path(__file__).resolve().parent / "lean"
IMPORT = re.compile(r"^\s*(?:(?:public|private|protected|meta|all)\s+)*import\s+(.+)$")
STAMP = re.compile(r"^(?:import |namespace |section$|end(?: |$)|open |#)")
WINDOW = 8


def without_comments(source: str) -> str:
    """Keep quoted strings and line breaks, including inside nested block comments."""
    pattern = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.DOTALL)
    result = list(source)
    index = 0
    depth = 0
    while index < len(source):
        if depth:
            if source.startswith("/-", index) or source.startswith("-/", index):
                depth += 1 if source.startswith("/-", index) else -1
                result[index:index + 2] = "  "
                index += 2
            else:
                if source[index] != "\n":
                    result[index] = " "
                index += 1
        else:
            token = pattern.search(source, index)
            if not token:
                break
            if token[0] == "/-":
                result[token.start():token.end()] = "  "
                depth = 1
            elif token[0].startswith("--"):
                result[token.start():token.end()] = " " * len(token[0])
            index = token.end()
    return "".join(result)


def repeated_blocks(lines: dict[str, list[tuple[str, int]]]) -> dict:
    occurrences = defaultdict(list)
    for name, rows in lines.items():
        for i in range(len(rows) - WINDOW + 1):
            key = tuple(text for text, _ in rows[i:i + WINDOW])
            occurrences[key].append((name, i))
    matches = {"within_file": [], "between_files": []}
    for positions in occurrences.values():
        if len(positions) < 2 or len(positions) > 24:
            continue
        for (first, i), (second, j) in combinations(positions, 2):
            same = first == second
            a, b = lines[first], lines[second]
            if same and j - i < WINDOW:
                continue
            if i and j and a[i - 1][0] == b[j - 1][0]:
                continue
            n = WINDOW
            while (i + n < len(a) and j + n < len(b) and (not same or n < j - i)
                   and a[i + n][0] == b[j + n][0]):
                n += 1
            matches["within_file" if same else "between_files"].append(
                {"lines": n, "first": [first, a[i][1]], "second": [second, b[j][1]]}
            )
    return {k: sorted(v, key=lambda r: (-r["lines"], r["first"], r["second"]))
            for k, v in matches.items()}


def check_lake_roots(package: Path, manifest: dict) -> None:
    with (package / "lakefile.toml").open("rb") as stream:
        lake = tomllib.load(stream)
    roots = manifest["roots"]
    replays = roots["bridge_replays"]
    cited = {name for bridge in manifest["bridges"].values() for name in bridge["replay_files"]}
    if len(replays) != 6 or len(set(replays)) != 6 or set(replays) != cited:
        raise ValueError("Expected six distinct bridge replays matching the bridge records")
    required = {"CosmosCheckpoint": [roots["checkpoint"]], "SpineReplays": replays}
    for target, filenames in required.items():
        libs = [lib for lib in lake["lean_lib"] if lib["name"] == target]
        if len(libs) != 1 or target not in lake["defaultTargets"]:
            raise ValueError(f"Expected one default Lean library named {target}")
        lib = libs[0]
        facets = lib.get("defaultFacets", ["leanArts"])
        if isinstance(facets, str):
            facets = [facets]
        if "leanArts" not in facets:
            raise ValueError(f"{target} defaultFacets must include leanArts")
        needed = {Path(name).stem for name in filenames}
        declared = set(lib.get("roots", [target]))
        missing = sorted(needed - declared)
        if missing:
            raise ValueError(f"Missing Lake roots in {target}: {', '.join(missing)}")
        # Explicit Lake globs override the default one-module glob for each root.
        # These modules have flat names, so only Name or Name.* includes Name.
        globs = lib.get("globs", list(declared))
        if isinstance(globs, str):
            globs = [globs]
        excluded = sorted(n for n in needed if n not in globs and f"{n}.*" not in globs)
        if excluded:
            raise ValueError(f"Lake globs in {target} omit: {', '.join(excluded)}")


def review_references(value, location="$", field=""):
    """Collect graph citations even when their contents are malformed."""
    if field == "reviewed_v1_incoming" and (not isinstance(value, dict) or "source" not in value):
        raise ValueError(f"Missing required review reference at {location}.source")
    citation_lists = {"prior_checks", "finite_controls", "component_evidence", "external_theorems"}
    if field in citation_lists or field == "review_evidence":
        if field == "review_evidence" and isinstance(value, str):
            yield location, value
        elif isinstance(value, list):
            for i, ref in enumerate(value):
                yield f"{location}[{i}]", ref
        else:
            raise ValueError(f"Malformed citation field at {location}")
    elif isinstance(value, dict):
        for key, item in value.items():
            path = f"{location}.{key}"
            if field == "reviewed_v1_incoming" and key == "source":
                yield path, item
            else:
                yield from review_references(item, path, key)
    elif isinstance(value, list):
        for i, item in enumerate(value):
            yield from review_references(item, f"{location}[{i}]")
    elif isinstance(value, str) and ".json#" in value:
        yield location, value


def check_review_inputs(directory: Path, graph: dict) -> int:
    documents = {}
    for name, record in graph["review_inputs"].items():
        if Path(name).name != name:
            raise ValueError(f"Expected a sibling review input: {name}")
        raw = (directory / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != record["sha256"]:
            raise ValueError(f"Review input hash mismatch: {name}")
        documents[name] = json.loads(raw)

    for name, digest in documents["bridge_reconciliation.json"]["input_files_sha256"].items():
        if digest != graph["review_inputs"][name]["sha256"]:
            raise ValueError(f"Reconciliation pin differs from graph: {name}")

    count = 0
    for location, reference in review_references(graph):
        if not isinstance(reference, str) or "#" not in reference:
            raise ValueError(f"Malformed review reference at {location}: {reference!r}")
        name, _, fragment = reference.partition("#")
        pointer = unquote(fragment)
        try:
            current = documents[name]
            if pointer and not pointer.startswith("/"):
                raise ValueError("expected a JSON pointer")
            for part in pointer.split("/")[1:]:
                if re.search(r"~(?![01])", part):
                    raise ValueError("invalid pointer escape")
                key = part.replace("~1", "/").replace("~0", "~")
                if isinstance(current, dict):
                    current = current[key]
                elif isinstance(current, list) and re.fullmatch(r"0|[1-9][0-9]*", key):
                    current = current[int(key)]
                else:
                    raise ValueError("invalid pointer traversal")
        except (KeyError, IndexError, ValueError) as exc:
            raise ValueError(f"Unresolved review reference at {location}: {reference}") from exc
        count += 1
    return count


def inspect(package: Path, transcript: Path | None = None) -> dict:
    raw_map = (package / "flat_sources.json").read_bytes()
    receipt = json.loads((package / "checkpoint_verification.json").read_bytes())
    if hashlib.sha256(raw_map).hexdigest() != receipt["layout_map_sha256"]:
        raise ValueError("Source map differs from the checkpoint receipt")
    manifest = json.loads(raw_map)
    check_lake_roots(package, manifest)
    expected = {row["file"]: row["flat_sha256"] for row in manifest["files"].values()}
    if len(expected) != len(manifest["files"]) or expected.keys() & manifest["added"].keys():
        raise ValueError("More than one manifest entry identifies the same current module")
    expected.update({name: row["flat_sha256"] for name, row in manifest["added"].items()})
    sources = {p.name: p for p in sorted(package.rglob("*.lean"))
               if ".lake" not in p.relative_to(package).parts}
    nested = [str(p.relative_to(package)) for p in package.rglob("*.lean")
              if ".lake" not in p.relative_to(package).parts and p.parent != package]
    if nested or expected.keys() != sources.keys():
        raise ValueError(f"Unexpected source inventory: {nested}, {expected.keys() ^ sources.keys()}")
    imports, lines, hashes, token_hashes = {}, {}, defaultdict(list), defaultdict(list)
    tokens = re.compile(r'"(?:\\.|[^"\\])*"|«[^»]*»|[\w\']+|:=|=>|<;>|<->|->|::|[^\s]')
    for name, path in sources.items():
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if expected[name] != digest or not re.fullmatch(r"[A-Z][A-Za-z0-9]*\.lean", name):
            raise ValueError(f"Filename or source hash mismatch: {name}")
        hashes[digest].append(name)
        code = without_comments(data.decode("utf-8-sig"))
        key = hashlib.sha256("\x1f".join(tokens.findall(code)).encode()).hexdigest()
        token_hashes[key].append(name)
        local, host, rows = set(), set(), []
        for i, raw in enumerate(code.splitlines(), 1):
            match = IMPORT.match(raw)
            if match:
                for term in match[1].split():
                    if term in {"all", "private", "public", "meta"}:
                        continue
                    if term + ".lean" in sources:
                        local.add(term + ".lean")
                    else:
                        host.add(term)
            line = " ".join(raw.split())
            if line and not STAMP.match(line):
                rows.append((line, i))
        if (sorted(local) != manifest["local_imports"].get(name, [])
                or sorted(host) != manifest["host_imports"].get(name, [])):
            raise ValueError(f"Recorded imports differ from the source: {name}")
        imports[name], lines[name] = local, rows
    graph_bytes = (package / manifest["graph"]).read_bytes()
    if hashlib.sha256(graph_bytes).hexdigest() != manifest["graph_sha256"]:
        raise ValueError("Graph bytes differ from the source map")
    graph = json.loads(graph_bytes)
    pointer_count = check_review_inputs((package / manifest["graph"]).parent, graph)
    if transcript is not None and (
        hashlib.sha256(transcript.read_bytes()).hexdigest() != graph["supplied_transcript"]["sha256"]
    ):
        raise ValueError("Supplied discussion transcript hash mismatch")
    ids = [node["id"] for node in graph["nodes"]]
    if (len(set(ids)) != len(ids) or set(ids) != set(manifest["nodes"])
            or set(graph["bridges"]) != set(manifest["bridges"])):
        raise ValueError("Graph nodes or bridges differ from the source map")
    roots = {manifest["roots"]["checkpoint"], *manifest["roots"]["bridge_replays"]}
    for node in manifest["nodes"].values():
        roots.update(node["cited_lean_files"])
        roots.update(node["active_comparisons"])
    seen, visiting = set(), set()

    def visit(name: str) -> None:
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        if name in seen:
            return
        visiting.add(name)
        for dep in imports[name]:
            visit(dep)
        visiting.remove(name)
        seen.add(name)

    for root in roots:
        visit(root)
    if seen != sources.keys():
        raise ValueError(f"Sources unreachable from the graph or package roots: {sources.keys() - seen}")
    return {"review_pointers": pointer_count, "files": len(sources), "roots": len(roots), "reachable": len(seen),
            "duplicate_files": [v for v in hashes.values() if len(v) > 1],
            "duplicate_token_streams": [v for v in token_hashes.values() if len(v) > 1],
            "repeated_blocks": repeated_blocks(lines)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print every matched pair with its source lines")
    parser.add_argument("--transcript", type=Path, help="Verify a separately supplied discussion transcript")
    args = parser.parse_args()
    audit = inspect(PACKAGE, args.transcript)
    if args.json:
        print(json.dumps(audit, indent=2))
    else:
        print(f"Review references resolved: {audit['review_pointers']}")
        print(f"{audit['reachable']}/{audit['files']} sources reachable from {audit['roots']} roots")
        print(f"Duplicate files: {len(audit['duplicate_files'])} raw, {len(audit['duplicate_token_streams'])} token-identical")
        for kind, groups in audit["repeated_blocks"].items():
            print(kind, {n: sum(g["lines"] >= n for g in groups) for n in (8, 12, 20, 40, 80)})
    raise SystemExit(bool(audit["duplicate_files"] or audit["duplicate_token_streams"]))
