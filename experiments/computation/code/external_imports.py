"""Resolve the recorded Lean headers in the two external complexity packages."""
from collections import Counter
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import tomllib


ROOT = Path(__file__).resolve().parents[1]
PACKAGES = ("eth", "vp-vnp")
MODULE = r"[A-Za-z_][A-Za-z_0-9'.]*"
IMPORT = re.compile(r"((?:(?:public|private|meta)\s+)*)import\s+(?:(all)\s+)?(" + MODULE + r"(?:\s+" + MODULE + r")*)")
COMMENT_TOKEN = re.compile(r"/-|-/|--")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_text(source):
    raw = Path(source["location"]).read_bytes()
    if digest(raw) != source["sha256"]:
        raise ValueError(f"Source changed: {source['path']}")
    return raw.decode("utf-8-sig")


def header(source):
    """Read only the initial module header. Keep original line numbers."""
    depth = 0
    imports = []
    prelude = False
    for number, raw in enumerate(source.splitlines(), 1):
        chunks = []
        cursor = 0
        for token in COMMENT_TOKEN.finditer(raw):
            if not depth:
                chunks.append(raw[cursor:token.start()])
                if token[0] == "--":
                    cursor = len(raw)
                    break
            if token[0] == "/-":
                depth += 1
                chunks.append(" ")
            elif token[0] == "-/" and depth:
                depth -= 1
            cursor = token.end()
        if not depth:
            chunks.append(raw[cursor:])
        line = "".join(chunks).strip()
        if not line or line == "module":
            continue
        if line == "prelude":
            prelude = True
            continue
        match = IMPORT.fullmatch(line)
        if match:
            qualifier = " ".join(part for part in (match[1].strip(), match[2]) if part)
            imports.extend((number, qualifier, name) for name in match[3].split())
        elif "import" in line.split():
            raise ValueError(f"Unexpected import syntax on line {number}: {line}")
        else:
            break
    return prelude, imports


def inspect_package(inventory, package):
    prefix = f"experiments/anthropic_math_ideas/{package}/"
    files = {row["path"][len(prefix):]: row for row in inventory if row["path"].startswith(prefix)}
    config = tomllib.loads(checked_text(files["lakefile.toml"]))
    lock = json.loads(checked_text(files["lake-manifest.json"]))
    toolchain = checked_text(files["lean-toolchain"]).strip()
    packages = {entry["name"].lower(): entry["rev"] for entry in lock["packages"]}
    roots = sorted({PurePosixPath(lib.get("srcDir", ".")) for lib in config["lean_lib"]},
                   key=lambda p: len(p.parts), reverse=True)
    rows = {}
    for path, source in sorted(files.items()):
        if not path.endswith(".lean"):
            continue
        rel = PurePosixPath(path)
        directory = next(d for d in roots if rel.is_relative_to(d))
        name = ".".join(rel.relative_to(directory).with_suffix("").parts)
        if name in rows:
            raise ValueError(f"Ambiguous module {name} in {package}")
        prelude, imports = header(checked_text(source))
        rows[name] = {"authority_effect": "None", "package": package, "module": name, "source_id": source["id"],
                      "implicit_init": not prelude, "imports": imports}
    deps = {}
    counts = Counter()
    external_modules = set()
    for name, row in rows.items():
        deps[name] = set()
        direct = []
        for line, qualifier, module in row["imports"]:
            if module in rows:
                target = rows[module]["source_id"]
                deps[name].add(module)
                counts["local"] += 1
            else:
                top = module.partition(".")[0]
                if top in {"Init", "Lean", "Std"}:
                    target = toolchain
                elif top.lower() in packages:
                    target = top.lower() + "@" + packages[top.lower()]
                else:
                    raise ValueError(f"Unknown import in {package}/{name}:{line}: {module}")
                external_modules.add(module)
                counts["external"] += 1
            direct.append({"line": line, "qualifier": qualifier, "module": module, "target": target})
        row["imports"] = direct
    order = list(TopologicalSorter(deps).static_order())
    needed = {"Solution"}
    for name in reversed(order):
        if name in needed:
            needed.update(deps[name])
    if "Challenge" in needed:
        raise ValueError(f"Challenge is imported by Solution in {package}")
    for name, row in rows.items():
        row["in_solution_closure"] = name in needed
    summary = {"lean_files": len(rows), "solution_closure_including_root": len(needed),
               "local_import_sites": counts["local"], "external_import_sites": counts["external"],
               "external_module_names": sorted(external_modules), "toolchain": toolchain,
               "package_pins": packages, "challenge_in_solution_closure": False}
    return list(rows.values()), summary


def snapshot(root=ROOT):
    inventory = [json.loads(l) for l in (root / "source_inventory.jsonl").read_bytes().splitlines()]
    records = []
    summaries = {}
    for package in PACKAGES:
        rows, summaries[package] = inspect_package(inventory, package)
        records.extend(rows)
    data = "".join(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n" for row in records).encode()
    return data, summaries


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the package import ledger")
    args = parser.parse_args()
    data, summaries = snapshot()
    ledger = ROOT / "derivations" / "external_package_imports.jsonl"
    if args.write:
        ledger.write_bytes(data)
    elif data != ledger.read_bytes():
        raise ValueError("Recorded imports differ from the current verified source headers")
    for package, summary in summaries.items():
        print(package, json.dumps({k: v for k, v in summary.items()
                                   if k not in {"external_module_names", "package_pins"}}))
