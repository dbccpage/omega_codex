#!/usr/bin/env python3
"""Mechanical inventory of this folder and the five related trees. From the repository root:

    python3 -I atlas/ANA-004-SYMBOLGAME/code/tools/inventory.py b84017a30dc06f391e22760d94424195836d0e05

Writes about 33,000 lines under code/target/inventory/, which git ignores: the
files are read from <base-revision>, so anyone can rebuild them and nobody has
to maintain them. What a person found by reading is in tools/rust_findings.json
and is merged in. The script records facts it can establish; it does not judge
meaning.
"""
import collections, hashlib, json, re, subprocess, sys

BASE = sys.argv[1]
ROOT = "atlas/ANA-004-SYMBOLGAME"
CODE = ROOT + "/code/"
EXTERNAL = ["omega_engine_pfp", "omega_engine_woland", "omega_engine_operads",
            "omega_engine_eis", "omega_engine_pciv"]
OUT = ROOT + "/code/target/inventory/"


def git(*a):
    return subprocess.run(["git", *a], check=True, capture_output=True).stdout


def tree(prefix):
    for line in git("ls-tree", "-r", "-l", BASE, "--", prefix).decode().splitlines():
        meta, path = line.split("\t", 1)
        _, _, oid, size = meta.split()
        yield path, oid, int(size) if size != "-" else 0


def blobs(oids):
    p = subprocess.run(["git", "cat-file", "--batch"], input="\n".join(oids).encode() + b"\n",
                       check=True, capture_output=True).stdout
    i = 0
    for _ in oids:
        j = p.index(b"\n", i)
        n = int(p[i:j].split()[2])
        yield p[j + 1:j + 1 + n]
        i = j + 2 + n


def read(prefix):
    rows = list(tree(prefix))
    return [(path, data) for (path, _, _), data in zip(rows, blobs([r[1] for r in rows]))]


def category(path, data):
    name = path.rsplit("/", 1)[-1]
    ext = name.rsplit(".", 1)[-1].lower()
    if ext == "py" and b"RAW_CONTRACT_JSON" in data:
        return "contract_python_twin"
    if name.endswith((".contract.yaml", ".contract.yml")):
        return "contract_schema"
    if ext in ("yaml", "yml"):
        if "template" in name or b"system_prompt" in data:
            return "prompt_template"
        if "workflow" in name:
            return "workflow_definition"
        return "yaml_data"
    if "test" in path and ext in ("rs", "py", "lean"):
        return "test"
    return {"rs": "rust_source", "py": "python_source", "lean": "lean_source",
            "json": "json_data", "jsonl": "json_records", "md": "documentation",
            "toml": "build_manifest", "log": "historical_record"}.get(ext, "other")


DECL = re.compile(r"^\s*pub(?:\([a-z]+\))?\s+(?:const\s+|async\s+|unsafe\s+)?(struct|enum|trait|fn|const|type)\s+([A-Za-z_]\w*)", re.M)


def normal(data):
    """Text identity up to line endings, comments, blank space and the host/engine renames."""
    s = data.decode("utf-8", "replace").replace("\r", "")
    s = re.sub(r"//.*", "", s)
    s = re.sub(r"SymbolGameHost|SymbolHost", "H", s)
    s = re.sub(r"SymbolGameProblem|SymbolHostProblem", "P", s)
    s = re.sub(r"\bengine_", "", s)
    return re.sub(r"\s+", "", s)


def main():
    subprocess.run(["mkdir", "-p", OUT], check=True)
    local = [(p, d) for p, d in read(ROOT) if not p.startswith(CODE + "tools/")]
    exact, norm = collections.defaultdict(list), collections.defaultdict(list)
    for p, d in local:
        exact[hashlib.sha256(d).hexdigest()].append(p)
        norm[hashlib.sha256(normal(d).encode()).hexdigest()].append(p)
    dup = {p: [q for q in g if q != p] for g in norm.values() if len(g) > 1 for p in g}
    files = [{"path": p, "sha256": hashlib.sha256(d).hexdigest(), "bytes": len(d),
              "category": category(p, d), "normalized_duplicates": dup.get(p, [])} for p, d in local]
    json.dump({"base_revision": BASE, "root": ROOT, "count": len(files),
               "by_category": dict(collections.Counter(f["category"] for f in files)),
               "exact_duplicate_groups": sum(len(g) > 1 for g in exact.values()),
               "normalized_duplicate_groups": sum(len(g) > 1 for g in norm.values()),
               "files": files}, open(OUT + "inventory.json", "w"), indent=1)

    cats = {}
    with open(OUT + "external_inventory.tsv", "w") as f:
        f.write("path\tsha256\tbytes\tcategory\n")
        for prefix in EXTERNAL:
            c = collections.Counter()
            for p, d in read(prefix):
                k = category(p, d)
                c[k] += 1
                f.write(f"{p}\t{hashlib.sha256(d).hexdigest()}\t{len(d)}\t{k}\n")
            cats[prefix] = dict(c)
    json.dump({"base_revision": BASE, "external": cats}, open(OUT + "external_summary.json", "w"), indent=1)

    crates = {"symbol_game": "Cargo crate, 30 path dependencies absent",
              "symbol_game_runtime": "Cargo crate, path dependencies absent",
              "symbol_host_runtime": "Cargo crate, path dependencies absent"}
    rust = []
    import pathlib
    new = [(str(q), q.read_bytes()) for d_ in ("src", "tests") for q in sorted(pathlib.Path(CODE + d_).rglob("*.rs"))]
    for p, d in [r for r in local if not r[0].startswith((CODE + "src/", CODE + "tests/"))] + new:
        if not (p.startswith(CODE) and p.endswith(".rs")):
            continue
        s = d.decode("utf-8", "replace")
        rel = p[len(CODE):]
        origin = rel.split("/")[0]
        kinds = collections.defaultdict(list)
        for kind, name in DECL.findall(s):
            if not name.startswith(("Boundary", "schema_component")):
                kinds[kind].append(name)
        ext = sorted(set(re.findall(r"^\s*use\s+([a-z_0-9]+)::", s, re.M)) - {"std", "super", "crate", "self", "core", "alloc"})
        rust.append({
            "path": p, "self_description": " ".join(re.findall(r"^//! ?(.*)$", s, re.M)[:3]).strip(), "source_revision": BASE, "sha256": hashlib.sha256(d).hexdigest(), "origin": origin,
            "compilation_status": "NOT_BUILDABLE: " + crates.get(origin, "not part of a crate"),
            "public_types": kinds["struct"] + kinds["enum"] + kinds["type"], "public_functions": kinds["fn"],
            "traits": kinds["trait"], "dependencies": ext, "lines": s.count("\n"),
            "mathematical_responsibilities": [], "execution_responsibilities": [], "paper_claim_ids": [],
            "lean_declarations": [],
            "existing_tests": ["inline #[cfg(test)]"] if "#[cfg(test)]" in s else [],
            "duplicate_candidates": dup.get(p, []), "known_defects": [], "missing_capabilities": [],
            "proposed_destination": "", "proposed_disposition": "UNRESOLVED",
            "disposition_evidence": [], "verification_status": "UNVERIFIED"})
    findings = json.load(open(ROOT + "/code/tools/rust_findings.json"))
    for r in rust:
        rel = r["path"][len(CODE):]
        for key, patch in findings.items():
            if rel == key or (key.endswith("/") and rel.startswith(key)):
                r.update(patch)
    json.dump({"base_revision": BASE,
               "note": "Files under code/src and code/tests are read from the working tree; the rest from base_revision. self_description quotes the file header and is not checked. Declaration lists are extracted by regular expression. Entries with UNRESOLVED disposition were inventoried but not read for meaning.",
               "count": len(rust),
               "dispositions": dict(collections.Counter(r["proposed_disposition"] for r in rust)),
               "files": rust}, open(OUT + "rust_audit.json", "w"), indent=1)
    print(len(files), "local;", sum(sum(v.values()) for v in cats.values()), "external;", len(rust), "rust")


main()
