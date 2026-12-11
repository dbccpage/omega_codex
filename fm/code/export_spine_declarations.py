"""Export the FM spine from built Lean environments. Run after the scoped Lake build."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

from audit_lean_sources import lake_sources


FM = Path(__file__).resolve().parents[1] / "lean"
REPO = FM.parent.parent
REPAIR_MODULES = {
    "InverseMaps", "PresentationDescent", "PrimitiveCore", "DifferenceVocabulary",
    "PrimitiveVocabulary", "ZeroEquivalence", "PrimitiveCats", "PresentationNaturality",
    "PresentationIdentity", "PrimDiff", "PrimitivePassage", "PrimitiveDifference", "WitnessedComparison",
}
APPLICATION_MODULES = {"FiniteQM", "DerivationDagQMClosure"}

# Derived from Genesis Inspect and ModuleAudit. Resolve names in the same environment
# that owns each constant. A structural projection refers to its inductive family.
COMMAND = r'''import Lean
open Lean Elab Command

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def ref (env : Environment) (n : Name) : Json :=
  let owner := (env.getModuleIdxFor? n).bind fun idx => env.header.moduleNames[idx.toNat]?
  Json.arr #[toJson (owner.map Name.toString), toJson n.toString]

private def refs (env : Environment) (e : Expr) : Json :=
  let names : NameSet := runST fun s => do
    let seen : ST.Ref s NameSet ← ST.mkRef ({} : NameSet)
    e.forEach (ω := s) (m := ST s) fun node => do
      match node with
      | .const n _ | .proj n _ _ => seen.modify (·.insert n)
      | _ => pure ()
    seen.get
  toJson <| (names.toList.toArray.qsort Name.quickLt).map (ref env)

private def binders : Expr → List Json
  | .forallE n domain body info =>
      Json.arr #[toJson n.toString, toJson (reprStr info), toJson (toString (hash domain))] :: binders body
  | .mdata _ body => binders body
  | _ => []

private def typ (e : Expr) : CommandElabM String := liftTermElabM do
  withOptions (fun opts => (((((opts.setBool `pp.universes true).setBool `pp.explicit true).setBool `pp.fullNames true).set `pp.maxSteps (5000 : Nat)).set `pp.maxDepth (192 : Nat)).setBool `pp.proofs false) do
    pure (← Meta.ppExpr e).pretty

elab "#spine " mods:ident+ : command => do
  let env ← getEnv
  let some dest ← liftIO <| IO.getEnv "FM_DECLARATION_ROWS" | throwError "missing output path"
  let output ← liftIO <| IO.FS.Handle.mk dest .append
  let selected ← mods.mapM fun id => do
    let some i := env.getModuleIdx? id.getId | throwError "unknown imported module {id}"
    return i
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless selected.contains i do continue
    let owner := env.header.moduleNames[i.toNat]!
    let body := ci.value? true
    let a ← collectAxioms n
    let ranges ← findDeclarationRanges? n
    let location := ranges.map fun r => [r.range.pos.line, r.range.pos.column, r.range.endPos.line, r.range.endPos.column]
    let rules := match ci with
      | .recInfo ri => ri.rules.map fun (rule : RecursorRule) => Json.arr #[ref env rule.ctor, refs env rule.rhs]
      | _ => []
    let constructors := match ci with
      | .inductInfo ii => ii.ctors.map (ref env)
      | _ => []
    let rendered ← typ ci.type
    let limit := 8192
    let row := Json.mkObj [
      ("module", toJson owner.toString), ("name", toJson n.toString), ("kind", toJson (kind ci)),
      ("private", toJson (isPrivateName n)), ("internal", toJson n.isInternal),
      ("universes", toJson (ci.levelParams.map Name.toString)), ("type", toJson (rendered.take limit).toString), ("type_capped", toJson (decide (rendered.length > limit))),
      ("type_hash", toJson (toString (hash ci.type))), ("binders", toJson (binders ci.type)), ("type_uses", refs env ci.type), ("body_uses", toJson (body.map (refs env))),
      ("constructors", toJson constructors), ("recursor_rules", toJson rules),
      ("range", toJson location), ("axioms", toJson (a.map (ref env)))]
    liftIO <| output.putStrLn row.compress
'''


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def lake(*args):
    return subprocess.check_output(["lake", "env", *args], cwd=FM, encoding="utf-8").strip()


def snapshot(paths):
    return {name: {"source_sha256": digest(source), "olean_sha256": digest(olean)}
            for name, (source, olean) in paths.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=FM / "spine_declarations.json.gz")
    args = parser.parse_args()
    walk = json.loads((FM / "flat_sources.json").read_bytes())["source_walk"]
    registered = lake_sources(FM, tomllib.loads((FM / "lakefile.toml").read_text())["lean_lib"])
    sources = {module: registered[module] for module in REPAIR_MODULES | APPLICATION_MODULES}
    for upstream in walk["roots"]:
        row = walk["sources"][upstream]
        local = Path(row["file"]).stem
        sources[local] = FM / row["file"]
        if row["disposition"] == "shared implementation":
            sources[upstream] = REPO / row["path"]

    build = FM / ".lake/build/lib/lean"
    paths = {name: (source, build / (name.replace(".", "/") + ".olean"))
             for name, source in sorted(sources.items())}
    # An unchanged source and an unchanged olean can still be from different
    # builds. Ask Lake to rehash the transitive inputs and refuse stale objects.
    freshness = ["lake", "--rehash", "--no-build", "build", *("+" + name for name in paths)]
    subprocess.run(freshness, cwd=FM, check=True, stdout=subprocess.DEVNULL)
    before = snapshot(paths)
    modules = {name: {"source": src.relative_to(REPO).as_posix(), **before[name]}
               for name, (src, _) in paths.items()}
    refs = {}
    rows = []

    def endpoint(target):
        owner, name = target
        if not owner:
            raise ValueError(f"Kernel did not resolve module for {name}")
        key = (owner, name)
        return key

    with tempfile.TemporaryDirectory(prefix="fm-declarations-") as work:
        workspace = Path(work)
        helper = workspace / "SpineInspector.lean"
        helper.write_text(COMMAND, encoding="utf-8")
        compiler = ["lake", "env", "lean", "-R", str(workspace)]
        subprocess.run([*compiler, "-o", str(helper.with_suffix(".olean")), str(helper)], cwd=FM, check=True)
        compiler_path = lake(sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])")
        compiler_bin = lake("lean", "--print-prefix")
        lean = Path(compiler_bin) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        env = {**os.environ, "LEAN_PATH": str(workspace) + os.pathsep + compiler_path}
        stream = workspace / "rows.jsonl"
        env["FM_DECLARATION_ROWS"] = str(stream)
        program = workspace / "Inventory.lean"
        ordered = list(paths)
        sizes = {module: paths[module][1].stat().st_size for module in paths}
        # Keep each imported environment bounded, even for the finite QM archive.
        groups = []
        small = [mod for mod in ordered if sizes[mod] < 1_000_000]
        groups.extend(small[start:start + 6] for start in range(0, len(small), 6))
        groups.extend([mod] for mod in ordered if sizes[mod] >= 1_000_000)
        for group in groups:
            text = "".join(f"import {mod}\n" for mod in group)
            program.write_text(text + "import SpineInspector\n#spine " + " ".join(group) + "\n", encoding="utf-8")
            subprocess.run([str(lean), str(program)], cwd=FM, env=env, check=True)
            print(f"Read {', '.join(group)}", flush=True)
        with stream.open(encoding="utf-8") as result:
            for line in result:
                row = json.loads(line)
                row["id"] = endpoint((row.pop("module"), row.pop("name")))
                rows.append(row)

    owned = {row["id"] for row in rows}
    if len(owned) != len(rows):
        raise ValueError("Duplicate owned declaration")
    shims = {Path(walk["sources"][k]["file"]).stem for k in walk["roots"]
             if walk["sources"][k]["disposition"] == "shared implementation"}
    counts = Counter(key[0] for key in owned)
    if set(modules) - counts.keys() != shims:
        raise ValueError(f"Unexpected empty modules: {sorted(set(modules) - counts.keys())}")

    def intern(raw):
        key = endpoint(raw)
        if key[0] in modules and key not in owned:
            raise ValueError(f"Unresolved local reference: {key}")
        if key not in refs:
            refs[key] = len(refs)
        return refs[key]

    rows.sort(key=lambda row: row["id"])
    for row in rows:
        row["id"] = intern(row["id"])
        for field in ("type_uses", "body_uses", "axioms", "constructors"):
            if row[field] is not None:
                row[field] = [intern(k) for k in sorted(row[field])]
        row["recursor_rules"] = [[intern(ctor), [intern(k) for k in sorted(uses)]]
                                 for ctor, uses in row["recursor_rules"]]

    data = {
        "schema": "omega_codex.elaborated_spine.v1", "walk_revision": walk["revision"],
        "lean": lake("lean", "--version"), "modules": modules,
        "conventions": {
            "identity": "Each endpoint is [declaring module, fully qualified name]. Local module records bind both source and olean SHA-256.",
            "type": "type is the universe- and implicit-argument-explicit rendering of the kernel type; proof arguments may be abbreviated. Lean pretty-print limits are 5000 steps and depth 192. Text over 8192 characters is marked type_capped. binders list the ordered forall names, binder modes and domain hashes. type_hash is a Lean expression fingerprint. Exact types are retrievable by owned name in the SHA-256 identified olean.",
            "edges": "type_uses records constants and projected families in the elaborated type. body_uses records proof_uses for theorems and definition_uses otherwise. null means no body accessible through ConstantInfo.value? true. [] means a visible body with no constant references.",
            "generated": "All constants discoverable by module ownership in the imported environment, including private and generated ones. constructors and recursor_rules preserve additional inductive data.",
            "axioms": "Transitive Lean.collectAxioms for each declaration. ranges are optional [first line, first column, end line, end column]; lines start at one, columns at zero.",
            "boundary": "External endpoints are named direct references and axiom dependencies, outside the selected modules. No inference here establishes a physical interpretation or a claim-to-proof bridge.",
        },
        "endpoints": list(refs), "declarations": rows,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=args.output.parent, delete=False) as staging:
        temp = Path(staging.name)
        try:
            with gzip.GzipFile(fileobj=staging, filename="", mode="wb", mtime=0, compresslevel=6) as zipped:
                zipped.write(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
        except BaseException:
            staging.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        subprocess.run(freshness, cwd=FM, check=True, stdout=subprocess.DEVNULL)
        if before != snapshot(paths):
            raise RuntimeError("A source or olean changed during extraction")
        os.replace(temp, args.output)
    finally:
        temp.unlink(missing_ok=True)
    print(f"{len(modules)} modules, {len(rows)} owned declarations, {len(refs)} named endpoints; {digest(args.output)}")


if __name__ == "__main__":
    main()
