"""Replay the named upstream theorems with the repository's pinned Lean compiler.

Pass a Git checkout (or bare clone) of 19L57G1. Only committed blobs are read.
Each package gets its own module search path. The replay prints the actual
axiom census and fails on missing declarations or unapproved axioms.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def run(args, **kwargs):
    return subprocess.run(args, check=True, stdout=subprocess.PIPE, text=True, **kwargs).stdout


def replay(repo, build, manifest):
    revision = manifest["revision"]
    git = ["git", "-C", str(repo)]
    paths = set(run(git + ["ls-tree", "-r", "--name-only", revision]).splitlines())
    packet = Path(__file__).resolve().parent
    codex = packet.parents[3]
    with (packet / "lean_sources.tsv").open() as index:
        adapted = {row["pinned_git_path"]: row["adapted_source"] for row in csv.DictReader(index, delimiter="\t")}
    prefix = "lean4/Reasoning/AgentFour/Legacy/"
    renames = {path.removeprefix(prefix).removesuffix(".lean").replace("/", "."):
               path.removeprefix("lean4/").removesuffix(".lean").replace("/", ".") for path in adapted.values()}
    seen = set()
    # Cache identical modules only when their full, resolved dependency trees agree.
    compiled = {}
    for target, spec in manifest["targets"].items():
        work = build / target
        work.mkdir()
        env = {**os.environ, "LEAN_PATH": str(work)}

        def compile_module(name):
            suffix = name.replace(".", "/")
            path = next((f"{root}/{suffix}.lean" for root in spec["roots"]
                         if f"{root}/{suffix}.lean" in paths), None)
            if path is None:
                if name.split(".")[0] in {"Init", "Std", "Lean"}:
                    return name
                raise ValueError(f"{target}: could not resolve {name}")
            obj = work / (suffix + ".olean")
            if obj in keys:
                return keys[obj]
            source = run(git + ["show", f"{revision}:{path}"])
            if path in adapted:
                seen.add(path)
                local = codex / adapted[path]
                expected = re.sub(r"(?m)^((?:public\s+)?import\s+)([\w.]+)",
                                  lambda m: m[1] + renames.get(m[2], m[2]), source)
            else:
                local = codex / "dag/derivations/integration/recovered_sources/external_sources/19L57G1" / path
                expected = source
            if local.read_text() != expected:
                raise ValueError(f"{target}: adapted source differs from pinned {path}")
            header = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
            deps = re.findall(r"^(?:public\s+)?import\s+([\w.]+)", header, flags=re.MULTILINE)
            key = (path, tuple(compile_module(dep) for dep in deps))
            obj.parent.mkdir(parents=True, exist_ok=True)
            if key in compiled:
                obj.symlink_to(compiled[key])
            else:
                local = work / (suffix + ".lean")
                local.write_text(source)
                run(["lean", "-o", str(obj), str(local.relative_to(work))], cwd=work, env=env)
                compiled[key] = obj
            keys[obj] = key
            return key

        keys = {}
        compile_module(spec["import"])
        probe = work / "ReplayProofs.lean"
        probe.write_text("import " + spec["import"] + "\n" +
                         "".join(f"#print axioms {name}\n" for name in spec["theorems"]))
        output = run(["lean", probe.name], cwd=work, env=env)
        for name in spec["theorems"]:
            match = re.search(r"'" + re.escape(name) +
                              r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            if match is None:
                raise ValueError(f"{target}: missing axiom census for {name}: {output}")
            axioms = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
            if axioms - {"propext", "Quot.sound"}:
                raise ValueError(f"{target}: {name} depends on {sorted(axioms)}")
            print(target, name, ",".join(sorted(axioms)) or "none", sep="\t", flush=True)

    if seen != set(adapted):
        raise ValueError("the local source manifest contains unused modules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    pin = (packet.parents[3] / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not re.search(r"version " + re.escape(pin) + r"\b", run(["lean", "--version"])):
        raise SystemExit(f"this replay requires Lean {pin}")
    with tempfile.TemporaryDirectory() as tmp:
        replay(args.repository.resolve(), Path(tmp), json.loads((packet / "upstream.json").read_text()))
