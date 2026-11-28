"""Build the S1.1 Lake target and compare its compiler audit with the recorded evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = HERE / "verification" / "obs_descent_bridge.json"
MODULE = "OmegaCodexEschaton.ObsDescentBridge"
TARGET = "EschatonObsDescent"


def check(*cmd):
    return subprocess.run(cmd, cwd=ROOT, check=True, encoding="utf-8",
                          capture_output=True).stdout


def collect():
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    libs = {lib["name"]: lib for lib in config["lean_lib"]}
    core = Path(check("lake", "env", "lean", "--print-prefix").strip()).resolve() / "src" / "lean"
    proof = Path(libs[TARGET]["srcDir"]) / (MODULE.replace(".", "/") + ".lean")
    if libs[TARGET]["roots"] != [MODULE]:
        raise ValueError("The registered target must cover the bridge")
    pin = (ROOT / "lean-toolchain").read_text().strip()
    version = check("lake", "env", "lean", "--version").strip()
    if pin != "leanprover/lean4:v4.33.0" or not version.startswith("Lean (version 4.33.0,"):
        raise ValueError(f"Unexpected toolchain: {pin} / {version}")
    check("lake", "build", TARGET)
    output = check("lake", "env", "lean", proof.as_posix())
    namespace = MODULE + "."
    pattern = r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
    audit = {name: deps.split(", ") if deps else []
             for name, deps in re.findall(pattern, output, re.M) if name.startswith(namespace)}
    sources = {}
    def visit(path):
        key = path.as_posix()
        if key in sources:
            return
        data = (ROOT / path).read_bytes().replace(b"\r\n", b"\n")
        sources[key] = hashlib.sha256(data).hexdigest()
        for line in check("lake", "env", "lean", "--src-deps", key).splitlines():
            child = Path(line).resolve()
            if child.is_relative_to(core):
                continue
            visit(child.relative_to(ROOT))
    visit(proof)
    names = re.findall(r"^(?:def|theorem) (\w+)", (ROOT / proof).read_text(encoding="utf-8"), re.M)
    if set(audit) != {namespace + name for name in names} or not names:
        raise ValueError("Incomplete compiler dependency report")
    if any(set(deps) - {"Quot.sound"} for deps in audit.values()):
        raise ValueError(f"Unexpected proof dependencies: {audit}")
    return {"target": TARGET, "lean_toolchain": pin, "commands": [
        ["lake", "build", TARGET], ["lake", "env", "lean", proof.as_posix()]],
        "exit_codes": [0, 0], "sources_sha256_lf": sources,
        "lakefile_sha256_lf": hashlib.sha256((ROOT / "lakefile.toml").read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
        "compiler_output": output.strip().splitlines(), "axioms": audit}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write fresh compiler evidence")
    args = parser.parse_args()
    evidence = collect()
    if args.record:
        RECEIPT.write_text(json.dumps(evidence, indent=2, ensure_ascii=False) + "\n",
                           encoding="utf-8", newline="\n")
    elif evidence != json.loads(RECEIPT.read_text(encoding="utf-8")):
        raise SystemExit("Compiler or source evidence differs from the recorded slice")
    print(f"{TARGET}: {len(evidence['axioms'])} declarations, {len(evidence['sources_sha256_lf'])} source files")
