"""Replay a narrow Eschaton target and verify its compiler and source evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TARGETS = {
    "bridge": ("EschatonObsDescent", "ObsDescentBridge", "obs_descent_bridge.json"),
    "native": ("EschatonObservation", "Observation", "observation.json"),
    "compat": ("EschatonObservationCompat", "ObservationCompat", "observation_compat.json"),
}
NATIVE_SOURCES = {
    "lean4/OmegaCodexEschaton/Observation.lean",
    "lean4/ZeroEquivalence.lean",
    "lean4/PrimitiveDifference.lean",
}


def check(*cmd):
    return subprocess.run(cmd, cwd=ROOT, check=True, encoding="utf-8",
                          capture_output=True).stdout


def collect(mode):
    target, leaf, _ = TARGETS[mode]
    module = "OmegaCodexEschaton." + leaf
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    libs = {lib["name"]: lib for lib in config["lean_lib"]}
    core = Path(check("lake", "env", "lean", "--print-prefix").strip()).resolve() / "src" / "lean"
    proof = Path(libs[target]["srcDir"]) / (module.replace(".", "/") + ".lean")
    if libs[target]["roots"] != [module]:
        raise ValueError(f"{target} must have {module} as its sole root")
    pin = (ROOT / "lean-toolchain").read_text().strip()
    version = check("lake", "env", "lean", "--version").strip()
    if pin != "leanprover/lean4:v4.33.0" or not version.startswith("Lean (version 4.33.0,"):
        raise ValueError(f"Unexpected toolchain: {pin} / {version}")
    check("lake", "build", target)
    output = check("lake", "env", "lean", proof.as_posix())
    namespace = module + "."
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
    if mode == "native" and set(sources) != NATIVE_SOURCES:
        raise ValueError(f"Unexpected native source closure: {sorted(sources)}")
    source = (ROOT / proof).read_text(encoding="utf-8")
    names = re.findall(r"^(?:abbrev|def|structure|theorem) (\w+)", source, re.M)
    if mode == "native":
        names.extend("Observer." + field for field in
                     ("mk", "delta", "Zero", "zero_refl", "zero_symm", "zero_trans"))
    if set(audit) != {namespace + name for name in names} or not names:
        raise ValueError("Incomplete compiler dependency report")
    if any(set(deps) - {"Quot.sound"} for deps in audit.values()):
        raise ValueError(f"Unexpected proof dependencies: {audit}")
    return {"target": target, "lean_toolchain": pin, "commands": [
        ["lake", "build", target], ["lake", "env", "lean", proof.as_posix()]],
        "exit_codes": [0, 0], "sources_sha256_lf": sources,
        "lakefile_sha256_lf": hashlib.sha256((ROOT / "lakefile.toml").read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
        "compiler_output": output.strip().splitlines(), "axioms": audit}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write fresh compiler evidence")
    parser.add_argument("--target", choices=TARGETS, default="bridge")
    args = parser.parse_args()
    target, _, filename = TARGETS[args.target]
    receipt = HERE / "verification" / filename
    evidence = collect(args.target)
    if args.record:
        if args.target == "bridge" and receipt.exists():
            raise SystemExit("The S1.1 bridge receipt is historical. Omit --record to replay it.")
        receipt.write_text(json.dumps(evidence, indent=2, ensure_ascii=False) + "\n",
                           encoding="utf-8", newline="\n")
    else:
        recorded = json.loads(receipt.read_text(encoding="utf-8"))
        if args.target == "bridge" and evidence["lakefile_sha256_lf"] != recorded["lakefile_sha256_lf"]:
            # Replay S1.1 with its original receipt. The only permitted delta to
            # that exact Lake prefix is registration of the two native-slice targets.
            lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
            before, marker, suffix = lakefile.partition('\n[[lean_lib]]\nname = "EschatonObservation"')
            extra = tomllib.loads(marker + suffix)
            allowed = [{"name": name, "srcDir": "lean4", "roots": ["OmegaCodexEschaton." + leaf]}
                       for name, leaf, _ in (TARGETS["native"], TARGETS["compat"])]
            if extra != {"lean_lib": allowed} or hashlib.sha256(before.encode()).hexdigest() != recorded["lakefile_sha256_lf"]:
                raise SystemExit("Historical bridge Lake configuration differs")
            # The current full configuration is bound in both new receipts.
            evidence["lakefile_sha256_lf"] = recorded["lakefile_sha256_lf"]
        if evidence != recorded:
            raise SystemExit("Compiler or source evidence differs from the recorded slice")
    print(f"{target}: {len(evidence['axioms'])} declarations, {len(evidence['sources_sha256_lf'])} source files")
