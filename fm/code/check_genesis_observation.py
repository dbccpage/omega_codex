"""Reproduce the frozen Genesis observation contract in its own Lean package.

Run from fm/lean with
  python3 ../code/check_genesis_observation.py /path/to/19L57G1
The checkout or export must contain the three Lean packages and the four
code/derivation Python modules listed by the original SEALED_PINS.json.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path


PIN = "f7bc4af97ed616c9f03c791dc038ae65146bd9ff"
PINNED_NATIVE = {
    "SEALED_PINS.json": "2f764deb078f46ca23b644b637a07ed31e8d6e2f",
    "TREE_CONTRACT.json": "e215a8806804f56d5fda6ae7a961763893c29b2e",
    "input.json": "1e7e9da5df695b58ba741f5096a418674bd71102",
    "lean/ResearchNativeBridge.lean": "78619310ba426edbb5eeb54b94154f04cdf21bbe",
    "lean/ResearchNativeBridge/Admission.lean": "b00a1dfe95b71aab61791a455b2d99244a60ac30",
    "lean/ResearchNativeBridge/AxiomReport.lean": "0854ae4d4ec76e0502b479d66030220297e53faf",
    "lean/ResearchNativeBridge/Observe.lean": "c8a9e005a83aea0300476fd87aa77c1b409f976b",
    "lean/ResearchNativeBridge/Passage.lean": "582a1c56f47f45fa9d09d1eba2b38ecf5e4b5fe1",
    "lean/ResearchNativeBridge/Path.lean": "16b82caaa1bc23da0a981c9149d1b899998fb62a",
    "lean/ResearchNativeBridge/Realize.lean": "d3338471a165e5cca6a5c006c70e75de725e482b",
    "lean/ResearchNativeBridge/Sim.lean": "ff153a12928c8cbfc3932ed36e1b288d5e06a01c",
    "lean/lake-manifest.json": "f3a007cd5b51705ae4b2b86778dac3c039e30f7d",
    "lean/lakefile.toml": "e3eb2af5faa98b1694cc1f016ec6e94e631d05bd",
    "lean/lean-toolchain": "025e59548e48cf71f2744154e2890beefe30a258"
}
PINNED_DEPENDENCIES = {
    "lean4/Derivation/PrimDiff.lean": "7f3f1863c6f72022f4e6011eea84e97f7ad1115a",
    "lean4/Derivation/PrimitiveCore.lean": "fbc044d92282529b7df423f7dc80fd66825a1472",
    "lean4/lake-manifest.json": "8e201944fa9d35190015955f1e21d458bc2cae14",
    "lean4/lakefile.toml": "7a714802e3af2c6a4ad362dfc073a4eb064f209a",
    "lean4/lean-toolchain": "025e59548e48cf71f2744154e2890beefe30a258",
    "research/g013_trace_calculus/lean/lake-manifest.json": "5a1709f486846b6605818da3daa68f7fec231154",
    "research/g013_trace_calculus/lean/lakefile.toml": "bf064d9677a4dee812b5c9f4e3d73186567530bd",
    "research/g013_trace_calculus/lean/lean-toolchain": "025e59548e48cf71f2744154e2890beefe30a258"
}


def check_blobs(root, inputs):
    for name, expected in inputs.items():
        data = (root / name).read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if blob != expected:
            raise ValueError(f"{name} differs from Genesis {PIN}")


def source_contract(checkout):
    native = checkout / "research/native_bridge"
    check_blobs(native, PINNED_NATIVE)
    contract = json.loads((native / "TREE_CONTRACT.json").read_text())
    if set(contract["pin_files"]) != {"SEALED_PINS.json", "input.json"}:
        raise ValueError("unexpected native bridge pin manifests")
    sealed = json.loads((native / "SEALED_PINS.json").read_text())["pins"]
    dependencies = PINNED_DEPENDENCIES | sealed
    check_blobs(checkout, dependencies)
    count = len(PINNED_NATIVE) + len(dependencies)
    return native / "lean", set(contract["axiom_declarations"]), count


def reproduce(checkout, lake):
    package, expected, inputs = source_contract(checkout)
    environment = os.environ.copy()
    environment["PATH"] = str(Path(lake).resolve().parent) + os.pathsep + environment["PATH"]
    subprocess.run([lake, "build", "+ResearchNativeBridge.AxiomReport"], cwd=package, env=environment, check=True)
    report = subprocess.check_output(
        [lake, "env", "lean", "ResearchNativeBridge/AxiomReport.lean"],
        cwd=package, env=environment, text=True,
    )
    reported = set(re.findall(r"^'(ResearchNativeBridge\.[^']+)' ", report, re.MULTILINE))
    if reported != expected or "sorryAx" in report:
        raise ValueError(f"axiom report disagrees with the frozen tree contract ({expected ^ reported})")
    examples = (
        Path(__file__).resolve().parents[2]
        / "fm" / "lean" / "verification" / "GenesisObservation.lean"
    )
    subprocess.run([lake, "env", "lean", str(examples)], cwd=package, env=environment, check=True)
    print(f"Genesis {PIN} reproduced the weak budget replay, faithful-observation obstruction, "
          f"and identity simulation. Checked {inputs} pinned inputs and {len(expected)} declared axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    arguments = parser.parse_args()
    try:
        reproduce(arguments.checkout.resolve(), arguments.lake)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"Genesis observation verification failed: {error}") from error
