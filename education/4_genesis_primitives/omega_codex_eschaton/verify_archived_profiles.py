"""Type-check maintained factors at their original archived theorem statements."""
import argparse
from pathlib import Path
import os
import sys
import subprocess
import tempfile

from verify_obs_descent import ROOT

REVISION = "13ddfcd35f68b350af528a77ce3a2f2431b28e2c"
ARCHIVE = "atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4"
NATIVE = "OmegaCodexEschaton.Observation"


def archived(module):
    return subprocess.check_output(["git", "show", f"{REVISION}:{ARCHIVE}/{module}.lean"], cwd=ROOT)


def compare(factors=False):
    # Lake has already prepared the root project's native object files.
    target = "EschatonFactorDomains" if factors else "EschatonObservation"
    subprocess.run(["lake", "build", target], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="eschaton-archive-") as tmp:
        stage = Path(tmp)
        for module in ("Paper", "Observation"):
            (stage / f"{module}.lean").write_bytes(archived(module))

        # Keep the two historical modules local to this replay. Include the
        # root Lake environment so Compare can import the maintained observer.
        lean_path = subprocess.check_output(
            ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
            cwd=ROOT, text=True,
        ).strip()
        paths = [str((ROOT / part).resolve()) for part in lean_path.split(os.pathsep) if part]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *paths]))
        compiler = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=ROOT,
                                           text=True).strip()
        lean = Path(compiler) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        for module in ("Paper", "Observation"):
            subprocess.run([lean, "-o", f"{module}.olean", f"{module}.lean"],
                           cwd=stage, env=env, check=True)
        if factors:
            module, namespace, native = "Paper", "PreMssn", "OmegaCodexEschaton.FactorDomains"
            pairs = [("history_report_criterion", "image_factor_iff", "report answer"),
                     ("history_factor_unique", "image_factor_unique", "report answer a b ha hb")]
        else:
            module, namespace, native = "Observation", "PreMssn.Observation", NATIVE
            pairs = [(name, name, args) for name, args in [
                ("task_descent_iff", "observe task"),
                ("task_descent_unique", "observe task f g hf hg"),
                ("collapsed_quotient_barrier", "observe task a b same different"),
            ]]
        source = (stage / f"{module}.lean").read_text(encoding="utf-8")
        examples = [f"import {module}", f"import {native}", f"namespace {namespace}", "universe u v w s"]
        for name, maintained, arguments in pairs:
            start = source.index(f"theorem {name} ")
            stop = source.index(" := by", start)
            signature = source[start:stop].removeprefix(f"theorem {name}")
            examples.append(f"example{signature} := {native}.{maintained} {arguments}")
        examples.append(f"end {namespace}")
        subprocess.run([lean, "--stdin"], input="\n".join(examples), encoding="utf-8",
                       cwd=stage, env=env, check=True)
    print(f"{len(pairs)} archived theorem statements inhabited by the maintained proofs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--factors", action="store_true", help="check the two report-image statements")
    compare(parser.parse_args().factors)
