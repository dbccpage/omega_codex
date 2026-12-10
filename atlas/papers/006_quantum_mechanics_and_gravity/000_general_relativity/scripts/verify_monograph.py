"""Replay the standalone GR edition. On success stdout is a JSON receipt."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from dataclasses import asdict
from fractions import Fraction
from importlib.metadata import version
from pathlib import Path

from monograph_sources import NULL_AUDIT, ROOT, Edition, local_path, read_edition, require


def progress(message: str) -> None:
    print(message, file=sys.stderr, flush=True)


def run(args: list[str], cwd: Path = ROOT, *, stdin: str | None = None,
        expected_exit: int = 0) -> str:
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "PYTHONPATH",
                "PYTEST_ADDOPTS", "PYTEST_PLUGINS"):
        env.pop(key, None)
    env.update(PYTEST_DISABLE_PLUGIN_AUTOLOAD="1", PYTHONIOENCODING="utf-8",
               CARGO_TARGET_DIR=str(ROOT / "rust/target"))
    result = subprocess.run(args, cwd=cwd, env=env, input=stdin, capture_output=True,
                            text=True, encoding="utf-8", errors="replace")
    if result.returncode != expected_exit:
        message = (result.stdout + "\n" + result.stderr).strip()
        raise RuntimeError(f"{' '.join(args)} exited {result.returncode}\n{message[-8000:]}")
    return result.stdout


def audit_lean(names: set[str], source: str) -> dict[str, list[str]]:
    commands = "\n".join(f"#print axioms {name}" for name in sorted(names))
    output = run(["lake", "env", "lean", "--stdin"], ROOT / "lean4", stdin=source + "\n" + commands + "\n")
    answers = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", output)
    audited = {}
    for name, listed in answers:
        if name in names:
            axioms = sorted(item.strip() for item in listed.split(",") if item.strip())
            require(set(axioms) <= {"propext", "Quot.sound", "Classical.choice"},
                    f"{name} depends on an unexpected axiom: {axioms}")
            audited[name] = axioms
    require(set(audited) == names, f"Missing Lean axiom reports: {sorted(names - audited.keys())}")
    return audited


def check_lean(edition: Edition) -> dict:
    lean = ROOT / "lean4"
    lean_version = run(["lean", "--version"], lean).strip()
    require(re.search(r"\bversion 4\.33\.0\b", lean_version) is not None, f"Unexpected toolchain: {lean_version}")
    lake = json.loads((lean / "lake-manifest.json").read_bytes())
    require(lake["packages"] == [], "Expected a standalone Core Lean package")
    run(["lake", "build", "Monograph"], lean)
    main_names = {name for path, group in edition.lean_names.items() if path != NULL_AUDIT for name in group}
    axioms = audit_lean(main_names, "import Monograph")
    # Elaborate the separate audit as its author wrote it, then query the cited declarations.
    axioms.update(audit_lean(edition.lean_names[NULL_AUDIT], (ROOT / NULL_AUDIT).read_text(encoding="utf-8")))
    return {"toolchain": lean_version, "declarations": dict(sorted(axioms.items()))}


def check_embedded(edition: Edition) -> dict:
    # Isolated interpreter ignores optimization environment flags. The reviewed program uses assertions.
    output = run([sys.executable, "-I", "-B", "-"], stdin=edition.program.decode("utf-8"))
    report = json.loads(output)
    require(report["exact_check_groups"] == len(report["checks"]) == 11, "Incomplete finite replay")
    require(report["checks"]["triangle_primal_dual_cases"] == 375, "Incomplete triangle cases")
    numeric = report["floating_crosscheck"]
    scalar, formula = numeric["scalar_deficit_coboundary"], numeric["analytic_formula_float"]
    require(scalar < 0 and abs(scalar - formula) == numeric["absolute_difference"] < 1e-12,
            "The floating Regge reconstruction disagrees with the formula")
    return report


def check_cases(selectors: list[str]) -> list[str]:
    with tempfile.TemporaryDirectory(prefix="gr-tests-") as temp:
        junit = Path(temp) / "cases.xml"
        run([sys.executable, "-E", "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider",
             "--confcutdir", str(ROOT), "--basetemp", str(Path(temp) / "pytest"),
             "--junitxml", str(junit), *selectors])
        cases = ET.parse(junit).findall(".//testcase")
    reported = []
    for case in cases:
        name = case.attrib["name"]
        require(all(case.find(tag) is None for tag in ("skipped", "failure", "error")),
                f"Required Python case did not pass: {name}")
        module = case.attrib["classname"].split(".")[-1]
        reported.append(f"code/tests/{module}.py::{name}")
    require(sorted(reported) == selectors, "Executed Python cases differ from the ledger selection")
    return selectors


def check_rust() -> dict:
    # Import the existing domain checker and typed parser from this copy.
    src = local_path(ROOT / "src")
    sys.path.insert(0, str(src))
    from gr_l1.application.regge.rust_parity import verify_regge_4d_domain_parity
    from gr_l1.domain.result import Err
    from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import parse_and_verify_regge_4d_json

    workspace = ROOT / "rust"
    lock_options = ["--offline", "--locked", "--manifest-path", str(workspace / "Cargo.toml")]
    metadata = json.loads(run(["cargo", "metadata", "--format-version", "1", *lock_options], workspace))
    require(Path(metadata["workspace_root"]).resolve() == workspace, "Cargo escaped the bundled workspace")
    for package in metadata["packages"]:
        if package["source"] is None:
            local_path(Path(package["manifest_path"]))
        else:
            require(package["source"].startswith("registry+"), f"Unexpected Cargo source: {package['source']}")

    live = run(["cargo", "run", "--quiet", *lock_options, "--bin", "regge_4d"], workspace)
    fixture = json.loads((workspace / "fixtures/regge_4d_receipt.json").read_bytes())
    actual = json.loads(live)
    require(json.dumps(actual, sort_keys=True) == json.dumps(fixture, sort_keys=True),
            "Live Rust JSON differs from the complete stored fixture")
    receipt = parse_and_verify_regge_4d_json(live, source_mode="cargo_run")
    if isinstance(receipt, Err):
        raise ValueError(f"Rust receipt rejected: {receipt.error}")
    parity = verify_regge_4d_domain_parity(receipt.value)
    if isinstance(parity, Err):
        raise ValueError(f"Regge domain parity failed: {parity.error}")
    for module, obj in sys.modules.copy().items():
        if module == "gr_l1" or module.startswith("gr_l1."):
            require(Path(obj.__file__).resolve().is_relative_to(src), f"External project import: {module}")
    values = {k: str(v) if isinstance(v, Fraction) else v for k, v in asdict(parity.value).items()}
    return {"compiler": run(["rustc", "--version"], workspace).strip(),
            "cargo": run(["cargo", "--version"], workspace).strip(),
            "producer": "regge_4d", "fixture_equal": True,
            "classical_regge_action": actual["classical_regge_action"], "python_parity": values}


def check_null_cone() -> dict:
    workspace = ROOT / "rust"
    crate = workspace / "null_cone_replay"
    review = ROOT / Path(NULL_AUDIT).parent
    selection = ["--locked", "--offline", "--manifest-path", str(workspace / "Cargo.toml"),
                 "-p", "null-cone-replay"]
    command = ["cargo", "run", "--quiet", *selection]
    with tempfile.TemporaryDirectory(prefix="null-cone-") as folder:
        temp = Path(folder)
        live = run([*command, "--bin", "null-cone-replay"], crate)
        native = json.loads(live)
        receipt = temp / "native.json"
        receipt.write_text(live, encoding="utf-8")
        compared = run([sys.executable, "-I", "-B", str(crate / "verification/compare.py"),
                        str(receipt), "--reference", str(review)], crate).strip()
        rows = native["checks"]
        require([row["id"] for row in rows] == list(range(1, 42))
                and all(row["passed"] is True for row in rows), "Incomplete null-cone Rust replay")

        transcription = local_path(review / "3_paper.md")
        source = json.loads(run([*command, "--bin", "null-cone-replay", "--", "source", str(transcription)], crate))
        require(len(source["passages"]) == 9 and any(p["equation"] == "(5.71)" for p in source["passages"]),
                "Missing null-cone source anchors")

        # The printed two-filling example supplies a fifth orthogonal coordinate.
        # Keep the boundary measurement fixed for the control with that coordinate zeroed.
        fixture = local_path(crate / "fixtures/boundary_gluing.json")
        experiment = [*command, "--example", "boundary_gluing", "--"]
        omitted = json.loads(run([*experiment, str(fixture)], crate, expected_exit=1))
        require(omitted["isometric_on_supplied_span"] is False
                and omitted["glued_gram"] == [[["2", "0"], ["1/2", "2"]], [["1/2", "-2"], ["13/4", "0"]]]
                and omitted["hilbert_schmidt_gram"] == [[["1", "0"], ["1/2", "1"]], [["1/2", "-1"], ["9/4", "0"]]]
                and omitted["difference"] == [[["1", "0"], ["0", "1"]], [["0", "-1"], ["1", "0"]]],
                "The omitted-direction fixture disagrees with the hand calculation")
        control = json.loads(fixture.read_bytes())
        for filling in control["fillings"]:
            filling["state"][-1] = "0"
        control_file = temp / "control.json"
        control_file.write_text(json.dumps(control), encoding="utf-8")
        matched = json.loads(run([*experiment, str(control_file)], crate))
        require(matched["isometric_on_supplied_span"] is True
                and matched["glued_gram"] == matched["hilbert_schmidt_gram"] == omitted["hilbert_schmidt_gram"]
                and matched["difference"] == [[["0", "0"]] * 2] * 2, "Isometric control failed")

    tested = run(["cargo", "test", *selection, "--all-targets", "--", "--format", "pretty"], crate)
    suites = re.findall(r"test result: ok\. (\d+) passed; 0 failed; (\d+) ignored;", tested)
    tests = re.findall(r"^test (\S+) \.\.\. ok$", tested, re.M)
    require(bool(suites) and sum(int(n) for n, _ in suites) == len(tests)
            and all(int(ignored) == 0 for _, ignored in suites)
            and "tests::conjugation_changes_an_overlap_even_when_both_norms_agree" in tests,
            "Incomplete or skipped null-cone Rust tests")
    return {"edition": "arXiv:2611.34924v1", "transcription_sha256": source["sha256"],
            "source_equations": [row["equation"] for row in source["passages"]],
            "native_rows": len(rows), "python_comparison": compared, "rust_tests": tests,
            "omitted_direction": omitted, "isometric_control": matched}


def main() -> None:
    require(sys.version_info >= (3, 12), "Use Python 3.12 or newer")
    progress("Checking source fingerprints, manuscript statements and local links")
    edition = read_edition()
    progress("Building Monograph with Lean 4.33.0 and auditing cited declarations")
    lean = check_lean(edition)
    progress("Replaying the embedded program and the selected package tests")
    embedded = check_embedded(edition)
    cases = check_cases(edition.python_tests)
    progress("Running the locked Rust producer and independent Python domain checks")
    rust = check_rust()
    progress("Comparing 41 null-cone rows with Python, testing boundary gluing and running the native tests")
    null_cone = check_null_cone()
    dependencies = {p: version(p) for p in ("pytest", "numpy", "scipy", "sympy")}
    print(json.dumps({"fingerprints": edition.fingerprints, "python_replay": embedded,
                      "python_packages": dependencies, "python_tests": cases, "lean": lean, "rust": rust,
                      "null_cone": null_cone},
                     indent=2))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, ImportError) as error:
        sys.exit(f"Standalone verification failed: {error}")
