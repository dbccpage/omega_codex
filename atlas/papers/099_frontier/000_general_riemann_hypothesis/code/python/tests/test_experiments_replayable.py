"""A receipt you cannot replay is a story about a number.

AuthorityEffect: None.

On 2026-09-05 the RH estate's `src/exact_F.py` was tracked as `src/exact_f.py`,
almost certainly case-folded by one of the cross-repo moves through a
case-insensitive filesystem (the file has carried the lowercase name since
`5e57fc20`, "Move anomalonpy research estate into CODA"). Six experiment scripts
import it as `exact_F`, and Python's import is case-sensitive even where the
filesystem is not.

The transitive closure of that one character was **14 of 38 experiments**: the
whole Simpson assembly chain (c024, c025, c026), the entire origin ladder (c030
through c033), and c036-c038 -- which is to say every experiment behind the
estate's headline numerical claims. `rh_bridge_obligations.md` names the file
`exact_F.py`, so the documentation was right and the tree was wrong.

Nothing caught it, because nothing ever tried to import them.

These tests are cheap and they close that gap two ways: statically, so the case
corruption is caught on a case-insensitive filesystem where the import would
still succeed by luck; and dynamically, so any other import-time breakage
surfaces.
"""

from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path

PLAYPEN = Path(__file__).resolve().parents[1]
EXPERIMENTS = PLAYPEN / "experiments"
SRC = PLAYPEN / "src"


def _experiment_scripts() -> list[Path]:
    return sorted(EXPERIMENTS.glob("exp_*.py"))


def test_there_are_experiments_to_check() -> None:
    """Guard against the two tests below passing vacuously on an empty glob."""
    assert len(_experiment_scripts()) >= 30


def test_every_src_import_resolves_with_exact_case() -> None:
    """Static check: `import exact_F` requires a file named exactly exact_F.py.

    Windows resolves `src/exact_f.py` for a stat of `src/exact_F.py`, so a
    filesystem existence check would pass while the import fails. Compare against
    the directory listing instead, which reports real names.
    """
    real_names = {p.name for p in SRC.glob("*.py")}
    src_modules = {p.stem for p in SRC.glob("*.py")}
    problems: list[str] = []

    for script in _experiment_scripts() + sorted(SRC.glob("*.py")):
        tree = ast.parse(script.read_text(encoding="utf-8"), filename=str(script))
        for node in ast.walk(tree):
            names: list[str] = []
            if isinstance(node, ast.Import):
                names = [a.name.split(".")[0] for a in node.names]
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                names = [node.module.split(".")[0]]
            for name in names:
                # only adjudicate names that plainly belong to src/, case-insensitively
                if name.lower() not in {m.lower() for m in src_modules}:
                    continue
                if f"{name}.py" not in real_names:
                    problems.append(
                        f"{script.name}: imports {name!r} but src/ holds "
                        f"{sorted(n for n in real_names if n.lower() == name.lower() + '.py')}"
                    )

    assert not problems, "case-mismatched src imports:\n  " + "\n  ".join(sorted(set(problems)))


def test_every_experiment_script_is_importable() -> None:
    """Dynamic check: import all 38 in one subprocess.

    A subprocess keeps the experiments' module-level `sys.path` mutations out of
    the test session. Import only -- each script guards its work behind
    `if __name__ == "__main__"`, so nothing is executed and no receipt is written.
    """
    program = (
        "import importlib.util, sys, pathlib\n"
        "root = pathlib.Path(sys.argv[1])\n"
        "sys.path.insert(0, str(root / 'src'))\n"
        "sys.path.insert(0, str(root / 'experiments'))\n"
        "bad = []\n"
        "for p in sorted((root / 'experiments').glob('exp_*.py')):\n"
        "    try:\n"
        "        spec = importlib.util.spec_from_file_location(p.stem, p)\n"
        "        mod = importlib.util.module_from_spec(spec)\n"
        "        sys.modules[p.stem] = mod\n"
        "        spec.loader.exec_module(mod)\n"
        "    except Exception as exc:\n"
        "        bad.append(f'{p.name}: {type(exc).__name__}: {exc}')\n"
        "print(chr(10).join(bad))\n"
        "sys.exit(1 if bad else 0)\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", program, str(PLAYPEN)],
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert proc.returncode == 0, (
        "experiment scripts that cannot be imported:\n" + proc.stdout + proc.stderr
    )
