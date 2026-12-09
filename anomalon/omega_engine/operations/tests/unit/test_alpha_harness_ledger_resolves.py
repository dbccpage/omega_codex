"""The alpha harness claim ledger resolves its Rust citations against the crate.

The Rust engine moved from the harness's ``engine/`` directory to
``omega_engine/crates_rs/alpha_engine``. ``verify.check_ledger`` resolves every
backticked name in ``paper_claim_ledger.md`` by presence in the harness source
blob, so the blob must scan the crate, or AE-INDEP-RUST stays unresolved.

The check runs in a child interpreter: ``verify.py`` puts the harness root on
``sys.path``, and its ``code/`` package would shadow the stdlib ``code`` module
inside the pytest process.
"""

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HARNESS = (
    ROOT
    / "anomalon/omega_engine/ppo"
    / "architecture_review"
    / "099_project_anomalon"
    / "000_the_alpha_engine_replayable_harness"
)

_SCRIPT = """
import importlib.util
import json
import sys

spec = importlib.util.spec_from_file_location("alpha_harness_verify", sys.argv[1])
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
print(json.dumps(module.check_ledger(), sort_keys=True))
"""


def _check_ledger() -> dict[str, object]:
    result = subprocess.run(
        [sys.executable, "-I", "-B", "-c", _SCRIPT, str(HARNESS / "verify.py")],
        cwd=HARNESS,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout.strip().splitlines()[-1])


def test_ae_indep_rust_citation_resolves_against_crate() -> None:
    ledger = _check_ledger()
    assert ledger["checked"] is True
    assert ledger["unresolved"] == []
    assert ledger["ok"] is True


def test_crate_still_defines_the_cited_rust_test() -> None:
    crosscheck = ROOT / "omega_engine" / "crates_rs" / "alpha_engine" / "tests" / "crosscheck.rs"
    moved = ROOT / "omega_engine" / "crates_rs" / "tests" / "alpha_engine" / "crosscheck.rs"
    source = next(path for path in (crosscheck, moved) if path.exists()).read_text(encoding="utf-8")
    assert "fn rust_receipt_matches_python_byte_for_byte" in source
