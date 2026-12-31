"""P2-E20 through P2-E23. AuthorityEffect: None.

No PORT row is added. The seam does not mark a registry test passing.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[1] / "analyze_routine" / "phase2" / "records"
ROOT = Path(__file__).resolve().parents[4]
PHASE = ROOT / "experiments" / "anomalon" / "omega_engine_moscow" / "analyze_routine" / "PHASE2.md"
LEDGER = (
    ROOT
    / "experiments"
    / "anomalon"
    / "omega_engine_moscow"
    / "analyze_routine"
    / "WOLAND_RETINUE_DONE.md"
)
ASSIGNED = {
    "omega_engine": "P2-E17",
    "wdp": "P2-E18",
    "protocol": "P2-E19",
    "runtime": "P2-E19",
    "governance": "P2-E20",
    "three_role_gate": "P2-E20",
    "auth_incompleteness": "P2-E20",
    "po": "P2-E20",
    "core": "P2-E21",
}
WOLAND_NAMED = "code/rust/core/contracts/enforcement_governance_woland.rs"
# The census is historical evidence, not a manifest of every future HEAD.
SOURCE_COMMIT = "186d52096e3dfb5383019b4554cdafd9840278f9"


def _paths(prefix: str) -> list[str]:
    raw = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", "-z", SOURCE_COMMIT, "--", prefix],
        cwd=ROOT,
    )
    return sorted(part.decode("utf-8") for part in raw.split(b"\0") if part)


def _epic(path: str) -> str:
    rest = path[len("code/rust/") :]
    top = "_rootfiles" if "/" not in rest else rest.split("/", 1)[0]
    return ASSIGNED.get(top, "P2-E22")


def _rows(name: str) -> list[dict]:
    text = (RECORDS / name).read_text(encoding="utf-8")
    assert "\r" not in text
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def _blob_sha256(paths: list[str]) -> dict[str, tuple[int, str]]:
    """Read immutable Git objects; never hash checkout-normalized file bytes."""
    assert len(paths) == len(set(paths)), "duplicate batch paths"
    # Spool requests before starting git; no writer thread or unbounded stdout
    # buffering, and clean up the process even on an invalid/truncated response.
    with tempfile.TemporaryFile() as requests:
        for path in paths:
            assert "\n" not in path and "\r" not in path, path
            requests.write(f"{SOURCE_COMMIT}:{path}\n".encode("utf-8"))
        requests.seek(0)
        proc = subprocess.Popen(
            ["git", "cat-file", "--batch"],
            cwd=ROOT,
            stdin=requests,
            stdout=subprocess.PIPE,
        )
        assert proc.stdout is not None
        try:
            found: dict[str, tuple[int, str]] = {}
            for path in paths:
                header = proc.stdout.readline()
                parts = header.split()
                assert len(parts) == 3 and parts[1] == b"blob", (path, header)
                size = int(parts[2])
                data = proc.stdout.read(size)
                assert len(data) == size, (path, size, len(data))
                assert proc.stdout.read(1) == b"\n", path
                found[path] = (size, hashlib.sha256(data).hexdigest())
            assert proc.stdout.read(1) == b"", "unexpected extra batch output"
            assert proc.wait() == 0
            return found
        finally:
            proc.stdout.close()
            if proc.poll() is None:
                proc.kill()
            proc.wait()


def _load(name: str) -> dict:
    text = (RECORDS / name).read_text(encoding="utf-8")
    assert "\r" not in text
    return json.loads(text)


def test_p2_e20_authority_stays_none_and_rows_are_out() -> None:
    """The forty authority-adjacent files stay OUT. Nothing is ported."""
    rust = _paths("code/rust")
    expected = [path for path in rust if _epic(path) == "P2-E20"]
    rows = _rows("p2_e20.jsonl")
    assert [row["path"] for row in rows] == expected
    assert len(rows) == 40
    assert {row["disposition"] for row in rows} == {"OUT"}
    blobs = _blob_sha256(expected)
    for row in rows:
        size, digest = blobs[row["path"]]
        assert row["byte_size"] == size
        assert row["sha256"] == digest
        assert row["negative_control"].endswith("AuthorityEffect stays None.")
    source = {
        path: subprocess.check_output(["git", "show", f"HEAD:{path}"], cwd=ROOT).decode("utf-8")
        for path in (
            "code/rust/auth_incompleteness/lib.rs",
            "code/rust/auth_incompleteness/carrier_candidates.rs",
            "code/rust/auth_incompleteness/replay_packet.rs",
            "code/rust/governance/lib.rs",
            "code/rust/governance/policy.rs",
            "code/rust/po/mod.rs",
            "code/rust/three_role_gate/lib.rs",
        )
    }
    assert "AuthorityEffect: None." in source["code/rust/auth_incompleteness/lib.rs"]
    assert 'if top["authority_effect"] != "None"' in source["code/rust/auth_incompleteness/carrier_candidates.rs"]
    assert '("authority_effect", "None", "manifest must declare AuthorityEffect None")' in source[
        "code/rust/auth_incompleteness/replay_packet.rs"
    ]
    assert "AuthorityEffect: None." in source["code/rust/governance/lib.rs"]
    assert 'push_str("  \\"AuthorityEffect\\": \\"None\\"' in source["code/rust/governance/policy.rs"]
    assert "AuthorityEffect: None." in source["code/rust/po/mod.rs"]
    assert 'pub const AUTHORITY_EFFECT: &str = "None";' in source["code/rust/three_role_gate/lib.rs"]
    assert "if authority_effect != AUTHORITY_EFFECT" in source["code/rust/three_role_gate/lib.rs"]
    callers = subprocess.run(
        [
            "git",
            "grep",
            "-l",
            "-e",
            "tfqm_three_role_gate",
            "-e",
            "tfqm_auth_incompleteness",
            "HEAD",
            "--",
            "src/omega_engine/woland",
            "src/rust/omega_engine/woland_v013",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert callers.returncode == 1
    assert callers.stdout.strip() == ""


def test_p2_e21_names_the_woland_file_and_leaves_the_rest_out() -> None:
    """One core file is Woland-named. enforce() refuses. No caller ports it."""
    rust = _paths("code/rust")
    expected = [path for path in rust if _epic(path) == "P2-E21"]
    named = [path for path in expected if "woland" in path.rsplit("/", 1)[-1].lower()]
    assert named == [WOLAND_NAMED]
    rows = _rows("p2_e21.jsonl")
    assert [row["path"] for row in rows] == expected
    assert len(rows) == 1035
    assert {row["disposition"] for row in rows} == {"OUT"}
    named_row = next(row for row in rows if row["path"] == WOLAND_NAMED)
    assert "AuthorityViolation" in named_row["why"]
    assert "stays OUT" in named_row["why"]
    blobs = _blob_sha256(expected)
    for row in rows:
        size, digest = blobs[row["path"]]
        assert row["byte_size"] == size
        assert row["sha256"] == digest
    text = subprocess.check_output(["git", "show", f"HEAD:{WOLAND_NAMED}"], cwd=ROOT).decode("utf-8")
    assert "pub fn enforce(&self) -> GovernanceResult<()> {" in text
    assert """pub fn enforce(&self) -> GovernanceResult<()> {
        Err(GovernanceError::AuthorityViolation(
            "Woland diagnoses but cannot enforce. Refer to Blackrod.".into(),
        ))
    }""" in text
    assert "// AuthorityEffect: None" in text
    includes = subprocess.check_output(
        [
            "git",
            "grep",
            "-n",
            "enforcement_governance_woland",
            "HEAD",
            "--",
            "*.rs",
            "*.toml",
        ],
        cwd=ROOT,
        text=True,
    )
    hits = []
    for line in includes.splitlines():
        if line.startswith("HEAD:"):
            hits.append(line[len("HEAD:") :].split(":", 1)[0])
    assert "code/rust/core/contracts/enforcement_governance.rs" in hits
    assert "src/omega_engine/contracts/src/enforcement_governance.rs" in hits
    assert not any(path.startswith("src/omega_engine/woland/") for path in hits)
    assert not any(path.startswith("src/rust/omega_engine/woland_v013/") for path in hits)


def test_p2_e22_caller_search_defaults_out() -> None:
    """Remaining code/rust files stay OUT. A port comment is not a caller."""
    rust = _paths("code/rust")
    expected = [path for path in rust if _epic(path) == "P2-E22"]
    rows = _rows("p2_e22.jsonl")
    assert [row["path"] for row in rows] == expected
    assert len(rows) == 4703
    assert {row["disposition"] for row in rows} == {"OUT"}
    assert all(row["why"].startswith("Remaining code/rust file.") for row in rows)
    blobs = _blob_sha256(expected)
    for row in rows:
        size, digest = blobs[row["path"]]
        assert (row["byte_size"], row["sha256"]) == (size, digest)
    tops = {path.split("/")[2] if path.count("/") >= 3 else "_rootfiles" for path in expected}
    assert "historical" not in tops
    assert "_rootfiles" in tops
    for name in (
        "math",
        "checks",
        "sciences",
        "cognitive_warfare",
        "autop",
        "atpu",
        "solvers",
        "lggr",
        "functional",
        "presentation",
        "tools",
        "code_manipulation",
        "divergence",
        "variety_fisher",
        "variety_graph",
        "genesis_tm",
        "spine",
        "tests",
        "_licenses",
    ):
        assert name in tops, name
    comment = subprocess.check_output(
        ["git", "show", "HEAD:src/omega_engine/woland/claim_terms.rs"],
        cwd=ROOT,
        text=True,
    )
    assert "//! `code/rust/checks/checks_g03/src/claim_terms.rs`" in comment
    stale = "code/rust/checks/checks_g03/src/claim_terms.rs"
    live = "code/rust/checks/checks_g03/claim_terms.rs"
    assert all(row["path"] != stale for row in rows)
    assert next(row for row in rows if row["path"] == live)["disposition"] == "OUT"


def test_p2_e23_seam_lists_three_sets_and_does_not_mark_passing() -> None:
    """The seam names covered, admitted-but-untested, and ported files."""
    seam = _load("p2_e23_seam.json")
    assert seam["source_commit"] == SOURCE_COMMIT
    assert seam["coverage_semantics"] == "historical inventory and reported probe associations only"
    assert seam["authority_effect"] == "None"
    assert seam["w_run_certificate"] is False
    assert seam["marks_tests_passing"] is False
    assert seam["republication_gate"] == "not a PASS"
    assert seam["historical_directory"] == "absent"
    assert not _paths("code/rust/historical")
    assert seam["reviewed_out"] == {"P2-E20": 40, "P2-E21": 1035, "P2-E22": 4703}
    assert seam["covered_by_woland_v013"] == _paths("src/rust/omega_engine/woland_v013")
    probe = seam["covered_by_passing_family_probe"]
    assert len(probe) == 1
    assert probe[0]["id"] == "T-W-017-001"
    assert "does not mark it passing" in probe[0]["ledger_status"]
    admitted = []
    probed = []
    for name in ("p2_e01.jsonl", "p2_e02.jsonl", "p2_e04.jsonl"):
        for row in _rows(name):
            if row["disposition"] != "ADMIT":
                continue
            if "W-017" in f"{row.get('test', '')} {row.get('why', '')}":
                probed.append(row["path"])
            else:
                admitted.append(row["path"])
    assert len(probed) == len(set(probed))
    assert len(admitted) == len(set(admitted))
    assert not set(probed).intersection(admitted)
    assert probe[0]["paths"] == sorted(probed)
    assert seam["admitted_but_untested"] == sorted(admitted)
    assert len(seam["admitted_but_untested"]) == 762
    ported = []
    for name in ("p2_e07.jsonl", "p2_e08.jsonl"):
        for row in _rows(name):
            if row["disposition"] == "PORT":
                ported.append(row)
    assert [item["path"] for item in seam["ported"]] == sorted(row["path"] for row in ported)
    by_path = {row["path"]: row["sha256"] for row in ported}
    assert len(by_path) == len(ported) == 4
    assert not set(by_path).intersection(admitted + probed)
    for item in seam["ported"]:
        assert item["sha256"] == by_path[item["path"]]
        for live in item["live_byte_match"]:
            size_digest = _blob_sha256([live])[live]
            assert size_digest[1] == item["sha256"]
    empty = next(item for item in seam["ported"] if item["path"].endswith("causal_witness.py"))
    assert empty["live_byte_match"] == []
    bureau = next(item for item in seam["ported"] if item["path"].endswith("/elenchus.py"))
    assert bureau["live_byte_match"] == ["omega_engine_pciv/domain/socratic_elenchus.py"]
    phase = PHASE.read_text(encoding="utf-8")
    ledger = LEDGER.read_text(encoding="utf-8")
    assert "There is no P2-E24" in phase
    assert "This note is not a PASS." in ledger
    assert "T-W-017-001" in ledger
    assert "| W-030 |" not in ledger
    assert "w_run_certificate` stays false" in ledger
