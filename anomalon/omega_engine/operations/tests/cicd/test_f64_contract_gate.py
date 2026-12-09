"""Tests for the float contract gate (no new floating point in tracked Rust).

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import f64_contract_gate as gate
from anomalon.omega_engine.operations.use_cases.cicd import pr_fast_gate


def _repo_root() -> Path:
    here = Path(__file__).resolve()
    for candidate in (here, *here.parents):
        if (candidate / ".git").exists() and (candidate / ".agents").is_dir():
            return candidate
    raise RuntimeError(f"no repository root with .git and .agents above {here}")


REPO_ROOT = _repo_root()


# --------------------------------------------------------------------------- counting


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("let x = 0.5;", {"float_literal": [1]}),
        ("let x = 1e-9;", {"float_literal": [1]}),
        ("let x = 2.;", {"float_literal": [1]}),
        ("let x = 3f64;", {"float_literal": [1]}),
        ("let x = 1_000.25_f64;", {"float_literal": [1]}),
        ("let x: f64 = y as f64;", {"f64": [1, 1]}),
        ("fn g(x: &f32) {}", {"f32": [1]}),
        ("let v = f64::EPSILON;", {"f64": [1]}),
    ],
)
def test_counts_float_uses(source: str, expected: dict[str, list[int]]) -> None:
    assert gate.count_floats(source) == expected


@pytest.mark.parametrize(
    "source",
    [
        "// 1.5 f64 in a line comment",
        "/* outer /* 3.0 */ f64 still comment */",
        'let s = "f64 2.0";',
        'let r = r#"f64 "quoted" 1.5"#;',
        "let b = b\"0.5\";",
        "fn f<'a>(x: &'a u8) -> u8 { 'b' as u8 }",
        "let q = '\\''; let n = '\"'; let t = t.0.1;",
        "for i in 0..10 { let m = 1.max(2); let h = 0x1e5; }",
        "let e = data.len(); let k = x.0;",
    ],
)
def test_ignores_non_floats(source: str) -> None:
    assert gate.count_floats(source) == {}


def test_reports_line_numbers() -> None:
    source = "let a = 1;\n// 2.0\nlet b: f64 = 0.25;\n"
    assert gate.count_floats(source) == {"f64": [3], "float_literal": [3]}


def test_string_does_not_hide_following_code() -> None:
    source = 'let s = "a\\"b"; let x = 1.5;'
    assert gate.count_floats(source) == {"float_literal": [1]}


# --------------------------------------------------------------------------- the tree


def test_tree_matches_the_contract() -> None:
    findings, _usage, _moves = gate.run_checks(REPO_ROOT, None, approve_sealed=False)
    assert [f.line() for f in findings] == []


def test_ceiling_is_pinned() -> None:
    # Raising a ceiling means editing the gate and this test; both are Jeremy's (CODEOWNERS).
    assert dict(gate.LEGACY_DEBT_CEILING) == {"f64": 4607, "f32": 2, "float_literal": 9030}


def test_contract_debt_is_within_the_ceiling() -> None:
    totals = gate._debt_totals(gate.load_contract(REPO_ROOT))
    assert all(totals[k] <= gate.LEGACY_DEBT_CEILING[k] for k in gate.KINDS)


def test_known_exact_files_carry_no_debt() -> None:
    debt = gate.load_contract(REPO_ROOT)["legacy_debt"]
    for rel in (
        "omega_engine/crates_rs/omega_replay/src/replay_harness.rs",
        "omega_engine/crates_rs/omega_wdp/src/phi1_d_sel.rs",
    ):
        assert rel not in debt


# --------------------------------------------------------------------------- a scratch repo


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)


def _contract(sealed: dict | None = None, debt: dict | None = None) -> dict:
    return {
        "schema": gate.SCHEMA,
        "authority_effect": "None",
        "sealed": sealed or {},
        "legacy_debt": debt or {},
    }


def _write(root: Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "t@example.invalid")
    _git(tmp_path, "config", "user.name", "t")
    _write(tmp_path, "src/a.rs", "fn a() -> f64 { 0.5 }\n")
    _write(tmp_path, gate.CONTRACT_REL, json.dumps(
        _contract(debt={"src/a.rs": {"f64": 1, "float_literal": 1}})))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "base")
    return tmp_path


def _codes(root: Path, base: str | None = None, approve: bool = False) -> list[str]:
    findings, _usage, _moves = gate.run_checks(root, base, approve_sealed=approve)
    return [f.code for f in findings]


def test_scratch_repo_is_clean(repo: Path) -> None:
    assert _codes(repo, "main") == []


def test_new_float_in_a_new_file_fails(repo: Path) -> None:
    _write(repo, "src/b.rs", "fn b(x: u8) -> f64 { x as f64 }\n")
    _git(repo, "add", "src/b.rs")
    assert _codes(repo, "main") == ["NEW_FLOAT"]


def test_new_float_in_a_debt_file_fails(repo: Path) -> None:
    _write(repo, "src/a.rs", "fn a() -> f64 { 0.5 + 1.5 }\n")
    assert _codes(repo, "main") == ["NEW_FLOAT"]


def test_removed_float_leaves_stale_debt_until_shrunk(repo: Path) -> None:
    _write(repo, "src/a.rs", "fn a(x: f64) -> u8 { 0 }\n")
    assert _codes(repo, "main") == ["STALE_DEBT"]
    assert gate.main(["--repo-root", str(repo), "--base", "main", "--shrink"]) == 0
    assert gate.load_contract(repo)["legacy_debt"] == {"src/a.rs": {"f64": 1}}


def test_shrink_never_raises(repo: Path) -> None:
    _write(repo, "src/a.rs", "fn a() -> f64 { 0.5 + 1.5 + 2.5 }\n")
    contract = gate.load_contract(repo)
    usage = gate.scan(repo, ["src/a.rs"])
    assert gate.shrunk_contract(contract, usage)["legacy_debt"] == {
        "src/a.rs": {"f64": 1, "float_literal": 1}
    }


def test_shrink_drops_deleted_files(repo: Path) -> None:
    _git(repo, "rm", "-q", "src/a.rs")
    assert _codes(repo) == ["STALE_DEBT", "STALE_DEBT"]
    contract = gate.load_contract(repo)
    assert gate.shrunk_contract(contract, {})["legacy_debt"] == {}


def test_recording_float_use_the_base_file_already_had_is_not_widening(repo: Path) -> None:
    _write(repo, "src/b.rs", "fn b() -> f64 { 0.5 }\n")
    _git(repo, "add", "src/b.rs")
    _git(repo, "commit", "-q", "-m", "preexisting float")
    assert "NEW_FLOAT" in _codes(repo, "main")
    path = repo / gate.CONTRACT_REL
    contract = json.loads(path.read_text(encoding="utf-8"))
    contract["legacy_debt"]["src/b.rs"] = {"f64": 1, "float_literal": 1}
    path.write_text(json.dumps(contract), encoding="utf-8")
    assert _codes(repo, "main") == []
    contract["legacy_debt"]["src/b.rs"] = {"f64": 2, "float_literal": 1}
    path.write_text(json.dumps(contract), encoding="utf-8")
    assert _codes(repo, "main") == ["STALE_DEBT", "DEBT_WIDENED"]


def test_raising_legacy_debt_is_widening(repo: Path) -> None:
    _write(repo, "src/a.rs", "fn a() -> f64 { 0.5 + 1.5 }\n")
    _write(repo, gate.CONTRACT_REL, json.dumps(
        _contract(debt={"src/a.rs": {"f64": 1, "float_literal": 2}})))
    assert _codes(repo, "main") == ["DEBT_WIDENED"]
    assert _codes(repo, "main", approve=True) == ["DEBT_WIDENED"]


def test_sealed_widening_needs_jeremys_flag(repo: Path) -> None:
    _write(repo, "src/s.rs", "fn s() -> f64 { 0.25 }\n")
    _git(repo, "add", "src/s.rs")
    sealed = {"src/s.rs": {
        "class": "SEARCH_OR_SOLVER", "reason": "proposal only", "approved_by": gate.APPROVER,
        "approved_on": "2026-10-16", "kinds": {"f64": 1, "float_literal": 1},
    }}
    _write(repo, gate.CONTRACT_REL, json.dumps(
        _contract(sealed=sealed, debt={"src/a.rs": {"f64": 1, "float_literal": 1}})))
    assert _codes(repo, "main") == ["SEALED_WIDENED"]
    assert _codes(repo, "main", approve=True) == []


@pytest.mark.parametrize(
    ("change", "expected"),
    [
        ({"class": None}, "missing class"),
        ({"class": "AUTHORITY"}, "is not one of"),
        ({"approved_by": "someone"}, "approved_by must be"),
    ],
)
def test_sealed_entries_must_be_complete(repo: Path, change: dict, expected: str) -> None:
    entry = {
        "class": "DIAGNOSTIC_ONLY", "reason": "display", "approved_by": gate.APPROVER,
        "approved_on": "2026-10-16", "kinds": {"f64": 1},
    }
    entry.update(change)
    contract = _contract(sealed={"src/a.rs": entry})
    findings = gate.check_sealed_shape(contract)
    assert [f.code for f in findings] == ["SEALED_MALFORMED"]
    assert expected in findings[0].detail


_BODY = "".join(f"fn helper_{i}(x: u8) -> u8 {{ x + {i} }}\n" for i in range(8))


def _moved_repo(repo: Path, new_text: str) -> None:
    _write(repo, "src/a.rs", _BODY + "fn a() -> f64 { 0.5 }\n")
    _git(repo, "add", "src/a.rs")
    _git(repo, "commit", "-q", "-m", "body")
    (repo / "src/moved").mkdir()
    _git(repo, "mv", "src/a.rs", "src/moved/a.rs")
    _write(repo, "src/moved/a.rs", new_text)
    _git(repo, "add", "src/moved/a.rs")


def _moves(root: Path, base: str | None = None) -> dict[str, str]:
    return gate.run_checks(root, base, approve_sealed=False)[2]


def test_moved_file_takes_its_debt(repo: Path) -> None:
    _moved_repo(repo, "use crate::x;\n" + _BODY + "fn a() -> f64 { 0.5 }\n")
    assert _codes(repo, "main") == []
    assert _moves(repo, "main") == {"src/moved/a.rs": "src/a.rs"}


def test_move_after_commit_still_follows(repo: Path) -> None:
    _moved_repo(repo, _BODY + "fn a() -> f64 { 0.5 }\n")
    _git(repo, "commit", "-q", "-m", "move")
    assert _codes(repo) == []
    assert _moves(repo) == {"src/moved/a.rs": "src/a.rs"}


def test_moved_file_that_lost_floats_follows_then_shrinks(repo: Path) -> None:
    _moved_repo(repo, _BODY + "fn a() -> f64 { 0 }\n")
    assert _codes(repo, "main") == ["STALE_DEBT"]
    assert gate.main(["--repo-root", str(repo), "--base", "main", "--shrink"]) == 0
    assert gate.load_contract(repo)["legacy_debt"] == {"src/moved/a.rs": {"f64": 1}}


def test_moved_file_with_more_floats_is_new_float(repo: Path) -> None:
    _moved_repo(repo, _BODY + "fn a() -> f64 { 0.5 + 1.5 }\n")
    assert sorted(_codes(repo, "main")) == ["NEW_FLOAT", "NEW_FLOAT", "STALE_DEBT", "STALE_DEBT"]
    assert _moves(repo, "main") == {}


def test_unrelated_file_does_not_inherit_deleted_debt(repo: Path) -> None:
    _moved_repo(repo, "fn other() -> f64 { 0.25 }\n")
    assert sorted(_codes(repo, "main")) == ["NEW_FLOAT", "NEW_FLOAT", "STALE_DEBT", "STALE_DEBT"]
    assert _moves(repo, "main") == {}


def test_gone_debt_moves_to_one_file_only(repo: Path) -> None:
    text = _BODY + "fn a() -> f64 { 0.5 }\n"
    _moved_repo(repo, text)
    _write(repo, "src/copy/a.rs", text)
    _git(repo, "add", "src/copy/a.rs")
    assert _moves(repo, "main") == {"src/copy/a.rs": "src/a.rs"}
    assert sorted(_codes(repo, "main")) == ["NEW_FLOAT", "NEW_FLOAT"]


def test_shrink_rekeys_a_move_and_base_sees_no_widening(repo: Path) -> None:
    _moved_repo(repo, _BODY + "fn a() -> f64 { 0.5 }\n")
    assert gate.main(["--repo-root", str(repo), "--shrink"]) == 0
    assert gate.load_contract(repo)["legacy_debt"] == {
        "src/moved/a.rs": {"f64": 1, "float_literal": 1}
    }
    assert _codes(repo, "main") == []
    assert _moves(repo, "main") == {}


def test_rekeyed_debt_without_a_move_is_widening(repo: Path) -> None:
    _write(repo, "src/b.rs", "fn b() -> f64 { 0.5 }\n")
    _git(repo, "add", "src/b.rs")
    _write(repo, gate.CONTRACT_REL, json.dumps(_contract(debt={
        "src/a.rs": {"f64": 1, "float_literal": 1}, "src/b.rs": {"f64": 1, "float_literal": 1},
    })))
    assert _codes(repo, "main") == ["DEBT_WIDENED"]


@pytest.mark.parametrize(
    ("old", "new", "expected"),
    [
        ("a\nb\nc\nd\n", "  a\nb\n\nc\nd  \n", True),
        ("a\nb\nc\nd\n", "w\nx\ny\nz\n", False),
        ("", "a\n", False),
    ],
)
def test_same_file_compares_stripped_lines(old: str, new: str, expected: bool) -> None:
    assert gate.same_file(old, new) is expected


def test_no_history_means_no_move(tmp_path: Path) -> None:
    _git(tmp_path, "init", "-q")
    assert gate.last_committed_text(tmp_path, "src/a.rs") is None


def test_ceiling_is_enforced() -> None:
    over = {k: v + 1 for k, v in gate.LEGACY_DEBT_CEILING.items()}
    findings = gate.check_ceiling(_contract(debt={"x.rs": over}))
    assert [f.code for f in findings] == ["CEILING_EXCEEDED"] * 3


@pytest.mark.parametrize(
    "payload",
    [
        "not json",
        json.dumps({"schema": "other", "sealed": {}, "legacy_debt": {}}),
        json.dumps({"schema": gate.SCHEMA, "sealed": {}}),
        json.dumps(_contract(debt={"x.rs": {"f64": 0}})),
        json.dumps(_contract(debt={"x.rs": {"f64": True}})),
        json.dumps(_contract(debt={"x.rs": {"double": 1}})),
    ],
)
def test_malformed_contract_is_refused(payload: str) -> None:
    with pytest.raises(gate.ContractError):
        gate.load_contract_text(payload, "test")


def test_missing_contract_exits_2(tmp_path: Path) -> None:
    _git(tmp_path, "init", "-q")
    assert gate.main(["--repo-root", str(tmp_path)]) == 2


def test_fast_gate_runs_the_float_contract(repo: Path) -> None:
    assert pr_fast_gate.check_f64_contract(repo, "main").status == "PASS"
    _write(repo, "src/b.rs", "fn b() -> f32 { 1.0 }\n")
    _git(repo, "add", "src/b.rs")
    result = pr_fast_gate.check_f64_contract(repo, "main")
    assert result.status == "FAIL"
    assert any("NEW_FLOAT src/b.rs" in line for line in result.details)
