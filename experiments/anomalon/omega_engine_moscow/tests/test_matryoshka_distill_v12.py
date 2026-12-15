import argparse
import copy
import hashlib
import importlib.util
import inspect
import json
import re
import sys
from pathlib import Path

import pytest

TEST_FILE = Path(__file__).resolve()
TEST_DIR = TEST_FILE.parent
MOSCOW_ROOT = TEST_DIR.parent
MODULE_PATH = MOSCOW_ROOT / "analyze_routine" / "matryoshka_distill.py"
REPO_ROOT = TEST_DIR.parents[3]
if not MODULE_PATH.is_file():
    for _parent in TEST_FILE.parents:
        _cand = _parent / "experiments" / "anomalon" / "omega_engine_moscow" / "analyze_routine" / "matryoshka_distill.py"
        if _cand.is_file():
            MODULE_PATH = _cand
            MOSCOW_ROOT = _cand.parent.parent
            REPO_ROOT = _parent
            break

_spec = importlib.util.spec_from_file_location("matryoshka_distill", MODULE_PATH)
m = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = m
_spec.loader.exec_module(m)


@pytest.fixture(autouse=True)
def _block_network(monkeypatch):
    def _raise(*args, **kwargs):
        raise AssertionError("network access attempted in tests")
    monkeypatch.setattr(m.urllib.request, "urlopen", _raise)
    yield


def _resolve_wave0_source(rel: str) -> Path:
    direct = REPO_ROOT / rel
    if direct.is_file():
        return direct
    prefix = "experiments/anomalon/omega_engine_moscow/"
    if rel.startswith(prefix):
        archived = MOSCOW_ROOT / "_archive" / "wave0_v13" / rel[len(prefix):]
        if archived.is_file():
            return archived
    raise FileNotFoundError(f"Wave 0 source missing in worktree and _archive/wave0_v13: {rel}")


@pytest.fixture
def wave0_repo(tmp_path, monkeypatch):
    repo = tmp_path / "wave0_fixture_repo"
    moscow = repo / "experiments" / "anomalon" / "omega_engine_moscow"
    moscow.mkdir(parents=True, exist_ok=True)
    for rel in sorted(m.WAVE0_PATHS):
        dst = repo / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(_resolve_wave0_source(rel).read_bytes())
    cal_src = MOSCOW_ROOT / "woland" / "002_first_consolidation.md"
    if cal_src.is_file():
        cal_dst = moscow / "woland" / "002_first_consolidation.md"
        cal_dst.parent.mkdir(parents=True, exist_ok=True)
        cal_dst.write_bytes(cal_src.read_bytes())
    rows = ["name\tlocation\ttype\tstructure\trelation\tbecause"]
    for rel in sorted(m.WAVE0_PATHS):
        rows.append(f"{Path(rel).name}\tomega_engine/moscow\tOMEGA_ENGINE\tomega_engine\tdefines\tfixture")
    (moscow / "_omega_engine_files_sorted.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    monkeypatch.setattr(m, "get_git_head_and_dirty", lambda _root: ("a" * 40, set()))
    monkeypatch.setattr(m, "get_tracked_paths", lambda _root: set(m.WAVE0_PATHS))
    return repo, moscow


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _namespace(**overrides):
    try:
        structures_default = ",".join(m.WAVE_PRESETS["1"])
    except Exception:
        structures_default = ""
    base = dict(
        wave="0",
        structures=structures_default,
        relations="defines",
        extensions=".md",
        extra_roots="",
        stop_after="l4",
        no_snapshot_dirty=False,
        max_batch_tokens=24000,
        max_fold_tokens=24000,
        max_file_bytes=65536,
        max_batches=0,
        workers=1,
        models=list(m.DEFAULT_FREE_MODELS),
        final_models=list(m.HELD_OUT_FINAL_MODELS),
        use_final_paid=False,
        l2_model="",
        l3_model="",
        l4_model="",
        out_dir="",
        max_context_tokens=64000,
        lineage_map="",
        max_fold_calls=40,
    )
    base.update(overrides)
    return argparse.Namespace(**base)


def _extract_after(prompt, marker):
    idx = prompt.find(marker)
    assert idx != -1, f"marker {marker!r} not in prompt {prompt[:400]!r}"
    rest = prompt[idx + len(marker):].lstrip()
    obj, _end = json.JSONDecoder().raw_decode(rest)
    return obj


def _l1_records_from_prompt(user_prompt):
    pattern = r"===== FILE: ([^\n|]+?) \|[^\n]*?sha256=([0-9a-fA-F]+)[^\n]*?lines=(\d+)-(\d+)"
    seen = {}
    for path, sha, a, b in re.findall(pattern, user_prompt):
        path = path.strip()
        if path not in seen:
            seen[path] = (sha, int(a), int(b))
    records = []
    for path, (sha, a, b) in seen.items():
        rec_id = "rec-" + re.sub(r"[^A-Za-z0-9]+", "-", path).strip("-")
        records.append({
            "id": rec_id,
            "kind": "invariant",
            "modality": "design",
            "statement": f"Statement about {path}",
            "scope": "",
            "assumptions": [],
            "dependencies": [],
            "sources": [{"path": path, "sha256": sha, "lines": [a, b]}],
            "evidence": [],
            "counterexamples": [],
            "status": ["RECOVERED"],
            "residual": [],
            "parent_ids": [],
        })
    return seen, records


def test_segment_ranges_edge_and_real_files():
    def check(raw: bytes, max_bytes: int):
        ranges = m.segment_ranges(raw, max_bytes)
        if not raw:
            assert ranges == []
            assert b"".join(raw[s:e] for s, e in ranges) == raw
            return
        assert ranges[0][0] == 0
        assert ranges[-1][1] == len(raw)
        for (s, e), (s2, e2) in zip(ranges, ranges[1:]):
            assert e == s2
            assert s < e
        joined = b"".join(raw[s:e] for s, e in ranges)
        assert joined == raw
        assert m.sha256_bytes(joined) == m.sha256_bytes(raw)
        assert _sha(joined) == _sha(raw)
        for s, e in ranges:
            raw[s:e].decode("utf-8")
    check(b"line1\r\nline2\r\nlast-no-newline", 16)
    check(b"line1\r\nline2\r\nlast-no-newline", 17)
    check(("héllo 🌍\n" * 100).encode("utf-8"), 16)
    check(("héllo 🌍\n" * 100).encode("utf-8"), 31)
    check(b"a" * 1000, 16)
    check(b"a" * 1000, 64)
    check(b"", 16)
    check(b"single line no newline", 16)
    check("🌍🌍🌍\nsecond 🌍 line\n".encode("utf-8"), 16)
    for fname in ("001_the_omega_engine.md", "textbook.md"):
        fpath = _resolve_wave0_source(f"experiments/anomalon/omega_engine_moscow/omega_engine/moscow/{fname}")
        assert fpath.is_file(), fpath
        raw = fpath.read_bytes()
        ranges = m.segment_ranges(raw, 4096)
        joined = b"".join(raw[s:e] for s, e in ranges)
        assert joined == raw
        assert _sha(joined) == _sha(raw)
        assert m.sha256_bytes(joined) == m.sha256_bytes(raw)
        decoded = raw.decode("utf-8", errors="replace")
        assert m.count_lines(raw) == len(m.split_lines(decoded))


def test_r02_enforce_verified():
    manifest = {
        "a/b.md": {"path": "a/b.md", "sha256": "a" * 64, "total_lines": 10, "modality": "design", "lineage_id": "lin1"},
    }
    def run_case(evidence):
        obj = {"records": [{
            "id": "claim1", "kind": "invariant", "modality": "design", "statement": "s",
            "sources": [{"path": "a/b.md", "sha256": "a" * 64, "lines": [1, 1]}],
            "evidence": evidence, "status": ["VERIFIED"], "residual": [],
        }]}
        m.enforce_m03_and_normalize_records(obj, manifest, None, None)
        return obj["records"][0]
    rec = run_case(["looks good"])
    assert "VERIFIED" not in rec["status"]
    assert any("R02" in r for r in rec["residual"])
    rec = run_case([{"foo": "bar"}])
    assert "VERIFIED" not in rec["status"]
    assert any("R02" in r for r in rec["residual"])
    rec = run_case([{"receipt": "nope.txt", "sha256": "x", "lines": [1, 1], "procedure": "p", "outcome": "PASS", "source_revision": "rev1"}])
    assert "VERIFIED" not in rec["status"]
    assert any("R02" in r for r in rec["residual"])


def test_r02_positive_and_negative_receipt(tmp_path):
    src_rel = "src/source.md"
    src_content = b"hello source\nsecond line\n"
    (tmp_path / "src").mkdir(parents=True)
    (tmp_path / src_rel).write_bytes(src_content)
    src_sha = _sha(src_content)
    receipt_rel = "receipts/run.log"
    (tmp_path / "receipts").mkdir(parents=True)

    def build(receipt_content: bytes, outcome="PASS", revision="rev123"):
        (tmp_path / receipt_rel).write_bytes(receipt_content)
        receipt_sha = _sha(receipt_content)
        manifest = {
            src_rel: {"path": src_rel, "sha256": src_sha, "total_lines": 2, "modality": "design", "lineage_id": "l1"},
            receipt_rel: {"path": receipt_rel, "sha256": receipt_sha, "total_lines": 3, "modality": "receipt", "lineage_id": "l2"},
        }
        loader = m.PinnedLoader(tmp_path, tmp_path, manifest)
        obj = {"records": [{
            "id": "claim1", "kind": "invariant", "modality": "design", "statement": "s",
            "sources": [{"path": src_rel, "sha256": src_sha, "lines": [1, 1]}],
            "evidence": [{"receipt": receipt_rel, "sha256": receipt_sha, "lines": [2, 2], "procedure": "pytest", "outcome": outcome, "source_revision": revision}],
            "status": ["VERIFIED"], "residual": [],
        }]}
        m.enforce_m03_and_normalize_records(obj, manifest, None, loader)
        return obj["records"][0]

    rec = build(b"header\nPASS source.md rev123 done\nfooter\n")
    assert "VERIFIED" in rec["status"]
    assert not any("R02" in r for r in rec["residual"])
    rec = build(b"header\nFAIL source.md rev123 done\nfooter\n")
    assert "VERIFIED" not in rec["status"]
    assert any("R02" in r for r in rec["residual"])
    rec = build(b"header\nPASS source.md rev123 done\nfooter\n", outcome="FAIL")
    assert "VERIFIED" not in rec["status"]
    assert any("R02" in r for r in rec["residual"])
    rec = build(b"header\nPASS source.md rev123 done\nfooter\n", revision="")
    assert "VERIFIED" not in rec["status"]
    assert any("R02" in r for r in rec["residual"])
    rec = build(b"header\nPASS source.md rev123 done\nfooter\n", revision="rev999")
    assert "VERIFIED" not in rec["status"]


def test_r03_corroboration():
    def run_case(sources, manifest):
        obj = {"records": [{
            "id": "c1", "kind": "invariant", "modality": "design", "statement": "s",
            "sources": sources, "evidence": [], "status": ["CORROBORATED"], "residual": [],
        }]}
        m.enforce_m03_and_normalize_records(obj, manifest, None, None)
        return obj["records"][0]
    manifest_one = {
        "a/one.md": {"path": "a/one.md", "sha256": "a" * 64, "total_lines": 5, "modality": "design", "lineage_id": "lin1"},
        "a/two.md": {"path": "a/two.md", "sha256": "b" * 64, "total_lines": 5, "modality": "design", "lineage_id": ""},
    }
    rec = run_case([{"path": "a/one.md", "sha256": "a" * 64, "lines": [1, 1]}], manifest_one)
    assert "CORROBORATED" not in rec["status"]
    assert any("R03" in r for r in rec["residual"])
    rec = run_case([
        {"path": "a/one.md", "sha256": "a" * 64, "lines": [1, 1]},
        {"path": "a/two.md", "sha256": "b" * 64, "lines": [1, 1]},
    ], manifest_one)
    assert "CORROBORATED" not in rec["status"]
    assert any("R03" in r for r in rec["residual"])
    manifest_two = {
        "a/one.md": {"path": "a/one.md", "sha256": "a" * 64, "total_lines": 5, "modality": "design", "lineage_id": "lin1"},
        "a/two.md": {"path": "a/two.md", "sha256": "b" * 64, "total_lines": 5, "modality": "design", "lineage_id": "lin2"},
    }
    rec = run_case([
        {"path": "a/one.md", "sha256": "a" * 64, "lines": [1, 1]},
        {"path": "a/two.md", "sha256": "b" * 64, "lines": [1, 1]},
    ], manifest_two)
    assert "CORROBORATED" in rec["status"]


def test_r04_citation_gate_and_excerpts(tmp_path):
    manifest = {"a/one.md": {"path": "a/one.md", "sha256": "a" * 64, "total_lines": 10, "modality": "design", "lineage_id": "l1"}}
    def check_bad(sources):
        item = {"id": "x1", "status": ["RECOVERED"], "sources": sources, "residual": []}
        flagged = m.apply_citation_gate([item], manifest)
        assert "RECOVERED" not in item["status"]
        assert "UNRESOLVED" in item["status"]
        assert item.get("citation_defects")
        assert flagged
        assert any("R04" in r for r in item.get("residual", []))
    check_bad([{"path": "a/one.md", "sha256": "wrong", "lines": [1, 2]}])
    check_bad([])
    check_bad([{"path": "a/one.md", "sha256": "a" * 64, "lines": "bad"}])
    check_bad([{"path": "a/one.md", "sha256": "a" * 64, "lines": [1, 999]}])
    check_bad([{"path": "a/one.md", "sha256": "a" * 64, "lines": [True, 2]}])
    check_bad([{"path": "nope.md", "sha256": "a" * 64, "lines": [1, 1]}])
    valid = {"id": "ok1", "status": ["RECOVERED"], "sources": [{"path": "a/one.md", "sha256": "a" * 64, "lines": [1, 2]}], "residual": []}
    m.apply_citation_gate([valid], manifest)
    assert valid["status"] == ["RECOVERED"]
    assert "citation_defects" not in valid
    content = ("\n".join(f"line {i}" for i in range(1, 101)) + "\n").encode("utf-8")
    (tmp_path / "a").mkdir(parents=True, exist_ok=True)
    (tmp_path / "a" / "one.md").write_bytes(content)
    sha = _sha(content)
    manifest2 = {"a/one.md": {"path": "a/one.md", "sha256": sha, "total_lines": 100, "modality": "design", "lineage_id": "l1"}}
    loader = m.PinnedLoader(tmp_path, tmp_path, manifest2)
    records = []
    for i in range(1, 36):
        records.append({"id": f"r{i}", "sources": [{"path": "a/one.md", "sha256": sha, "lines": [i, i]}]})
    records.append({"id": "wrong1", "sources": [{"path": "a/one.md", "sha256": "0" * 64, "lines": [1, 1]}]})
    bad_refs, excerpts = m.gather_l0_descent_excerpts(tmp_path, records, manifest2, loader=loader)
    assert len(excerpts) > 30
    assert len(excerpts) == 35
    assert any("wrong1" in b or "sha_mismatch" in b for b in bad_refs)
    budget = m.estimate_tokens(json.dumps(excerpts[0], indent=1)) * 3 + 10
    group, left = m.select_excerpt_group(excerpts, budget)
    assert left == len(excerpts) - len(group)
    assert left > 0
    used = sum(m.estimate_tokens(json.dumps(ex, indent=1)) for ex in group)
    assert used <= budget


def test_r05_fold_receipts():
    incoming = [{"id": "A", "status": []}, {"id": "B", "status": []}, {"id": "C", "status": []}]
    out_obj = {"records": [
        {"id": "r1", "parent_ids": ["A"], "status": ["CONTESTED"]},
        {"id": "r2", "parent_ids": ["A", "B"], "status": []},
    ], "fold_excluded": []}
    rc = m.compute_fold_receipt("L2", "s", "f", incoming, out_obj)
    assert rc["multi_disposition_ids"] == ["A"]
    with pytest.raises(m.FoldRejected):
        m.conserve_fold(copy.deepcopy(incoming), copy.deepcopy(out_obj))
    out2 = {"records": [
        {"id": "r1", "parent_ids": ["A"], "status": []},
        {"id": "r2", "parent_ids": ["B"], "status": []},
    ], "fold_excluded": []}
    carried = m.conserve_fold(copy.deepcopy(incoming), out2)
    assert carried == ["C"]
    assert any(r.get("id") == "C" and "UNRESOLVED" in r.get("status", []) for r in out2["records"])
    out3 = {"records": [
        {"id": "r1", "parent_ids": ["A"], "status": []},
        {"id": "r2", "parent_ids": ["B", "C"], "status": []},
    ], "fold_excluded": []}
    rc3 = m.compute_fold_receipt("L2", "s", "f", incoming, out3)
    assert rc3["complete"] is True
    assert m.conserve_fold(copy.deepcopy(incoming), copy.deepcopy(out3)) == []
    out4 = {"records": [{"id": "r1", "parent_ids": ["Z"], "status": []}], "fold_excluded": []}
    with pytest.raises(m.FoldRejected):
        m.conserve_fold(copy.deepcopy(incoming), copy.deepcopy(out4))
    out5 = {"records": [
        {"id": "r1", "parent_ids": ["A"], "status": []},
        {"id": "r2", "parent_ids": ["B"], "status": []},
    ], "fold_excluded": [{"id": "C"}]}
    carried5 = m.conserve_fold(copy.deepcopy(incoming), out5)
    assert carried5 == ["C"]
    out6 = {"records": [
        {"id": "r1", "parent_ids": ["A"], "status": []},
        {"id": "r2", "parent_ids": ["B"], "status": []},
    ], "fold_excluded": [{"id": "C", "reason": "duplicate"}]}
    carried6 = m.conserve_fold(copy.deepcopy(incoming), out6)
    assert carried6 == []
    assert out6["fold_excluded"][0].get("record", {}).get("id") == "C"


def test_r06_porcelain_and_tracked():
    data = b'?? dir/a.md\0 M b.md\0R  new.md\0old.md\0'
    assert m.parse_porcelain_z(data) == {'dir/a.md', 'b.md', 'new.md'}
    tracked = m.get_tracked_paths(REPO_ROOT)
    assert "experiments/anomalon/omega_engine_moscow/analyze_routine/matryoshka_distill.py" in tracked


def test_r07_budget_and_calibration_gates(monkeypatch):
    monkeypatch.setattr(m, "CONTEXT_TOKEN_LIMIT", 200)
    def _fail_urlopen(*args, **kwargs):
        raise AssertionError("urlopen must not be called")
    monkeypatch.setattr(m.urllib.request, "urlopen", _fail_urlopen)
    with pytest.raises(m.BudgetObstruction):
        m.call_with_failover(api_key="x", models=["test/model:free"], start_idx=0, system_prompt="sys", user_prompt="x" * 5000, validator=lambda obj: None, temperature=0.0, max_tokens=8192)
    with pytest.raises(m.BudgetObstruction):
        m.check_prompt_gates("sys", "x" * 1000, 8192)
    with pytest.raises(m.CalibrationLeak):
        m.check_prompt_gates("sys", "===== FILE: woland/002_first_consolidation.md | sha256=abc =====", 10)
    with pytest.raises(m.CalibrationLeak):
        m.check_prompt_gates("sys", "contains CALIBRATION_CONCEPTS here", 10)


def test_r07_fold_and_output_budget_controls(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    bad_out = _namespace(wave="0", out_dir=str(tmp_path / "bad_out"), stop_after="l0", max_context_tokens=1000, max_output_tokens=1000)
    with pytest.raises(ValueError, match="max_output_tokens"):
        m.cmd_run(bad_out, repo_root, moscow_root, api_key="")

    bad_fold = _namespace(wave="0", out_dir=str(tmp_path / "bad_fold"), stop_after="l0", max_fold_tokens=0)
    with pytest.raises(ValueError, match="max_fold_tokens"):
        m.cmd_run(bad_fold, repo_root, moscow_root, api_key="")

    seen_l2_tokens = []

    def fake_call_openrouter(api_key=None, model=None, system_prompt=None, user_prompt=None, temperature=0.0, max_tokens=8192, **kwargs):
        if system_prompt == m.L1_SYSTEM:
            seen, records = _l1_records_from_prompt(user_prompt)
            return {"usage": {"total_tokens": 10}}, json.dumps({"batch_id": "B", "structure": "omega_engine", "records": records, "contradictions": [], "slop_exclusions": []})
        if system_prompt == m.L2_SYSTEM:
            seen_l2_tokens.append((m.estimate_tokens(user_prompt), max_tokens))
            data = _extract_after(user_prompt, "INPUT L1/SUB-FOLD DATA:")
            recs = [r for ch in data for r in ch.get("records", [])]
            ids = [r["id"] for r in recs]
            rec = {
                "id": "fold-" + hashlib.sha1("|".join(ids).encode("utf-8")).hexdigest()[:8],
                "kind": recs[0]["kind"] if recs else "definition",
                "modality": "design",
                "statement": "Consolidated statement",
                "scope": "wave0",
                "assumptions": [],
                "dependencies": [],
                "sources": [s for r in recs for s in r.get("sources", [])],
                "evidence": [],
                "counterexamples": [],
                "status": ["RECOVERED"],
                "residual": [],
                "parent_ids": ids,
            }
            return {"usage": {"total_tokens": 10}}, json.dumps({"structure": "omega_engine", "records": [rec], "fold_excluded": [], "contradictions": [], "slop_exclusions": []})
        raise AssertionError(f"Unexpected prompt in test_r07_fold_and_output_budget_controls: {system_prompt[:60]}")

    monkeypatch.setattr(m, "call_openrouter", fake_call_openrouter)
    out_dir = tmp_path / "split_l2"
    ns = _namespace(
        wave="0",
        out_dir=str(out_dir),
        stop_after="l2",
        max_context_tokens=128000,
        max_output_tokens=16384,
        max_fold_tokens=700,
        max_batch_tokens=2000,
        workers=1,
    )
    m.cmd_run(ns, repo_root, moscow_root, api_key="k")
    assert len(seen_l2_tokens) >= 2
    assert all(tok <= 700 for tok, _ in seen_l2_tokens)
    assert all(mo == 16384 for _, mo in seen_l2_tokens)


def test_l4_intra_structure_record_splitting(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    l4_calls = []

    def fake_call_openrouter(api_key=None, model=None, system_prompt=None, user_prompt=None, temperature=0.0, max_tokens=8192, **kwargs):
        if system_prompt == m.L1_SYSTEM:
            seen, base_recs = _l1_records_from_prompt(user_prompt)
            out_recs = []
            for path, (sha, a, b) in seen.items():
                for k in range(3):
                    out_recs.append({
                        "id": f"rec-{hashlib.sha1(path.encode()).hexdigest()[:6]}-{a}-{k}",
                        "kind": "invariant",
                        "modality": "design",
                        "statement": f"Statement {k} " + ("detail " * 85),
                        "scope": "wave0",
                        "assumptions": [],
                        "dependencies": [],
                        "sources": [{"path": path, "sha256": sha, "lines": [a, b]}],
                        "evidence": [],
                        "counterexamples": [],
                        "status": ["RECOVERED"],
                        "residual": [],
                        "parent_ids": [],
                    })
            return {"usage": {"total_tokens": 10}}, json.dumps({"batch_id": "B", "structure": "omega_engine", "records": out_recs, "contradictions": [], "slop_exclusions": []})
        if system_prompt == m.L2_SYSTEM:
            data = _extract_after(user_prompt, "INPUT L1/SUB-FOLD DATA:")
            recs = [r for ch in data for r in ch.get("records", [])]
            out_recs = [dict(r, parent_ids=[r["id"]]) for r in recs]
            return {"usage": {"total_tokens": 10}}, json.dumps({"structure": "omega_engine", "records": out_recs, "fold_excluded": [], "contradictions": [], "slop_exclusions": []})
        if system_prompt == m.L3_SYSTEM:
            data = _extract_after(user_prompt, "L2 DOSSIER TO AUDIT:")
            recs = data.get("records", [])
            out_recs = [dict(r, parent_ids=[r["id"]]) for r in recs]
            return {"usage": {"total_tokens": 10}}, json.dumps({"structure": "omega_engine", "records": out_recs, "fold_excluded": [], "contradictions": [], "slop_exclusions": [], "audit_flags": []})
        if system_prompt == m.L4_SYSTEM:
            l4_calls.append(m.estimate_tokens(system_prompt) + m.estimate_tokens(user_prompt) + int(max_tokens or 0))
            data = _extract_after(user_prompt, "AUDITED L3 STRUCTURE DOSSIERS:")
            st_obj = next(iter(data.values()))
            recs = st_obj.get("records", [])
            invs = []
            if recs:
                r0 = recs[0]
                invs.append({
                    "id": "core",
                    "kind": "invariant",
                    "modality": "design",
                    "statement": "Split core statement",
                    "structures": ["omega_engine"],
                    "parent_ids": [r0["id"]],
                    "sources": r0["sources"],
                    "status": ["RECOVERED"],
                    "falsifier": "counterexample",
                })
            return {"usage": {"total_tokens": 10}}, json.dumps({"core_invariants": invs, "high_value_mechanisms": [], "cross_structure_contradictions": [], "open_decisions": []})
        raise AssertionError(f"Unexpected prompt: {system_prompt[:60]}")

    monkeypatch.setattr(m, "call_openrouter", fake_call_openrouter)
    out_dir = tmp_path / "l4_split"
    ns = _namespace(
        wave="0",
        out_dir=str(out_dir),
        stop_after="l4",
        max_context_tokens=16000,
        max_output_tokens=2048,
        max_fold_tokens=3000,
        max_batch_tokens=8000,
        max_file_bytes=16000,
        workers=1,
    )
    m.cmd_run(ns, repo_root, moscow_root, api_key="k")
    assert len(l4_calls) >= 2
    assert all(tok <= 16000 for tok in l4_calls)
    ci = json.loads((out_dir / "distillation" / "core_invariants.json").read_text(encoding="utf-8"))
    l4_groups = ci["meta"]["l4_groups"]
    assert len(l4_groups) >= 2
    assert l4_groups[0] == "omega_engine#0" and l4_groups[1] == "omega_engine#1"
    assert [inv["id"] for inv in ci["core_invariants"]] == [f"G{i}-core" for i in range(len(l4_groups))]


def test_select_excerpt_group_respects_array_json_budget():
    excerpts = [
        {"path": f"p{i}.md", "lines": [i, i + 2], "excerpt": "\n".join(f"line {k}: alpha beta gamma" for k in range(5))}
        for i in range(40)
    ]
    selected, dropped = m.select_excerpt_group(excerpts, 1200)
    assert len(selected) + dropped == 40
    assert m.estimate_tokens(json.dumps(selected, indent=1)) <= 1200
    assert len(selected) > 0 and dropped > 0


def test_end_to_end_mock_provider(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    calls = []
    dropped_ids = []

    def fake_call_openrouter(api_key=None, model=None, system_prompt=None, user_prompt=None, temperature=0.0, max_tokens=8192, **kwargs):
        calls.append((system_prompt, user_prompt, max_tokens))
        if system_prompt == m.L1_SYSTEM:
            seen, records = _l1_records_from_prompt(user_prompt)
            if seen:
                first_path, (first_sha, fa, fb) = next(iter(seen.items()))
                records.append({
                    "id": "hostile-verified", "kind": "invariant", "modality": "design", "statement": "hostile claim",
                    "scope": "", "assumptions": [], "dependencies": [],
                    "sources": [{"path": first_path, "sha256": first_sha, "lines": [fa, fb]}],
                    "evidence": ["looks good"], "counterexamples": [], "status": ["VERIFIED"], "residual": [], "parent_ids": [],
                })
                records.append({
                    "id": "wrong-sha-rec", "kind": "invariant", "modality": "design", "statement": "wrong sha claim",
                    "scope": "", "assumptions": [], "dependencies": [],
                    "sources": [{"path": first_path, "sha256": "0" * 64, "lines": [1, 1]}],
                    "evidence": [], "counterexamples": [], "status": ["RECOVERED"], "residual": [], "parent_ids": [],
                })
            obj = {"records": records}
        elif system_prompt == m.L2_SYSTEM:
            data = _extract_after(user_prompt, "INPUT L1/SUB-FOLD DATA:")
            recs = []
            if isinstance(data, list):
                for ch in data:
                    if isinstance(ch, dict) and "records" in ch:
                        recs.extend(ch["records"])
                    elif isinstance(ch, dict):
                        recs.append(ch)
            elif isinstance(data, dict):
                if "records" in data:
                    recs.extend(data["records"])
                elif "chunks" in data:
                    for ch in data["chunks"]:
                        recs.extend(ch.get("records", []))
            if recs:
                dropped_ids.append(recs[-1].get("id"))
                kept = recs[:-1]
            else:
                kept = []
            out_records = []
            for r in kept:
                nr = copy.deepcopy(r)
                nr["parent_ids"] = [r.get("id")]
                out_records.append(nr)
            obj = {"records": out_records, "fold_excluded": [], "contradictions": [], "slop_exclusions": []}
        elif system_prompt == m.L3_SYSTEM:
            data = _extract_after(user_prompt, "L2 DOSSIER TO AUDIT:")
            recs = data.get("records", []) if isinstance(data, dict) else []
            out_records = []
            for r in recs:
                nr = copy.deepcopy(r)
                nr["parent_ids"] = [r.get("id")]
                nr["status"] = ["CORROBORATED"]
                out_records.append(nr)
            obj = {"records": out_records, "fold_excluded": [], "contradictions": data.get("contradictions", []) if isinstance(data, dict) else [], "slop_exclusions": data.get("slop_exclusions", []) if isinstance(data, dict) else [], "audit_flags": []}
        elif system_prompt == m.L4_SYSTEM:
            sm = re.search(r'"path"\s*:\s*"([^"]+)"[^\}]*?"sha256"\s*:\s*"([0-9a-fA-F]{64})"[^\}]*?"lines"\s*:\s*\[\s*(\d+)\s*,\s*(\d+)\s*\]', user_prompt, flags=re.S)
            im = re.search(r'"id"\s*:\s*"([^"]+)"', user_prompt)
            assert sm is not None and im is not None, user_prompt[:1000]
            path, sha, a, b = sm.group(1), sm.group(2), int(sm.group(3)), int(sm.group(4))
            obj = {
                "core_invariants": [{
                    "id": "core-1", "kind": "invariant", "modality": "design", "statement": "Core invariant statement",
                    "scope": "", "assumptions": [], "dependencies": [],
                    "sources": [{"path": path, "sha256": sha, "lines": [a, b]}],
                    "evidence": [], "counterexamples": [], "status": ["RECOVERED"], "residual": [], "parent_ids": [im.group(1)],
                }],
                "high_value_mechanisms": [], "cross_structure_contradictions": [], "open_decisions": [],
            }
        else:
            raise AssertionError(f"unknown system prompt {str(system_prompt)[:120]!r}")
        return {"usage": {"total_tokens": 1}}, json.dumps(obj)

    monkeypatch.setattr(m, "call_openrouter", fake_call_openrouter)
    monkeypatch.setattr(m.time, "sleep", lambda *a, **k: None)
    out_dir = tmp_path / "run"
    ns = _namespace(wave="0", out_dir=str(out_dir), stop_after="l4", models=list(m.DEFAULT_FREE_MODELS), final_models=list(m.HELD_OUT_FINAL_MODELS), use_final_paid=False, workers=1)
    m.cmd_run(ns, repo_root, moscow_root, api_key="test-key")
    assert calls
    for system_prompt, user_prompt, max_tokens in calls:
        assert m.estimate_tokens(system_prompt) + m.estimate_tokens(user_prompt) + int(max_tokens or 0) <= m.CONTEXT_TOKEN_LIMIT
        assert "002_first_consolidation" not in user_prompt
        assert "003_kwik_kwio" not in user_prompt
        assert "002_first_consolidation" not in system_prompt
        assert "003_kwik_kwio" not in system_prompt
    dist_dir = out_dir / "distillation"
    records_path = dist_dir / "records.jsonl"
    assert records_path.is_file()
    records = [json.loads(line) for line in records_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert records
    for rec in records:
        assert "VERIFIED" not in rec.get("status", [])
        assert "CORROBORATED" not in rec.get("status", [])
    wrong = [r for r in records if str(r.get("id", "")).startswith("wrong-sha-rec")]
    assert wrong
    for rec in wrong:
        assert "UNRESOLVED" in rec.get("status", [])
    receipts_path = dist_dir / "fold_receipts.jsonl"
    assert receipts_path.is_file()
    receipts = [json.loads(line) for line in receipts_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    for rc in receipts:
        if "complete" in rc:
            assert rc["complete"] is True
    carried_all = []
    for rc in receipts:
        if rc.get("layer") == "L2":
            carried_all.extend(rc.get("carried_forward_ids", []) or [])
    assert carried_all
    assert any(d in carried_all for d in dropped_ids if d)
    assert (dist_dir / "freeze.json").is_file()
    manifest_candidates = list(out_dir.rglob("source_manifest.json"))
    assert manifest_candidates
    manifest_text = manifest_candidates[0].read_text(encoding="utf-8").strip()
    try:
        manifest_data = json.loads(manifest_text)
        rows = manifest_data if isinstance(manifest_data, list) else manifest_data.get("rows", manifest_data.get("manifest", []))
    except Exception:
        rows = [json.loads(line) for line in manifest_text.splitlines() if line.strip()]
    assert rows
    for row in rows:
        assert row.get("truncated") is False
        assert row.get("reconstructed_sha256") == row.get("sha256")
    l1_prompts = [u for s, u, _mt in calls if s == m.L1_SYSTEM]
    joined = "\n".join(l1_prompts)
    for fname in ("001_the_omega_engine.md", "textbook.md"):
        assert re.search(rf"{re.escape(fname)}[^\n]*segment=\d+/([2-9]|\d{{2,}})", joined), fname


def test_stop_after_l0_and_incomplete(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    def _fail(*args, **kwargs):
        raise AssertionError("provider must not be called for l0")
    monkeypatch.setattr(m, "call_openrouter", _fail)
    out_dir = tmp_path / "run0"
    ns = _namespace(wave="0", out_dir=str(out_dir), stop_after="l0")
    m.cmd_run(ns, repo_root, moscow_root, api_key="")
    assert list(out_dir.rglob("source_manifest.json"))
    assert list(out_dir.rglob("batches.tsv"))
    out2 = tmp_path / "run_incomplete"
    out2.mkdir(parents=True)
    (out2 / "INCOMPLETE.json").write_text("{}", encoding="utf-8")
    ns2 = _namespace(wave="0", out_dir=str(out2), stop_after="l0")
    with pytest.raises(RuntimeError, match="partial outputs ineligible for reuse"):
        m.cmd_run(ns2, repo_root, moscow_root, api_key="")


def test_calibration_isolation():
    for fn in (m.l1_user_prompt, m.l2_user_prompt, m.l3_user_prompt, m.l4_user_prompt):
        assert "CALIBRATION_CONCEPTS" not in inspect.getsource(fn)
    for const_name in ("L1_SYSTEM", "L2_SYSTEM", "L3_SYSTEM", "L4_SYSTEM"):
        assert "CALIBRATION_CONCEPTS" not in str(getattr(m, const_name))
    for p in m.WAVE0_PATHS:
        assert "002" not in str(p)
        assert "003" not in str(p)


def test_r10_cache_binding_stale_regeneration(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    assert m.cache_binding("L1", {"a": 1}, "head1", ["x/model:free"]) == m.cache_binding("L1", {"a": 1}, "head1", ["x/model:free"])
    assert m.cache_binding("L1", {"a": 1}, "head1", ["x/model:free"]) != m.cache_binding("L1", {"a": 1}, "head2", ["x/model:free"])
    assert m.cache_binding("L1", {"a": 1}, "head1", ["x/model:free"]) != m.cache_binding("L1", {"a": 2}, "head1", ["x/model:free"])
    assert m.cache_binding("L1", {"a": 1}, "head1", ["x/model:free"]) != m.cache_binding("L1", {"a": 1}, "head1", ["y/model:free"])
    calls = []

    def fake(api_key=None, model=None, system_prompt=None, user_prompt=None, temperature=0.0, max_tokens=8192, **kwargs):
        calls.append(system_prompt)
        assert system_prompt == m.L1_SYSTEM
        _seen, records = _l1_records_from_prompt(user_prompt)
        return {"usage": {}}, json.dumps({"records": records})

    monkeypatch.setattr(m, "call_openrouter", fake)
    monkeypatch.setattr(m.time, "sleep", lambda *a, **k: None)
    out_dir = tmp_path / "run_cache"
    ns = _namespace(wave="0", out_dir=str(out_dir), stop_after="l1", max_batches=2, workers=1)
    m.cmd_run(ns, repo_root, moscow_root, api_key="k")
    first_count = len(calls)
    assert first_count >= 1
    calls.clear()
    m.cmd_run(ns, repo_root, moscow_root, api_key="k")
    assert len(calls) == 0
    cache_files = sorted((out_dir / "l1").glob("*.json"))
    assert cache_files
    first_cache = cache_files[0]
    data = json.loads(first_cache.read_text(encoding="utf-8"))
    assert data.get("binding")
    data["binding"] = "stale-bogus"
    first_cache.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    calls.clear()
    m.cmd_run(ns, repo_root, moscow_root, api_key="k")
    assert len(calls) >= 1


def test_r11_l4_authority():
    manifest = {"a/one.md": {"path": "a/one.md", "sha256": "a" * 64, "total_lines": 10, "modality": "design", "lineage_id": "l1"}}
    obj = {
        "core_invariants": [{
            "id": "core-x", "status": ["VERIFIED"], "residual": [],
            "sources": [{"path": "a/one.md", "sha256": "a" * 64, "lines": [1, 1]}], "parent_ids": [],
        }],
        "high_value_mechanisms": [], "cross_structure_contradictions": [], "open_decisions": [],
    }
    m.validate_l4(obj)
    inv = obj["core_invariants"][0]
    assert "VERIFIED" not in inv.get("status", [])
    assert any("R11" in r for r in inv.get("residual", []))
    m.apply_citation_gate(obj["core_invariants"], manifest, valid_parent_ids={"rec1"})
    assert "UNRESOLVED" in inv["status"]
    assert inv.get("citation_defects")
    with pytest.raises(ValueError):
        m.validate_l4({"core_invariants": [], "high_value_mechanisms": "bad", "cross_structure_contradictions": [], "open_decisions": []})
    with pytest.raises(ValueError):
        m.validate_l4({"core_invariants": [], "high_value_mechanisms": [{"paths": "notlist"}], "cross_structure_contradictions": [], "open_decisions": []})
    with pytest.raises(ValueError):
        m.validate_l4({"core_invariants": [], "high_value_mechanisms": [], "cross_structure_contradictions": [], "open_decisions": [123]})


def test_r12_model_authorization(monkeypatch):
    assert m.authorize_model("a/b:free", True, set()) is True
    with pytest.raises(PermissionError):
        m.authorize_model("a/b:paid", True, set())
    assert m.authorize_model("a/b:paid", True, {"a/b:paid"}) is True
    called = []
    def fake(*args, **kwargs):
        called.append((args, kwargs))
        raise AssertionError("provider must not be called for paid model")
    monkeypatch.setattr(m, "call_openrouter", fake)
    monkeypatch.setattr(m, "ALLOWED_PAID_MODELS", set(), raising=False)
    with pytest.raises(PermissionError):
        m.call_with_failover(api_key="x", models=["openai/gpt-4o"], start_idx=0, system_prompt="s", user_prompt="u", validator=lambda obj: None, temperature=0.0, max_tokens=100)
    assert called == []


def test_termination_noncompressing_mock(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    l2_calls = []

    def fake(api_key=None, model=None, system_prompt=None, user_prompt=None, temperature=0.0, max_tokens=8192, **kwargs):
        if system_prompt == m.L1_SYSTEM:
            seen, _records = _l1_records_from_prompt(user_prompt)
            records = []
            for path, (sha, a, b) in seen.items():
                base = re.sub(r"[^A-Za-z0-9]+", "-", path).strip("-")
                for i in range(50):
                    records.append({
                        "id": f"rec-{base}-{i}", "kind": "invariant", "modality": "design", "statement": f"Statement {i} about {path}",
                        "scope": "", "assumptions": [], "dependencies": [],
                        "sources": [{"path": path, "sha256": sha, "lines": [a, b]}],
                        "evidence": [], "counterexamples": [], "status": ["RECOVERED"], "residual": [], "parent_ids": [],
                    })
            return {"usage": {}}, json.dumps({"records": records})
        elif system_prompt == m.L2_SYSTEM:
            l2_calls.append(user_prompt)
            data = _extract_after(user_prompt, "INPUT L1/SUB-FOLD DATA:")
            recs = []
            if isinstance(data, list):
                for ch in data:
                    if isinstance(ch, dict):
                        recs.extend(ch.get("records", []))
            elif isinstance(data, dict):
                recs.extend(data.get("records", []))
            out_records = []
            for r in recs:
                nr = copy.deepcopy(r)
                nr["parent_ids"] = [r.get("id")]
                out_records.append(nr)
            return {"usage": {}}, json.dumps({"records": out_records, "fold_excluded": [], "contradictions": [], "slop_exclusions": []})
        raise AssertionError("unexpected system prompt in termination test")

    monkeypatch.setattr(m, "call_openrouter", fake)
    monkeypatch.setattr(m.time, "sleep", lambda *a, **k: None)
    out_dir = tmp_path / "run_term"
    ns = _namespace(wave="0", out_dir=str(out_dir), stop_after="l2", max_context_tokens=12000, max_batch_tokens=2000, max_fold_calls=2, workers=1)
    with pytest.raises(m.BudgetObstruction):
        m.cmd_run(ns, repo_root, moscow_root, api_key="k")
    assert len(l2_calls) <= 2


def test_sealed_wave0(tmp_path, monkeypatch, wave0_repo):
    repo_root, moscow_root = wave0_repo
    bad_plan_dir = tmp_path / "plan_bad_extra"
    ns_bad_plan = _namespace(wave="0", out_dir=str(bad_plan_dir), extra_roots="experiments/anomalon/omega_engine_moscow/woland")
    with pytest.raises(ValueError, match="M-01|extra_roots|Wave 0"):
        m.cmd_plan(ns_bad_plan, repo_root, moscow_root)

    bad_run_dir = tmp_path / "run_bad_extra"
    ns_bad_run = _namespace(wave="0", out_dir=str(bad_run_dir), stop_after="l0", extra_roots="experiments/anomalon/omega_engine_moscow/woland")
    with pytest.raises(ValueError, match="M-01|extra_roots|Wave 0"):
        m.cmd_run(ns_bad_run, repo_root, moscow_root, api_key="")

    missing_extra_dir = tmp_path / "plan_missing_extra"
    ns_missing_extra = _namespace(wave="1", out_dir=str(missing_extra_dir), extra_roots="nonexistent_extra_root_xyz")
    with pytest.raises(FileNotFoundError, match="M-02|missing"):
        m.cmd_plan(ns_missing_extra, repo_root, moscow_root)

    out_dir = tmp_path / "run_sealed"
    ns = _namespace(wave="0", out_dir=str(out_dir), stop_after="l0", extra_roots="")
    m.cmd_run(ns, repo_root, moscow_root, api_key="")
    manifest_candidates = list(out_dir.rglob("source_manifest.json"))
    assert manifest_candidates
    text = manifest_candidates[0].read_text(encoding="utf-8").strip()
    try:
        data = json.loads(text)
        rows = data if isinstance(data, list) else data.get("rows", [])
    except Exception:
        rows = [json.loads(line) for line in text.splitlines() if line.strip()]
    paths = {row.get("path") for row in rows}
    assert paths == set(m.WAVE0_PATHS)
    assert not any("002" in str(p) for p in paths)

    def fake_collect(**kwargs):
        assert kwargs.get("extra_roots") == []
        return [], [{"path": "bogus.md", "sha256": "0" * 64, "total_lines": 1, "dirty_in_worktree": False, "snapshot_rel": ""}], [], "head"
    monkeypatch.setattr(m, "collect_corpus_candidates", fake_collect)
    out2 = tmp_path / "run_sealed_bad"
    ns2 = _namespace(wave="0", out_dir=str(out2), stop_after="l0", extra_roots="")
    with pytest.raises(RuntimeError, match="missing|unexpected|sealed"):
        m.cmd_run(ns2, repo_root, moscow_root, api_key="")


def test_archive_and_restore_option_b(tmp_path):
    repo = tmp_path / "repo"
    moscow = repo / "experiments" / "anomalon" / "omega_engine_moscow"
    src_file = moscow / "woland" / "spec.md"
    extra_file = repo / "anomalon" / "omega_engine" / "live.md"
    src_file.parent.mkdir(parents=True, exist_ok=True)
    extra_file.parent.mkdir(parents=True, exist_ok=True)
    src_bytes = b"# Spec\nbody\n"
    extra_bytes = b"# Live\n"
    src_file.write_bytes(src_bytes)
    extra_file.write_bytes(extra_bytes)

    run_dir = moscow / "analyze_routine" / "runs" / "test_run_b"
    dist = run_dir / "distillation"
    dist.mkdir(parents=True, exist_ok=True)
    (dist / "freeze.json").write_text("{}", encoding="utf-8")
    (dist / "core_invariants.json").write_text(json.dumps({"meta": {"run_completeness": "FULL", "stop_after": "l4"}}), encoding="utf-8")
    (dist / "source_manifest.json").write_text(json.dumps([
        {"path": "experiments/anomalon/omega_engine_moscow/woland/spec.md", "sha256": _sha(src_bytes), "bytes": len(src_bytes), "origin_is_extra_root": False},
        {"path": "anomalon/omega_engine/live.md", "sha256": _sha(extra_bytes), "bytes": len(extra_bytes), "origin_is_extra_root": True},
    ]), encoding="utf-8")

    # The W-RUN schedule admits FULL+l4 and then refuses. The file stays put.
    with pytest.raises(RuntimeError, match="Complete is not Authorized"):
        m.cmd_archive(_namespace(out_dir=str(run_dir), apply=False), repo, moscow)
    with pytest.raises(RuntimeError, match="Complete is not Authorized"):
        m.cmd_archive(_namespace(out_dir=str(run_dir), apply=True), repo, moscow)
    assert src_file.read_bytes() == src_bytes
    assert extra_file.read_bytes() == extra_bytes
    assert not (dist / "archive_manifest.json").exists()

    # Restore still returns a byte-identical file when an archive manifest already exists.
    archived = moscow / "_archive" / "test_run_b" / "woland" / "spec.md"
    archived.parent.mkdir(parents=True, exist_ok=True)
    archived.write_bytes(src_bytes)
    src_file.unlink()
    (dist / "archive_manifest.json").write_text(
        json.dumps(
            {
                "authority_effect": "None",
                "run_id": "test_run_b",
                "archive_root": "experiments/anomalon/omega_engine_moscow/_archive/test_run_b",
                "items": [
                    {
                        "original_path": "experiments/anomalon/omega_engine_moscow/woland/spec.md",
                        "archive_path": "experiments/anomalon/omega_engine_moscow/_archive/test_run_b/woland/spec.md",
                        "sha256": _sha(src_bytes),
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    m.cmd_restore(_namespace(out_dir=str(run_dir), apply=True), repo, moscow)
    assert src_file.read_bytes() == src_bytes
    assert not archived.exists()

    # Incomplete run must fail closed
    (dist / "core_invariants.json").write_text(json.dumps({"meta": {"run_completeness": "PARTIAL", "stop_after": "l4"}}), encoding="utf-8")
    with pytest.raises(RuntimeError, match="FULL"):
        m.cmd_archive(_namespace(out_dir=str(run_dir), apply=True), repo, moscow)
