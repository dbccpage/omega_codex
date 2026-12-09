"""Package synchronization cannot copy, roll back, or delete trace custody."""

from pathlib import Path

from anomalon.omega_engine.operations.tests.packaging.test_skill_mirror_transaction import (
    estate,
    recovery,
    run,
    update,
)
from anomalon.omega_engine.operations.use_cases.packaging import sync_cross_host_skills as sync
from anomalon.omega_engine.operads.domain.ddc_execution.trace_contract import is_trace_runtime_name

RUNTIME = {
    "evidence_trace.json": b"historical report",
    "evidence_trace.control.json": b"operation outcomes",
    "evidence_trace.pending.json": b"published irreversible decision",
    "evidence_trace.json.lock": b"stable lock inode",
    ".evidence_trace.pending.json.oeop-trace-0123456789abcdef0123456789abcdef.tmp": b"unpublished staging",
}


def runtime_files(root):
    return {
        path: (path.read_bytes(), path.stat().st_ino)
        for host in (sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS)
        for path in (root / host / "demo").iterdir()
        if is_trace_runtime_name(path.name)
    }


def install_runtime(root):
    for number, host in enumerate((sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS)):
        for name, content in RUNTIME.items():
            (root / host / "demo" / name).write_bytes(content + str(number).encode())


def test_package_hash_copy_and_receipts_exclude_all_runtime_names(estate):
    before = sync.package_tree_hash(estate / sync.DEFAULT_SOURCE_HOST / "demo")
    install_runtime(estate)
    original = runtime_files(estate)
    assert sync.package_tree_hash(estate / sync.DEFAULT_SOURCE_HOST / "demo") == before
    assert sync.FourHostSkillMirror(estate).receipt(["demo"]).all_agree()
    update(estate)
    assert run(estate) == 0
    assert runtime_files(estate) == original


def test_package_rollback_preserves_new_and_changed_pending_trace_state(estate):
    install_runtime(estate)
    state = recovery(estate)
    update(estate)
    with state.lock:
        state.begin()
        state.mirror.copy_package("demo", sync.HOST_SKILL_ROOTS[0])
        pending = estate / sync.HOST_SKILL_ROOTS[0] / "demo/evidence_trace.pending.json"
        pending.write_bytes(b"new trace transaction after package snapshot")
        original = runtime_files(estate)
        assert state.recover()
    assert runtime_files(estate) == original


def test_runtime_namespace_is_exact_and_staging_is_recognized():
    assert all(is_trace_runtime_name(name) for name in RUNTIME)
    assert not is_trace_runtime_name("diagnostic_trace.json")
    assert not is_trace_runtime_name("evidence_trace.pending.json.bak")


def test_binary_delimiters_cannot_alias_a_different_package_tree(tmp_path):
    left, right = tmp_path / "left", tmp_path / "right"
    left.mkdir()
    right.mkdir()
    (left / "a").write_bytes(b"x\0PATH\0b\0DATA\0y")
    (right / "a").write_bytes(b"x")
    (right / "b").write_bytes(b"y")
    assert sync.package_tree_hash(left) != sync.package_tree_hash(right)
