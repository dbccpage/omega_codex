"""Run with `pytest code/test_ladder.py`. The sandbox tests need bwrap and a Rust toolchain."""
import shutil
import socket
from pathlib import Path

import pytest

import ladder_run as L

sandboxed = pytest.mark.skipif(not (shutil.which("bwrap") and shutil.which("cargo")), reason="needs bwrap and cargo")


def test_the_reservation_counts_the_prompt():
    assert L.worst_cost("x" * 1_000_000, 0) == pytest.approx((1_000_000 + 1024) * 0.5 / 1e6)
    assert L.worst_cost("é", 1000) > 1000 * 2.0 / 1e6


def test_the_cap_holds_reservations_across_calls(tmp_path):
    ledger = tmp_path / "spend.txt"
    L.reserve(ledger, 0.6, 1.0)
    with pytest.raises(RuntimeError, match="cap"):
        L.reserve(ledger, 0.6, 1.0)
    L.record(ledger, 0.1 - 0.6)  # the call reported 0.1
    L.reserve(ledger, 0.6, 1.0)
    assert L.spent(ledger) == pytest.approx(0.7)


def run(command, **kw):
    return L.sandbox(command, kw.get("binds", []), 20, L.limits(10, 4 << 30, 1 << 20))


@sandboxed
def test_sandbox_hides_files_and_network(tmp_path):
    secret = tmp_path / "secret"
    secret.write_text("do-not-read")
    status, out = run(["/usr/bin/cat", str(secret)])
    assert status != 0 and "do-not-read" not in out
    with socket.socket() as server:
        server.bind(("127.0.0.1", 0))
        server.listen()
        port = server.getsockname()[1]
        status, _ = run(["/usr/bin/python3", "-c", f"import socket; socket.create_connection(('127.0.0.1', {port}), 3)"])
    assert status != 0


@sandboxed
def test_sandbox_writes_only_to_tmp_and_limits_file_size(tmp_path, monkeypatch):
    monkeypatch.setenv("OPENROUTER_API_KEY", "sk-test")
    for target in (tmp_path / "x", Path("/usr/x"), Path("/x")):
        status, _ = run(["/usr/bin/touch", str(target)])
        assert status != 0 and not target.exists()
    status, _ = run(["/usr/bin/sh", "-c", "head -c 4000000 /dev/zero > /tmp/big"])
    assert status != 0
    status, out = run(["/usr/bin/sh", "-c", "env; id -u"])
    assert status == 0 and "OPENROUTER" not in out and out.split()[-1] == "65534"


@sandboxed
def test_a_slow_program_is_stopped():
    status, _ = L.sandbox(["/usr/bin/sleep", "60"], [], 2, L.limits(10, 1 << 30, 1 << 20))
    assert status is None


@sandboxed
def test_compile_cannot_read_outside_the_sandbox(tmp_path):
    secret = tmp_path / "secret"
    secret.write_text("do-not-read")
    crate = tmp_path / "crate"
    (crate / "src").mkdir(parents=True)
    (crate / "Cargo.toml").write_text('[package]\nname="l"\nversion="0.1.0"\nedition="2021"\n[workspace]\n')
    (crate / "src/lib.rs").write_text(f'pub const S: &str = include_str!("{secret}");\n')
    status, out = L.build(crate, "check")
    assert status != 0 and "do-not-read" not in out
    (crate / "src/lib.rs").write_text("pub fn f() {}\n")
    status, out = L.build(crate, "check")
    assert status == 0, out
