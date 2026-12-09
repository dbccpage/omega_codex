"""Shared isolated fixtures for Omega Codex Research DAG v2 E2E tests."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import subprocess
import threading

import pytest

from harness.db_probe import create_ephemeral_sqlite, init_dag_v2_sqlite_schema


def pytest_configure(config: pytest.Config) -> None:
    """Ensure parent directory of --basetemp exists on Windows (pytest calls mkdir without parents=True)."""
    basetemp = getattr(config.option, "basetemp", None)
    if basetemp:
        Path(basetemp).parent.mkdir(parents=True, exist_ok=True)


@pytest.fixture(scope="session")
def e2e_root() -> Path:
    """Return absolute path to anomalon/omega_engine/operations/operations/dag/e2e_dag_v2/."""
    return Path(__file__).resolve().parent


@pytest.fixture(scope="session")
def repo_root(e2e_root: Path) -> Path:
    """Return repository root containing anomalon/omega_engine/operations/operations/dag/e2e_dag_v2/."""
    return e2e_root.parents[5]


@pytest.fixture()
def isolated_workspace(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """Create an isolated temporary Omega Codex workspace and pin OMEGA_CODEX_ROOT."""
    ws = tmp_path / "omega_ws"
    for rel in (
        "dag/v2/nodes",
        "dag/v2/edges",
        "dag/v2/terms_docs",
        "dag/v2/proposals",
        "dag/v2/receipts",
        "dag/v2/schemas",
        "dag/taxonomy",
        "storage/blobs",
        "apps/codex_reader/web/public/preview",
    ):
        (ws / rel).mkdir(parents=True, exist_ok=True)
    monkeypatch.setenv("OMEGA_CODEX_ROOT", str(ws))
    return ws


@pytest.fixture()
def free_tcp_port() -> int:
    """Allocate an unused ephemeral localhost TCP port."""
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return int(sock.getsockname()[1])


@pytest.fixture()
def sqlite_dag_db(tmp_path: Path) -> Iterator[sqlite3.Connection]:
    """Provide an initialized ephemeral SQLite FTS5 DAG v2 database."""
    conn = create_ephemeral_sqlite(tmp_path / "dag_v2_test.sqlite3")
    init_dag_v2_sqlite_schema(conn)
    try:
        yield conn
    finally:
        conn.close()


class _EphemeralHTTPServer(ThreadingHTTPServer):
    allow_reuse_address = False


@pytest.fixture()
def ephemeral_http_server() -> Iterator[Callable[[type[BaseHTTPRequestHandler]], str]]:
    """Start a local ThreadingHTTPServer on a kernel-assigned free port and shut it down cleanly."""
    servers: list[ThreadingHTTPServer] = []
    threads: list[threading.Thread] = []

    def _start(handler_cls: type[BaseHTTPRequestHandler]) -> str:
        srv = _EphemeralHTTPServer(("127.0.0.1", 0), handler_cls)
        actual_port = srv.server_address[1]
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        servers.append(srv)
        threads.append(t)
        return f"http://127.0.0.1:{actual_port}"

    try:
        yield _start
    finally:
        for srv in servers:
            srv.shutdown()
            srv.server_close()
        for t in threads:
            t.join(timeout=2.0)


@pytest.fixture(scope="session")
def ephemeral_pg_uri(tmp_path_factory: pytest.TempPathFactory, repo_root: Path) -> Iterator[str]:
    """Provide a live PostgreSQL 16 + pgvector URI via env or offline uv pgserver."""
    existing = (os.environ.get("OMEGA_TEST_PG_URI") or os.environ.get("DATABASE_URL") or "").strip()
    if existing:
        yield existing
        return

    uv_bin = shutil.which("uv")
    if uv_bin is None:
        raise AssertionError(
            "OMEGA_TEST_PG_URI/DATABASE_URL is unset and `uv` is not available to boot pgserver."
        )

    pg_data_dir = tmp_path_factory.mktemp("pgserver_data")
    helper_code = (
        "import sys, pgserver; "
        "srv = pgserver.get_server(sys.argv[1]); "
        "srv.__enter__(); "
        "print(srv.get_uri(), flush=True); "
        "sys.stdin.read(); "
        "srv.__exit__(None, None, None)"
    )
    proc = subprocess.Popen(
        [
            uv_bin,
            "run",
            "--offline",
            "--python",
            "3.12",
            "--with",
            "pgserver",
            "--with",
            "psycopg[binary]",
            "python",
            "-c",
            helper_code,
            str(pg_data_dir),
        ],
        cwd=str(repo_root),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )

    uri_holder: list[str] = []
    err_holder: list[str] = []

    def _read_uri() -> None:
        assert proc.stdout is not None
        line = proc.stdout.readline().strip()
        if line:
            uri_holder.append(line)

    reader = threading.Thread(target=_read_uri, daemon=True)
    reader.start()
    reader.join(timeout=60.0)

    if not uri_holder:
        stderr_out = ""
        if proc.poll() is not None and proc.stderr is not None:
            stderr_out = proc.stderr.read()
        else:
            err_holder.append("Timed out waiting for pgserver URI")
        proc.kill()
        proc.wait(timeout=5)
        raise AssertionError(
            f"Failed to start ephemeral pgserver via uv: {stderr_out or err_holder}"
        )

    uri = uri_holder[0]
    prev_val = os.environ.get("OMEGA_TEST_PG_URI")
    os.environ["OMEGA_TEST_PG_URI"] = uri
    try:
        yield uri
    finally:
        if prev_val is None:
            os.environ.pop("OMEGA_TEST_PG_URI", None)
        else:
            os.environ["OMEGA_TEST_PG_URI"] = prev_val
        try:
            if proc.stdin is not None:
                proc.stdin.close()
        except OSError:
            pass
        try:
            proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=5)
        for stream in (proc.stdout, proc.stderr):
            if stream is not None:
                try:
                    stream.close()
                except OSError:
                    pass
