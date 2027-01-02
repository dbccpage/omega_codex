"""Durable, sequential call accounting and receipt replay."""
from __future__ import annotations

import hashlib
import json
import os
from contextlib import contextmanager
from pathlib import Path

try:
    import fcntl
except ImportError:  # Windows
    fcntl = None
    import msvcrt


def sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def canonical(value: object) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


@contextmanager
def locked_ledger(path: Path):
    """Hold the writer lock on a sidecar file across dispatch and settlement.

    Both POSIX (fcntl.flock) and Windows (msvcrt.locking) lock the same
    ``<ledger>.lock`` sidecar so readers and replay() are never blocked by
    mandatory byte-range locks on the ledger file itself.
    """
    path.parent.mkdir(parents=True, exist_ok=True)
    lock_path = path.with_suffix(path.suffix + ".lock")
    with lock_path.open("a+b") as lock_stream:
        if fcntl is not None:
            fcntl.flock(lock_stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                with path.open("a+", encoding="utf-8") as stream:
                    yield stream
            finally:
                fcntl.flock(lock_stream, fcntl.LOCK_UN)
        else:
            lock_stream.seek(0)
            msvcrt.locking(lock_stream.fileno(), msvcrt.LK_NBLCK, 1)
            try:
                with path.open("a+", encoding="utf-8") as stream:
                    yield stream
            finally:
                lock_stream.seek(0)
                msvcrt.locking(lock_stream.fileno(), msvcrt.LK_UNLCK, 1)


def read_events(stream) -> list[dict]:
    stream.seek(0)
    events = []
    previous = None
    for sequence, line in enumerate(stream, start=1):
        if not line.endswith("\n"):
            raise ValueError(f"incomplete receipt at event {sequence}")
        row = json.loads(line)
        if not isinstance(row, dict):
            raise ValueError(f"invalid receipt at event {sequence}")
        digest = row.pop("sha256", None)
        if row.get("event") != sequence or row.get("parent") != previous or digest != sha256_text(canonical(row)):
            raise ValueError(f"broken receipt chain at event {sequence}")
        row["sha256"] = previous = digest
        events.append(row)
    return events


def append_event(stream, events: list[dict], **fields) -> None:
    previous = events[-1]["sha256"] if events else None
    row = {"event": len(events) + 1, "parent": previous, **fields}
    row["sha256"] = sha256_text(canonical(row))
    stream.write(canonical(row) + "\n")
    stream.flush()
    os.fsync(stream.fileno())
    events.append(row)


def paired_calls(events: list[dict]) -> list[tuple[dict, dict | None]]:
    calls = []
    for row in events:
        if row.get("type") == "reserve":
            if row["call"] != len(calls) + 1:
                raise ValueError("out-of-sequence reservation")
            calls.append((row, None))
        elif row.get("type") == "settle":
            if not calls or calls[-1][1] is not None or row["call"] != calls[-1][0]["call"]:
                raise ValueError("settlement must match the latest reservation")
            calls[-1] = (calls[-1][0], row)
        else:
            raise ValueError("unrecognized ledger event")
    return calls
