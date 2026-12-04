"""Preserve the provider's response ID and exact SSE bytes before a terminal event."""

import json
import sqlite3
from contextlib import closing

from . import providers


class StreamJournal:
    """A worker owns this connection. Commit the first provider ID immediately."""

    def __init__(self, db, attempt):
        self.db = db
        self.attempt = attempt
        self.sequence = 0
        self.buffer = bytearray()

    def chunk(self, data):
        self.buffer.extend(data)
        if len(self.buffer) >= 32768:
            self.flush()

    def flush(self):
        if self.buffer:
            self.db.execute(
                "INSERT INTO stream_chunks VALUES (?,?,?)",
                (self.attempt, self.sequence, bytes(self.buffer)),
            )
            self.sequence += 1
            self.buffer.clear()

    def created(self, response_id):
        self.db.execute("BEGIN IMMEDIATE")
        try:
            self.flush()
            changed = self.db.execute(
                """UPDATE attempts SET provider_id=? WHERE n=? AND state='SENT'
                  AND (provider_id IS NULL OR provider_id=?)""",
                (response_id, self.attempt, response_id),
            ).rowcount
            if changed != 1:
                raise OSError("stream no longer matches an active attempt")
            self.db.execute("COMMIT")
        except BaseException:
            self.db.execute("ROLLBACK")
            raise


def bound_sender(db, attempt, send):
    # Fake transports used in fault tests need no HTTP or stream callbacks.
    if send is not providers.transport:
        return send
    path = db.execute("PRAGMA database_list").fetchone()["file"]

    def send_frozen(route, key, method, endpoint, body):
        if route.name != "fugu" or not json.loads(body).get("stream"):
            return send(route, key, method, endpoint, body)
        with closing(sqlite3.connect(path, isolation_level=None)) as worker:
            journal = StreamJournal(worker, attempt)
            try:
                return send(
                    route,
                    key,
                    method,
                    endpoint,
                    body,
                    on_response_id=journal.created,
                    on_chunk=journal.chunk,
                )
            finally:
                journal.flush()

    return send_frozen


def inspect_stream(db, row):
    """Hash the saved bytes and replay the parser offline; emit no raw IDs or deltas."""
    import hashlib
    import io

    from .fugu_stream import FuguStreamError, read_response

    saved = io.BytesIO()
    stream_hash = hashlib.sha256()
    size = 0
    cap = 64 * 1024 * 1024
    for (data,) in db.execute(
        "SELECT data FROM stream_chunks WHERE attempt=? ORDER BY seq", (row["n"],)
    ):
        size += len(data)
        stream_hash.update(data)
        if size <= cap:
            saved.write(data)
    if not size:
        return None
    summary = {
        "bytes": size,
        "sha256": stream_hash.hexdigest(),
        "terminal_verified": False,
        "matches_recorded_id": False,
    }
    if size > cap:
        summary["parse_status"] = "size_limit"
        return summary
    captured = []
    saved.seek(0)
    try:
        terminal = read_response(saved, captured.append)
    except FuguStreamError:
        summary["parse_status"] = "partial_or_invalid_stream"
    else:
        # The parser returns bounded, normalized JSON only from a terminal
        # envelope with the same ID throughout the retained stream.
        import json

        summary["terminal_status"] = json.loads(terminal)["status"]
        summary["terminal_matches_stored_response"] = (
            hashlib.sha256(terminal).hexdigest() == row["raw_sha"]
        )
        summary["parse_status"] = "terminal_envelope"
    summary["matches_recorded_id"] = bool(
        captured and captured[0] == row["provider_id"]
    )
    summary["terminal_verified"] = bool(
        summary.get("terminal_matches_stored_response")
        and summary["matches_recorded_id"]
    )
    return summary
