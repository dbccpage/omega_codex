"""Crash-conservative reservation of a fixed finite episode allowance.

One durable database must be retained across process restarts. Losing/replacing
the database is not a supported resume. No authorization is conferred by a row.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
import sqlite3
from contextlib import closing
from dataclasses import dataclass
from pathlib import Path

from anomalon.omega_engine.operations.domain.rop.result import Err, Ok, Refusal, Result


def _refuse(code: str, message: str) -> Err:
    return Err(Refusal(code=code, message=message, locus=__name__))


@dataclass(frozen=True)
class SQLiteEpisodeBudget:
    path: Path

    def reserve(self, episode: str, request_sha256: str, allowance: int) -> Result[int, Refusal]:
        if str(self.path) in {"", ":memory:"}:
            return _refuse("EPISODE_STORAGE", "a retained on-disk database is required")
        if (
            type(episode) is not str
            or not 1 <= len(episode) <= 128
            or type(request_sha256) is not str
            or not re.fullmatch(r"[0-9a-f]{64}", request_sha256)
            or type(allowance) is not int
            or not 1 <= allowance <= 64
        ):
            return _refuse("EPISODE_INPUT", "invalid identity, commitment, or allowance")
        try:
            with closing(sqlite3.connect(self.path, timeout=5)) as connection, connection:
                connection.execute("BEGIN IMMEDIATE")
                connection.execute("""CREATE TABLE IF NOT EXISTS bounded_episode_v1 (
                    episode TEXT PRIMARY KEY, request_sha256 TEXT NOT NULL,
                    allowance INTEGER NOT NULL CHECK(allowance BETWEEN 1 AND 64),
                    consumed INTEGER NOT NULL CHECK(consumed BETWEEN 0 AND allowance))""")
                current = connection.execute(
                    "SELECT request_sha256, allowance, consumed FROM bounded_episode_v1 WHERE episode = ?",
                    (episode,),
                ).fetchone()
                if current is None:
                    connection.execute(
                        "INSERT INTO bounded_episode_v1 VALUES (?, ?, ?, 0)",
                        (episode, request_sha256, allowance),
                    )
                    consumed = 0
                else:
                    digest, original_allowance, consumed = current
                    if digest != request_sha256 or original_allowance != allowance:
                        return _refuse(
                            "EPISODE_BINDING", "episode task and allowance are immutable"
                        )
                if consumed >= allowance:
                    return _refuse("EPISODE_EXHAUSTED", "durable attempt allowance is exhausted")
                connection.execute(
                    "UPDATE bounded_episode_v1 SET consumed = consumed + 1 WHERE episode = ?",
                    (episode,),
                )
                return Ok(consumed + 1)
        except (OSError, sqlite3.Error) as error:
            return _refuse("EPISODE_STORAGE", str(error))
