"""Durable, cumulative local evaluation and active-runtime limits."""

from contextlib import contextmanager
from pathlib import Path
import os
import sqlite3
import time


class BudgetRefusal(RuntimeError):
    pass


class Budget:
    def __init__(self, path, *, seconds=28800, evaluations=1000000):
        self.path = Path(path)
        self.db = sqlite3.connect(self.path, timeout=30)
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS budget (id INTEGER PRIMARY KEY CHECK(id=1), seconds_limit REAL, evaluations_limit INTEGER, spent_seconds REAL, evaluations INTEGER, active_since REAL, owner INTEGER)"
        )
        self.db.execute(
            "INSERT OR IGNORE INTO budget VALUES (1,?,?,0,0,NULL,NULL)", (seconds, evaluations)
        )
        self.db.commit()
        row = self.db.execute("SELECT seconds_limit,evaluations_limit FROM budget").fetchone()
        if row != (seconds, evaluations):
            raise BudgetRefusal("BUDGET_LIMIT_CHANGE")

    def snapshot(self):
        keys = (
            "seconds_limit",
            "evaluations_limit",
            "spent_seconds",
            "evaluations",
            "active_since",
            "owner",
        )
        row = dict(
            zip(
                keys,
                self.db.execute(
                    "SELECT seconds_limit,evaluations_limit,spent_seconds,evaluations,active_since,owner FROM budget"
                ).fetchone(),
            )
        )
        row["remaining_seconds"] = max(
            0,
            row["seconds_limit"]
            - row["spent_seconds"]
            - (max(0, time.time() - row["active_since"]) if row["active_since"] else 0),
        )
        return row

    @contextmanager
    def session(self):
        self.db.execute("BEGIN IMMEDIATE")
        row = self.snapshot()
        if row["active_since"] is not None:
            self.db.rollback()
            raise BudgetRefusal("ACTIVE_OR_UNRECOVERED_SESSION")
        if row["remaining_seconds"] <= 0 or row["evaluations"] >= row["evaluations_limit"]:
            self.db.rollback()
            raise BudgetRefusal("BUDGET_EXHAUSTED")
        self.db.execute(
            "UPDATE budget SET active_since=?,owner=? WHERE id=1", (time.time(), os.getpid())
        )
        self.db.commit()
        try:
            yield self
        finally:
            self.db.execute("BEGIN IMMEDIATE")
            row = self.snapshot()
            if row["owner"] == os.getpid():
                elapsed = max(0, time.time() - row["active_since"])
                self.db.execute(
                    "UPDATE budget SET spent_seconds=spent_seconds+?,active_since=NULL,owner=NULL WHERE id=1",
                    (elapsed,),
                )
            self.db.commit()

    def debit(self):
        self.db.execute("BEGIN IMMEDIATE")
        row = self.snapshot()
        if (
            row["active_since"] is None
            or row["remaining_seconds"] <= 0
            or row["evaluations"] >= row["evaluations_limit"]
        ):
            self.db.rollback()
            raise BudgetRefusal("BUDGET_EXHAUSTED")
        self.db.execute("UPDATE budget SET evaluations=evaluations+1 WHERE id=1")
        self.db.commit()

    def recover(self):
        # Conservative recovery charges all elapsed wall time since the interrupted start.
        self.db.execute("BEGIN IMMEDIATE")
        row = self.snapshot()
        if row["owner"]:
            alive = False
            if os.name == "nt":
                import ctypes

                kernel = ctypes.windll.kernel32
                kernel.OpenProcess.restype = ctypes.c_void_p
                handle = kernel.OpenProcess(0x1000, False, row["owner"])
                if handle:
                    code = ctypes.c_ulong()
                    kernel.GetExitCodeProcess(ctypes.c_void_p(handle), ctypes.byref(code))
                    alive = code.value == 259
                    kernel.CloseHandle(ctypes.c_void_p(handle))
            else:
                try:
                    os.kill(row["owner"], 0)
                    alive = True
                except OSError:
                    pass
            if alive:
                self.db.rollback()
                raise BudgetRefusal("OWNER_STILL_RUNNING")
            elapsed = max(0, time.time() - row["active_since"])
            self.db.execute(
                "UPDATE budget SET spent_seconds=spent_seconds+?,active_since=NULL,owner=NULL WHERE id=1",
                (elapsed,),
            )
        self.db.commit()

    def close(self):
        self.db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        self.db.close()
