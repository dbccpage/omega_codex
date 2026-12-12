"""Durable atomic budget/attempt metadata. Prompts, replies and keys are not stored."""

import json
import sqlite3
from contextlib import contextmanager
from pathlib import Path

from omega_engine_woland.domain.providers.ledger import initial_state
from omega_engine_woland.domain.providers.types import BudgetExceeded

_SQLITE_MAX_INT = (1 << 63) - 1


def _adjust_balance(connection: sqlite3.Connection, state: dict, billed: int, precharge: int) -> dict[str, int]:
    limit, spent = state["limit"], state["spent"]
    for name, amount in (("microusd", billed), ("precharge", precharge)):
        if type(amount) is not int or amount < 0:
            raise ValueError(f"{name} must be a non-negative exact integer")
    if precharge > spent:
        raise ValueError("precharge exceeds reserved spend")
    if max(limit, billed) <= _SQLITE_MAX_INT:
        updated = connection.execute(
            '''
            SELECT (:spent - :precharge) + :billed, :billed - :precharge
            WHERE :billed <= :limit - (:spent - :precharge)
            ''',
            {"limit": limit, "spent": spent, "billed": billed, "precharge": precharge},
        ).fetchone()
        if updated is None:
            raise BudgetExceeded(requested=spent - precharge + billed, limit=limit)
        after, delta = updated
    else:
        # Preserve the integer range of existing JSON ledgers beyond SQLite INTEGER.
        delta = billed - precharge
        after = spent + delta
        if after > limit:
            raise BudgetExceeded(requested=after, limit=limit)
    state["spent"] = after
    return {"spent_microusd": after, "delta_microusd": delta}


class SqliteBudgetLedger:
    def __init__(self, path: Path, *, budget_id: str) -> None:
        if type(budget_id) is not str or not budget_id:
            raise ValueError("budget_id must be a nonempty string")
        self.path, self.budget_id = path, budget_id
        connection = sqlite3.connect(path)
        try:
            connection.execute("CREATE TABLE IF NOT EXISTS provider_budget (id TEXT PRIMARY KEY, state TEXT NOT NULL)")
            connection.commit()
        finally:
            connection.close()

    @contextmanager
    def transaction(self, limit: int):
        with self._transaction(limit) as (_, state):
            yield state

    @contextmanager
    def balance_transaction(self, limit: int):
        if type(limit) is not int or limit < 0:
            raise ValueError("limit_microusd must be a non-negative exact integer")
        with self._transaction(limit) as (connection, state):
            spent = state["spent"]
            if type(state["limit"]) is not int or type(spent) is not int or not 0 <= spent <= limit:
                raise ValueError("invalid nonnegative cumulative spend or budget limit")

            def adjust(billed: int, precharge: int) -> dict[str, int]:
                return _adjust_balance(connection, state, billed, precharge)

            yield state, adjust

    @contextmanager
    def _transaction(self, limit: int):
        connection = sqlite3.connect(self.path, timeout=30, isolation_level=None)
        try:
            connection.execute("PRAGMA synchronous=FULL")
            connection.execute("BEGIN IMMEDIATE")
            row = connection.execute("SELECT state FROM provider_budget WHERE id=?", (self.budget_id,)).fetchone()
            state = json.loads(row[0]) if row else initial_state(limit)
            if state["limit"] != limit:
                raise ValueError("ledger budget limit differs from configured limit")
            yield connection, state
            encoded = json.dumps(state, sort_keys=True, separators=(",", ":"))
            if row is None or row[0] != encoded:
                connection.execute(
                    "INSERT INTO provider_budget VALUES (?,?) ON CONFLICT(id) DO UPDATE SET state=excluded.state",
                    (self.budget_id, encoded),
                )
            connection.commit()
        except BaseException:
            connection.rollback()
            raise
        finally:
            connection.close()
