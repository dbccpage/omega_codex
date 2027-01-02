"""Multiprocessing regression tests for sidecar ledger locking (R02)."""
from __future__ import annotations

import multiprocessing
import tempfile
import unittest
from pathlib import Path

from omega_engine_nano.code.ledger import append_event, locked_ledger, paired_calls, read_events


def _hold_lock(ledger_path: str, ready, release) -> None:
    with locked_ledger(Path(ledger_path)):
        ready.set()
        release.wait(timeout=10)


def _try_acquire(ledger_path: str, result_queue) -> None:
    try:
        with locked_ledger(Path(ledger_path)):
            result_queue.put("acquired")
    except OSError:
        result_queue.put("blocked")


def _hold_and_wait_forever(ledger_path: str, ready) -> None:
    import time

    with locked_ledger(Path(ledger_path)):
        ready.set()
        time.sleep(30)


class LedgerLockingTests(unittest.TestCase):
    def test_competing_writer_is_blocked_then_allowed_after_release(self) -> None:
        ctx = multiprocessing.get_context("spawn")
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "ledger.jsonl"
            ready = ctx.Event()
            release = ctx.Event()
            queue = ctx.Queue()

            holder = ctx.Process(target=_hold_lock, args=(str(ledger), ready, release))
            holder.start()
            self.assertTrue(ready.wait(timeout=10), "lock holder did not acquire lock")

            contender = ctx.Process(target=_try_acquire, args=(str(ledger), queue))
            contender.start()
            contender.join(timeout=10)
            self.assertEqual(contender.exitcode, 0)
            self.assertEqual(queue.get(timeout=5), "blocked")

            release.set()
            holder.join(timeout=10)
            self.assertEqual(holder.exitcode, 0)

            after = ctx.Process(target=_try_acquire, args=(str(ledger), queue))
            after.start()
            after.join(timeout=10)
            self.assertEqual(after.exitcode, 0)
            self.assertEqual(queue.get(timeout=5), "acquired")

    def test_lock_released_after_exception(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "ledger.jsonl"
            with self.assertRaisesRegex(RuntimeError, "boom"):
                with locked_ledger(ledger):
                    raise RuntimeError("boom")
            with locked_ledger(ledger) as stream:
                self.assertTrue(stream.writable())

    def test_lock_released_after_process_termination(self) -> None:
        ctx = multiprocessing.get_context("spawn")
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "ledger.jsonl"
            ready = ctx.Event()
            holder = ctx.Process(target=_hold_and_wait_forever, args=(str(ledger), ready))
            holder.start()
            self.assertTrue(ready.wait(timeout=10), "lock holder did not acquire lock")
            holder.terminate()
            holder.join(timeout=10)

            queue = ctx.Queue()
            after = ctx.Process(target=_try_acquire, args=(str(ledger), queue))
            after.start()
            after.join(timeout=10)
            self.assertEqual(after.exitcode, 0)
            self.assertEqual(queue.get(timeout=5), "acquired")

    def test_empty_sidecar_file_and_reader_coexistence(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "ledger.jsonl"
            sidecar = ledger.with_suffix(".jsonl.lock")
            sidecar.write_bytes(b"")
            with locked_ledger(ledger) as stream:
                events = read_events(stream)
                append_event(stream, events, type="reserve", call=1, step=1)
                with ledger.open(encoding="utf-8") as reader:
                    parsed = read_events(reader)
                self.assertEqual(len(parsed), 1)
                self.assertEqual(paired_calls(parsed)[0][1], None)

    def test_interrupted_settlement_recovery_preserves_chain(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "ledger.jsonl"
            with locked_ledger(ledger) as stream:
                events = read_events(stream)
                append_event(stream, events, type="reserve", call=1, step=1, basin="operad")
            # Simulate crash before settlement; next reader sees unsettled reserve intact.
            with locked_ledger(ledger) as stream:
                events = read_events(stream)
                calls = paired_calls(events)
                self.assertEqual(len(calls), 1)
                self.assertEqual(calls[0][0]["call"], 1)
                self.assertIsNone(calls[0][1])
                append_event(stream, events, type="settle", call=1, status="outcome_unknown")
                settled = paired_calls(read_events(stream))
                self.assertEqual(settled[0][1]["status"], "outcome_unknown")


if __name__ == "__main__":
    unittest.main()
