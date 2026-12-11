"""OEAGS-S2: watch-mode residual ledger + interval runner (opt-in, local).

Detect + append-only. Never rewrites contracts, never git commit, never GlobalGreen.
AuthorityEffect: None.
"""

from __future__ import annotations



import argparse
import json
import time
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

from omega_engine_governance.contracts.oeags_bijection_residual import (
    ResidualRow,
    build_oeags_packet,
)

_PY_PKG = Path(__file__).resolve().parent
_REPO = _PY_PKG.parents[1]

DEFAULT_LEDGER_DIR = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-oeags-s2"
    / "evidence"
    / "oeags"
)
DEFAULT_LEDGER = DEFAULT_LEDGER_DIR / "watch_residuals.ndjson"
DEFAULT_C2S4 = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s4"
    / "evidence"
    / "c2s4_residual_open.ndjson"
)
DEFAULT_C3S3_INDEX = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-003-s3"
    / "evidence"
    / "review_status_index_c3s3.json"
)


@dataclass
class WatchTickReport:
    authority_effect: str = "None"
    mode: str = "watch"
    tick: int = 0
    generated_at: str = ""
    rows_appended: int = 0
    rows_seen: int = 0
    sources: list[str] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Watch mode is detect+ledger only",
            "Does not rewrite contracts or git commit",
            "Does not mint GlobalGreen or AuthorityEffect",
            "Opt-in local/interval only — not unattended production autonomy",
        ]
    )

    def to_text(self) -> str:
        lines = [
            "OEAGS-S2 watch tick report",
            f"authority_effect: {self.authority_effect}",
            f"mode: {self.mode}",
            f"tick: {self.tick}",
            f"generated_at: {self.generated_at}",
            f"rows_seen: {self.rows_seen}",
            f"rows_appended: {self.rows_appended}",
            f"sources: {', '.join(self.sources)}",
            "",
            "nonclaims:",
        ]
        for n in self.nonclaims:
            lines.append(f"  - {n}")
        lines.append("")
        return "\n".join(lines)


def _now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _row_key(r: ResidualRow) -> str:
    return f"{r.code}|{r.disposition}|{r.path}|{r.detail}|{r.source}"


def load_ledger_keys(ledger_path: Path) -> set[str]:
    keys: set[str] = set()
    if not ledger_path.is_file():
        return keys
    for line in ledger_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        try:
            d = json.loads(line)
            keys.add(
                f"{d.get('code')}|{d.get('disposition')}|{d.get('path')}|{d.get('detail')}|{d.get('source')}"
            )
        except json.JSONDecodeError:
            continue
    return keys


def append_rows(ledger_path: Path, rows: Iterable[ResidualRow]) -> int:
    """Append-only. Never rewrites prior lines. Returns count newly written."""
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    existing = load_ledger_keys(ledger_path)
    new_lines: list[str] = []
    for r in rows:
        k = _row_key(r)
        if k in existing:
            continue
        existing.add(k)
        # stamp watch metadata without mutating ResidualRow fields used as key
        payload = asdict(r)
        payload["watched_at"] = _now()
        payload["authority_effect"] = "None"
        new_lines.append(json.dumps(payload, ensure_ascii=False))
    if new_lines:
        with ledger_path.open("a", encoding="utf-8") as f:
            for ln in new_lines:
                f.write(ln + "\n")
    return len(new_lines)


def collect_from_bijection() -> list[ResidualRow]:
    pkt = build_oeags_packet(mode="watch")
    return list(pkt.residuals)


def collect_from_c2s4_ndjson(path: Path | None = None) -> list[ResidualRow]:
    path = path or DEFAULT_C2S4
    if not path.is_file():
        return []
    rows: list[ResidualRow] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        d = json.loads(line)
        rows.append(
            ResidualRow(
                code=str(d.get("code") or "DEV-UNCONTRACTED"),
                disposition=str(d.get("disposition") or "OPEN"),
                detail=str(d.get("detail") or ""),
                path=str(d.get("path") or ""),
                source=str(d.get("source") or "c2s4_residual"),
            )
        )
    return rows


def collect_from_c3s3_index(path: Path | None = None) -> list[ResidualRow]:
    """Diagnostic: admitted-batch presence only — does NOT rewrite math YAML.

    Emits a single OPEN residual if the sidecar index is missing (honesty gap),
    and PARTIAL if admitted count is zero after C3-S3 land expectation.
    Does not enumerate all suspect math files (other convos own math corpus).
    """
    path = path or DEFAULT_C3S3_INDEX
    if not path.is_file():
        return [
            ResidualRow(
                code="DEV-CORPUS",
                disposition="OPEN",
                detail="C3-S3 review_status_index sidecar missing",
                path=str(path),
                source="c3s3_index",
            )
        ]
    data = json.loads(path.read_text(encoding="utf-8"))
    entries = data.get("entries") or {}
    admitted = sum(1 for v in entries.values() if str(v) == "admitted")
    if admitted == 0:
        return [
            ResidualRow(
                code="DEV-THEATER",
                disposition="PARTIAL",
                detail="C3-S3 index present but admitted count is 0",
                path=str(path),
                source="c3s3_index",
            )
        ]
    # Healthy: no residual spam of remaining suspects (math ownership elsewhere)
    return []


def collect_all(
    include_bijection: bool = True,
    include_c2s4: bool = True,
    include_c3s3: bool = True,
    c2s4_path: Path | None = None,
    c3s3_path: Path | None = None,
) -> tuple[list[ResidualRow], list[str]]:
    rows: list[ResidualRow] = []
    sources: list[str] = []
    if include_bijection:
        rows.extend(collect_from_bijection())
        sources.append("bijection")
    if include_c2s4:
        rows.extend(collect_from_c2s4_ndjson(c2s4_path))
        sources.append("c2s4")
    if include_c3s3:
        rows.extend(collect_from_c3s3_index(c3s3_path))
        sources.append("c3s3_index")
    return rows, sources


def run_tick(
    tick: int = 0,
    ledger_path: Path | None = None,
    include_bijection: bool = True,
    include_c2s4: bool = True,
    include_c3s3: bool = True,
    c2s4_path: Path | None = None,
    c3s3_path: Path | None = None,
) -> WatchTickReport:
    ledger_path = ledger_path or DEFAULT_LEDGER
    rows, sources = collect_all(
        include_bijection=include_bijection,
        include_c2s4=include_c2s4,
        include_c3s3=include_c3s3,
        c2s4_path=c2s4_path,
        c3s3_path=c3s3_path,
    )
    appended = append_rows(ledger_path, rows)
    return WatchTickReport(
        tick=tick,
        generated_at=_now(),
        rows_appended=appended,
        rows_seen=len(rows),
        sources=sources,
    )


def run_interval(
    interval_s: float,
    max_ticks: int,
    ledger_path: Path | None = None,
    **collect_kwargs: Any,
) -> list[WatchTickReport]:
    """Opt-in local loop. max_ticks must be finite (tests + safe default)."""
    if max_ticks < 1:
        raise ValueError("max_ticks must be >= 1")
    if interval_s < 0:
        raise ValueError("interval_s must be >= 0")
    reports: list[WatchTickReport] = []
    for i in range(max_ticks):
        reports.append(run_tick(tick=i + 1, ledger_path=ledger_path, **collect_kwargs))
        if i + 1 < max_ticks and interval_s > 0:
            time.sleep(interval_s)
    return reports


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="OEAGS-S2 watch residual ledger (detect+append only)"
    )
    p.add_argument(
        "--mode",
        choices=("tick", "watch"),
        default="tick",
        help="tick=one sample; watch=interval loop with finite max-ticks",
    )
    p.add_argument("--interval-s", type=float, default=0.0)
    p.add_argument(
        "--max-ticks",
        type=int,
        default=1,
        help="finite bound (required for watch; default 1)",
    )
    p.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER)
    p.add_argument("--report", type=Path, default=None)
    p.add_argument("--no-bijection", action="store_true")
    p.add_argument("--no-c2s4", action="store_true")
    p.add_argument("--no-c3s3", action="store_true")
    p.add_argument("--c2s4", type=Path, default=None)
    p.add_argument("--c3s3-index", type=Path, default=None)
    args = p.parse_args(argv)

    kwargs = dict(
        include_bijection=not args.no_bijection,
        include_c2s4=not args.no_c2s4,
        include_c3s3=not args.no_c3s3,
        c2s4_path=args.c2s4,
        c3s3_path=args.c3s3_index,
    )

    try:
        if args.mode == "tick":
            reports = [run_tick(tick=1, ledger_path=args.ledger, **kwargs)]
        else:
            reports = run_interval(
                interval_s=args.interval_s,
                max_ticks=args.max_ticks,
                ledger_path=args.ledger,
                **kwargs,
            )
    except (OSError, ValueError, FileNotFoundError) as e:
        print(f"oeags watch: FAILURE: {e}")
        return 1

    text = "\n".join(r.to_text() for r in reports)
    print(text)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


