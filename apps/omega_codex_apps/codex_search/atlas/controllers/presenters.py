"""Controller presenters mapping ROP Results and Refusals to Python or CLI boundaries."""

from __future__ import annotations

import json
import sys
from typing import Any, NoReturn, TypeVar

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Refusal, Result

T = TypeVar("T")


def unwrap_or_value_error(result: Result[T, Refusal]) -> T:
    """Bridge an ROP Result into legacy Python callers expecting ValueError on failure."""
    if result.is_err:
        raise ValueError(result.unwrap_err().message)
    return result.unwrap()


def emit_json_result(payload: Any, compact: bool = False) -> None:
    print(json.dumps(payload, indent=None if compact else 2, ensure_ascii=False))


def exit_with_refusal(refusal: Refusal, exit_code: int = 1) -> NoReturn:
    print(f"[{refusal.code_str}] {refusal.message}", file=sys.stderr)
    raise SystemExit(exit_code)
