"""One auxiliary-query law for public admission and the hand ledger.

AuthorityEffect: None.

A declaration is a query id, plus an optional scope and baseline. A sample is
applicable only when its scope is ``every_prefix`` or its terminal flag is
exactly true. Malformed declarations and samples raise ``ValueError``.
"""

from __future__ import annotations

import json
from dataclasses import dataclass


@dataclass(frozen=True)
class AuxiliaryDeclaration:
    query_id: str
    scope: str | None
    baseline: object
    has_baseline: bool


def declarations_from(raw_list: object) -> tuple[AuxiliaryDeclaration, ...]:
    if type(raw_list) is not list:
        raise ValueError("auxiliary declarations must be a list")
    result: list[AuxiliaryDeclaration] = []
    for raw in raw_list:
        item = {"query_id": raw} if type(raw) is str else raw
        if (
            type(item) is not dict
            or type(item.get("query_id")) is not str
            or not item["query_id"]
            or ("scope" in item and item["scope"] not in ("endpoint", "every_prefix"))
        ):
            raise ValueError("malformed auxiliary query declaration")
        has_baseline = "baseline" in item
        result.append(
            AuxiliaryDeclaration(
                query_id=item["query_id"],
                scope=item["scope"] if "scope" in item else None,
                baseline=item["baseline"] if has_baseline else None,
                has_baseline=has_baseline,
            )
        )
    return tuple(result)


def require_samples(samples: object) -> list[dict]:
    if type(samples) is not list:
        raise ValueError("auxiliary samples must be a list")
    for sample in samples:
        if type(sample) is not dict:
            raise ValueError("auxiliary sample must be an object")
    return samples


def _canonical(value: object) -> str:
    try:
        return json.dumps(
            value,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=False,
            allow_nan=False,
        )
    except (TypeError, ValueError) as exc:
        raise ValueError("auxiliary baseline is not canonical JSON") from exc


def matches(declaration: AuxiliaryDeclaration, sample: dict) -> bool:
    if type(sample) is not dict:
        raise ValueError("auxiliary sample must be an object")
    if sample.get("query_id") != declaration.query_id:
        return False
    if declaration.scope is not None and sample.get("scope") != declaration.scope:
        return False
    if declaration.has_baseline and _canonical(sample.get("baseline")) != _canonical(declaration.baseline):
        return False
    return True


def applicable(sample: dict) -> bool:
    if type(sample) is not dict:
        raise ValueError("auxiliary sample must be an object")
    return sample.get("scope") == "every_prefix" or sample.get("terminal") is True
