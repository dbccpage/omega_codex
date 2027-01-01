"""Check the structured payload and record its exact scope."""
from dataclasses import asdict
from typing import Any

from .finite import CheckError, check_all, check_fin
from .ledger import canonical
from .symbol_game import (
    check_antibody, check_composition, check_factorization, check_rewrite, parse_inscription,
    run_two_rule_step,
)

CHECKS = {
    "factorization": "reports, readouts (objects from input names to string results)",
    "wire": "dialect (g38 or legacy), wire (string)",
    "rewrite": "before, after (input names to string results), mapping (before names to after names)",
    "antibody": "trigger and control (rewrite payloads with the same before and mapping)",
    "compose": "before, middle, after (readout tables), first and second (maps with the shared middle)",
    "fin": "n (1..8), optional rel/pred/map/const dictionaries, hold and fail formula lists",
    "all": "n (1..3), optional rel/pred/map/const lists of names, hyp list and goal formula",
}


def check_payload(check: dict[str, Any] | None) -> dict[str, Any]:
    if check is None:
        return {"status": "unverified"}
    kind, payload = check["kind"], check["payload"]
    try:
        if kind == "factorization" and set(payload) == {"reports", "readouts"}:
            result = check_factorization(payload["reports"], payload["readouts"])
            branch, _ = run_two_rule_step(not result.factors, lambda: None, lambda: None)
            return {"status": "checked", "scope": "finite table on realized reports",
                    "two_rule_branch_on_this_table": branch,
                    "factors": result.factors,
                    "collision": asdict(result.collision) if result.collision else None}
        if kind == "rewrite" and set(payload) == {"before", "after", "mapping"}:
            return {"status": "checked", "scope": "protected readout on the supplied input table",
                    **check_rewrite(**payload)}
        if kind == "antibody" and set(payload) == {"trigger", "control"}:
            return {"status": "checked", "scope": "one trigger and control for protected readout loss",
                    **check_antibody(**payload)}
        if kind == "compose" and set(payload) == {"before", "middle", "after", "first", "second"}:
            return {"status": "checked", "scope": "two finite rewrites and their composite",
                    **check_composition(**payload)}
        if kind == "wire" and set(payload) == {"dialect", "wire"}:
            return {"status": "checked", "scope": "one raw inscription",
                    "result": parse_inscription(**payload)}
        if kind in ("fin", "all"):
            result = {"fin": check_fin, "all": check_all}[kind](canonical(payload))
            return {"status": "checked", **result}
        return {"status": "refused", "detail": "unsupported checker or payload fields"}
    except (CheckError, ValueError, TypeError, KeyError, RecursionError) as error:
        return {"status": "refused", "detail": str(error)[:300]}
