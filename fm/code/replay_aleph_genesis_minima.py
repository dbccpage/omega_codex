"""Replay bounded Genesis Challenge 3 from its sealed engine and certificate.

The original engine enumerates canonical encoded deltas at item counts 0, 1
and 2. New forms have positive arity at most 2, datum and form indices come
from the base and the items in the delta, and the requested pair is marked
before quotienting by the implemented regime isomorphism.
"""

import json
import sys
from pathlib import Path


ORIGINAL = (
    Path(__file__).resolve().parents[2]
    / "atlas/papers/008_proposal_fidelity_protocol/pfp"
    / "011_recreated_demos_and_proposal_fidelity_evidence/code/native_genesis_g01/original"
)


def main() -> None:
    sys.path.insert(0, str(ORIGINAL / "code"))
    from derivation import candidates, engine, model

    recorded = json.loads((ORIGINAL / "artifacts/challenges.json").read_text())["challenge3"]
    bounds = candidates.Bounds(max_items=2, max_arity=2)
    results = {}
    for reading in engine.READINGS:
        report = engine.challenge3_report(reading, bounds)
        if report != recorded[reading.name]:
            raise ValueError(f"{reading.name}: replay differs from the full sealed certificate")

        base = model.replay(reading.genesis)
        layer_sizes = []
        solutions = set()
        for cost in range(bounds.max_items + 1):
            layer = list(candidates.iter_full_deltas(base, cost, bounds))
            layer_sizes.append(len(layer))
            solutions.update(
                delta for delta in layer if candidates.response_valid_naive(base, reading.target, delta)
            )
        item_min = min(map(candidates.mu1, solutions))
        lex_min = min(map(candidates.mu2, solutions))
        for measure, price, value in (
            ("mu1", candidates.mu1, item_min),
            ("mu2", candidates.mu2, lex_min),
        ):
            full = {delta for delta in solutions if price(delta) == value}
            pruned = candidates.min_responses(base, reading.target, measure, bounds)
            if pruned is None or full != set(pruned.deltas):
                raise ValueError(f"{reading.name}/{measure}: exhaustive and pruned minima differ")
        results[reading.name] = {
            "target": list(reading.target),
            "candidates_by_item_count": layer_sizes,
            "valid_item_minimizers": report["mu1"]["valid_deltas_at_minimum"],
            "item_minimum": item_min,
            "item_class_sizes": [row["class_size"] for row in report["mu1"]["iso_classes"]],
            "lex_minimum": list(lex_min),
            "lex_class_sizes": [row["class_size"] for row in report["mu2"]["iso_classes"]],
        }
    output = {"max_items": bounds.max_items, "max_arity": bounds.max_arity, "readings": results}
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
