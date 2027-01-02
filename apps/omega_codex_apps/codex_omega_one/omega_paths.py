"""Compare two parallel paths on a single agreed OmegaOne edge."""

import json
import sys

from omegaone import accepts, unique_fields


def path_on_edge(vertices, ends):
    if not isinstance(vertices, list) or not vertices:
        return False
    if any(type(vertex) is not int or vertex not in ends for vertex in vertices):
        return False
    return all(left != right for left, right in zip(vertices, vertices[1:]))


def compare(record):
    if not isinstance(record, dict) or set(record) != {"sheets", "reading", "left", "right"}:
        return "refused"
    if record["reading"] not in ("endpoint", "history"):
        return "refused"
    sheets = record["sheets"]
    if not accepts({"claim": "edge", "sheets": sheets}):
        return "refused"

    ends = sheets[0]["edge"]
    left, right = record["left"], record["right"]
    if not path_on_edge(left, ends) or not path_on_edge(right, ends):
        return "refused"
    if left[0] != right[0] or left[-1] != right[-1]:
        return "refused"
    if record["reading"] == "endpoint" or left == right:
        return "equal"
    return "different"


def main():
    try:
        receipt = json.load(sys.stdin, object_pairs_hook=unique_fields)
        result = compare(receipt)
    except (ValueError, RecursionError):
        result = "refused"
    print(result)
    return int(result == "refused")


if __name__ == "__main__":
    sys.exit(main())
