"""Replay the genome, edge, and precedent operations in one fresh local store."""
from replay import Case, content_id, refused, run, success

VERSION = "v005"


def gid(text):
    return content_id("woland-v005-genome", text.encode("utf-8"))


def cases(_profile):
    a, b = "é\nα", "e\u0301\nα"
    first, second = gid(a), gid(b)
    record = {"op": "record", "text": a}
    edge = {"op": "edge", "from": first, "to": second}
    weight = {"numerator": 0, "denominator": 1}
    prior = {"op": "precedent", "genome_id": first, "citation": "paper §3", "weight": weight}

    def ok(label, body, row, count):
        return Case(label, VERSION, "genome", body, success(row, causal_edge_count=count))

    def bad(label, body, error):
        return Case(label, VERSION, "genome", body, refused(error), 1)

    return [
        Case("older_command", "v004", "genome", record, {"ok": False, "error": "unknown command: genome"}, 1),
        ok("first_genome", record, {**record, "genome_id": first}, 0),
        ok("repeat", record, {**record, "genome_id": first}, 0),
        ok("distinct_bytes", {"op": "record", "text": b}, {"op": "record", "text": b, "genome_id": second}, 0),
        bad("self_edge", {**edge, "to": first}, "SELF_EDGE"),
        bad("unknown_endpoint", {**edge, "to": "op_" + "0" * 64}, "UNKNOWN_GENOME"),
        ok("precedent_without_edge", prior, prior, 0),
        ok("real_edge", edge, edge, 1),
        bad("nonzero_weight", {**prior, "weight": {"numerator": 1, "denominator": 1}}, "ZERO_WEIGHT_REQUIRED"),
        bad("float_weight", {**prior, "weight": 0.0}, "ZERO_WEIGHT_REQUIRED"),
        bad("supplied_count", {**prior, "causal_edge_count": 2}, "extra property: causal_edge_count"),
        ok("count_after_refusals", prior, prior, 1),
        bad("missing_before_extra", {"op": "record", "bogus": 1}, "missing property: text"),
        bad("empty_bytes", {"op": "record", "text": ""}, "EMPTY_GENOME"),
    ]


def validate(case, payload):
    row = payload.get("row")
    if isinstance(row, dict) and row.get("op") == "record":
        text = row.get("text")
        if not isinstance(text, str) or gid(text) != row.get("genome_id"):
            return [case.label + ": genome id differs from returned bytes"]
    return []


def self_cases():
    rows = cases("offline")
    return rows[1], rows[4], lambda reply: reply["row"].update(text="substituted")


if __name__ == "__main__":
    run(__file__, VERSION, cases, validate, self_cases)
