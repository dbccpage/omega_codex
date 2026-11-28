"""Domain checks for stack projection."""
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_stack_projection(root, graph, sources):
    from support.stack_projection import LEAN as stack_LEAN
    from support.stack_projection import NOTE as stack_NOTE
    from support.stack_projection import RECORD as stack_RECORD
    from support.stack_projection import RING_LEAN as stack_RING_LEAN
    from support.stack_projection import RING_RUST as stack_RING_RUST
    from support.stack_projection import RING_TESTS as stack_RING_TESTS
    from support.stack_projection import RING_THEOREMS as stack_RING_THEOREMS
    from support.stack_projection import RUST as stack_RUST
    from support.stack_projection import TESTS as stack_TESTS
    from support.stack_projection import THEOREMS as stack_THEOREMS
    from custody import digest as stack_digest
    from support.stack_projection import source_evidence as stack_source_evidence

    record = read_json(root / graph["stack_projection_evidence"])
    reviewed, archived = stack_source_evidence(graph, sources)
    if (record["authority_effect"] != "None" or record["reviewed_sources"] != reviewed
            or record["archived_core_modules"] != archived
            or record["guide_revision"] != graph["guide"]["repository_revision"]
            or record["external_revision"] != read_json(root / graph["external_complexity_evidence"])["revision"]):
        raise ValueError("stack projection source or receipt differs")
    if (set(record["axioms_by_declaration"]) != ({"StackProjection." + n for n in stack_THEOREMS}
            | {"IsingCycle." + n for n in stack_RING_THEOREMS})
            or record["rust_tests"] != stack_TESTS + stack_RING_TESTS
            or any(set(xs) - {"propext", "Quot.sound"} for xs in record["axioms_by_declaration"].values())):
        raise ValueError("stack projection declaration or control coverage differs")
    local = {stack_LEAN, stack_RUST, stack_RING_LEAN, stack_RING_RUST, "code/check_stack_projection.py", "code/check_lean_package.py"}
    if set(record["local_sha256"]) != local or any(
            stack_digest((root / p).read_bytes()) != h for p, h in record["local_sha256"].items()):
        raise ValueError("stack projection replay source differs")
    affected = {"CMP-008", "CMP-013", "CMP-016", "CMP-022", "CMP-029"}
    actual = {n["id"] for n in graph["nodes"] if "stack_projection" in n.get("supplemental_evidence", {})}
    if actual != affected:
        raise ValueError("stack projection node coverage differs")
    for n in graph["nodes"]:
        if n["id"] in affected:
            entry = n["supplemental_evidence"]["stack_projection"]
            if (entry["receipt"] != stack_RECORD or entry["review_note"] != stack_NOTE
                    or entry["authority_effect"] != "None" or not entry["scope"]):
                raise ValueError(n["id"])
    return len(stack_THEOREMS) + len(stack_RING_THEOREMS)
