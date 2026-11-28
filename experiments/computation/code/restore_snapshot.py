"""Materialize missing frozen research inputs from verified local Git objects."""
import json
from custody import ROOT, resolve_sources


def materialize(graph, sources):
    """Return the number of exact files restored into the configured cache."""
    return resolve_sources(sources)


if __name__ == "__main__":
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    print("Restored", materialize(graph, rows), "hash-verified files in the temporary snapshot cache.")
