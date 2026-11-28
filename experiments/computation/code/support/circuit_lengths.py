"""Pinned source and receipt helpers for circuit lengths."""
from collections import deque


REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


def paths_from(root_id, entries):
    paths = {root_id: [entries[root_id]["module"]]}
    todo = deque([root_id])
    while todo:
        current = todo.popleft()
        for site in entries[current]["imports"]:
            target = site["target"]
            if target in entries and target not in paths:
                paths[target] = [*paths[current], entries[target]["module"]]
                todo.append(target)
    return paths
