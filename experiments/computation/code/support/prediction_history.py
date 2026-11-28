"""Pinned source and receipt helpers for prediction history."""
from custody import require


RECORD = "derivations/prediction_history_evidence.json"


LEAN_SOURCE = "code/PredictionAndHistory.lean"


RUST_SOURCE = "code/prediction_and_history.rs"


CONTROLS = {
    "CMP-019": ["changing_either_endpoint_changes_the_dyadic_answer", "eight_cell_ring_needs_zero_queries_at_four"],
    "CMP-020": ["endpoint_and_label_counts_can_agree_while_costs_differ"],
    "CMP-021": ["finite_stages_cover_the_chosen_descriptions"],
}


GROUPS = {"Prediction": "CMP-019", "History": "CMP-020", "RuleStages": "CMP-021"}


ARCHIVE = (
    ("code/ca_shortcut_and_hierarchy.py", "evidence/irreducibility_receipt.json"),
    ("code/multiway_causal_check.py", "evidence/multiway_receipt.json"),
)


def theorem_names(source):
    names = {}
    namespace = []
    for line in source.splitlines():
        words = line.split()
        if line.startswith("namespace "):
            namespace.append(words[1])
        elif line.startswith("end "):
            require(namespace.pop() == words[1], line)
        elif line.startswith("theorem "):
            name = ".".join([*namespace, words[1]])
            names[name] = GROUPS[namespace[-1]]
    require(not namespace and set(names.values()) == set(CONTROLS), "incomplete theorem groups")
    return names
