"""Domain checks for grid patterns."""
from custody import digest
from custody import require
from support.grid_patterns import STATEMENT
from support.grid_patterns import pinned_sources


NOTE = "derivations/grid_patterns.md"


RECORD = "derivations/grid_patterns.json"


LEAN = "code/GridPatterns.lean"


RUST = "code/grid_patterns.rs"


GROUPS = {
    "groundwork": ["Groundwork/Grid/" + n for n in ("Defs", "Expand", "RowNet", "Grid", "Size")],
    "grid": ["Eight/SecLevel_" + n for n in ("GridDefs", "Grid", "GridWords")],
    "crossing": ["Eight/SecCrossing_" + n for n in ("PolyDefs", "FactDefs", "LemPieces", "Identity", "Blocks", "PiecesAC")],
    "appendix": ["Eight/App_Pieces", "Eight/App_Rate"],
    "level": ["Eight/Level/" + n for n in ("Defs", "Arith", "Pieces", "Cert", "Min", "Presents", "End", "SecPseudocode")],
    "limit": ["Eight/SecLevel_EStar", "Eight/SecPseudocode_Levels"],
}


MODULES = sorted(n for group in GROUPS.values() for n in group)


ROUTES = {
    "CMP-009": ["Eight/SecLevel_GridWords", "Groundwork/Grid/Grid", "Eight/SecCrossing_Blocks"],
    "CMP-013": ["Groundwork/Grid/Size", "Eight/Level/Min", "Eight/Level/Defs", "Eight/Level/Arith",
                "Eight/Level/Cert", "Eight/Level/Presents"],
    "CMP-018": ["Groundwork/Grid/Expand", "Eight/SecCrossing_Identity", "Eight/SecCrossing_Blocks",
                "Eight/SecCrossing_PiecesAC", "Eight/SecLevel_Grid"],
    "CMP-022": ["Groundwork/Grid/Defs", "Groundwork/Grid/RowNet", "Eight/SecCrossing_FactDefs", "Eight/Level/Pieces"],
    "CMP-029": MODULES,
}


def inputs(root, graph, sources):
    result, attribution = pinned_sources(root, graph, sources, [*MODULES, STATEMENT], NOTE, "grid_pattern_reading")
    routes = {}
    for n in graph["nodes"]:
        data = n.get("supplemental_evidence", {}).get("grid_patterns")
        if n["id"] not in ROUTES:
            require(data is None, n["id"])
            continue
        ids = sorted(result[m]["id"] for m in [*ROUTES[n["id"]], STATEMENT])
        require(isinstance(data, dict) and data["source_refs"] == ids and set(ids) <= set(n["source_refs"])
                and NOTE in n["review_notes"] and data["review_note"] == NOTE and data["receipt"] == RECORD
                and data["authority_effect"] == "None" and data["scope"].strip(), n["id"])
        routes[n["id"]] = data
    require(set(routes) == set(ROUTES) and graph["grid_patterns"] == RECORD, RECORD)
    local = [NOTE, LEAN, RUST, "code/check_grid_patterns.py", "code/check_lean_package.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {**attribution, "sources": result, "routes": routes,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in local}}
