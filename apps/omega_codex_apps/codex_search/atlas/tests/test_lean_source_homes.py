import json

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.edition_rules import build_dag_inventory_rows


def test_shared_lean_home_keeps_both_origins_and_the_native_owner():
    current = "fm/lean/U1/Archive/Derivation/Example.lean"
    sources = ["dag/derivations/01_pregenesis/Example.lean", "dag/derivations/integration/Run.lean"]
    entries = {current: ("100644", "blob-id", 10), "fm/lean/Other.lean": ("100644", "unrelated", 12)}
    layout = "previous_path\tcurrent_path\tprevious_git_blob\tkind\n"
    layout += "".join(f"{old}\t{current}\tblob-id\tlean-source\n" for old in sources)
    dag = {"nodes": [{"id": "DER-1", "artifacts": {"doc_refs": [current]}}]}
    result = build_dag_inventory_rows(layout, entries, dag).unwrap()
    assert len(result) == 1
    assert result[0].path == current
    assert json.loads(result[0].previous_paths_json) == sources
    assert result[0].topic == "01_pregenesis, integration"
    assert result[0].native_artifact_owners == "DER-1"
