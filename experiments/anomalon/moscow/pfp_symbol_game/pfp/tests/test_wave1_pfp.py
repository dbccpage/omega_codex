"""Wave 1 Topic 2 (pfp) verification tests.

AuthorityEffect: None.
GenesisEffect: None.
"""

from __future__ import annotations

from decimal import Decimal
import ast
import importlib.util
import json
import math
import os
import pathlib
import re
import sys

from pydantic import ValidationError
import pytest
import yaml

PFP_TOPIC_DIR = pathlib.Path(__file__).resolve().parents[1]
REPO_ROOT = pathlib.Path(__file__).resolve().parents[6]
MANIFEST_PATH = PFP_TOPIC_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = PFP_TOPIC_DIR / "contracts.py"

FORBIDDEN_HYPE_WORDS: tuple[str, ...] = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

EXPECTED_OWNED_PFP_PATHS: tuple[str, ...] = (
    "experiments/pfp/pfp",
    "experiments/pfp/pfp_lab",
    "experiments/pfp/contracts",
    "experiments/pfp/workflows",
    "experiments/pfp/experiments",
    "experiments/pfp/lean4",
    "experiments/pfp/dag",
    "experiments/pfp/tests",
    "experiments/pfp/pfp_data",
    "experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md",
    "experiments/pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md",
    "experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md",
    "experiments/pfp/pfp_core/fidelity.py",
    "experiments/pfp/pfp_core/funnel_v1rc.py",
    "experiments/pfp/pfp_core/legacy_importer.py",
    "experiments/pfp/pfp_core/llm_mechanisms.py",
    "experiments/pfp/pfp_core/normalize.py",
    "experiments/pfp/pfp_core/outer_loop_v1rc.py",
    "experiments/pfp/pfp_core/release_surface_v1rc.py",
    "experiments/pfp/pfp_core/sequential_ablation_v1rc.py",
)

_contracts_spec = importlib.util.spec_from_file_location("wave1_pfp_contracts", CONTRACTS_PATH)
assert _contracts_spec is not None and _contracts_spec.loader is not None
_contracts_mod = importlib.util.module_from_spec(_contracts_spec)
sys.modules["wave1_pfp_contracts"] = _contracts_mod
_contracts_spec.loader.exec_module(_contracts_mod)

CanonicalJsonProfileV1 = _contracts_mod.CanonicalJsonProfileV1
MAX_SAFE_JCS_INTEGER = _contracts_mod.MAX_SAFE_JCS_INTEGER
RefusalError = _contracts_mod.RefusalError
StimulusProjectionV1 = _contracts_mod.StimulusProjectionV1


def _count_regular_files(rel_path: str, excluded_subpaths: tuple[str, ...] = ()) -> int:
    target = REPO_ROOT / rel_path
    if not target.exists():
        return 0
    if target.is_file():
        return 1
    excluded_abs = {
        os.path.normcase(os.path.abspath(REPO_ROOT / sub)) for sub in excluded_subpaths
    }
    total = 0
    stack = [os.path.abspath(target)]
    while stack:
        current = stack.pop()
        base_name = os.path.basename(current)
        if base_name in {"__pycache__", ".pytest_cache"}:
            continue
        with os.scandir(current) as it:
            for entry in it:
                norm_entry = os.path.normcase(entry.path)
                if norm_entry in excluded_abs:
                    continue
                if entry.is_dir(follow_symlinks=False):
                    stack.append(entry.path)
                elif entry.is_file(follow_symlinks=False) and not entry.name.endswith(".pyc"):
                    total += 1
    return total


def test_decomposition_manifest_schema_exact_paths_and_disk_counts() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "pfp"
    assert manifest["tier"] == "tier1"
    assert manifest["authority_effect"] == "None"
    assert manifest["genesis_effect"] == "None"
    assert set(manifest["terms"].keys()) == {"holds_on", "supplies_terms"}

    owned_pfp = manifest["owned_pfp_paths"]
    assert [entry["path"] for entry in owned_pfp] == list(EXPECTED_OWNED_PFP_PATHS)

    for entry in owned_pfp:
        rel_path = entry["path"]
        target = REPO_ROOT / rel_path
        assert target.exists(), f"missing owned_pfp_paths entry: {rel_path}"
        excludes = tuple(sub["path"] for sub in entry.get("excluded_subpaths", []))
        actual_count = _count_regular_files(rel_path, excludes)
        assert actual_count == entry["file_count"], (
            f"file_count mismatch for {rel_path}: manifest={entry['file_count']} disk={actual_count}"
        )
        assert entry["disposition"]

        if rel_path == "experiments/pfp/pfp":
            assert set(excludes) == {
                "experiments/pfp/pfp/ffi.py",
                "experiments/pfp/pfp/domain/immune",
            }
            for sub in entry["excluded_subpaths"]:
                assert (REPO_ROOT / sub["path"]).exists()
                assert _count_regular_files(sub["path"]) == sub["file_count"]

        if rel_path == "experiments/pfp/pfp_data":
            part = entry["custody_partition"]
            assert (part["kept"], part["expanded_updated"], part["rejected"]) == (7, 9, 19)
            assert part["kept"] + part["expanded_updated"] + part["rejected"] == 35
            yaml_files = list((REPO_ROOT / rel_path).glob("*.yaml"))
            md_files = list((REPO_ROOT / rel_path).glob("*.md"))
            assert len(yaml_files) == 5
            assert len(md_files) == 30
            sub = part["pciv_read_only_subset"]
            assert (
                sub["yaml_seeds"],
                sub["verified_md_witnesses"],
                sub["compiler_failure_md_witnesses"],
                sub["prompt_lineage_roots"],
            ) == (5, 2, 2, 7)

    expected_woland = [
        "experiments/anomalon/woland/07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md",
        "experiments/anomalon/woland/08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md",
        "experiments/anomalon/woland/design/01_MODERN_SYMBOL_GAME_PFP.md",
        "experiments/anomalon/woland/design/P1_MODERN_SYMBOL_GAME_PFP.md",
    ]
    assert [e["path"] for e in manifest["owned_woland_paths"]] == expected_woland
    for entry in manifest["owned_woland_paths"]:
        assert (REPO_ROOT / entry["path"]).is_file()
        assert _count_regular_files(entry["path"]) == entry["file_count"] == 1

    expected_world_b = [
        "code/rust/runtime/symbol_host_runtime",
        "code/rust/protocol/pfp_operads",
    ]
    assert [e["path"] for e in manifest["world_b_rust_owners"]] == expected_world_b
    for entry in manifest["world_b_rust_owners"]:
        assert (REPO_ROOT / entry["path"]).is_dir()
        assert _count_regular_files(entry["path"]) == entry["file_count"]

    expected_world_c = [
        "code/rust/anomalon/omega_engine/crates_rs/omega_symbol_game_runtime",
        "code/rust/anomalon/omega_engine/crates_rs/omega_symbol_game",
        "code/rust/anomalon/omega_engine/crates_rs/omega_context_verify",
        "code/rust/anomalon/omega_engine/crates_rs/omega_replay",
    ]
    assert [e["path"] for e in manifest["world_c_rust_references"]] == expected_world_c
    for entry in manifest["world_c_rust_references"]:
        assert entry["tag"] == "[UNCOMPILED_UNVERIFIED]"
        if entry["status"] == "ABSENT_ON_DISK":
            assert not (REPO_ROOT / entry["path"]).exists()
            assert entry["file_count"] == 0
            assert (REPO_ROOT / "code/rust/anomalon/crates_rs/tests/omega_replay").is_dir()
        else:
            assert (REPO_ROOT / entry["path"]).exists()
            assert _count_regular_files(entry["path"]) == entry["file_count"]

    for dep in manifest["read_only_dependencies"]:
        assert (REPO_ROOT / dep["path"]).exists(), f"missing read-only dep: {dep['path']}"

    decision_ids = {item["id"] for item in manifest["open_decisions"]}
    assert {
        "D-01",
        "D-02",
        "D-03",
        "D-04",
        "D-05",
        "D-wo_005-1",
        "C-01",
        "C-02",
        "C-03",
        "C-04",
        "W-02",
        "W-03",
        "W-04",
    } <= decision_ids

    neg_ids = {item["id"] for item in manifest["negative_controls_retained"]}
    assert neg_ids == {"WF52", "WF53", "GUEST_SHOWCASE_V1RC.md", "14.30x"}


def test_stimulus_projection_v1_allowlist_pass_and_refusals() -> None:
    valid_payload = {
        "task_id": "wf01_task_001",
        "attempt_id": "attempt_1",
        "objective": "Compute exact integer sum of input terms.",
        "public_input": {
            "terms": [3, 4, -2],
            "bounds": {"min_sum": -100, "max_sum": 100},
        },
        "answer_schema": {
            "type": "object",
            "properties": {"sum": {"type": "integer"}},
            "required": ["sum"],
        },
    }
    projected = StimulusProjectionV1.project(
        valid_payload,
        allowed_public_input_keys=frozenset({"terms", "bounds"}),
    )
    assert projected.authority_effect == "None"
    assert projected.task_id == "wf01_task_001"
    assert projected.input_sha256 is not None and len(projected.input_sha256) == 64
    assert projected.input_sha256 == projected.compute_input_sha256()

    # Digest verification succeeds on matching hash and refuses on mismatch
    verified = StimulusProjectionV1.project(
        {**valid_payload, "input_sha256": projected.input_sha256},
        verify_digest=True,
    )
    assert verified.input_sha256 == projected.input_sha256
    with pytest.raises(RefusalError) as mismatch_exc:
        StimulusProjectionV1.project(
            {**valid_payload, "input_sha256": "0" * 64},
            verify_digest=True,
        )
    assert mismatch_exc.value.code == "INPUT_SHA256_MISMATCH"

    # Top-level unallowlisted keys refused (both project() and Pydantic model_validate())
    for bad_key, bad_val in (
        ("expected", 5),
        ("ground_truth", {"sum": 5}),
        ("authorized_by", "agent_x"),
        ("omega_provider_secret_headers", {"Authorization": "Bearer secret"}),
        ("api_key", "sk-secret"),
        ("extra_unlisted", "nope"),
    ):
        bad_top = {**valid_payload, bad_key: bad_val}
        with pytest.raises(RefusalError) as exc:
            StimulusProjectionV1.project(bad_top)
        assert exc.value.code == "STIMULUS_KEY_NOT_ALLOWLISTED"
        with pytest.raises(ValidationError):
            StimulusProjectionV1.model_validate(bad_top)

    # Non-None authority_effect refused
    with pytest.raises(RefusalError) as auth_exc:
        StimulusProjectionV1.project({**valid_payload, "authority_effect": "Promote"})
    assert auth_exc.value.code == "AUTHORITY_EFFECT_NON_NONE"

    # Public input key outside caller allowlist refused
    with pytest.raises(RefusalError) as pub_exc:
        StimulusProjectionV1.project(
            valid_payload,
            allowed_public_input_keys=frozenset({"terms"}),
        )
    assert pub_exc.value.code == "PUBLIC_INPUT_KEY_NOT_ALLOWLISTED"

    # Synonym, secret/provider, authority, and nested forbidden keys refused recursively
    nested_forbidden_cases = [
        {"terms": [1, 2], "gold_answer": 3},
        {"nested": {"reference_answer": 5}},
        {"items": [{"expected_output": 5}]},
        {"items": [{"output_expected": 5}]},
        {"provider": {"OMEGA_PROVIDER_SECRET_HEADERS": {"x": "y"}}},
        {"provider": {"api_key": "sk-live"}},
        {"provider": {"Bearer-Token": "tok"}},
        {"meta": {"authorized_by": "host"}},
        {"meta": {"authority_effect": "None"}},
        {"meta": {"rubric": "hidden"}},
        {"meta": {"grading_key": "k"}},
        {"meta": {"held_out_terms": [9]}},
    ]
    for bad_input in nested_forbidden_cases:
        payload_bad = {**valid_payload, "public_input": bad_input}
        with pytest.raises(RefusalError) as nested_exc:
            StimulusProjectionV1.project(payload_bad)
        assert nested_exc.value.code == "FORBIDDEN_NESTED_KEY"
        with pytest.raises(ValidationError):
            StimulusProjectionV1.model_validate(payload_bad)

    # Nested forbidden key inside answer_schema also refused
    bad_schema_payload = {
        **valid_payload,
        "answer_schema": {"type": "object", "properties": {"secret_key": {"type": "string"}}},
    }
    with pytest.raises(RefusalError) as schema_exc:
        StimulusProjectionV1.project(bad_schema_payload)
    assert schema_exc.value.code == "FORBIDDEN_NESTED_KEY"

    # Nested float inside public_input refused
    with pytest.raises(RefusalError) as float_exc:
        StimulusProjectionV1.project({**valid_payload, "public_input": {"weight": 0.1}})
    assert float_exc.value.code == "FLOAT_FORBIDDEN"


def test_canonical_json_profile_v1_exact_serialization_and_float_refusal() -> None:
    omega = CanonicalJsonProfileV1.from_name("omega-canonical-v1")
    jcs = CanonicalJsonProfileV1.from_name("rfc8785-jcs")

    sample = {
        "z": [True, False, None, -7, 42],
        "a": "hello\nworld",
        "nested": {"k": 0},
    }
    omega_text = omega.serialize(sample)
    assert omega_text == (
        '["omega-canonical-v1","mapping",['
        '["omega-canonical-v1","string","builtins"],'
        '["omega-canonical-v1","string","dict"],'
        '["omega-canonical-v1","entry",[["omega-canonical-v1","string","a"],["omega-canonical-v1","string","hello\\nworld"]]],'
        '["omega-canonical-v1","entry",[["omega-canonical-v1","string","nested"],["omega-canonical-v1","mapping",['
        '["omega-canonical-v1","string","builtins"],'
        '["omega-canonical-v1","string","dict"],'
        '["omega-canonical-v1","entry",[["omega-canonical-v1","string","k"],["omega-canonical-v1","int","0"]]]]]]],'
        '["omega-canonical-v1","entry",[["omega-canonical-v1","string","z"],["omega-canonical-v1","list",['
        '["omega-canonical-v1","bool",true],'
        '["omega-canonical-v1","bool",false],'
        '["omega-canonical-v1","null",null],'
        '["omega-canonical-v1","int","-7"],'
        '["omega-canonical-v1","int","42"]]]]]]]'
    )
    assert jcs.serialize(sample) == '{"a":"hello\\nworld","nested":{"k":0},"z":[true,false,null,-7,42]}'
    assert len(omega.sha256(sample)) == 64
    assert len(jcs.sha256(sample)) == 64

    # RFC 8785 UTF-16 code unit ordering: U+1F600 (surrogate 0xD83D) sorts before U+FF00 (0xFF00)
    utf16_sample = {"\uff00": 1, "\U0001f600": 2}
    assert jcs.serialize(utf16_sample) == '{"\U0001f600":2,"\uff00":1}'

    # Bool must not coerce to int, and ints > 2^53-1 are permitted in omega-canonical-v1 but refused in JCS
    big_int = MAX_SAFE_JCS_INTEGER + 1
    assert '"int","9007199254740992"' in omega.serialize({"big": big_int})
    with pytest.raises(RefusalError) as jcs_int_exc:
        jcs.serialize({"big": big_int})
    assert jcs_int_exc.value.code == "INTEGER_OUT_OF_RANGE"

    # Legacy/unknown profiles refused (W-02 4 -> 2 cut)
    for bad_prof in ("sorted_ascii_json", "omega-sorted-json-no-float-v1", "custom"):
        with pytest.raises(RefusalError) as prof_exc:
            CanonicalJsonProfileV1.from_name(bad_prof)
        assert prof_exc.value.code == "UNSUPPORTED_CANONICAL_PROFILE"

    # Reject float, NaN, Inf, and nested floats recursively in both profiles (W-02)
    bad_values = [
        (0.1, "FLOAT_FORBIDDEN"),
        (1.0, "FLOAT_FORBIDDEN"),
        (math.nan, "NON_FINITE_FLOAT"),
        (math.inf, "NON_FINITE_FLOAT"),
        (-math.inf, "NON_FINITE_FLOAT"),
        ({"outer": [{"inner": 0.25}]}, "FLOAT_FORBIDDEN"),
        ({"outer": [{"inner": float("nan")}]}, "NON_FINITE_FLOAT"),
        ({"outer": [float("inf")]}, "NON_FINITE_FLOAT"),
        (Decimal("0.1"), "UNSUPPORTED_JSON_VALUE"),
    ]
    for profile_obj in (omega, jcs):
        for bad_val, expected_code in bad_values:
            with pytest.raises(RefusalError) as val_exc:
                profile_obj.serialize(bad_val)
            assert val_exc.value.code == expected_code


def test_rq_pfp_01_to_03_and_negative_controls_retained() -> None:
    # RQ-PFP-01: driver.rs and prompt_artifact.rs share Open/Closed/Exact colours without f64
    driver_src = (REPO_ROOT / "code/rust/runtime/symbol_host_runtime/driver.rs").read_text(
        encoding="utf-8"
    )
    prompt_artifact_src = (
        REPO_ROOT / "code/rust/runtime/symbol_host_runtime/prompt_artifact.rs"
    ).read_text(encoding="utf-8")
    assert '"Open"' in driver_src and '"Closed"' in driver_src and '"Exact"' in driver_src
    assert '"RED_BLUE"' not in driver_src and '"RED"' not in driver_src and '"BLUE"' not in driver_src
    assert "as f64" not in driver_src
    assert 'matches!(value, "Open" | "Closed" | "Exact")' in prompt_artifact_src
    norm_match = re.search(
        r"fn normalize_hint_magnitude\(.*?\n\}", prompt_artifact_src, flags=re.S
    )
    assert norm_match is not None
    norm_body = norm_match.group(0)
    assert "is_valid_finite_json_number_token" in norm_body
    assert ".parse::<f64>()" not in norm_body

    # RQ-PFP-02: lean_verify.rs adopts #1778 MANDATORY_FORBIDDEN_CONSTRUCTS; pfp/lean4 stays v4.35.0
    lean_verify_src = (
        REPO_ROOT / "code/rust/runtime/symbol_host_runtime/lean_verify.rs"
    ).read_text(encoding="utf-8")
    for token in ("MANDATORY_FORBIDDEN_CONSTRUCTS", '"run_cmd"', '"run_elab"', '"run_meta"', '"run_tac"'):
        assert token in lean_verify_src
    lean_toolchain = (REPO_ROOT / "experiments/pfp/lean4/lean-toolchain").read_text(
        encoding="utf-8"
    ).strip()
    assert lean_toolchain == "leanprover/lean4:v4.35.0"
    for lean_file in (REPO_ROOT / "experiments/pfp/lean4").glob("*.lean"):
        if lean_file.name == "AxiomCensus.lean":
            continue
        content = lean_file.read_text(encoding="utf-8")
        assert not re.search(r"\b(run_cmd|run_elab|run_meta|run_tac)\b", content), lean_file.name

    # RQ-PFP-03 + Mandatory Negative Controls
    committee_txt = (
        REPO_ROOT / "experiments/anomalon/moscow/docs/2026_11_05_committee_report.md"
    ).read_text(encoding="utf-8")
    assert "Defects to fix first" in committee_txt
    assert "WF3" in committee_txt and "WF4/WF5" in committee_txt

    wf52_readme = (
        REPO_ROOT / "experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md"
    ).read_text(encoding="utf-8")
    wf52_receipt = json.loads(
        (
            REPO_ROOT
            / "experiments/pfp/workflows/wf52_finite_qm_benchmark/native_sidecar_host/build_receipt.json"
        ).read_text(encoding="utf-8")
    )
    assert "24 graded frozen attempts" in wf52_readme
    assert "no fully correct answer yet" in wf52_readme
    assert "88/100" in wf52_readme
    assert "dag/benchmark" in wf52_readme or "dag\\benchmark" in json.dumps(wf52_receipt)

    wf53_readme = (
        REPO_ROOT / "experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md"
    ).read_text(encoding="utf-8")
    assert "pfp_eis_pciv_regulated` equals `direct_with_public_checks`" in wf53_readme
    assert "`decide()` holds only on host danger" in wf53_readme

    showcase_txt = (REPO_ROOT / "experiments/anomalon/moscow/docs/guest_showcase_v1rc.md").read_text(
        encoding="utf-8"
    )
    assert "holdout accuracy of the full loop matches PFP alone" in showcase_txt
    assert not (REPO_ROOT / ".github/workflows/deploy_showcase_v1rc.yml").exists()
    assert not (REPO_ROOT / "experiments/pfp/lean4/PfpKernel.lean").exists()

    modern_pfp_txt = (REPO_ROOT / "experiments/anomalon/moscow/woland_v0001/design/01_MODERN_SYMBOL_GAME_PFP.md").read_text(
        encoding="utf-8"
    )
    assert "14.30x" in modern_pfp_txt
    assert "COPP-v2-COMPACT" in modern_pfp_txt
    assert "pilot_008" in modern_pfp_txt


def test_wave1_deliverables_have_zero_mocks_hype_words_or_prose_admission() -> None:
    for py_path in (CONTRACTS_PATH, pathlib.Path(__file__)):
        tree = ast.parse(py_path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith("unittest.mock")
                    assert alias.name != "mock"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not mod.startswith("unittest.mock")
                for alias in node.names:
                    assert alias.name not in {"MagicMock", "Mock", "patch"}
            elif isinstance(node, ast.Name):
                assert node.id not in {"MagicMock", "Mock"}
            elif isinstance(node, ast.Attribute):
                assert node.attr not in {"MagicMock"}

    for path in (MANIFEST_PATH, CONTRACTS_PATH):
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for word in FORBIDDEN_HYPE_WORDS:
            assert not re.search(rf"\b{re.escape(word)}\b", lower), f"{path.name} contains {word!r}"
        if path == MANIFEST_PATH:
            assert "admission" not in lower
