"""Wave 1 Topic 4 (pciv) verification tests.

AuthorityEffect: None.
GenesisEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import sys

import pytest
import yaml

PCIV_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PCIV_DIR.parents[2]
MANIFEST_PATH = PCIV_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = PCIV_DIR / "contracts.py"


def _load_contracts():
    module_name = "anomalon_pciv_contracts"
    if module_name in sys.modules:
        return sys.modules[module_name]
    spec = importlib.util.spec_from_file_location(module_name, CONTRACTS_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


contracts = _load_contracts()


def _disk_file_count(rel_path: str, count_mode: str = "all_files") -> int:
    target = REPO_ROOT / rel_path
    assert target.exists(), f"Missing manifest path on disk: {rel_path}"
    if target.is_file():
        return 1
    files = [p for p in target.rglob("*") if p.is_file()]
    if count_mode == "excluding_pycache":
        files = [p for p in files if "__pycache__" not in p.parts and p.suffix != ".pyc"]
    return len(files)


def test_decomposition_manifest_schema_and_exact_disk_counts() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "pciv"
    assert manifest["tier"] == "tier1"
    assert manifest["authority_effect"] == "None"
    assert manifest["genesis_effect"] == "None"
    assert set(manifest["terms"].keys()) >= {"holds_on", "supplies_terms"}

    owned_pfp = manifest["owned_pfp_paths"]
    assert [entry["path"] for entry in owned_pfp] == [
        "experiments/pfp/pciv",
        "experiments/pfp/pfp_core/civilization.py",
        "experiments/pfp/code/rust/core_prompt_civilization",
        "experiments/pfp/docs/07_EXPANSION_PLAN_PCIV.md",
    ]
    for entry in owned_pfp:
        assert entry["disposition"]
        mode = entry.get("count_mode", "all_files")
        assert _disk_file_count(entry["path"], mode) == entry["file_count"]

    for section in (
        "owned_woland_paths",
        "world_b_rust_owners",
        "world_c_rust_references",
        "read_only_dependencies",
        "negative_controls_retained",
    ):
        entries = manifest[section]
        assert len(entries) >= 1
        for entry in entries:
            mode = entry.get("count_mode", "all_files")
            assert _disk_file_count(entry["path"], mode) == entry["file_count"], entry["path"]
            if "rs_file_count" in entry:
                rs_files = [
                    p
                    for p in (REPO_ROOT / entry["path"]).rglob("*.rs")
                    if p.is_file()
                ]
                assert len(rs_files) == entry["rs_file_count"]

    pfp_data_entry = next(
        e for e in manifest["read_only_dependencies"] if e["path"] == "experiments/pfp/pfp_data"
    )
    assert pfp_data_entry["primary_owner"] == "pfp"
    part = pfp_data_entry["corpus_partition"]
    assert (
        part["yaml_seeds_kept"]
        + part["verified_md_witnesses_kept"]
        + part["compiler_failure_md_roots"]
        + part["prompt_lineage_roots"]
        + part["quarantined_rejected_logs"]
        == 35
    )

    assert [d["id"] for d in manifest["open_decisions"]] == [
        "PCIV-DEC-01",
        "PCIV-DEC-02",
        "PCIV-DEC-03",
        "PCIV-DEC-04",
        "PCIV-DEC-05",
    ]
    assert [n["id"] for n in manifest["negative_controls_retained"]] == [
        "WF52",
        "WF53",
        "GUEST_SHOWCASE_V1RC.md",
    ]


def test_rq_pciv_02_population_policy_exact_partition_and_guards() -> None:
    policy = contracts.PopulationPolicyV1
    assert policy.allocate_reserves(0, "Core603010") == (0, 0, 0)
    assert policy.allocate_reserves(1, "Core603010") == (1, 0, 0)
    assert policy.allocate_reserves(2, "Core603010") == (1, 1, 0)
    assert policy.allocate_reserves(3, "Core603010") == (2, 1, 0)
    assert policy.allocate_reserves(10, "Core603010") == (6, 3, 1)
    assert policy.allocate_reserves(20, "Level07_602515") == (12, 5, 3)

    for preset in (contracts.ReservePreset.Core603010, contracts.ReservePreset.Level07_602515):
        for n in range(0, 50):
            exp, mat, unm = policy.allocate_reserves(n, preset)
            assert all(type(x) is int and x >= 0 for x in (exp, mat, unm))
            assert exp + mat + unm == n

    for bad_n in (-1, -10, True, False, 10.0, 3.5, "10"):
        with pytest.raises(ValueError, match="NOT_EXACT_NONNEGATIVE_INT"):
            policy.allocate_reserves(bad_n, "Core603010")  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="UNKNOWN_RESERVE_PRESET"):
        policy.allocate_reserves(10, "InvalidPreset")


def test_rq_pciv_01_two_graph_retrieved_precedent_zero_weight_invariance() -> None:
    edge_cls = contracts.TwoGraphEdgeV1
    digest_fn = contracts.causal_witness_digest

    nodes = [
        "prompt_1a",
        "seed_01",
        "seed_02",
        "seed_03",
        "owe_200",
        "owe200_seed_01",
        "owe200_seed_02",
    ]
    causal_pairs = [
        ("prompt_1a", "seed_01", "DirectMutation"),
        ("seed_01", "seed_02", "Repair"),
        ("seed_02", "seed_03", "Repair"),
        ("owe_200", "owe200_seed_01", "DirectMutation"),
        ("owe200_seed_01", "owe200_seed_02", "Retry"),
    ]
    causal_edges = [
        edge_cls(
            parent_id=p,
            child_id=c,
            edge_kind="Inheritance",
            relationship=rel,
            witness_receipt_digest=digest_fn(p, c, rel),
        )
        for p, c, rel in causal_pairs
    ]
    precedent_edges = [
        edge_cls(
            parent_id="owe_200",
            child_id="seed_03",
            edge_kind="RetrievedPrecedent",
            relationship="RetrievedPrecedent",
        ),
        edge_cls(
            parent_id="seed_01",
            child_id="owe200_seed_02",
            edge_kind="RetrievedPrecedent",
            relationship="RetrievedPrecedent",
        ),
    ]

    for edge in causal_edges:
        assert edge.participates_in_causal_pagerank is True
        assert edge.participates_in_lamarckian_attenuation is True
        assert edge.participates_in_forward_taint is True
        for d in range(1, 11):
            assert edge.lamarckian_attenuation_weight(d) == Fraction(1, 2**d)

    for edge in precedent_edges:
        assert edge.participates_in_causal_pagerank is False
        assert edge.participates_in_lamarckian_attenuation is False
        assert edge.participates_in_forward_taint is False
        for d in range(1, 11):
            assert edge.lamarckian_attenuation_weight(d) == Fraction(0, 1)

    for bad_hop in (0, 11, -1, True, 1.0):
        with pytest.raises(ValueError, match="HOP_DISTANCE_OUT_OF_BOUNDS"):
            causal_edges[0].lamarckian_attenuation_weight(bad_hop)  # type: ignore[arg-type]

    evidence = {
        "seed_01": (2, 1),
        "seed_02": (3, 1),
        "seed_03": (4, 1),
        "owe200_seed_02": (1, 0),
    }
    ranks_without = contracts.solve_causal_pagerank_exact(nodes, causal_edges, evidence)
    ranks_with = contracts.solve_causal_pagerank_exact(
        nodes, causal_edges + precedent_edges, evidence
    )
    assert ranks_without == ranks_with
    assert sum(ranks_without.values()) == Fraction(1, 1)

    taint_without = contracts.compute_causal_forward_taint({"owe_200"}, causal_edges)
    taint_with = contracts.compute_causal_forward_taint(
        {"owe_200"}, causal_edges + precedent_edges
    )
    assert taint_without == taint_with == {"owe_200", "owe200_seed_01", "owe200_seed_02"}
    assert "seed_03" not in taint_with

    with pytest.raises(ValueError, match="WITNESS_RECEIPT_REQUIRED"):
        edge_cls(
            parent_id="seed_01",
            child_id="seed_02",
            edge_kind="Inheritance",
            relationship="Repair",
            witness_receipt_digest="sha256:causal_witness_ok",
        )
    with pytest.raises(ValueError, match="LINEAGE_CYCLE_REFUSED"):
        edge_cls(
            parent_id="seed_01",
            child_id="seed_01",
            edge_kind="Inheritance",
            relationship="Repair",
            witness_receipt_digest=digest_fn("seed_01", "seed_01", "Repair"),
        )


def test_rq_pciv_03_tier2_empirical_gate_fail_closed() -> None:
    gate = contracts.Tier2EmpiricalGateV1
    receipt_cls = contracts.ExactSolverReceiptV1
    bench_cls = contracts.BenchmarkComparisonReceiptV1

    valid_solver = receipt_cls.create_verified(
        receipt_id="rcpt-001",
        solver_name="core_solvers.cochain_v1",
        phi1="1/4",
        gamma2="0/1",
        xi="1/8",
    )
    positive_bench = bench_cls(
        candidate_correct=7,
        candidate_total=7,
        baseline_correct=6,
        baseline_total=7,
        held_out_split=True,
    )
    zero_delta_wf53 = bench_cls(
        candidate_correct=6,
        candidate_total=7,
        baseline_correct=6,
        baseline_total=7,
        held_out_split=True,
    )
    negative_delta = bench_cls(
        candidate_correct=5,
        candidate_total=7,
        baseline_correct=6,
        baseline_total=7,
        held_out_split=True,
    )

    ast_missing = gate.evaluate(
        "ast_unmeasured_curvature",
        exact_solver_receipt=None,
        benchmark_receipt=positive_bench,
        ast_curvature_measured=False,
    )
    assert ast_missing.allowed is False
    assert ast_missing.refusal_code == "UNMEASURED_CURVATURE"

    workbench_no_solver = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=None,
        benchmark_receipt=positive_bench,
    )
    assert workbench_no_solver.allowed is False
    assert workbench_no_solver.refusal_code == "EXACT_SOLVER_RECEIPT_REQUIRED"

    tampered_solver = receipt_cls(
        receipt_id="rcpt-001",
        solver_name="core_solvers.cochain_v1",
        phi1="1/4",
        gamma2="0/1",
        xi="1/8",
        receipt_sha256="sha256:" + "0" * 64,
    )
    tampered_decision = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=tampered_solver,
        benchmark_receipt=positive_bench,
    )
    assert tampered_decision.allowed is False
    assert tampered_decision.refusal_code == "RECEIPT_ID_DIGEST_MISMATCH"

    float_solver = receipt_cls(
        receipt_id="rcpt-002",
        solver_name="core_solvers.cochain_v1",
        phi1="0.25",
        gamma2="0/1",
        xi="1/8",
        receipt_sha256=receipt_cls.compute_digest(
            receipt_id="rcpt-002",
            solver_name="core_solvers.cochain_v1",
            phi1="0.25",
            gamma2="0/1",
            xi="1/8",
        ),
    )
    float_decision = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=float_solver,
        benchmark_receipt=positive_bench,
    )
    assert float_decision.allowed is False
    assert float_decision.refusal_code == "NOT_EXACT"

    zero_decision = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=valid_solver,
        benchmark_receipt=zero_delta_wf53,
    )
    assert zero_decision.allowed is False
    assert zero_decision.refusal_code == "NON_POSITIVE_HELD_OUT_DELTA"
    assert zero_decision.held_out_delta == Fraction(0, 1)

    neg_decision = gate.evaluate(
        "ast_unmeasured_curvature",
        exact_solver_receipt=valid_solver,
        benchmark_receipt=negative_delta,
        ast_curvature_measured=True,
    )
    assert neg_decision.allowed is False
    assert neg_decision.refusal_code == "NON_POSITIVE_HELD_OUT_DELTA"
    assert neg_decision.held_out_delta == Fraction(-1, 7)

    in_sample_decision = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=valid_solver,
        benchmark_receipt=bench_cls(
            candidate_correct=7,
            candidate_total=7,
            baseline_correct=6,
            baseline_total=7,
            held_out_split=False,
        ),
    )
    assert in_sample_decision.allowed is False
    assert in_sample_decision.refusal_code == "HELD_OUT_SPLIT_REQUIRED"

    wrong_baseline_decision = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=valid_solver,
        benchmark_receipt=bench_cls(
            candidate_correct=7,
            candidate_total=7,
            baseline_correct=4,
            baseline_total=7,
            held_out_split=True,
            baseline_arm="direct_baseline",
        ),
    )
    assert wrong_baseline_decision.allowed is False
    assert wrong_baseline_decision.refusal_code == "INVALID_BASELINE_ARM"

    passing = gate.evaluate(
        "omega_prompt_workbench",
        exact_solver_receipt=valid_solver,
        benchmark_receipt=positive_bench,
    )
    assert passing.allowed is True
    assert passing.refusal_code is None
    assert passing.held_out_delta == Fraction(1, 7)
    assert passing.authority_effect == "None"
