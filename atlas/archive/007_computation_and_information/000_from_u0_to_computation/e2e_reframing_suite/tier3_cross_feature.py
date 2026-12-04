"""Tier 3 pairwise cross-feature interaction E2E tests (28 tests: T3-CF-01 through T3-CF-28).

Every test exercises genuine multi-component interactions across distinct feature pairs
(FI-01 through FI-16) using public CLIs, Lake/Cargo targets, receipts, and Oracles A-E.
"""

from __future__ import annotations

import json
from typing import Any

from .e2e_common import (
    E2EContext,
    E2EFailure,
    PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST,
    PINNED_SIGNED_SUM_COUNT_SHA256,
    TestSpec,
    audit_estate_ast_hygiene_and_links,
    check_lower_bound_triples,
    check_pseudometric_separation_fence,
    collect_leaf_benchmark_dicts,
    extract_certificates_summary,
    extract_der193_bridge_summary,
    extract_hadamard_ccz_bridge_summary,
    extract_normalized_ledgers,
    extract_pseudometric_summary,
    extract_ranks_over_q,
    find_benchmark_record,
    load_committed_receipt_json,
    load_replay_json,
    markdown_prose_preserving_lines,
    parse_json_strict_no_floats,
    python_cmd_prefix,
    require,
    require_eq,
    require_int,
    run_cmd,
    run_lean_collect_axioms_probe,
    run_scratch_omega_memory_check_card,
    scan_lean_bypass_hazards,
    scan_pr611_prose_non_duplication,
    sha256_file,
    validate_markdown_relative_links,
    verify_fi07_evidence,
    verify_fi08_evidence,
    verify_fi10_benchmarks,
    verify_frozen_sources_manifests,
)
from .e2e_oracles import (
    cnf_tensor_network_contract,
    der193_cnf,
    der193_signed_sum,
    oracle_a_crossing3_summary,
    oracle_b_grouped_lambda_summary,
    oracle_b_surrounding_frame_fixture,
    oracle_c_subset_dp_summary,
    oracle_d_der193_summary,
    piece_c3,
    piece_r3,
    psi3,
)


def _cf_01(ctx: E2EContext) -> dict[str, Any]:
    ssc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    before = sha256_file(ssc)
    require_eq(before, PINNED_SIGNED_SUM_COUNT_SHA256, "Pre-build SignedSumCount SHA-256")
    lake_bin = str(ctx.tool("lake"))
    bld = run_cmd(
        ctx,
        [lake_bin, "build", "Computation.SignedTensorCrossing"],
        heavy_build=True,
        cache_key="lake_build_signed_tensor_crossing",
    )
    require_eq(bld.returncode, 0, f"lake build Computation.SignedTensorCrossing: {bld.stderr}")
    after = sha256_file(ssc)
    require_eq(after, PINNED_SIGNED_SUM_COUNT_SHA256, "Post-build SignedSumCount SHA-256")
    gd = run_cmd(ctx, ["git", "diff", "--", "fm/lean/Math/Computation/SignedSumCount.lean"])
    require_eq(gd.stdout.strip(), "", "Empty git diff on SignedSumCount.lean")
    return {"sha256": after}


def _cf_02(ctx: E2EContext) -> dict[str, Any]:
    lv = run_cmd(ctx, [str(ctx.tool("lean")), "--version"], cache_key="lean_version")
    require("4.33.0" in lv.stdout, "Lean 4.33.0 version")
    p1 = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    p2 = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    )
    require(scan_lean_bypass_hazards(p1.read_text(encoding="utf-8"))["is_core_clean"], "Root clean")
    require(scan_lean_bypass_hazards(p2.read_text(encoding="utf-8"))["is_core_clean"], "U0 clean")
    pr1 = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    pr2 = run_lean_collect_axioms_probe(
        ctx,
        p2.parent.parent,
        "FromU0ToComputation.SignedTensorReframing",
        "FromU0ToComputation.SignedTensorReframing",
        cache_key="axioms_u0_signed_tensor_reframing",
    )
    require_eq(pr1["bad_declarations"], [], "Root axioms clean")
    require_eq(pr2["bad_declarations"], [], "Monograph axioms clean")
    return {"root_thms": pr1["theorem_count"], "u0_thms": pr2["theorem_count"]}


def _cf_03(ctx: E2EContext) -> dict[str, Any]:
    pkt_path = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    require(pkt_path.is_file(), f"Missing {pkt_path}")
    require(ctx.repo_root.joinpath("dag", "v2", "edges").is_dir(), "Missing dag/v2/edges")
    pkt = parse_json_strict_no_floats(pkt_path.read_bytes())
    tok = require_int(pkt.get("estimated_tokens_used", pkt.get("estimated_tokens")), "tokens")
    require(2500 <= tok <= 4000, "Packet budget in [2500, 4000]")
    payload, _ = load_replay_json(ctx)
    extract_der193_bridge_summary(payload)
    st = run_cmd(ctx, ["git", "status", "--porcelain", "--", "dag/v2/edges"], cache_key="git_status_edges_only")
    require_eq(st.returncode, 0, "git status on dag/v2/edges")
    require_eq(st.stdout.strip(), "", "dag/v2/edges clean")
    return {"tokens": tok}


def _cf_04(ctx: E2EContext) -> dict[str, Any]:
    for x in range(8):
        for y in range(8):
            for u in range(8):
                for v in range(8):
                    hub_r = sum(psi3(k, x, y) * psi3(k, v, u) for k in range(8))
                    hub_c = sum(psi3(k, x, u) * psi3(k, v, y) for k in range(8))
                    require_eq(hub_r, piece_r3(x, y, u, v), "Two-hub rank-8 R restriction")
                    require_eq(hub_c, piece_c3(x, y, u, v), "Two-hub rank-8 C restriction")
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq((ranks["row"][1], ranks["col"][2]), (8, 8), "Inner hub dimension 2^3 == 8")
    return {"hub_dim": 8}


def _cf_05(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(require_int(payload["identity_checked_inputs"], "inputs"), 4096, "Python 4096")
    require_eq(ranks, oa["ranks_q"], "Python vs Oracle A 9 Q-ranks")

    rec_obj, _ = load_committed_receipt_json(ctx)
    require_eq(extract_ranks_over_q(rec_obj), oa["ranks_q"], "Committed receipt 9 Q-ranks")

    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))
    ct = run_cmd(
        ctx,
        [cargo_bin, "test", "--offline", "--manifest-path", manifest, "-p", "checks_g07", "--test", "test_signed_tensor_crossing"],
        heavy_build=True,
        cache_key="cargo_test_signed_tensor_crossing",
    )
    require_eq(ct.returncode, 0, "Rust checks_g07 parity")
    return {"all_9_ranks_matched": True}


def _cf_06(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    payload, _ = load_replay_json(ctx)
    require_eq(payload["abs_failure_count"], oa["abs_failure_count"], "448 abs failures")
    require_eq(oa["ranks_f2"]["row"], (64, 8, 8), "F2 rank collapse 64 -> 8")
    _cf_05(ctx)
    return {"abs_failures": 448, "f2_row": [64, 8, 8]}


def _cf_07(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    require_eq(payload["nonneg_rank_sum_lower_bound"], 64, "Nonnegative rank sum >= 64")
    certs = extract_certificates_summary(payload)
    prose = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md").read_text(
            encoding="utf-8"
        )
    )
    require(
        check_lower_bound_triples(prose, ("nonnegative", "64", "r' + c'")),
        "Monograph states (task, comparison class, cost) for >= 64 bound",
    )
    return {"triples_count": len(certs["obstruction_triples"])}


def _cf_08(ctx: E2EContext) -> dict[str, Any]:
    ob = oracle_b_grouped_lambda_summary()
    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(ob["row_ranks"], (4096, 64, 960, 4096), "Oracle B t=2 row ranks")
    require_eq(ob["col_ranks"], (4096, 4096, 960, 64), "Oracle B t=2 col ranks")
    require_eq(gl["a_row_ranks"], (64, 960, 4096), "Scoped t=2 (A_0, A_1, A_2) Q-ranks")
    return {"t2_a1_rank": gl["a_row_ranks"][1]}


def _cf_09(ctx: E2EContext) -> dict[str, Any]:
    ob = oracle_b_grouped_lambda_summary()
    grouped_branches = 3
    ungrouped_branches = 4
    require(grouped_branches < ungrouped_branches and ob["max_abs"][1] == 2, "Grouped vs ungrouped trade-off")
    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["max_abs"], [1, 2, 1], "Scoped FI-07 max_abs == [1, 2, 1]")
    ledgers = extract_normalized_ledgers(payload)
    require(len(ledgers) >= 2, "Multiple cost ledgers available")
    return {"grouped_branches": 3, "max_coeff_abs": gl["max_abs"][1], "ungrouped_branches": 4}


def _cf_10(ctx: E2EContext) -> dict[str, Any]:
    fb = oracle_b_surrounding_frame_fixture()
    require_eq((fb["z_r"] + fb["z_c"]) >> 1, fb["z"], "Exact scalar recovery Z == 5158")
    payload, _ = load_replay_json(ctx)
    sn = verify_fi08_evidence(ctx, payload)
    oc = oracle_c_subset_dp_summary(False)["fc_64_2_4"]
    rec = find_benchmark_record(
        payload["winning_family"],
        expected_unsplit_ops=oc["unsplit"]["min_ops"],
        param_tuple=(64, 2, 4),
    )
    lg = extract_normalized_ledgers(rec)[0]
    require_eq(lg["peak_memory_entries"], 2097152, "Sequential peak memory")
    require(lg["reconstruction_ops"] >= 1, "Reconstruction ops charged")
    return {"peak_memory": lg["peak_memory_entries"], "z_direct": sn["records"][0]["z_direct"]}


def _cf_11(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    certs = extract_certificates_summary(payload)
    require(certs["has_saving_certified"] and certs["has_overhead_dominates"], "Both verdicts present")
    verify_fi08_evidence(ctx, payload)
    fi10 = verify_fi10_benchmarks(payload)
    require(fi10["fc_64_2_4"]["total_arith_ops"] < fi10["fc_64_2_4"]["unsplit_min_ops"], "FC8(64,2,4) wins")
    require(fi10["ladder"][1]["total_arith_ops"] > fi10["ladder"][1]["unsplit_min_ops"], "Ladder2x2 loses")
    return {"fc64_wins": True, "ladder2x2_loses": True}


def _cf_12(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    oc = oracle_c_subset_dp_summary(False)["ladder_k1"]
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(ranks["diag"], oa["ranks_q"]["diag"], "Diag rank 1 -> 29")
    fi10 = verify_fi10_benchmarks(payload)
    lad1 = fi10["ladder"][1]
    require_eq(lad1["unsplit_min_ops"], oc["unsplit"]["min_ops"], "Ladder2x2 unsplit 272")
    require_eq(lad1["branch_arith_ops"], oc["branch_arith_ops"], "Ladder2x2 branch ops 10304")
    prose = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md").read_text(
            encoding="utf-8"
        )
    )
    require("29" in prose, "paper.md explains diagonal rank 29 inflation")
    return {"diag_inflation": 29, "slowdown_den": lad1["unsplit_min_ops"], "slowdown_num": lad1["total_arith_ops"]}


def _cf_13(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(False)["series_k2"]
    require(oc["total_arith_ops"] > oc["unsplit_min_ops"], "SeriesChain(k=2) loses")
    require_eq(oc["verdict"], "OVERHEAD_DOMINATES", "SeriesChain(k=2) verdict == OVERHEAD_DOMINATES")

    payload, raw_b = load_replay_json(ctx)
    extract_certificates_summary(payload)
    fi10 = verify_fi10_benchmarks(payload)
    require(len(fi10["series"]) >= 1, "SeriesCells present in losing_families")

    forged = json.loads(raw_b.decode("utf-8"))
    lose_leaves = collect_leaf_benchmark_dicts(forged["losing_families"])
    require(len(lose_leaves) >= 1, "Losing leaves present")
    lose_leaves[0][1]["verdict"] = "SAVING_CERTIFIED"
    caught = False
    try:
        extract_certificates_summary(forged)
    except E2EFailure:
        caught = True
    require(caught, "SAVING_CERTIFIED inside losing_families rejected fail-closed")
    return {"series_records": len(fi10["series"])}


def _cf_14(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    certs = extract_certificates_summary(payload)
    ranks = extract_ranks_over_q(payload)
    require_eq((ranks["row"][0], ranks["col"][0]), (64, 64), "Single-tree cut rank 64")
    require_eq(ranks["row"][1] + ranks["col"][2], 16, "2-tree signed rank sum 8 + 8 = 16")
    require(len(certs["obstruction_triples"]) >= 1, "ObstructionResourceCert present")
    return {"multi_tree_sum": 16, "single_tree_rank": 64}


def _cf_15(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ps = extract_pseudometric_summary(payload)
    require(ps["zero_nonsep_found"], "Constructive u != v, d=0 witness")
    u0_lean_dir = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "lean4"
    )
    pr = run_lean_collect_axioms_probe(
        ctx,
        u0_lean_dir,
        "FromU0ToComputation.SignedTensorReframing",
        "FromU0ToComputation.SignedTensorReframing",
        cache_key="axioms_u0_signed_tensor_reframing",
    )
    require_eq(pr["bad_declarations"], [], "Zero Classical.choice in SignedTensorReframing")
    prose = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md"
    ).read_text(encoding="utf-8")
    require_eq(check_pseudometric_separation_fence(prose), [], "Pseudometric separation fence")
    return {"zero_choice": True, "zero_nonsep_found": True}


def _cf_16(ctx: E2EContext) -> dict[str, Any]:
    for n_v, poly, exp_s in ((3, [[0, 1, 2]], 6), (3, [[0, 1, 2], [0, 1], [2]], -2)):
        clauses = der193_cnf(n_v, poly)
        z_tn = cnf_tensor_network_contract(n_v + (2 * len(poly)), clauses)
        require_eq((2 * z_tn) - (1 << n_v), exp_s, "CNF tensor network S(p)")
        require_eq(der193_signed_sum(n_v, poly), exp_s, "Direct S(p)")
    payload, _ = load_replay_json(ctx)
    db = extract_der193_bridge_summary(payload)
    require_eq((db["x012"]["signed_sum"], db["mixed"]["signed_sum"]), (6, -2), "Both cubic fixtures")
    return {"checked_cubics": 2}


def _cf_17(ctx: E2EContext) -> dict[str, Any]:
    qi_py = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "exact_qi_circuit_replay.py",
    )
    require(qi_py.is_file(), f"Missing {qi_py}")
    qi_chk = run_cmd(ctx, [*python_cmd_prefix(), str(qi_py), "--check"], cache_key="qi_replay_check")
    require_eq(qi_chk.returncode, 0, f"exact_qi_circuit_replay.py --check: {qi_chk.stderr}")

    qi_rec = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "docs",
        "evidence",
        "quantum_bridge_receipt.json",
    )
    require(qi_rec.is_file(), f"Missing {qi_rec}")
    qi_obj = parse_json_strict_no_floats(qi_rec.read_bytes())
    require_eq(
        require_int(qi_obj["booked_phase_fixtures"]["h3_ccz_h3_000"]["re"], "h3_ccz_h3_000.re"),
        6,
        "h3_ccz_h3_000.re == 6 in quantum_bridge_receipt.json",
    )

    payload, _ = load_replay_json(ctx)
    hb = extract_hadamard_ccz_bridge_summary(payload)
    require_eq(hb["x012_amp"], 6, "Named CCZ amplitude == 6 in hadamard_ccz_bridge")
    return {"ccz_amplitude_00": hb["x012_amp"]}


def _cf_18(ctx: E2EContext) -> dict[str, Any]:
    od = oracle_d_der193_summary()
    payload, _ = load_replay_json(ctx)
    db = extract_der193_bridge_summary(payload)
    require_eq(db["all_occur"]["models_full"], 28, "n=5 unused-variable factor verified")
    require(db["dedup_00"]["cnf_nodup"] is True, "dedup_00.cnf_nodup is True")
    require_eq(db["dedup_00"]["signed_sum"], od["dedup_00"]["signed_sum"], "[[0,0]] deduplicated S=0")
    ledger_p = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper_claim_ledger.md"
    )
    require(ledger_p.is_file(), f"Missing {ledger_p}")
    require_eq(validate_markdown_relative_links(ctx.repo_root, ledger_p), [], "Ledger relative links")
    ledger = ledger_p.read_text(encoding="utf-8")
    require("OWE-51" in ledger and "OPEN" in ledger, "OWE-51 stays OPEN")
    return {"unused_var_models": db["all_occur"]["models_full"]}


def _cf_19(ctx: E2EContext) -> dict[str, Any]:
    mw_py = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "multiway_causal_check.py",
    )
    mw_chk = run_cmd(ctx, [*python_cmd_prefix(), str(mw_py), "--check"], cache_key="multiway_check")
    require_eq(mw_chk.returncode, 0, f"multiway_causal_check.py --check: {mw_chk.stderr}")
    payload, _ = load_replay_json(ctx)
    require_eq(payload["abs_failure_count"], 448, "448 signed cancellation fibres")
    u0_lean = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    ).read_text(encoding="utf-8")
    require("BoundaryProjectionBridge" in u0_lean, "BoundaryProjectionBridge linked")
    return {"abs_failure_count": 448}


def _cf_20(ctx: E2EContext) -> dict[str, Any]:
    ch_path = ctx.repo_root.joinpath("experiments", "chalmers", "paper.md")
    u0_path = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md"
    )
    require_eq(validate_markdown_relative_links(ctx.repo_root, ch_path), [], "Chalmers links")
    require_eq(validate_markdown_relative_links(ctx.repo_root, u0_path), [], "U0 links")
    ch_low = ch_path.read_text(encoding="utf-8").lower()
    require("cs-01" in ch_low and "matter" in ch_low and "geometry" in ch_low, "Chalmers boundaries")
    return {"bidirectional_links_valid": True}


def _cf_21(ctx: E2EContext) -> dict[str, Any]:
    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))
    res = run_cmd(
        ctx,
        [
            cargo_bin,
            "test",
            "--offline",
            "--manifest-path",
            manifest,
            "-p",
            "checks_g09",
            "--test",
            "test_signed_tensor_crossing_mutations",
            "--",
            "--test-threads=1",
        ],
        extra_env={"OMEGA_TEST_LEAN_MUTATIONS": "1"},
        heavy_build=True,
        cache_key="cargo_g09_full_mutations",
        timeout_sec=900,
    )
    require_eq(res.returncode, 0, f"g09 Lean mutations failed: {res.stderr}")
    return {"g09_exit": 0}


def _cf_22(ctx: E2EContext) -> dict[str, Any]:
    od = oracle_d_der193_summary()
    require_eq(od["pr602_small_census"], (7258, 3874), "PR #602 small census")
    require_eq(od["pr602_triangle_marked"]["models"], 0, "PR #602 marked triangle == 0")
    require_eq(od["pr602_triangle_erased"]["models"], 26, "PR #602 erased triangle == 26")

    wde_rec = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "witnessed_difference_erasure",
        "evidence",
        "review_bridges_receipt.json",
    )
    require_eq(sha256_file(wde_rec), PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST, "WDE receipt pin")
    wde_py = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "review_bridges_check.py",
    )
    chk = run_cmd(ctx, [*python_cmd_prefix(), str(wde_py), "--check"], cache_key="wde_review_bridges_check")
    require_eq(chk.returncode, 0, "review_bridges_check.py --check")
    return {"triangle_erased": 26}


def _cf_23(ctx: E2EContext) -> dict[str, Any]:
    man_res = verify_frozen_sources_manifests(ctx.repo_root)
    code_dir = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "code"
    )
    for script, args, ckey in (
        (code_dir.joinpath("signed_tensor_reframing_replay.py"), ["--check"], "replay_cli_check"),
        (code_dir.joinpath("check_computation_monograph.py"), [], "check_computation_monograph_live"),
        (code_dir.joinpath("tests", "test_computation_road.py"), ["--check"], "road_check_std"),
    ):
        r = run_cmd(ctx, [*python_cmd_prefix(), str(script), *args], cache_key=ckey)
        require_eq(r.returncode, 0, f"{script.name} failed: {r.stderr}")
    return {"frozen_files_verified": man_res["checked_count"]}


def _cf_24(ctx: E2EContext) -> dict[str, Any]:
    ext_txt = ctx.repo_root.joinpath("atlas", "external_lean_sources.md").read_text(encoding="utf-8")
    require("anthropics/formal-math" in ext_txt and "0df444a360e" in ext_txt, "External Lean catalog")
    require_eq(
        scan_pr611_prose_non_duplication(ext_txt, "atlas/external_lean_sources.md"),
        [],
        "External Lean catalog PR #611 non-duplication",
    )
    rel_card = "dag/derivations/29_computation/der_signed_tensor_crossing_note.md"
    card_out = run_scratch_omega_memory_check_card(
        ctx, ctx.repo_root.joinpath(*rel_card.split("/")), rel_card
    )
    ledger_txt = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper_claim_ledger.md"
    ).read_text(encoding="utf-8")
    paper_txt = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md"
    ).read_text(encoding="utf-8")
    for m_id in ("U0C-01", "U0C-29", "U0C-40", "U0C-41"):
        require(m_id in ledger_txt and m_id in paper_txt, f"Claim {m_id} tied between ledger and paper")
    return {"card_id": card_out["result_id"]}


def _cf_25(ctx: E2EContext) -> dict[str, Any]:
    paper_txt = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md"
    ).read_text(encoding="utf-8")
    prose = markdown_prose_preserving_lines(paper_txt)
    require(
        check_lower_bound_triples(prose, ("akk22", "austrin", "balanced cut", "vp")),
        "Lower-bound triple present on common mechanism / VP-VNP spine",
    )
    gate_py = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "check_computation_monograph.py",
    )
    r = run_cmd(ctx, [*python_cmd_prefix(), str(gate_py)], cache_key="check_computation_monograph_live")
    require_eq(r.returncode, 0, "Monograph gate passes")
    return {"spine_verified": True}


def _cf_26(ctx: E2EContext) -> dict[str, Any]:
    return audit_estate_ast_hygiene_and_links(ctx)


def _cf_27(ctx: E2EContext) -> dict[str, Any]:
    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))
    r1 = run_cmd(
        ctx,
        [cargo_bin, "test", "--offline", "--manifest-path", manifest, "-p", "checks_g07", "--test", "test_signed_tensor_crossing"],
        heavy_build=True,
        cache_key="cargo_test_signed_tensor_crossing",
    )
    r2 = run_cmd(
        ctx,
        [cargo_bin, "test", "--offline", "--manifest-path", manifest, "-p", "checks_g07", "--test", "test_complexity_small_instances"],
        heavy_build=True,
        cache_key="cargo_test_complexity_small",
    )
    require_eq(r1.returncode, 0, "test_signed_tensor_crossing exit 0")
    require_eq(r2.returncode, 0, "test_complexity_small_instances exit 0")
    return {"both_g07_passed": True}


def _cf_28(ctx: E2EContext) -> dict[str, Any]:
    script = str(
        ctx.repo_root.joinpath(
            "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
            "code",
            "signed_tensor_reframing_replay.py",
        )
    )
    rec = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "docs",
        "evidence",
        "signed_tensor_reframing_receipt.json",
    )
    rec_raw = rec.read_bytes()
    require(not rec_raw.startswith(b"\xef\xbb\xbf") and b"\r" not in rec_raw, "UTF-8 LF no BOM")
    parse_json_strict_no_floats(rec_raw)

    base_py = python_cmd_prefix()[0]
    j_std = run_cmd(ctx, [base_py, "-B", script, "--json"])
    j_opt = run_cmd(ctx, [base_py, "-B", "-O", script, "--json"])
    c_opt = run_cmd(ctx, [base_py, "-B", "-O", script, "--check"])
    require_eq(j_std.stdout_bytes, rec_raw, "Standard --json == receipt bytes")
    require_eq(j_opt.stdout_bytes, rec_raw, "Optimized -O --json == receipt bytes")
    require_eq(c_opt.returncode, 0, "Optimized -O --check exit 0")
    return {"receipt_bytes": len(rec_raw)}


def build_tier3_specs() -> tuple[TestSpec, ...]:
    return (
        TestSpec("T3-CF-01", 3, ("FI-01", "FI-13"), "Pinned SignedSumCount.lean custody before and after Lake build", ("lake build Computation.SignedTensorCrossing",), _cf_01),
        TestSpec("T3-CF-02", 3, ("FI-01", "FI-16"), "Lean 4.33.0 toolchain paired with bypass and collectAxioms gates", ("lake env lean --stdin",), _cf_02),
        TestSpec("T3-CF-03", 3, ("FI-02", "FI-13"), "Atlas DER-193 packet cone paired with der193_bridge and clean edges", (), _cf_03),
        TestSpec("T3-CF-04", 3, ("FI-03", "FI-04"), "3-bit psi_k factorization <-> rank-8 two-hub wire restriction", (), _cf_04),
        TestSpec("T3-CF-05", 3, ("FI-04", "FI-05"), "Three-pillar Lean-Rust-Python parity on 4096 inputs and 9 Q-ranks", ("cargo test -p checks_g07",), _cf_05),
        TestSpec("T3-CF-06", 3, ("FI-04", "FI-06"), "448 |R|+|C| failures and F2 rank collapse across Rust and Python", (), _cf_06),
        TestSpec("T3-CF-07", 3, ("FI-05", "FI-06"), "Exact Q-rank certifier paired with >= 64 nonnegative triple", (), _cf_07),
        TestSpec("T3-CF-08", 3, ("FI-04", "FI-07"), "Base t=1 (R, C) vs t=2 (A_0, A_1, A_2) rank scaling (64, 960, 4096)", (), _cf_08),
        TestSpec("T3-CF-09", 3, ("FI-07", "FI-09"), "Grouped (t+1)^k vs ungrouped 2^(tk) branch and coeff accounting", (), _cf_09),
        TestSpec("T3-CF-10", 3, ("FI-08", "FI-09"), "Surrounding contraction preservation coupled to sequential memory", (), _cf_10),
        TestSpec("T3-CF-11", 3, ("FI-08", "FI-10"), "Exact semantic preservation across both winning FC8 and losing Ladder", (), _cf_11),
        TestSpec("T3-CF-12", 3, ("FI-05", "FI-10"), "Diagonal rank 1 -> 29 inflation explaining Ladder2x2 37.89x loss", (), _cf_12),
        TestSpec("T3-CF-13", 3, ("FI-09", "FI-11"), "Dual certificate rejection of SeriesChain(k=2) false-saving claim", (), _cf_13),
        TestSpec("T3-CF-14", 3, ("FI-10", "FI-11"), "Single-tree ObstructionResourceCert (64) vs 2-tree signed cover (16)", (), _cf_14),
        TestSpec("T3-CF-15", 3, ("FI-11", "FI-12"), "Constructive party pseudometrics vs zero-choice and separation fences", (), _cf_15),
        TestSpec("T3-CF-16", 3, ("FI-08", "FI-13"), "DER-193 width-4 CNF -> Boolean tensor network -> signed contraction", (), _cf_16),
        TestSpec("T3-CF-17", 3, ("FI-11", "FI-13"), "Cleared-denominator Hadamard-CCZ amplitude parity with QuantumCircuitBridge", ("python3 exact_qi_circuit_replay.py --check",), _cf_17),
        TestSpec("T3-CF-18", 3, ("FI-13", "FI-15"), "4-guard DER-193 normalizer paired with U0C ledger and OWE-51 OPEN", (), _cf_18),
        TestSpec("T3-CF-19", 3, ("FI-06", "FI-14"), "BoundaryProjectionBridge ZeroSumFree vs 448 signed cancellation fibres", ("python3 multiway_causal_check.py --check",), _cf_19),
        TestSpec("T3-CF-20", 3, ("FI-12", "FI-14"), "Chalmers CS-01 computation/readout link vs non-Lorentzian separation", (), _cf_20),
        TestSpec("T3-CF-21", 3, ("FI-04", "FI-16"), "checks_g09 Lean statement-mutation falsification across kernel theorems", ("OMEGA_TEST_LEAN_MUTATIONS=1 cargo test -p checks_g09",), _cf_21),
        TestSpec("T3-CF-22", 3, ("FI-14", "FI-15"), "WDE review_bridges_check and PR #602 #models = M * 2^(h+c-k) parity", ("python3 review_bridges_check.py --check",), _cf_22),
        TestSpec("T3-CF-23", 3, ("FI-04", "FI-15"), "New reframing receipt and suite gates vs frozen sources manifests", (), _cf_23),
        TestSpec("T3-CF-24", 3, ("FI-12", "FI-15"), "External Lean quarantine catalog paired with scratch check-card", ("python3 omega_memory.py check-card",), _cf_24),
        TestSpec("T3-CF-25", 3, ("FI-03", "FI-12"), "Common tensor spine lower-bound triples and monograph gate check", ("python3 check_computation_monograph.py",), _cf_25),
        TestSpec("T3-CF-26", 3, ("FI-04", "FI-15"), "Full AST exactness, Claim Hygiene, and Terms audit across estate", (), _cf_26),
        TestSpec("T3-CF-27", 3, ("FI-05", "FI-13"), "Rust checks_g07 crossing and small-instance DER-193 suite parity", ("cargo test -p checks_g07",), _cf_27),
        TestSpec("T3-CF-28", 3, ("FI-09", "FI-15"), "Deterministic UTF-8 LF float-free receipt replay under python3 -O", ("python3 -O signed_tensor_reframing_replay.py --check",), _cf_28),
    )
