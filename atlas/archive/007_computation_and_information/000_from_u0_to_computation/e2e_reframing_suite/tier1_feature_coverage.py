"""Tier 1 isolated happy-path E2E feature coverage (80 tests across FI-01 through FI-16).

Every test exercises public entrypoints, CLI commands, receipts, or Lake/Cargo targets
in ctx.repo_root and cross-checks results against Independent Oracles A through E.
"""

from __future__ import annotations

import json
import re
from typing import Any

from .e2e_common import (
    EXTERNAL_LEAN_SOURCES_SKIP_HREFS,
    PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST,
    PINNED_SIGNED_SUM_COUNT_BYTES,
    PINNED_SIGNED_SUM_COUNT_SHA256,
    E2EContext,
    TestSpec,
    audit_estate_ast_hygiene_and_links,
    check_lower_bound_triples,
    collect_all_ints,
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
    resolve_git_comparison_base,
    run_cmd,
    run_lean_collect_axioms_probe,
    run_scratch_omega_memory_check_card,
    scan_lean_bypass_hazards,
    scan_pr611_prose_non_duplication,
    scan_text_claim_hygiene,
    scan_text_legacy_terms,
    sha256_file,
    strip_lean_comments_and_strings,
    validate_markdown_relative_links,
    verify_fi07_evidence,
    verify_fi08_evidence,
    verify_fi10_benchmarks,
    verify_frozen_sources_manifests,
)
from .e2e_oracles import (
    oracle_a_crossing3_summary,
    oracle_b_grouped_lambda_summary,
    oracle_b_surrounding_frame_fixture,
    oracle_c_subset_dp_summary,
    oracle_d_der193_summary,
    oracle_e_pseudometric_summary,
)


# ---------------------------------------------------------------------------
# FI-01: Toolchain, Cache & Feature Branch Provisioning
# ---------------------------------------------------------------------------


def _t1_fi01_01(ctx: E2EContext) -> dict[str, Any]:
    br = run_cmd(ctx, ["git", "branch", "--show-current"], cache_key="git_branch")
    require_eq(br.returncode, 0, "git branch --show-current exit")
    if ctx.expected_branch is not None:
        require_eq(br.stdout.strip(), ctx.expected_branch, "Active git branch name")

    anc = run_cmd(
        ctx,
        ["git", "merge-base", "--is-ancestor", ctx.base_commit, "HEAD"],
        cache_key="git_is_ancestor",
    )
    require_eq(anc.returncode, 0, f"HEAD must descend from {ctx.base_commit}")

    rev_md = ctx.repo_root.joinpath("atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "COMPUTATION_REVIEW.md")
    idx_md = ctx.repo_root.joinpath("atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "COMPUTATION_EVIDENCE_INDEX.md")
    require(rev_md.exists() and rev_md.stat().st_size > 100, "COMPUTATION_REVIEW.md intact")
    require(idx_md.exists() and idx_md.stat().st_size > 100, "COMPUTATION_EVIDENCE_INDEX.md intact")
    return {"base_commit": ctx.base_commit, "branch": br.stdout.strip()}


def _t1_fi01_02(ctx: E2EContext) -> dict[str, Any]:
    lean_bin = ctx.tool("lean")
    lake_bin = ctx.tool("lake")
    require(lean_bin.exists(), f"Missing lean binary at {lean_bin}")
    require(lake_bin.exists(), f"Missing lake binary at {lake_bin}")

    lv = run_cmd(ctx, [str(lean_bin), "--version"], cache_key="lean_version")
    kv = run_cmd(ctx, [str(lake_bin), "--version"], cache_key="lake_version")
    require_eq(lv.returncode, 0, "lean --version exit")
    require_eq(kv.returncode, 0, "lake --version exit")
    require("4.33.0" in lv.stdout, f"Expected Lean 4.33.0, got {lv.stdout!r}")

    tc = ctx.repo_root.joinpath("lean-toolchain").read_text(encoding="utf-8").strip()
    require_eq(tc, "leanprover/lean4:v4.33.0", "Root lean-toolchain pin")
    return {"lean_toolchain": tc, "lean_version": lv.stdout.splitlines()[0]}


def _t1_fi01_03(ctx: E2EContext) -> dict[str, Any]:
    cargo_bin = ctx.tool("cargo")
    manifest = ctx.repo_root.joinpath("code", "rust", "Cargo.toml")
    require(manifest.exists(), f"Missing Cargo workspace manifest {manifest}")
    res = run_cmd(
        ctx,
        [
            str(cargo_bin),
            "metadata",
            "--offline",
            "--manifest-path",
            str(manifest),
            "--format-version",
            "1",
        ],
        heavy_build=True,
        cache_key="cargo_metadata_offline",
    )
    require_eq(res.returncode, 0, f"cargo metadata --offline failed: {res.stderr}")
    meta = json.loads(res.stdout)
    pkg_names = {p.get("name") for p in meta.get("packages", [])}
    for req_crate in (
        "omega_codex_kernels",
        "linear_algebra",
        "checks_g02",
        "checks_g07",
        "checks_g09",
    ):
        require(req_crate in pkg_names, f"Missing Rust workspace crate {req_crate}")
    return {"crate_count": len(pkg_names)}


def _t1_fi01_04(ctx: E2EContext) -> dict[str, Any]:
    ssc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    require(ssc.exists(), f"Missing {ssc}")
    raw = ssc.read_bytes()
    require_eq(len(raw), PINNED_SIGNED_SUM_COUNT_BYTES, "SignedSumCount.lean byte count")
    digest = sha256_file(ssc)
    require_eq(digest, PINNED_SIGNED_SUM_COUNT_SHA256, "SignedSumCount.lean SHA-256")

    der193_node = ctx.repo_root.joinpath("dag", "v2", "nodes", "dd", "der-193.json")
    require(der193_node.is_file(), f"Missing {der193_node}")
    node_obj = parse_json_strict_no_floats(der193_node.read_bytes())
    require_eq(
        node_obj["artifacts"][0]["source_sha256"],
        digest,
        "der-193.json pinned source_sha256",
    )
    return {"bytes": len(raw), "sha256": digest}


def _t1_fi01_05(ctx: E2EContext) -> dict[str, Any]:
    lake_bin = str(ctx.tool("lake"))
    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))

    lb = run_cmd(
        ctx,
        [lake_bin, "build", "Computation.SignedSumCount"],
        heavy_build=True,
        cache_key="lake_build_signed_sum_count",
    )
    require_eq(lb.returncode, 0, f"lake build Computation.SignedSumCount failed: {lb.stderr}")

    ct = run_cmd(
        ctx,
        [
            cargo_bin,
            "test",
            "--offline",
            "--manifest-path",
            manifest,
            "-p",
            "checks_g07",
            "--test",
            "test_complexity_small_instances",
        ],
        heavy_build=True,
        cache_key="cargo_test_complexity_small",
    )
    require_eq(ct.returncode, 0, f"test_complexity_small_instances failed: {ct.stderr}")
    return {"cargo_exit": ct.returncode, "lake_exit": lb.returncode}


# ---------------------------------------------------------------------------
# FI-02: Local Atlas Derivation Packet (DER-193 Cone)
# ---------------------------------------------------------------------------


def _load_atlas_packet(ctx: E2EContext) -> dict[str, Any]:
    pkt_path = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    require(pkt_path.exists(), f"Missing Atlas packet at {pkt_path}")
    pkt = parse_json_strict_no_floats(pkt_path.read_bytes())
    require(isinstance(pkt, dict), "Atlas packet must be JSON object")
    return pkt


def _t1_fi02_01(ctx: E2EContext) -> dict[str, Any]:
    pkt = _load_atlas_packet(ctx)
    tok = pkt.get("estimated_tokens_used", pkt.get("estimated_tokens"))
    tok_int = require_int(tok, "Atlas packet estimated_tokens_used")
    require(
        2500 <= tok_int <= 4000,
        f"Atlas packet token count {tok_int} must lie in [2500, 4000]",
    )
    return {"estimated_tokens_used": tok_int}


def _t1_fi02_02(ctx: E2EContext) -> dict[str, Any]:
    pkt = _load_atlas_packet(ctx)
    cards = pkt.get("included_result_cards", [])
    require(isinstance(cards, list) and len(cards) >= 1, "Packet must include result cards")
    der193_cards = [c for c in cards if isinstance(c, dict) and c.get("result_id") == "DER-193"]
    require(len(der193_cards) == 1, "Packet must include primary DER-193 card")
    c0 = der193_cards[0]
    require_eq(c0.get("code"), "COMP-SIGNED-SUM-MODEL-COUNT", "DER-193 code")
    require("S0_lean_core_host" in c0.get("holds_on", []), "DER-193 holds_on S0_lean_core_host")
    require("signedSum_eq_models" in str(c0.get("statement", "")), "DER-193 statement")
    snap = str(pkt.get("snapshot_revision", ""))
    require(len(snap) >= 7, "Non-empty snapshot_revision")
    return {"result_id": "DER-193", "snapshot_revision": snap}


def _t1_fi02_03(ctx: E2EContext) -> dict[str, Any]:
    pkt = _load_atlas_packet(ctx)
    raw = json.dumps(pkt, sort_keys=True)
    cone_targets = (
        "DER-44983",
        "DER-44988",
        "DER-44990",
        "DER-44991",
        "DER-44992",
        "DER-12901",
        "DER-9800",
    )
    present = [cid for cid in cone_targets if cid in raw]
    require(
        len(present) >= 4,
        f"Packet must cover DER-193 S0_lean_core_host cone companions, found {present}",
    )
    require("S0_lean_core_host" in raw, "Packet must include S0_lean_core_host term metadata")
    return {"cone_present": present}


def _t1_fi02_04(ctx: E2EContext) -> dict[str, Any]:
    pkt = _load_atlas_packet(ctx)
    omitted_cnt = require_int(pkt.get("omitted_count", 0), "omitted_count")
    require(omitted_cnt >= 0, "omitted_count >= 0")
    warnings = pkt.get("missing_evidence_warnings", [])
    cards = pkt.get("included_result_cards", [])
    excl = cards[0].get("counterexamples_and_excluded_scope", []) if cards else []
    require(
        bool(warnings) or bool(excl),
        "Packet must retain warnings or counterexamples_and_excluded_scope",
    )
    raw = json.dumps(pkt, sort_keys=True)
    require("OWE-51" in raw, "Packet must record OWE-51 open boundary")
    return {"omitted_count": omitted_cnt, "warnings_count": len(warnings)}


def _t1_fi02_05(ctx: E2EContext) -> dict[str, Any]:
    require(ctx.repo_root.joinpath(".git").exists(), f"Missing .git in {ctx.repo_root}")
    _load_atlas_packet(ctx)
    dag_json = ctx.repo_root.joinpath("dag", "derivation_dag.json")
    edges_dir = ctx.repo_root.joinpath("dag", "v2", "edges")
    require(dag_json.is_file(), f"Missing {dag_json}")
    require(edges_dir.is_dir(), f"Missing {edges_dir}")
    require(
        next(edges_dir.rglob("*.json"), None) is not None,
        "dag/v2/edges must contain >= 1 JSON file",
    )

    st = run_cmd(
        ctx,
        ["git", "status", "--porcelain", "--", "dag/v2/edges", "dag/derivation_dag.json"],
        cache_key="git_status_dag_edges",
    )
    require_eq(st.returncode, 0, "git status on dag/v2/edges")
    require_eq(st.stdout.strip(), "", "dag/v2/edges and derivation_dag.json must be clean")

    _ref_base, inherited_ref, _has_head = resolve_git_comparison_base(ctx)
    diff_base = inherited_ref if inherited_ref is not None else ctx.base_commit
    df = run_cmd(
        ctx,
        ["git", "diff", "--name-only", diff_base, "--", "dag/v2/edges"],
        cache_key="git_diff_dag_edges",
    )
    require_eq(df.returncode, 0, "git diff on dag/v2/edges")
    require_eq(df.stdout.strip(), "", "Zero committed edge rewrites in dag/v2/edges")
    return {"dirty_files": 0}


# ---------------------------------------------------------------------------
# FI-03: Common Tensor Mechanism Formal & Prose Spine
# ---------------------------------------------------------------------------


def _read_u0_paper(ctx: E2EContext) -> str:
    p = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper.md"
    )
    require(p.exists(), f"Missing {p}")
    return p.read_text(encoding="utf-8")


def _t1_fi03_01(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    low = prose.lower()
    has_clique = ("clique" in low) and (("k," in low) or ("\\lambda" in low) or ("λ" in prose))
    has_complete_net = ("t_{k" in low) or ("f_{k" in low) or ("complete network" in low) or ("wire network" in low)
    require(
        has_clique and has_complete_net,
        "paper.md must connect (K, lambda)-cliques and complete wire networks T_{k,l} / f_{k,l}",
    )
    return {"has_clique": has_clique, "has_complete_net": has_complete_net}


def _t1_fi03_02(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx)).lower()
    has_bit_fact = ("factors through" in prose) or ("bit factorization" in prose) or ("2^c" in prose)
    has_hub = ("hub" in prose) and ("restriction" in prose)
    require(
        has_bit_fact and has_hub,
        "paper.md must document equivalence between c-bit integer factorization and two-hub wire restriction",
    )
    return {"has_bit_fact": has_bit_fact, "has_hub": has_hub}


def _t1_fi03_03(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    low = prose.lower()
    require(
        ("akk22" in low) or ("austrin" in low) or ("balanced cut" in low),
        "paper.md must discuss [AKK22] balanced-cut single-tree lower bound",
    )
    require(
        check_lower_bound_triples(prose, ("akk22", "austrin", "balanced cut", "single-tree")),
        "[AKK22] single-tree lower bound in paper.md must state (task, comparison class, cost)",
    )
    return {"akk22_triple_present": True}


def _t1_fi03_04(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    low = prose.lower()
    has_11_12 = ("11/12" in prose) or ("\\frac{11}{12}" in prose)
    has_sqrt2 = ("\\sqrt{2}" in prose) or ("sqrt(2)" in low) or ("sqrt{2}" in low)
    has_partition = ("octonion" in low) and (
        ("heisenberg" in low) or ("meixner" in low) or ("frobenius" in low) or ("partition" in low)
    )
    require(
        has_11_12 and has_sqrt2 and has_partition,
        "paper.md must compare octonion 11/12 and partition/Heisenberg/Meixner 1/sqrt(2) crossing trade-offs",
    )
    ledger = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper_claim_ledger.md"
    ).read_text(encoding="utf-8")
    require("U0C-41" in ledger or "SignedTensorCrossing" in ledger, "New U0C-* claim bound in ledger")
    return {"has_11_12": has_11_12, "has_sqrt2": has_sqrt2}


def _t1_fi03_05(ctx: E2EContext) -> dict[str, Any]:
    root_lake = ctx.repo_root.joinpath("lakefile.toml").read_text(encoding="utf-8")
    require(
        "Computation.SignedTensorCrossing" in root_lake,
        "Root lakefile.toml must register Computation.SignedTensorCrossing",
    )
    lean_file = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(lean_file.exists(), f"Missing {lean_file}")

    lake_bin = str(ctx.tool("lake"))
    bld = run_cmd(
        ctx,
        [lake_bin, "build", "Computation.SignedTensorCrossing"],
        heavy_build=True,
        cache_key="lake_build_signed_tensor_crossing",
    )
    require_eq(
        bld.returncode,
        0,
        f"lake build Computation.SignedTensorCrossing failed: {bld.stderr}",
    )
    return {"lake_exit": bld.returncode}


# ---------------------------------------------------------------------------
# FI-04: 3-Bit Crossing Tensor & Octonion Signed Decomposition (2X = R + C)
# ---------------------------------------------------------------------------


def _t1_fi04_01(ctx: E2EContext) -> dict[str, Any]:
    payload, raw_bytes = load_replay_json(ctx)
    oa = oracle_a_crossing3_summary()
    checked = require_int(payload.get("identity_checked_inputs"), "identity_checked_inputs")
    require_eq(checked, oa["checked_inputs"], "identity_checked_inputs == 4096")
    require(b"\r" not in raw_bytes and raw_bytes.endswith(b"\n"), "LF-terminated JSON stdout")
    return {"identity_checked_inputs": checked}


def _t1_fi04_02(ctx: E2EContext) -> dict[str, Any]:
    _, json_bytes = load_replay_json(ctx)
    _, rec_bytes = load_committed_receipt_json(ctx)
    require_eq(rec_bytes, json_bytes, "Receipt must match --json stdout byte-for-byte")

    script = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "signed_tensor_reframing_replay.py",
    )
    chk = run_cmd(
        ctx,
        [*python_cmd_prefix(), str(script), "--check"],
        cache_key="replay_cli_check",
    )
    require_eq(chk.returncode, 0, f"signed_tensor_reframing_replay.py --check failed: {chk.stderr}")
    return {"receipt_bytes": len(rec_bytes)}


def _t1_fi04_03(ctx: E2EContext) -> dict[str, Any]:
    script = str(
        ctx.repo_root.joinpath(
            "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
            "code",
            "signed_tensor_reframing_replay.py",
        )
    )
    base_py = python_cmd_prefix()[0]
    r1 = run_cmd(ctx, [base_py, "-B", script, "--json"])
    r2 = run_cmd(ctx, [base_py, "-B", script, "--json"])
    r3 = run_cmd(ctx, [base_py, "-B", "-O", script, "--json"])
    require_eq(r1.returncode, 0, "Run 1 exit")
    require_eq(r2.returncode, 0, "Run 2 exit")
    require_eq(r3.returncode, 0, "Run 3 (-O) exit")
    require_eq(r1.stdout_bytes, r2.stdout_bytes, "Run 1 vs Run 2 deterministic bytes")
    require_eq(r1.stdout_bytes, r3.stdout_bytes, "Standard vs -O deterministic bytes")
    return {"byte_len": len(r1.stdout_bytes)}


def _t1_fi04_04(ctx: E2EContext) -> dict[str, Any]:
    probe = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    require(probe["decl_count"] >= 5, "SignedTensorCrossing declarations present")
    require(probe["theorem_count"] >= 1, "SignedTensorCrossing theorems present")
    lean_txt = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").read_text(
        encoding="utf-8"
    )
    require("sigma" in lean_txt or "phi" in lean_txt, "Octonion sign/phase defined in Lean")
    return {"decl_count": probe["decl_count"], "theorem_count": probe["theorem_count"]}


def _t1_fi04_05(ctx: E2EContext) -> dict[str, Any]:
    g07_toml = ctx.repo_root.joinpath("code", "rust", "checks", "checks_g07", "Cargo.toml")
    require(
        "test_signed_tensor_crossing" in g07_toml.read_text(encoding="utf-8"),
        "checks_g07/Cargo.toml must register [[test]] test_signed_tensor_crossing",
    )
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
            "checks_g07",
            "--test",
            "test_signed_tensor_crossing",
        ],
        heavy_build=True,
        cache_key="cargo_test_signed_tensor_crossing",
    )
    require_eq(res.returncode, 0, f"Rust test_signed_tensor_crossing failed: {res.stderr}")
    return {"cargo_exit": res.returncode}


# ---------------------------------------------------------------------------
# FI-05: Exact Q-Ranks Across Splits ((64,8,64), (64,64,8), (1,29,29))
# ---------------------------------------------------------------------------


def _t1_fi05_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    oa = oracle_a_crossing3_summary()
    require_eq(ranks["row"], oa["ranks_q"]["row"], "Row split Q-ranks (X=64, R=8, C=64)")
    return {"row_ranks": list(ranks["row"])}


def _t1_fi05_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    oa = oracle_a_crossing3_summary()
    require_eq(ranks["col"], oa["ranks_q"]["col"], "Col split Q-ranks (X=64, R=64, C=8)")
    require_eq(ranks["row"][1], ranks["col"][2], "y <-> u symmetry rk_row(R) == rk_col(C)")
    return {"col_ranks": list(ranks["col"])}


def _t1_fi05_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    oa = oracle_a_crossing3_summary()
    require_eq(ranks["diag"], oa["ranks_q"]["diag"], "Diag split Q-ranks (X=1, R=29, C=29)")
    return {"diag_ranks": list(ranks["diag"])}


def _t1_fi05_04(ctx: E2EContext) -> dict[str, Any]:
    lean_path = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    txt = lean_path.read_text(encoding="utf-8")
    require(
        "CountDerivLowerBounds" in txt and "ConstructiveRationalHost" in txt,
        "SignedTensorCrossing.lean must import CountDerivLowerBounds and ConstructiveRationalHost",
    )
    probe = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    require_eq(probe["bad_declarations"], [], "Zero disallowed axioms in rank proofs")
    return {"theorem_count": probe["theorem_count"]}


def _t1_fi05_05(ctx: E2EContext) -> dict[str, Any]:
    spine_mod = ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "mod.rs").read_text(encoding="utf-8")
    spine_rs = ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs")
    test_rs = ctx.repo_root.joinpath(
        "code", "rust", "checks", "checks_g07", "tests", "test_signed_tensor_crossing.rs"
    )
    require("signed_tensor_crossing" in spine_mod, "information_theory/mod.rs must expose signed_tensor_crossing")
    require(spine_rs.exists() and test_rs.exists(), "Rust kernel and integration test files exist")
    res = _t1_fi04_05(ctx)
    return {"rust_passed": res["cargo_exit"] == 0}


# ---------------------------------------------------------------------------
# FI-06: Sign-Necessity, Single-Piece Insufficiency & Nonnegative Obstruction
# ---------------------------------------------------------------------------


def _t1_fi06_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    oa = oracle_a_crossing3_summary()
    abs_fail = require_int(payload.get("abs_failure_count"), "abs_failure_count")
    require_eq(abs_fail, oa["abs_failure_count"], "abs_failure_count == 448")
    return {"abs_failure_count": abs_fail, "first_witness": list(oa["first_abs_witness"])}


def _t1_fi06_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    oa = oracle_a_crossing3_summary()
    nn_lb = require_int(
        payload.get("nonneg_rank_sum_lower_bound"),
        "nonneg_rank_sum_lower_bound",
    )
    require_eq(nn_lb, oa["nonneg_rank_sum_lower_bound"], "nonneg_rank_sum_lower_bound == 64")
    ranks = extract_ranks_over_q(payload)
    signed_sum = ranks["row"][1] + ranks["col"][2]
    require_eq(signed_sum, 16, "Signed directional rank sum 8 + 8 == 16")
    require(nn_lb == 4 * signed_sum, "4x additive rank-sum gap")
    return {"nonneg_lb": nn_lb, "signed_sum": signed_sum}


def _t1_fi06_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    lean_txt = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").read_text(
        encoding="utf-8"
    )
    raw_json = json.dumps(payload, sort_keys=True).lower()
    has_single_piece = (
        ("single_piece" in raw_json)
        or ("insufficien" in raw_json)
        or ("alone" in lean_txt.lower())
        or ("single" in lean_txt.lower())
    )
    require(
        has_single_piece,
        "Replay JSON or Lean module must record single-piece insufficiency witness",
    )
    return {"single_piece_recorded": True}


def _t1_fi06_04(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    oa = oracle_a_crossing3_summary()
    require_eq(oa["ranks_f2"]["row"], (64, 8, 8), "Oracle A F2 rank collapse")
    lean_txt = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").read_text(
        encoding="utf-8"
    )
    raw_json = json.dumps(payload, sort_keys=True).lower()
    has_char2 = (
        ("f2" in raw_json)
        or ("mod2" in raw_json)
        or ("mod_2" in raw_json)
        or ("char" in raw_json)
        or ("% 2" in lean_txt)
        or ("mod 2" in lean_txt.lower())
    )
    require(has_char2, "Characteristic-2 / mod-2 collapse witness must be recorded")
    return {"f2_row_ranks": list(oa["ranks_f2"]["row"])}


def _t1_fi06_05(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    certs = extract_certificates_summary(payload)
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    require(
        check_lower_bound_triples(prose, ("nonnegative", "r' + c'", "64", "rk_")),
        "Monograph nonnegative rank-sum lower bound must state (task, comparison class, cost)",
    )
    return {"obstruction_triples_count": len(certs["obstruction_triples"])}


# ---------------------------------------------------------------------------
# FI-07: General lambda-Bit Grouped Pieces A_0..A_t (Lemma 2, rho = 11/12)
# ---------------------------------------------------------------------------


def _t1_fi07_01(ctx: E2EContext) -> dict[str, Any]:
    ob = oracle_b_grouped_lambda_summary()
    require_eq(ob["parity_zero_checked"], 262144, "Oracle B t=2 parity-zero inputs")
    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["parity_zero_checked"], ob["parity_zero_checked"], "FI-07 t=2 parity-zero inputs")
    require_eq(gl["a_row_ranks"], (64, 960, 4096), "FI-07 t=2 grouped piece row ranks")
    return {"mode": gl["mode"], "t2_parity_zero_checked": gl["parity_zero_checked"]}


def _t1_fi07_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ob = oracle_b_grouped_lambda_summary()
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["max_abs"], ob["max_abs"], "FI-07 t=2 max |A_i| == [1, 2, 1]")
    return {"max_abs_t2": gl["max_abs"]}


def _t1_fi07_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ob = oracle_b_grouped_lambda_summary()
    exps = ob["exponents"]
    require_eq(exps["c_row"], [8, 11, 12], "t=2 c_row")
    require_eq(exps["c_col"], [12, 11, 8], "t=2 c_col")
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["c_row"], [8, 11, 12], "Reported t=2 c_row")
    require_eq(gl["c_col"], [12, 11, 8], "Reported t=2 c_col")
    for idx_i in range(3):
        require(
            gl["c_row"][idx_i] + gl["c_col"][idx_i] <= 22,
            "Reported c_row + c_col must satisfy <= 11*t",
        )
    return {"c_sum": exps["c_sum"]}


def _t1_fi07_04(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ob = oracle_b_grouped_lambda_summary()
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["a_row_ranks"], ob["row_ranks"][1:], "t=2 (lambda=6) (A_0, A_1, A_2) Q-ranks")
    _t1_fi04_05(ctx)
    return {"oracle_t2_row_ranks": list(ob["row_ranks"]), "verified_a_ranks": list(gl["a_row_ranks"])}


def _t1_fi07_05(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(len(gl["a_row_ranks"]), 3, "t=2 grouped expansion has t+1 == 3 pieces")
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    require(
        ("t+1" in prose.replace(" ", "")) or ("t + 1" in prose),
        "paper.md must explain grouped (t+1) polynomial pieces vs 2^t ungrouped explosion",
    )
    return {"grouped_t2_pieces": len(gl["a_row_ranks"]), "ungrouped_t2_pieces": 4}


# ---------------------------------------------------------------------------
# FI-08: Surrounding Finite Tensor Network Contraction Preservation
# ---------------------------------------------------------------------------


def _t1_fi08_01(ctx: E2EContext) -> dict[str, Any]:
    fb = oracle_b_surrounding_frame_fixture()
    require_eq(fb["z_r"] + fb["z_c"], 2 * fb["z"], "Surrounding k=1 contraction preservation")
    payload, _ = load_replay_json(ctx)
    sn = verify_fi08_evidence(ctx, payload)
    require(len(sn["records"]) >= 1, "At least 1 verified surrounding network record")
    r0 = sn["records"][0]
    require_eq(r0["reconstructed_z"], r0["z_direct"], "reconstructed_z == z_direct")
    return {"mode": sn["mode"], "z_direct": r0["z_direct"]}


def _t1_fi08_02(ctx: E2EContext) -> dict[str, Any]:
    fb = oracle_b_surrounding_frame_fixture()
    require_eq(sum(fb["k2_branches"].values()), 4 * fb["k2_direct"], "k=2 4-branch sum == 4*Z")
    payload, _ = load_replay_json(ctx)
    verify_fi08_evidence(ctx, payload)
    fi10 = verify_fi10_benchmarks(payload)
    require_eq(fi10["ladder"][2]["branch_count"], 4, "k=2 multi-crossing 4-branch evaluation")
    _t1_fi04_05(ctx)
    return {"k2_direct": fb["k2_direct"]}


def _t1_fi08_03(ctx: E2EContext) -> dict[str, Any]:
    lean_path = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(lean_path.is_file(), f"Missing {lean_path}")
    lean_raw = lean_path.read_text(encoding="utf-8")
    require(scan_lean_bypass_hazards(lean_raw)["is_core_clean"], "Lean bypass scan clean")
    lean_clean = strip_lean_comments_and_strings(lean_raw).lower()
    require(
        any(tok in lean_clean for tok in ("network", "contract", "surrounding", "branch")),
        "SignedTensorCrossing.lean must declare finite network contraction preservation",
    )
    probe = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    require(probe["theorem_count"] >= 8, f"Expected >= 8 theorems, got {probe['theorem_count']}")
    require_eq(probe["bad_declarations"], [], "Zero Classical.choice in network theorems")
    return {"theorem_count": probe["theorem_count"]}


def _t1_fi08_04(ctx: E2EContext) -> dict[str, Any]:
    tests_dir = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "code", "tests"
    )
    new_test = tests_dir.joinpath("test_signed_tensor_reframing.py")
    require(new_test.is_file(), f"Missing {new_test}")
    res = run_cmd(
        ctx,
        [
            *python_cmd_prefix(),
            "-m",
            "unittest",
            "discover",
            "-s",
            str(tests_dir),
            "-p",
            "test_signed_tensor_reframing.py",
        ],
        cache_key="unittest_discover_u0",
    )
    require_eq(res.returncode, 0, f"unittest discover failed: {res.stderr}\n{res.stdout}")
    return {"unittest_exit": res.returncode}


def _t1_fi08_05(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    sn = verify_fi08_evidence(ctx, payload)
    for rec in sn["records"]:
        k_val = rec["k"]
        require_eq(rec["branch_sum"] % (1 << k_val), 0, "branch_sum divisible by 2^k")
        require_eq(rec["branch_sum"] >> k_val, rec["z_direct"], "(branch_sum >> k) == z_direct")
        require_eq(rec["reconstructed_z"], rec["z_direct"], "reconstructed_z == z_direct")
    fb = oracle_b_surrounding_frame_fixture()
    require_eq((fb["z_r"] + fb["z_c"]) >> 1, fb["z"], "Exact shift recovery")
    return {"records_checked": len(sn["records"]), "reconstructed_z": sn["records"][0]["reconstructed_z"]}


# ---------------------------------------------------------------------------
# FI-09: Full 5-Parameter Resource Cost Accounting (DecompCostLedger)
# ---------------------------------------------------------------------------


def _t1_fi09_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ledgers = extract_normalized_ledgers(payload)
    require(len(ledgers) >= 2, "At least 2 DecompCostLedger records must be emitted")
    has_coeff = any(lg["coeff_metric"] is not None for lg in ledgers)
    require(has_coeff, "DecompCostLedger must include max_coeff_abs / coeff_bits")
    for lg in ledgers:
        require(lg["branch_count"] >= 1, "branch_count >= 1")
        require(lg["branch_arith_ops"] >= 0, "branch_arith_ops >= 0")
        require(lg["peak_memory_entries"] >= 1, "peak_memory_entries >= 1")
        require(lg["reconstruction_ops"] >= 0, "reconstruction_ops >= 0")
    return {"ledger_count": len(ledgers)}


def _t1_fi09_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    oc = oracle_c_subset_dp_summary(False)
    rec = find_benchmark_record(
        payload["winning_family"],
        expected_unsplit_ops=oc["fc_64_2_4"]["unsplit"]["min_ops"],
        param_tuple=(64, 2, 4),
    )
    sub_ledgers = extract_normalized_ledgers(rec)
    require(len(sub_ledgers) >= 1, "FC8(64,2,4) must carry a normalized ledger")
    require_eq(
        sub_ledgers[0]["peak_memory_entries"],
        oc["fc_64_2_4"]["peak_memory_entries"],
        "Sequential accumulator peak_memory_entries == 2097152 (NOT multiplied by B=2)",
    )
    return {"fc64_peak_memory": sub_ledgers[0]["peak_memory_entries"]}


def _t1_fi09_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ledgers = extract_normalized_ledgers(payload)
    require(len(ledgers) >= 1, "Ledgers present")
    for lg in ledgers:
        if lg["branch_count"] >= 2:
            require(
                lg["reconstruction_ops"] >= lg["branch_count"] - 1,
                f"Multi-branch reconstruction_ops ({lg['reconstruction_ops']}) must be >= B-1",
            )
            require_eq(
                lg["total_arith_ops"],
                lg["branch_arith_ops"] + lg["reconstruction_ops"],
                "total_arith_ops == branch_arith_ops + reconstruction_ops",
            )
    return {"checked_ledgers": len(ledgers)}


def _t1_fi09_04(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ledgers = extract_normalized_ledgers(payload)
    with_coeff = [
        lg
        for lg in ledgers
        if lg["max_coeff_abs"] is not None or lg["coeff_bits"] is not None
    ]
    require(len(with_coeff) >= 1, "At least 1 ledger must report max_coeff_abs or coeff_bits")
    for lg in with_coeff:
        if lg["max_coeff_abs"] is not None:
            require(type(lg["max_coeff_abs"]) is int and lg["max_coeff_abs"] >= 1, "max_coeff_abs >= 1")
        if lg["coeff_bits"] is not None:
            require(type(lg["coeff_bits"]) is int and lg["coeff_bits"] >= 0, "coeff_bits >= 0")
    return {"coeff_ledgers": len(with_coeff)}


def _t1_fi09_05(ctx: E2EContext) -> dict[str, Any]:
    lean_txt = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").read_text(
        encoding="utf-8"
    )
    rust_txt = ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs").read_text(
        encoding="utf-8"
    )
    require(
        "DecompCostLedger" in lean_txt or "branch_count" in lean_txt or "branchCount" in lean_txt,
        "DecompCostLedger formalized in SignedTensorCrossing.lean",
    )
    require(
        "DecompCostLedger" in rust_txt,
        "DecompCostLedger implemented in signed_tensor_crossing.rs",
    )
    return {"lean_and_rust_ledger_present": True}


# ---------------------------------------------------------------------------
# FI-10: Winning vs Disappearing-Saving Finite Network Families (Subset-DP)
# ---------------------------------------------------------------------------


def _t1_fi10_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    lg32 = fi10["fc_32_2_4"]
    oc = oracle_c_subset_dp_summary(False)["fc_32_2_4"]
    require_eq(lg32["unsplit_min_ops"], oc["unsplit"]["min_ops"], "FC8(32,2,4) unsplit_min_ops")
    require_eq(lg32["branch_arith_ops"], oc["branch_arith_ops"], "FC8(32,2,4) branch_arith_ops")
    require(lg32["total_arith_ops"] < lg32["unsplit_min_ops"], "FC8(32,2,4) strict op win")
    require_eq(lg32["peak_memory_entries"], 524288, "FC8(32,2,4) signed peak memory")
    return {"signed_ops": lg32["total_arith_ops"], "unsplit_ops": lg32["unsplit_min_ops"]}


def _t1_fi10_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    lg64 = fi10["fc_64_2_4"]
    oc = oracle_c_subset_dp_summary(False)["fc_64_2_4"]
    require_eq(lg64["unsplit_min_ops"], oc["unsplit"]["min_ops"], "FC8(64,2,4) unsplit_min_ops")
    require_eq(lg64["branch_arith_ops"], oc["branch_arith_ops"], "FC8(64,2,4) branch_arith_ops")
    require(lg64["total_arith_ops"] < 2751496192, "FC8(64,2,4) strict op saving")
    return {"op_saving": 2751496192 - lg64["total_arith_ops"]}


def _t1_fi10_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    lg128 = fi10["fc_128_2_32"]
    lg_mem = fi10["fc_32_2_2"]
    require_eq(lg128["unsplit_min_ops"], 1260573032448, "FC8(128,2,32) unsplit_min_ops")
    require(2 * lg128["total_arith_ops"] < lg128["unsplit_min_ops"], "FC8(128,2,32) >2x op saving")
    require_eq(lg_mem["peak_memory_entries"], 131072, "FC8(32,2,2) signed peak 131072")
    require(lg_mem["unsplit_min_peak"] >= 4 * lg_mem["peak_memory_entries"], "FC8(32,2,2) >=4x memory win")
    return {
        "fc128_signed_ops": lg128["total_arith_ops"],
        "fc32_2_2_peak": lg_mem["peak_memory_entries"],
    }


def _t1_fi10_04(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    oc = oracle_c_subset_dp_summary(True)
    lad = fi10["ladder"]
    require_eq(lad[1]["unsplit_min_ops"], oc["ladder_k1"]["unsplit"]["min_ops"], "Ladder k=1 unsplit")
    require_eq(lad[2]["unsplit_min_ops"], oc["ladder_k2"]["unsplit"]["min_ops"], "Ladder k=2 unsplit")
    require_eq(lad[3]["unsplit_min_ops"], oc["ladder_k3"]["unsplit"]["min_ops"], "Ladder k=3 unsplit")
    return {
        "ladder_k1": [lad[1]["unsplit_min_ops"], lad[1]["total_arith_ops"]],
        "ladder_k3": [lad[3]["unsplit_min_ops"], lad[3]["total_arith_ops"]],
    }


def _t1_fi10_05(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    oc = oracle_c_subset_dp_summary(False)
    require(oc["series_k2"]["total_arith_ops"] > oc["series_k2"]["unsplit_min_ops"], "Oracle C SeriesCells k=2 loss")
    k0, lg0 = fi10["series"][0]
    require(k0 >= 2 and lg0["total_arith_ops"] > lg0["unsplit_min_ops"], "SeriesCells loss verified")
    return {"series_first_k": k0, "series_records": len(fi10["series"])}


# ---------------------------------------------------------------------------
# FI-11: Dual Semantic + Resource Certificate & Constructive Party Pseudometrics
# ---------------------------------------------------------------------------


def _t1_fi11_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    cs = extract_certificates_summary(payload)
    require(cs["has_saving_certified"] and cs["semantic_found"], "SAVING_CERTIFIED + SemanticCert")
    return {"saving_certified": True}


def _t1_fi11_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    cs = extract_certificates_summary(payload)
    require(cs["has_overhead_dominates"], "OVERHEAD_DOMINATES certificate present")
    return {"overhead_dominates": True}


def _t1_fi11_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    cs = extract_certificates_summary(payload)
    require(
        cs["has_crossing_64_obstruction"] and 64 in cs["obstruction_lower_bounds"],
        "ObstructionResourceCert lower bound 64 present",
    )
    return {"triples": len(cs["obstruction_triples"])}


def _t1_fi11_04(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ps = extract_pseudometric_summary(payload)
    oe = oracle_e_pseudometric_summary()
    require(ps["zero_nonsep_found"], "Explicit u != v, d(u,v) == 0 witness present")
    return {
        "matrices_checked": ps["matrices_checked"],
        "oracle_ghz3_exp": str(oe["ghz3_exponent"]),
    }


def _t1_fi11_05(ctx: E2EContext) -> dict[str, Any]:
    u0_lean_dir = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "lean4"
    )
    ltoml = u0_lean_dir.joinpath("lakefile.toml").read_text(encoding="utf-8")
    require(
        "FromU0ToComputation.SignedTensorReframing" in ltoml,
        "Monograph lakefile.toml must register FromU0ToComputation.SignedTensorReframing",
    )
    mod_path = u0_lean_dir.joinpath("FromU0ToComputation", "SignedTensorReframing.lean")
    require(mod_path.exists(), f"Missing {mod_path}")

    lake_bin = str(ctx.tool("lake"))
    bld = run_cmd(
        ctx,
        [lake_bin, "build", "FromU0ToComputation.SignedTensorReframing"],
        cwd=u0_lean_dir,
        heavy_build=True,
        cache_key="lake_build_u0_signed_tensor_reframing",
    )
    require_eq(
        bld.returncode,
        0,
        f"Monograph lake build FromU0ToComputation.SignedTensorReframing failed: {bld.stderr}",
    )
    return {"u0_lake_exit": bld.returncode}


# ---------------------------------------------------------------------------
# FI-12: VP-VNP Resource Geometry, Flat-vs-Contracting & Two Strict Boundaries
# ---------------------------------------------------------------------------


def _t1_fi12_01(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx)).lower()
    for term in ("spectral", "pseudometric", "cat(0)", "hub"):
        require(term in prose, f"paper.md missing VP-VNP resource-geometry concept {term!r}")
    return {"geometry_terms_checked": 4}


def _t1_fi12_02(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    low = prose.lower()
    require("flat" in low and "contracting" in low, "paper.md must state flat-vs-contracting split")
    require("vp" in low and "vnp" in low, "paper.md must discuss VP vs VNP")
    ledger = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "from_u0_to_computation_paper_claim_ledger.md"
    ).read_text(encoding="utf-8")
    require("OWE-51" in ledger and "OPEN" in ledger, "OWE-51 must remain OPEN in ledger")
    return {"owe51_open": True}


def _t1_fi12_03(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    low = prose.lower()
    has_char2_guard = ("hamiltonian" in low or "hc_" in low or "hc" in low) and (
        "perm" in low and "det" in low
    )
    has_m0 = ("m_0" in prose) or ("non-effective" in low) or ("noneffective" in low)
    has_bool_ideal = ("boolean" in low and "ideal" in low) or bool(re.search(r"(x(?:_[0-9i]+)?)\^2\s*-\s*\1\b", prose))
    require(
        has_char2_guard and has_m0 and has_bool_ideal,
        "paper.md must state char-2 PERM=det vs HC_m guard, non-effective m_0, and Boolean ideal barrier",
    )
    return {"char2_guard": True, "m0_guard": True, "boolean_ideal_guard": True}


def _t1_fi12_04(ctx: E2EContext) -> dict[str, Any]:
    u0_prose = markdown_prose_preserving_lines(_read_u0_paper(ctx)).lower()
    ch_prose = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("experiments", "chalmers", "paper.md").read_text(encoding="utf-8")
    ).lower()
    require(
        "lorentzian" in u0_prose and ("backreaction" in u0_prose or "matter" in u0_prose),
        "papers/paper.md must enforce non-Lorentzian / non-backreaction boundary",
    )
    require(
        ("matter" in ch_prose or "geometry" in ch_prose),
        "chalmers/paper.md must maintain matter-geometry boundary",
    )
    return {"strict_boundary_1": True}


def _t1_fi12_05(ctx: E2EContext) -> dict[str, Any]:
    u0_prose = markdown_prose_preserving_lines(_read_u0_paper(ctx))
    low = u0_prose.lower()
    has_nonconst = ("zorn" in low or "ultrafilter" in low or "classical.choice" in low) and (
        "oracle" in low or "nonconstructive" in low
    )
    require(
        has_nonconst,
        "paper.md must state Zorn/ultrafilter/Classical.choice spectral non-oracle boundary",
    )
    return {"strict_boundary_2": True}


# ---------------------------------------------------------------------------
# FI-13: Direct Bridge to DER-193, Hadamard-CCZ & 4-Guard Conditional Route
# ---------------------------------------------------------------------------


def _t1_fi13_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    od = oracle_d_der193_summary()
    db = extract_der193_bridge_summary(payload)
    require_eq(db["x012"]["models"], 7, "x012 models == 7")
    require_eq(db["x012"]["signed_sum"], od["x012"]["signed_sum"], "x012 S == 6")
    require_eq(db["mixed"]["models"], 3, "mixed models == 3")
    require_eq(db["mixed"]["signed_sum"], -2, "mixed S == -2")
    require_eq(
        sha256_file(ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")),
        PINNED_SIGNED_SUM_COUNT_SHA256,
        "SignedSumCount.lean untouched",
    )
    return {"x012_s": db["x012"]["signed_sum"]}


def _t1_fi13_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    hb = extract_hadamard_ccz_bridge_summary(payload)
    require_eq(hb["x012_amp"], 6, "Hadamard-CCZ x012 amplitude 6 == S(x0*x1*x2)")
    u0_lean_p = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    )
    require(u0_lean_p.is_file(), f"Missing {u0_lean_p}")
    u0_lean = u0_lean_p.read_text(encoding="utf-8")
    require(
        "QuantumCircuitBridge" in u0_lean or "h3_ccz_h3" in u0_lean,
        "SignedTensorReframing.lean must bridge QuantumCircuitBridge",
    )
    return {"h3_ccz_h3_000_re": hb["x012_amp"]}


def _t1_fi13_03(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    extract_hadamard_ccz_bridge_summary(payload)
    raw = json.dumps(payload["hadamard_ccz_bridge"], sort_keys=True).lower()
    require(
        ("degree" in raw or "quadratic" in raw or "cubic" in raw or "ccz" in raw),
        "hadamard_ccz_bridge must contrast degree-2 vs degree-3 phase polynomials",
    )
    return {"degree2_vs_degree3_recorded": True}


def _t1_fi13_04(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    od = oracle_d_der193_summary()
    db = extract_der193_bridge_summary(payload)
    require_eq(db["all_occur"]["models_full"], od["unused_5"]["models_full"], "AllOccur n=5 models == 28")
    require_eq(db["all_occur"]["signed_sum"], od["unused_5"]["signed_sum"], "AllOccur n=5 S == 24")
    require(db["dedup_00"]["cnf_nodup"] is True, "dedup_00.cnf_nodup must be True")
    require_eq(db["dedup_00"]["signed_sum"], 0, "dedup_00.signed_sum == 0")
    return {"n5_models": db["all_occur"]["models_full"], "n5_s": db["all_occur"]["signed_sum"]}


def _t1_fi13_05(ctx: E2EContext) -> dict[str, Any]:
    u0_txt = _read_u0_paper(ctx)
    eth_txt = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "p_vs_np_and_eth_from_genesis.md"
    ).read_text(encoding="utf-8")
    combined = u0_txt + "\n" + eth_txt
    require(
        ("\\sqrt{\\log n}" in combined or "sqrt(log n)" in combined.lower()),
        "Conditional 2^{O(n / sqrt(log n))} bound must be documented",
    )
    require(
        ("10000" in combined.replace(",", "").replace("\\,", "") or "10^8" in combined or "10^{10" in combined),
        "Explicit practical-SAT threshold disclaimers (10^{10,000} / 10^{10^8}) must be documented",
    )
    return {"practical_sat_disclaimer_present": True}


# ---------------------------------------------------------------------------
# FI-14: Discovery-Projection-Reconstruction Unification & Chalmers Link
# ---------------------------------------------------------------------------


def _t1_fi14_01(ctx: E2EContext) -> dict[str, Any]:
    prose = markdown_prose_preserving_lines(_read_u0_paper(ctx)).lower()
    for triad_word in ("discovery", "projection", "reconstruction"):
        require(triad_word in prose, f"paper.md missing triad stage {triad_word!r}")
    u0_lean = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    ).read_text(encoding="utf-8")
    require(
        "BoundaryProjectionBridge" in u0_lean,
        "SignedTensorReframing.lean must import/extend BoundaryProjectionBridge",
    )
    return {"triad_unified": True}


def _t1_fi14_02(ctx: E2EContext) -> dict[str, Any]:
    wde_paper = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers", "witnessed_difference_erasure_paper.md"
    )
    wde_txt = wde_paper.read_text(encoding="utf-8")
    require(
        "crossing" in wde_txt.lower() or "reframing" in wde_txt.lower(),
        "witnessed_difference_erasure/paper.md must cross-reference signed tensor reframing",
    )
    require_eq(scan_text_claim_hygiene(wde_txt), [], "WDE paper.md Claim Hygiene")
    require_eq(scan_text_legacy_terms(wde_txt), [], "WDE paper.md Terms fence")
    require_eq(validate_markdown_relative_links(ctx.repo_root, wde_paper), [], "WDE paper.md links")
    return {"wde_clean": True}


def _t1_fi14_03(ctx: E2EContext) -> dict[str, Any]:
    wde_script = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "review_bridges_check.py",
    )
    wde_rec = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "witnessed_difference_erasure",
        "evidence",
        "review_bridges_receipt.json",
    )
    require_eq(
        sha256_file(wde_rec),
        PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST,
        "review_bridges_receipt.json pinned SHA-256",
    )
    chk = run_cmd(
        ctx,
        [*python_cmd_prefix(), str(wde_script), "--check"],
        cache_key="wde_review_bridges_check",
    )
    require_eq(chk.returncode, 0, f"review_bridges_check.py --check failed: {chk.stderr}")
    return {"review_bridges_exit": chk.returncode}


def _t1_fi14_04(ctx: E2EContext) -> dict[str, Any]:
    ch_paper = ctx.repo_root.joinpath("experiments", "chalmers", "paper.md")
    ch_txt = ch_paper.read_text(encoding="utf-8")
    low = ch_txt.lower()
    require(
        ("crossing" in low or "reframing" in low) and ("cs-01" in low or "der-16579" in low),
        "chalmers/paper.md must link tensor reframing to CS-01 / DER-16579 computation/readout leg",
    )
    require_eq(scan_text_claim_hygiene(ch_txt), [], "chalmers/paper.md Claim Hygiene")
    require_eq(scan_text_legacy_terms(ch_txt), [], "chalmers/paper.md Terms fence")
    require_eq(
        validate_markdown_relative_links(ctx.repo_root, ch_paper),
        [],
        "chalmers/paper.md relative links",
    )
    return {"chalmers_clean": True}


def _t1_fi14_05(ctx: E2EContext) -> dict[str, Any]:
    ch_low = ctx.repo_root.joinpath("experiments", "chalmers", "paper.md").read_text(
        encoding="utf-8"
    ).lower()
    u0_low = _read_u0_paper(ctx).lower()
    require(
        ("matter" in ch_low and "geometry" in ch_low) and ("matter" in u0_low and "geometry" in u0_low),
        "Both chalmers/paper.md and papers/paper.md must keep shared matter-geometry dynamics separate",
    )
    return {"matter_geometry_separated": True}


# ---------------------------------------------------------------------------
# FI-15: External Lean Quarantine Audit & Monograph Remediation
# ---------------------------------------------------------------------------


def _t1_fi15_01(ctx: E2EContext) -> dict[str, Any]:
    ext_md = ctx.repo_root.joinpath("atlas", "external_lean_sources.md")
    txt = ext_md.read_text(encoding="utf-8")
    low = txt.lower()
    for req_tok in (
        "anthropics/formal-math",
        "4.33.1",
        "0df444a360e",
        "classical.choice",
        "apache",
    ):
        require(req_tok in low, f"atlas/external_lean_sources.md missing {req_tok!r}")
    require(
        "eth" in low and ("vp-vnp" in low or "vp_vnp" in low),
        "external_lean_sources.md must list both eth/ and vp-vnp/",
    )
    require_eq(
        scan_pr611_prose_non_duplication(txt, "atlas/external_lean_sources.md"),
        [],
        "external_lean_sources.md PR #611 non-duplication fence",
    )
    link_errs = validate_markdown_relative_links(
        ctx.repo_root,
        ext_md,
        skip_href_substrings=EXTERNAL_LEAN_SOURCES_SKIP_HREFS,
    )
    require_eq(link_errs, [], "external_lean_sources.md new relative links")
    return {"external_quarantine_recorded": True}


def _t1_fi15_02(ctx: E2EContext) -> dict[str, Any]:
    rel_card = "dag/derivations/29_computation/der_signed_tensor_crossing_note.md"
    card_path = ctx.repo_root.joinpath(*rel_card.split("/"))
    card_out = run_scratch_omega_memory_check_card(ctx, card_path, rel_card)
    card_txt = card_path.read_text(encoding="utf-8")
    require_eq(scan_text_claim_hygiene(card_txt), [], "Claim card Claim Hygiene")
    require_eq(scan_text_legacy_terms(card_txt), [], "Claim card Terms fence")
    require_eq(
        validate_markdown_relative_links(ctx.repo_root, card_path),
        [],
        "Claim card relative links",
    )
    return {"card_result_id": card_out["result_id"]}


def _t1_fi15_03(ctx: E2EContext) -> dict[str, Any]:
    gate_py = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "code",
        "check_computation_monograph.py",
    )
    require(gate_py.is_file(), f"Missing {gate_py}")
    audit_res = audit_estate_ast_hygiene_and_links(ctx)

    res = run_cmd(
        ctx,
        [*python_cmd_prefix(), str(gate_py)],
        cache_key="check_computation_monograph_live",
    )
    require_eq(res.returncode, 0, f"check_computation_monograph.py failed: {res.stderr}\n{res.stdout}")
    return {"md_checked": audit_res["md_checked"], "monograph_gate_exit": res.returncode}


def _t1_fi15_04(ctx: E2EContext) -> dict[str, Any]:
    code_dir = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "code"
    )
    shared = code_dir
    road_py = shared.joinpath("tests", "test_computation_road.py")
    census_py = shared.joinpath("dag_computation_census.py")
    census_json = code_dir.parent.joinpath("docs", "evidence", "dag_computation_census.json")

    base_py = python_cmd_prefix()[0]
    r_std = run_cmd(ctx, [base_py, "-B", str(road_py), "--check"], cache_key="road_check_std")
    r_opt = run_cmd(ctx, [base_py, "-B", "-O", str(road_py), "--check"], cache_key="road_check_opt")
    c_chk = run_cmd(ctx, [base_py, "-B", str(census_py), "--check"], cache_key="census_check")
    require_eq(r_std.returncode, 0, f"test_computation_road.py --check failed: {r_std.stderr}")
    require_eq(r_opt.returncode, 0, f"python3 -O test_computation_road.py --check failed: {r_opt.stderr}")
    require_eq(c_chk.returncode, 0, f"dag_computation_census.py --check failed: {c_chk.stderr}")

    c_obj = parse_json_strict_no_floats(census_json.read_bytes())
    all_c_ints = collect_all_ints(c_obj)
    require(any(v >= 4802 for v in all_c_ints), "dag_computation_census.json must record >= 4802 nodes")
    return {"road_std": 0, "road_opt": 0}


def _t1_fi15_05(ctx: E2EContext) -> dict[str, Any]:
    return verify_frozen_sources_manifests(ctx.repo_root)


# ---------------------------------------------------------------------------
# FI-16: Lean Axiom/Bypass Census & Statement-Mutation Falsification
# ---------------------------------------------------------------------------


def _t1_fi16_01(ctx: E2EContext) -> dict[str, Any]:
    p_root = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    p_u0 = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    )
    require(p_root.exists() and p_u0.exists(), "Both Lean files must exist")
    s1 = scan_lean_bypass_hazards(p_root.read_text(encoding="utf-8"))
    s2 = scan_lean_bypass_hazards(p_u0.read_text(encoding="utf-8"))
    require(s1["is_core_clean"], f"SignedTensorCrossing.lean failed bypass scan: {s1}")
    require(s2["is_core_clean"], f"SignedTensorReframing.lean failed bypass scan: {s2}")
    return {"root_clean": True, "u0_clean": True}


def _t1_fi16_02(ctx: E2EContext) -> dict[str, Any]:
    probe = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    require(
        probe["theorem_count"] >= 8,
        f"Expected >= 8 theorems in SignedTensorCrossing, got {probe['theorem_count']}",
    )
    require_eq(probe["bad_declarations"], [], "Disallowed axioms in SignedTensorCrossing")
    return probe


def _t1_fi16_03(ctx: E2EContext) -> dict[str, Any]:
    u0_lean_dir = ctx.repo_root.joinpath(
        "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "lean4"
    )
    probe = run_lean_collect_axioms_probe(
        ctx,
        u0_lean_dir,
        "FromU0ToComputation.SignedTensorReframing",
        "FromU0ToComputation.SignedTensorReframing",
        cache_key="axioms_u0_signed_tensor_reframing",
    )
    require(
        probe["theorem_count"] >= 5,
        f"Expected >= 5 theorems in SignedTensorReframing, got {probe['theorem_count']}",
    )
    require_eq(probe["bad_declarations"], [], "Disallowed axioms in SignedTensorReframing")
    return probe


def _t1_fi16_04(ctx: E2EContext) -> dict[str, Any]:
    mut_rs = ctx.repo_root.joinpath(
        "code", "rust", "checks", "checks_g09", "tests", "test_signed_tensor_crossing_mutations.rs"
    )
    require(mut_rs.exists(), f"Missing {mut_rs}")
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
            "mutation_anchors_occur_exactly_once",
        ],
        heavy_build=True,
        cache_key="cargo_g09_anchors_only",
    )
    require_eq(res.returncode, 0, f"mutation_anchors_occur_exactly_once failed: {res.stderr}")
    return {"anchors_test_exit": res.returncode}


def _t1_fi16_05(ctx: E2EContext) -> dict[str, Any]:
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
    require_eq(
        res.returncode,
        0,
        f"OMEGA_TEST_LEAN_MUTATIONS=1 test_signed_tensor_crossing_mutations failed: {res.stderr}\n{res.stdout}",
    )
    return {"full_mutations_exit": res.returncode}


def build_tier1_specs() -> tuple[TestSpec, ...]:
    return (
        # FI-01
        TestSpec("T1-FI01-01", 1, ("FI-01",), "Feature branch and PR #602 ancestry check", ("git branch", "git merge-base"), _t1_fi01_01),
        TestSpec("T1-FI01-02", 1, ("FI-01",), "Lean 4.33.0 and Lake binary version parity", ("lean --version", "lake --version"), _t1_fi01_02),
        TestSpec("T1-FI01-03", 1, ("FI-01",), "Cargo offline workspace resolution check", ("cargo metadata --offline",), _t1_fi01_03),
        TestSpec("T1-FI01-04", 1, ("FI-01",), "Pinned SignedSumCount.lean SHA-256 and byte custody", (), _t1_fi01_04),
        TestSpec("T1-FI01-05", 1, ("FI-01",), "Baseline DER-193 Lean and Rust small-instance build", ("lake build Computation.SignedSumCount", "cargo test -p checks_g07"), _t1_fi01_05),
        # FI-02
        TestSpec("T1-FI02-01", 1, ("FI-02",), "Atlas DER-193 packet token budget in [2500, 4000]", (), _t1_fi02_01),
        TestSpec("T1-FI02-02", 1, ("FI-02",), "Atlas packet primary DER-193 card and S0_lean_core_host terms", (), _t1_fi02_02),
        TestSpec("T1-FI02-03", 1, ("FI-02",), "Atlas packet shared holds_on dependency cone coverage", (), _t1_fi02_03),
        TestSpec("T1-FI02-04", 1, ("FI-02",), "Atlas packet warnings, excluded scope, and OWE-51 open status", (), _t1_fi02_04),
        TestSpec("T1-FI02-05", 1, ("FI-02",), "Clean dag/v2/edges and derivation_dag.json after packet build", ("git status", "git diff"), _t1_fi02_05),
        # FI-03
        TestSpec("T1-FI03-01", 1, ("FI-03",), "Clique (K, lambda) and complete wire network T_{k,l} / f_{k,l} correspondence", (), _t1_fi03_01),
        TestSpec("T1-FI03-02", 1, ("FI-03",), "Bit factorization and two-hub wire restriction correspondence", (), _t1_fi03_02),
        TestSpec("T1-FI03-03", 1, ("FI-03",), "[AKK22] single-tree balanced-cut lower-bound triple vs multi-tree escape", (), _t1_fi03_03),
        TestSpec("T1-FI03-04", 1, ("FI-03",), "Octonion 11/12 vs Heisenberg/Frobenius/Meixner 1/sqrt(2) trade-off and ledger tie", (), _t1_fi03_04),
        TestSpec("T1-FI03-05", 1, ("FI-03",), "Root Lake registration and build of Computation.SignedTensorCrossing", ("lake build Computation.SignedTensorCrossing",), _t1_fi03_05),
        # FI-04
        TestSpec("T1-FI04-01", 1, ("FI-04",), "Replay CLI --json 4096-input 2X = R + C check", ("python3 signed_tensor_reframing_replay.py --json",), _t1_fi04_01),
        TestSpec("T1-FI04-02", 1, ("FI-04",), "Committed signed_tensor_reframing_receipt.json byte-exact --check", ("python3 signed_tensor_reframing_replay.py --check",), _t1_fi04_02),
        TestSpec("T1-FI04-03", 1, ("FI-04",), "Replay CLI deterministic output under standard and -O Python", ("python3 -O signed_tensor_reframing_replay.py --json",), _t1_fi04_03),
        TestSpec("T1-FI04-04", 1, ("FI-04",), "Lean 4.33 core 3-bit crossing and octonion decomposition declarations", ("lake env lean --stdin",), _t1_fi04_04),
        TestSpec("T1-FI04-05", 1, ("FI-04",), "Rust checks_g07 test_signed_tensor_crossing integration target", ("cargo test -p checks_g07 --test test_signed_tensor_crossing",), _t1_fi04_05),
        # FI-05
        TestSpec("T1-FI05-01", 1, ("FI-05",), "Exact Q-ranks on row split (64, 8, 64) vs Oracle A", ("python3 signed_tensor_reframing_replay.py --json",), _t1_fi05_01),
        TestSpec("T1-FI05-02", 1, ("FI-05",), "Exact Q-ranks on col split (64, 64, 8) and y <-> u symmetry", ("python3 signed_tensor_reframing_replay.py --json",), _t1_fi05_02),
        TestSpec("T1-FI05-03", 1, ("FI-05",), "Exact Q-ranks on diag split (1, 29, 29) vs Oracle A", ("python3 signed_tensor_reframing_replay.py --json",), _t1_fi05_03),
        TestSpec("T1-FI05-04", 1, ("FI-05",), "Zero-choice Lean rational rank theorems via ConstructiveRationalHost", ("lake env lean --stdin",), _t1_fi05_04),
        TestSpec("T1-FI05-05", 1, ("FI-05",), "Rust spine signed_tensor_crossing 9-entry Q-rank parity", ("cargo test -p checks_g07 --test test_signed_tensor_crossing",), _t1_fi05_05),
        # FI-06
        TestSpec("T1-FI06-01", 1, ("FI-06",), "Exhaustive 448-input |R| + |C| != 2X failure census", ("python3 signed_tensor_reframing_replay.py --json",), _t1_fi06_01),
        TestSpec("T1-FI06-02", 1, ("FI-06",), "Nonnegative rank-sum lower bound 64 vs signed 8 + 8 = 16", ("python3 signed_tensor_reframing_replay.py --json",), _t1_fi06_02),
        TestSpec("T1-FI06-03", 1, ("FI-06",), "Single-piece insufficiency witness (retaining R, C, and rule)", (), _t1_fi06_03),
        TestSpec("T1-FI06-04", 1, ("FI-06",), "Characteristic-2 rank and 2X == 0 (mod 2) collapse witness", (), _t1_fi06_04),
        TestSpec("T1-FI06-05", 1, ("FI-06",), "Nonnegative rank-sum lower-bound (task, comparison class, cost) triple", (), _t1_fi06_05),
        # FI-07
        TestSpec("T1-FI07-01", 1, ("FI-07",), "Multi-block Lemma 2 polynomial expansion prod (R_s + T*C_s) = sum A_i T^i", (), _t1_fi07_01),
        TestSpec("T1-FI07-02", 1, ("FI-07",), "Coefficient magnitude bound |A_i| <= C(t, i) <= 2^t at t=1,2", (), _t1_fi07_02),
        TestSpec("T1-FI07-03", 1, ("FI-07",), "Bit-factorization exponents c_row + c_col <= 11*t (rho = 11/12)", (), _t1_fi07_03),
        TestSpec("T1-FI07-04", 1, ("FI-07",), "6-bit (t=2) grouped (A_0, A_1, A_2) directional Q-rank profile", (), _t1_fi07_04),
        TestSpec("T1-FI07-05", 1, ("FI-07",), "Branch-count reduction from 2^t ungrouped to t + 1 grouped pieces", (), _t1_fi07_05),
        # FI-08
        TestSpec("T1-FI08-01", 1, ("FI-08",), "Single-crossing surrounding finite network contraction preservation", (), _t1_fi08_01),
        TestSpec("T1-FI08-02", 1, ("FI-08",), "Multi-crossing (k=2) surrounding network per-branch tree preservation", (), _t1_fi08_02),
        TestSpec("T1-FI08-03", 1, ("FI-08",), "Lean core surrounding-network contraction preservation theorem", ("lake env lean --stdin",), _t1_fi08_03),
        TestSpec("T1-FI08-04", 1, ("FI-08",), "Python unittest discovery including test_signed_tensor_reframing.py", ("python3 -m unittest discover",), _t1_fi08_04),
        TestSpec("T1-FI08-05", 1, ("FI-08",), "Exact dyadic clearing and bit-shift reconstruction (sum Z_sigma) >> k == Z", (), _t1_fi08_05),
        # FI-09
        TestSpec("T1-FI09-01", 1, ("FI-09",), "Presence and integer typing of all 5 DecompCostLedger parameters", (), _t1_fi09_01),
        TestSpec("T1-FI09-02", 1, ("FI-09",), "Sequential running-accumulator peak memory law (not multiplied by B)", (), _t1_fi09_02),
        TestSpec("T1-FI09-03", 1, ("FI-09",), "Total arithmetic conservation law (sum branch ops + reconstruction ops)", (), _t1_fi09_03),
        TestSpec("T1-FI09-04", 1, ("FI-09",), "Coefficient magnitude and bit-width accounting across expansions", (), _t1_fi09_04),
        TestSpec("T1-FI09-05", 1, ("FI-09",), "DecompCostLedger formal and executable parity across Lean and Rust", (), _t1_fi09_05),
        # FI-10
        TestSpec("T1-FI10-01", 1, ("FI-10",), "FramedCrossing8(32, 2, 4) 135,135-tree subset-DP op and memory win", (), _t1_fi10_01),
        TestSpec("T1-FI10-02", 1, ("FI-10",), "FramedCrossing8(64, 2, 4) global subset-DP saving of 461,405,182 ops", (), _t1_fi10_02),
        TestSpec("T1-FI10-03", 1, ("FI-10",), "FramedCrossing8(128, 2, 32) >2x op win and (32, 2, 2) 4x memory win", (), _t1_fi10_03),
        TestSpec("T1-FI10-04", 1, ("FI-10",), "Disappearing saving on Ladder2x(k+1) (k=1,2,3) vs Oracle C", (), _t1_fi10_04),
        TestSpec("T1-FI10-05", 1, ("FI-10",), "Disappearing saving on global 2^k SeriesCells expansion (k >= 2)", (), _t1_fi10_05),
        # FI-11
        TestSpec("T1-FI11-01", 1, ("FI-11",), "Paired (SemanticCert, UpperResourceCert) with SAVING_CERTIFIED", (), _t1_fi11_01),
        TestSpec("T1-FI11-02", 1, ("FI-11",), "Paired (SemanticCert, UpperResourceCert) with OVERHEAD_DOMINATES", (), _t1_fi11_02),
        TestSpec("T1-FI11-03", 1, ("FI-11",), "ObstructionResourceCert lower bound 64 with explicit (task, class, cost)", (), _t1_fi11_03),
        TestSpec("T1-FI11-04", 1, ("FI-11",), "Constructive party pseudometrics in Q cap [0,1] with u != v, d=0 witness", (), _t1_fi11_04),
        TestSpec("T1-FI11-05", 1, ("FI-11",), "Monograph Lake build of FromU0ToComputation.SignedTensorReframing", ("lake build FromU0ToComputation.SignedTensorReframing",), _t1_fi11_05),
        # FI-12
        TestSpec("T1-FI12-01", 1, ("FI-12",), "Monograph integration of spectral points, pseudometrics, CAT(0), and hubs", (), _t1_fi12_01),
        TestSpec("T1-FI12-02", 1, ("FI-12",), "Flat-versus-contracting VP != VNP dichotomy and OWE-51 OPEN status", (), _t1_fi12_02),
        TestSpec("T1-FI12-03", 1, ("FI-12",), "Char-2 PERM=det vs HC_m guard, non-effective m_0, and Boolean ideal barrier", (), _t1_fi12_03),
        TestSpec("T1-FI12-04", 1, ("FI-12",), "Strict Boundary 1: tensor pseudometrics are not Lorentzian/backreaction", (), _t1_fi12_04),
        TestSpec("T1-FI12-05", 1, ("FI-12",), "Strict Boundary 2: Zorn/ultrafilter/choice spectral points are not an oracle", (), _t1_fi12_05),
        # FI-13
        TestSpec("T1-FI13-01", 1, ("FI-13",), "DER-193 CNF tensor network identity S(p) = 2*Z(TN) - 2^n", (), _t1_fi13_01),
        TestSpec("T1-FI13-02", 1, ("FI-13",), "Cleared-denominator Hadamard-CCZ amplitude (H^n D_p H^n)_00 == S(p)", (), _t1_fi13_02),
        TestSpec("T1-FI13-03", 1, ("FI-13",), "Degree-2 vs degree-3 phase polynomial evaluation dichotomy", (), _t1_fi13_03),
        TestSpec("T1-FI13-04", 1, ("FI-13",), "4-guard DER-193 normalizer (Nodup, AllOccur 2^n_unused, base cases)", (), _t1_fi13_04),
        TestSpec("T1-FI13-05", 1, ("FI-13",), "Conditional 2^{O(n/sqrt(log n))} prose and practical-SAT disclaimers", (), _t1_fi13_05),
        # FI-14
        TestSpec("T1-FI14-01", 1, ("FI-14",), "Discovery, Projection, and Reconstruction unification across Lean and prose", (), _t1_fi14_01),
        TestSpec("T1-FI14-02", 1, ("FI-14",), "Companion witnessed_difference_erasure cross-reference, links, and hygiene", (), _t1_fi14_02),
        TestSpec("T1-FI14-03", 1, ("FI-14",), "Pinned review_bridges_receipt.json byte-exact check", ("python3 review_bridges_check.py --check",), _t1_fi14_03),
        TestSpec("T1-FI14-04", 1, ("FI-14",), "Chalmers capstone CS-01 / DER-16579 computation-readout link and hygiene", (), _t1_fi14_04),
        TestSpec("T1-FI14-05", 1, ("FI-14",), "Separation of shared matter-geometry dynamics from computation/readout", (), _t1_fi14_05),
        # FI-15
        TestSpec("T1-FI15-01", 1, ("FI-15",), "External Lean quarantine entry for anthropics/formal-math (eth & vp-vnp)", (), _t1_fi15_01),
        TestSpec("T1-FI15-02", 1, ("FI-15",), "Five-field claim card validation and isolated scratch omega_memory check-card", ("python3 omega_memory.py check-card",), _t1_fi15_02),
        TestSpec("T1-FI15-03", 1, ("FI-15",), "Monograph verifier CLI check_computation_monograph.py AST and live pass", ("python3 check_computation_monograph.py",), _t1_fi15_03),
        TestSpec("T1-FI15-04", 1, ("FI-15",), "Synchronized dag_computation_census.json and test_computation_road.py --check", ("python3 test_computation_road.py --check",), _t1_fi15_04),
        TestSpec("T1-FI15-05", 1, ("FI-15",), "Frozen SHA256_MANIFEST.json, ADDENDUM_SHA256_MANIFEST.json, and 8 source files", (), _t1_fi15_05),
        # FI-16
        TestSpec("T1-FI16-01", 1, ("FI-16",), "Comment-stripped Lean bypass hazard scan on both new Lean modules", (), _t1_fi16_01),
        TestSpec("T1-FI16-02", 1, ("FI-16",), "Root Lean.collectAxioms census on Computation.SignedTensorCrossing (>= 8 thms)", ("lake env lean --stdin",), _t1_fi16_02),
        TestSpec("T1-FI16-03", 1, ("FI-16",), "Monograph Lean.collectAxioms census on SignedTensorReframing (>= 5 thms)", ("lake env lean --stdin",), _t1_fi16_03),
        TestSpec("T1-FI16-04", 1, ("FI-16",), "Rust checks_g09 mutation anchor uniqueness offline check", ("cargo test -p checks_g09 mutation_anchors_occur_exactly_once",), _t1_fi16_04),
        TestSpec("T1-FI16-05", 1, ("FI-16",), "Full OMEGA_TEST_LEAN_MUTATIONS=1 statement-mutation falsification run", ("OMEGA_TEST_LEAN_MUTATIONS=1 cargo test -p checks_g09",), _t1_fi16_05),
    )
