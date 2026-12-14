"""Tier 4 complete multi-step real-world workload scenarios (10 tests: T4-RW-01 through T4-RW-10).

Each scenario executes a 4-to-7 step end-to-end researcher, formal auditor, or monograph
referee workflow across public CLIs, Lake/Cargo targets, receipts, and Oracles A-E.
"""

from __future__ import annotations

from fractions import Fraction
import shutil
from typing import Any

from .e2e_common import (
    E2EContext,
    PINNED_ADDENDUM_MANIFEST_DIGEST,
    PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST,
    PINNED_SHA256_MANIFEST_DIGEST,
    PINNED_SIGNED_SUM_COUNT_SHA256,
    TestSpec,
    check_lower_bound_triples,
    check_pseudometric_separation_fence,
    extract_certificates_summary,
    extract_der193_bridge_summary,
    extract_hadamard_ccz_bridge_summary,
    extract_pseudometric_summary,
    extract_ranks_over_q,
    load_replay_json,
    markdown_prose_preserving_lines,
    python_cmd_prefix,
    require,
    require_eq,
    run_cmd,
    run_lean_collect_axioms_probe,
    run_scratch_omega_memory_check_card,
    scan_lean_bypass_hazards,
    sha256_bytes,
    sha256_file,
    wde_section_bytes,
    validate_five_field_claim_card_text,
    verify_fi07_evidence,
    verify_fi08_evidence,
    verify_fi10_benchmarks,
    verify_frozen_sources_manifests,
)
from .e2e_oracles import (
    cnf_tensor_network_contract,
    der193_cnf,
    der193_normalize_4guard,
    eval_grouped_pieces_lambda,
    hadamard_ccz_amplitude_00,
    lemma2_bit_exponents,
    oracle_a_crossing3_summary,
    oracle_b_grouped_lambda_summary,
    oracle_b_surrounding_frame_fixture,
    oracle_c_subset_dp_summary,
    oracle_d_der193_summary,
    oracle_e_pseudometric_summary,
)
from .tier2_boundary_corner import _stage_u0_mini_tree_in_scratch


def _rw_01(ctx: E2EContext) -> dict[str, Any]:
    """End-to-end finite tensor reframing & dual-certificate workflow (FramedCrossing8 winning slice)."""
    fb = oracle_b_surrounding_frame_fixture()
    require_eq(fb["z_r"] + fb["z_c"], 2 * fb["z"], "Step 1 surrounding network 2*Z == Z_R + Z_C")

    payload, _ = load_replay_json(ctx)
    verify_fi08_evidence(ctx, payload)
    certs = extract_certificates_summary(payload)
    ranks = extract_ranks_over_q(payload)
    fi10 = verify_fi10_benchmarks(payload)

    oa = oracle_a_crossing3_summary()
    oc = oracle_c_subset_dp_summary(False)
    require_eq(payload["identity_checked_inputs"], oa["checked_inputs"], "Step 3 4096 inputs")
    require_eq(ranks, oa["ranks_q"], "Step 3 all 9 Q-ranks")
    lg64 = fi10["fc_64_2_4"]
    require_eq(lg64["branch_arith_ops"], oc["fc_64_2_4"]["branch_arith_ops"], "Step 3 FC8(64,2,4) branch ops")
    require(lg64["total_arith_ops"] < lg64["unsplit_min_ops"], "Step 3 FC8(64,2,4) strict op saving")
    require_eq(lg64["peak_memory_entries"], 2097152, "Step 3 FC8(64,2,4) peak memory")

    lake_bin = str(ctx.tool("lake"))
    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))
    lb = run_cmd(
        ctx,
        [lake_bin, "build", "Computation.SignedTensorCrossing"],
        heavy_build=True,
        cache_key="lake_build_signed_tensor_crossing",
    )
    ct = run_cmd(
        ctx,
        [cargo_bin, "test", "--offline", "--manifest-path", manifest, "-p", "checks_g07", "--test", "test_signed_tensor_crossing"],
        heavy_build=True,
        cache_key="cargo_test_signed_tensor_crossing",
    )
    require_eq(lb.returncode, 0, "Step 4 Lean build")
    require_eq(ct.returncode, 0, "Step 4 Rust test")

    script = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "signed_tensor_reframing_replay.py"
    )
    chk = run_cmd(ctx, [*python_cmd_prefix(), str(script), "--check"], cache_key="replay_cli_check")
    require_eq(chk.returncode, 0, "Step 5 --check byte parity")
    return {"certs": certs["has_saving_certified"], "op_saving_fc64": 2751496192 - lg64["total_arith_ops"]}


def _rw_02(ctx: E2EContext) -> dict[str, Any]:
    """Adversarial illusion-of-saving audit (Ladder2x(k+1) & global 2^k SeriesChain losing workflow)."""
    fb = oracle_b_surrounding_frame_fixture()
    require_eq(sum(fb["k2_branches"].values()), 4 * fb["k2_direct"], "Semantic exactness at k=2")

    oc = oracle_c_subset_dp_summary(True)
    payload, _ = load_replay_json(ctx)
    verify_fi08_evidence(ctx, payload)
    certs = extract_certificates_summary(payload)
    require(certs["has_overhead_dominates"], "OVERHEAD_DOMINATES certificate emitted")
    fi10 = verify_fi10_benchmarks(payload)
    require_eq(fi10["ladder"][3]["branch_arith_ops"], oc["ladder_k3"]["branch_arith_ops"], "Ladder k=3 branch ops")
    require(len(fi10["series"]) >= 1, "SeriesCells losing benchmark verified")

    ranks = extract_ranks_over_q(payload)
    require_eq(ranks["diag"], (1, 29, 29), "Diagonal rank inflation 1 -> 29")

    rel_card = "dag/derivations/29_computation/der_signed_tensor_crossing_note.md"
    card_txt = ctx.repo_root.joinpath(*rel_card.split("/")).read_text(encoding="utf-8")
    meta = validate_five_field_claim_card_text(card_txt, rel_card)
    require_eq(meta["witness_kinds"], ["countermodel", "obstructs"], "Claim card witnesses")
    return {"ladder_k3_ops": fi10["ladder"][3]["total_arith_ops"]}


def _rw_03(ctx: E2EContext) -> dict[str, Any]:
    """Cubic phase-sum & Hadamard-CCZ amplitude pipeline (QuantumCircuitBridge -> DER-193 -> #4-SAT)."""
    # Step 1: Certify Z[i] QuantumCircuitBridge replay
    qi_py = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "exact_qi_circuit_replay.py"
    )
    r_qi = run_cmd(ctx, [*python_cmd_prefix(), str(qi_py), "--check"], cache_key="qi_replay_check")
    require_eq(r_qi.returncode, 0, "Step 1 exact_qi_circuit_replay --check")

    # Step 2: Evaluate Walsh-Hadamard, DER-193 CNF, 4-guard normalizer, and CNF TN across 5 fixtures
    for n_v, poly, exp_s in (
        (3, [[0, 1, 2]], 6),
        (3, [[0, 1, 2], [0, 1], [2]], -2),
        (2, [[0, 0]], 0),
        (5, [[0, 1, 2]], 24),
        (4, [], 16),
    ):
        norm = der193_normalize_4guard(n_v, poly)
        amp = hadamard_ccz_amplitude_00(n_v, poly)
        require_eq(norm["signed_sum"], exp_s, f"4-guard S(p) for {poly}")
        require_eq(amp, exp_s, f"Hadamard-CCZ amplitude for {poly}")
        if poly:
            dedup = [[idx for i_pos, idx in enumerate(m) if idx not in m[:i_pos]] for m in poly]
            tn_z = cnf_tensor_network_contract(n_v + (2 * len(dedup)), der193_cnf(n_v, dedup))
            require_eq((2 * tn_z) - (1 << n_v), exp_s, f"CNF tensor network for {poly}")

    # Step 3: Cross-check replay JSON bridges via scoped extractors
    payload, _ = load_replay_json(ctx)
    hb = extract_hadamard_ccz_bridge_summary(payload)
    db = extract_der193_bridge_summary(payload)
    require_eq(hb["x012_amp"], 6, "Step 3 CCZ amplitude 6")
    require_eq(db["all_occur"]["models_full"], 28, "Step 3 unused-var 28 models")

    # Step 4: Build monograph Lean bridge FromU0ToComputation.SignedTensorReframing
    u0_lean_dir = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4"
    )
    lake_bin = str(ctx.tool("lake"))
    bld = run_cmd(
        ctx,
        [lake_bin, "build", "FromU0ToComputation.SignedTensorReframing"],
        cwd=u0_lean_dir,
        heavy_build=True,
        cache_key="lake_build_u0_signed_tensor_reframing",
    )
    require_eq(bld.returncode, 0, "Step 4 monograph Lean build")

    # Step 5: Verify conditional 2^{O(n/sqrt(log n))} prose + practical-SAT disclaimers
    eth_txt = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "p_vs_np_and_eth_from_genesis.md"
    ).read_text(encoding="utf-8")
    u0_txt = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
    ).read_text(encoding="utf-8")
    comb = eth_txt + "\n" + u0_txt
    require("10000" in comb.replace(",", "").replace("\\,", "") or "10^8" in comb, "Step 5 disclaimers")
    return {"checked_fixtures": 5}


def _rw_04(ctx: E2EContext) -> dict[str, Any]:
    """Sovereign Lean core axiom, anti-bypass & mutation-sensitivity audit (Track A vs external)."""
    # Step 1: Verify SignedSumCount.lean byte-exact SHA-256
    ssc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    require_eq(sha256_file(ssc), PINNED_SIGNED_SUM_COUNT_SHA256, "Step 1 SignedSumCount pin")

    # Step 2: Build both Lean targets sequentially behind single-build lock
    lake_bin = str(ctx.tool("lake"))
    u0_lean_dir = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4"
    )
    b1 = run_cmd(
        ctx,
        [lake_bin, "build", "Computation.SignedTensorCrossing"],
        heavy_build=True,
        cache_key="lake_build_signed_tensor_crossing",
    )
    b2 = run_cmd(
        ctx,
        [lake_bin, "build", "FromU0ToComputation.SignedTensorReframing"],
        cwd=u0_lean_dir,
        heavy_build=True,
        cache_key="lake_build_u0_signed_tensor_reframing",
    )
    require_eq((b1.returncode, b2.returncode), (0, 0), "Step 2 both Lake builds")

    # Step 3: Lexical bypass + kernel Lean.collectAxioms audit
    p1 = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    p2 = u0_lean_dir.joinpath("FromU0ToComputation", "SignedTensorReframing.lean")
    require(scan_lean_bypass_hazards(p1.read_text(encoding="utf-8"))["is_core_clean"], "Root bypass")
    require(scan_lean_bypass_hazards(p2.read_text(encoding="utf-8"))["is_core_clean"], "U0 bypass")
    ax1 = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    ax2 = run_lean_collect_axioms_probe(
        ctx,
        u0_lean_dir,
        "FromU0ToComputation.SignedTensorReframing",
        "FromU0ToComputation.SignedTensorReframing",
        cache_key="axioms_u0_signed_tensor_reframing",
    )
    require_eq((ax1["bad_declarations"], ax2["bad_declarations"]), ([], []), "Step 3 axioms clean")

    # Step 4: Run checks_g09 statement-mutation falsification
    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))
    mut = run_cmd(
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
    require_eq(mut.returncode, 0, "Step 4 checks_g09 Lean mutations")

    # Step 5: Audit external_lean_sources.md quarantine
    ext = ctx.repo_root.joinpath("atlas", "external_lean_sources.md").read_text(encoding="utf-8")
    require("anthropics/formal-math" in ext and "Classical.choice" in ext, "Step 5 quarantine")
    return {"root_thms": ax1["theorem_count"], "u0_thms": ax2["theorem_count"]}


def _rw_05(ctx: E2EContext) -> dict[str, Any]:
    """VP-VNP resource geometry & pseudometric separation gate audit."""
    # Step 1: Recompute constructive flattening pseudometrics & Steiner bound via Oracle E
    oe = oracle_e_pseudometric_summary()
    require_eq(oe["non_separation_witness"]["d"], Fraction(0, 1), "Step 1 d(0,1) == 0 for 0 != 1")

    # Step 2: Cross-check replay JSON party_pseudometric_witnesses
    payload, _ = load_replay_json(ctx)
    ps = extract_pseudometric_summary(payload)
    require(ps["zero_nonsep_found"], "Step 2 replay zero-distance non-separation witness")

    # Step 3: Inspect monograph VP != VNP section
    paper_txt = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
    ).read_text(encoding="utf-8")
    prose = markdown_prose_preserving_lines(paper_txt)
    low = prose.lower()
    for req_kw in ("spectral", "cat(0)", "flat", "contracting", "hamiltonian", "boolean"):
        require(req_kw in low, f"Step 3 VP-VNP keyword {req_kw!r}")

    # Step 4: Enforce pseudometric separation gate and both strict boundaries
    require_eq(check_pseudometric_separation_fence(paper_txt), [], "Step 4 separation gate")
    require("lorentzian" in low and "oracle" in low, "Step 4 both strict boundaries")
    return {"matrices_checked": ps["matrices_checked"]}


def _rw_06(ctx: E2EContext) -> dict[str, Any]:
    """Discovery-Projection-Reconstruction cross-estate synthesis (U0 <-> WDE <-> Chalmers)."""
    # Step 1: Execute all 3 cross-estate replay checks
    mw_py = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "multiway_causal_check.py"
    )
    wde_py = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "review_bridges_check.py"
    )
    sr_py = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "signed_tensor_reframing_replay.py"
    )
    for sp, ck in (
        (mw_py, "multiway_check"),
        (wde_py, "wde_review_bridges_check"),
        (sr_py, "replay_cli_check"),
    ):
        r = run_cmd(ctx, [*python_cmd_prefix(), str(sp), "--check"], cache_key=ck)
        require_eq(r.returncode, 0, f"Step 1 {sp.name} --check")

    # Step 2: Verify Discovery-Projection-Reconstruction triad across manuscripts + PR #602 formula
    od = oracle_d_der193_summary()
    require_eq(od["pr602_triangle_erased"]["models"], 26, "PR #602 component deduction 26")
    u0_low = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
    ).read_text(encoding="utf-8").lower()
    for word in ("discovery", "projection", "reconstruction"):
        require(word in u0_low, f"Triad stage {word!r}")

    # Step 3: Verify Chalmers CS-01 link + SD-08D matter-geometry separation
    ch_low = ctx.repo_root.joinpath("experiments", "chalmers", "paper.md").read_text(
        encoding="utf-8"
    ).lower()
    require("cs-01" in ch_low and "matter" in ch_low and "geometry" in ch_low, "Step 3 Chalmers")
    return {"cross_estate_checks": 3}


def _rw_07(ctx: E2EContext) -> dict[str, Any]:
    """Full Computation Monograph referee & custody preflight."""
    # Step 1: Verify COMPUTATION_REVIEW.md and COMPUTATION_EVIDENCE_INDEX.md from PR #602
    for name in ("COMPUTATION_REVIEW.md", "COMPUTATION_EVIDENCE_INDEX.md"):
        p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", name)
        require(p.exists() and p.stat().st_size > 1000, f"Step 1 {name} present")

    code_dir = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"
    )
    # Step 2: Run unittest discover
    ut = run_cmd(
        ctx,
        [*python_cmd_prefix(), "-m", "unittest", "discover", "-s", str(code_dir.joinpath("tests")), "-p", "test_signed_tensor_reframing.py"],
        cache_key="unittest_discover_u0",
    )
    require_eq(ut.returncode, 0, "Step 2 unittest discover")

    # Step 3: Run check_computation_monograph.py + verify frozen manifests
    mg = run_cmd(
        ctx,
        [*python_cmd_prefix(), str(code_dir.joinpath("check_computation_monograph.py"))],
        cache_key="check_computation_monograph_live",
    )
    require_eq(mg.returncode, 0, "Step 3 check_computation_monograph.py")
    man = verify_frozen_sources_manifests(ctx.repo_root)

    # Step 4: Run test_computation_road.py --check
    rd = run_cmd(
        ctx,
        [*python_cmd_prefix(), str(code_dir.joinpath("tests", "test_computation_road.py")), "--check"],
        cache_key="road_check_std",
    )
    require_eq(rd.returncode, 0, "Step 4 test_computation_road.py --check")

    # Step 5: Run isolated scratch omega_memory.py check-card on five-field claim card
    rel_card = "dag/derivations/29_computation/der_signed_tensor_crossing_note.md"
    card_res = run_scratch_omega_memory_check_card(
        ctx, ctx.repo_root.joinpath(*rel_card.split("/")), rel_card
    )
    return {"card_id": card_res["result_id"], "frozen_files": man["checked_count"]}


def _rw_08(ctx: E2EContext) -> dict[str, Any]:
    """Multi-block scaling & non-saving boundary workflow (lambda in {1, 2, 3, 6})."""
    # Step 1: Evaluate lambda=1 (N=2), lambda=2 (N=4), lambda=3 (t=1), lambda=6 (t=2)
    ob = oracle_b_grouped_lambda_summary()
    require_eq(ob["hurwitz_b1_row_ranks"], (2, 2), "lambda=1 Hurwitz 2-square (2,2)")
    require_eq(ob["hurwitz_b2_row_ranks"][0], 4, "lambda=2 Hurwitz 4-square R rank 4")
    ex3 = lemma2_bit_exponents(3)
    ex6 = lemma2_bit_exponents(6)
    require_eq(ex3["c_sum"], [10, 10], "lambda=3 bit sum <= 11")
    require_eq(ex6["c_sum"], [20, 22, 20], "lambda=6 bit sum <= 22 < 24")
    require_eq(sum(eval_grouped_pieces_lambda(6, 7, 13, 13, 7)), 4, "lambda=6 diagonal sum == 4")

    # Step 2: Cross-check replay JSON via scoped FI-07 verifier
    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["a_row_ranks"], (64, 960, 4096), "Scoped FI-07 t=2 Q-ranks")

    # Step 3: Verify polynomial grouping (t+1)^k beats ungrouped 2^(t*k)
    prose = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md").read_text(
            encoding="utf-8"
        )
    )
    require(check_lower_bound_triples(prose, ("nonnegative", "akk22", "64")), "Lower-bound triples")
    return {"lambda6_row_ranks": list(ob["row_ranks"])}


def _rw_09(ctx: E2EContext) -> dict[str, Any]:
    """Tamper-evident receipt & corrupt-input rejection workflow (end-to-end fail-closed custody)."""
    scratch_root = _stage_u0_mini_tree_in_scratch(ctx, "rw09_tamper_suite")
    try:
        code_dir = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"
        )
        replay_py = code_dir.joinpath("signed_tensor_reframing_replay.py")
        gate_py = code_dir.joinpath("check_computation_monograph.py")
        rec_path = code_dir.parent.joinpath("docs", "evidence", "signed_tensor_reframing_receipt.json")
        paper_path = code_dir.parent.joinpath("papers", "from_u0_to_computation_paper.md")
        require(
            replay_py.is_file() and gate_py.is_file() and rec_path.is_file() and paper_path.is_file(),
            "All staged scripts, receipt, and paper.md must exist before tamper checks",
        )

        ok_replay = run_cmd(ctx, [*python_cmd_prefix(), str(replay_py), "--check"], cwd=scratch_root)
        ok_gate = run_cmd(ctx, [*python_cmd_prefix(), str(gate_py)], cwd=scratch_root)
        require_eq((ok_replay.returncode, ok_gate.returncode), (0, 0), "Positive baseline before tamper")

        orig_rec = rec_path.read_bytes()
        orig_paper = paper_path.read_text(encoding="utf-8")

        rec_path.write_bytes(orig_rec.replace(b"8", b"9", 1))
        t1 = run_cmd(ctx, [*python_cmd_prefix(), str(replay_py), "--check"], cwd=scratch_root)
        require(t1.returncode != 0 and "no such file" not in t1.stderr.lower(), "Tamper 1 rejected")

        rec_path.write_bytes(orig_rec.replace(b"4096", b"4096.0", 1))
        t2 = run_cmd(ctx, [*python_cmd_prefix(), str(replay_py), "--check"], cwd=scratch_root)
        require(t2.returncode != 0 and "no such file" not in t2.stderr.lower(), "Tamper 2 rejected")
        rec_path.write_bytes(orig_rec)

        legacy_w = "".join(("ad", "mission"))
        paper_path.write_text(orig_paper + f"\nHidden {legacy_w} token.\n", encoding="utf-8", newline="\n")
        t3 = run_cmd(ctx, [*python_cmd_prefix(), str(gate_py)], cwd=scratch_root)
        require(t3.returncode != 0 and "no such file" not in t3.stderr.lower(), "Tamper 3 rejected")

        hype_w = "".join(("pro", "ves"))
        paper_path.write_text(orig_paper + f"\nThis {hype_w} all claims.\n", encoding="utf-8", newline="\n")
        t4 = run_cmd(ctx, [*python_cmd_prefix(), str(gate_py)], cwd=scratch_root)
        require(t4.returncode != 0 and "no such file" not in t4.stderr.lower(), "Tamper 4 rejected")
    finally:
        shutil.rmtree(scratch_root, ignore_errors=True)

    live_replay = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "signed_tensor_reframing_replay.py"
    )
    ok = run_cmd(ctx, [*python_cmd_prefix(), str(live_replay), "--check"], cache_key="replay_cli_check")
    require_eq(ok.returncode, 0, "Live receipt untouched and valid")
    return {"tamper_classes_killed": 4}


def _rw_10(ctx: E2EContext) -> dict[str, Any]:
    """Clean worktree, optimized-bytecode (python3 -O), and zero-artifact-leak replay."""
    require(ctx.repo_root.joinpath(".git").exists(), f"Missing .git in {ctx.repo_root}")
    st_before = run_cmd(ctx, ["git", "status", "--porcelain"]).stdout
    pins = {
        "addendum": (
            ctx.repo_root.joinpath(
                "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "ADDENDUM_SHA256_MANIFEST.json"
            ),
            PINNED_ADDENDUM_MANIFEST_DIGEST,
        ),
        "manifest": (
            ctx.repo_root.joinpath(
                "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "SHA256_MANIFEST.json"
            ),
            PINNED_SHA256_MANIFEST_DIGEST,
        ),
        "ssc": (
            ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean"),
            PINNED_SIGNED_SUM_COUNT_SHA256,
        ),
        "wde": (
            None,
            PINNED_REVIEW_BRIDGES_RECEIPT_DIGEST,
        ),
    }
    for name, (pth, expected_sha) in pins.items():
        got = (
            sha256_bytes(wde_section_bytes(ctx.repo_root, "evidence/review_bridges_receipt.json"))
            if name == "wde"
            else sha256_file(pth)
        )
        require_eq(got, expected_sha, f"Pre-run pin {name}")

    # Step 2: Execute replay --check and monograph gate under python3 -B -O
    base_py = python_cmd_prefix()[0]
    code_dir = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"
    )
    r1 = run_cmd(
        ctx,
        [base_py, "-B", "-O", str(code_dir.joinpath("signed_tensor_reframing_replay.py")), "--check"],
    )
    r2 = run_cmd(
        ctx,
        [base_py, "-B", "-O", str(code_dir.joinpath("check_computation_monograph.py"))],
    )
    require_eq((r1.returncode, r2.returncode), (0, 0), "Step 2 -O execution")

    # Step 3: Verify zero new __pycache__ pollution and identical git status + pins
    st_after = run_cmd(ctx, ["git", "status", "--porcelain"]).stdout
    require_eq(st_after, st_before, "Worktree git status unchanged after -B -O replay")
    for name, (pth, expected_sha) in pins.items():
        got = (
            sha256_bytes(wde_section_bytes(ctx.repo_root, "evidence/review_bridges_receipt.json"))
            if name == "wde"
            else sha256_file(pth)
        )
        require_eq(got, expected_sha, f"Post-run pin {name}")
    return {"opt_replay_clean": True}


def build_tier4_specs() -> tuple[TestSpec, ...]:
    return (
        TestSpec("T4-RW-01", 4, ("FI-04", "FI-05", "FI-08", "FI-09", "FI-10", "FI-11"), "End-to-end finite tensor reframing and dual-certificate winning workflow", ("python3 signed_tensor_reframing_replay.py --json", "lake build", "cargo test"), _rw_01),
        TestSpec("T4-RW-02", 4, ("FI-05", "FI-08", "FI-09", "FI-10", "FI-11", "FI-15"), "Adversarial illusion-of-saving audit on Ladder2x(k+1) and SeriesChain", ("python3 signed_tensor_reframing_replay.py --json",), _rw_02),
        TestSpec("T4-RW-03", 4, ("FI-11", "FI-13", "FI-15"), "Cubic phase-sum and Hadamard-CCZ amplitude pipeline to 4-guard #4-SAT", ("python3 exact_qi_circuit_replay.py --check", "lake build"), _rw_03),
        TestSpec("T4-RW-04", 4, ("FI-01", "FI-15", "FI-16"), "Sovereign Lean core axiom, anti-bypass, and mutation-sensitivity audit", ("lake build", "lake env lean --stdin", "OMEGA_TEST_LEAN_MUTATIONS=1 cargo test"), _rw_04),
        TestSpec("T4-RW-05", 4, ("FI-11", "FI-12"), "VP-VNP resource geometry and pseudometric separation gate audit", ("python3 signed_tensor_reframing_replay.py --json",), _rw_05),
        TestSpec("T4-RW-06", 4, ("FI-06", "FI-12", "FI-14", "FI-15"), "Discovery-Projection-Reconstruction cross-estate synthesis (U0, WDE, Chalmers)", ("python3 multiway_causal_check.py --check", "python3 review_bridges_check.py --check"), _rw_06),
        TestSpec("T4-RW-07", 4, ("FI-02", "FI-08", "FI-15"), "Full Computation Monograph referee, unit test, and custody preflight", ("python3 check_computation_monograph.py", "python3 test_computation_road.py --check", "python3 omega_memory.py check-card"), _rw_07),
        TestSpec("T4-RW-08", 4, ("FI-03", "FI-07", "FI-09"), "Multi-block scaling and Hurwitz b=1,2 no-saving vs b=3,6 Lemma 2 workflow", ("python3 signed_tensor_reframing_replay.py --json",), _rw_08),
        TestSpec("T4-RW-09", 4, ("FI-04", "FI-15"), "Tamper-evident receipt and corrupt-input fail-closed rejection workflow", ("python3 signed_tensor_reframing_replay.py --check", "python3 check_computation_monograph.py"), _rw_09),
        TestSpec("T4-RW-10", 4, ("FI-01", "FI-04", "FI-14", "FI-15"), "Clean worktree, python3 -O optimized-bytecode, and zero-leak replay", ("python3 -O signed_tensor_reframing_replay.py --check", "python3 -O check_computation_monograph.py"), _rw_10),
    )
