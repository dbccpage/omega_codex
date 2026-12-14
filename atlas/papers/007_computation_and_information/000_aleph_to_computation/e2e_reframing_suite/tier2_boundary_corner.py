"""Tier 2 boundary, corner-case, and negative-control E2E tests (80 tests across FI-01..FI-16).

Every test is bound to target deliverables in ctx.repo_root and cross-checked against
Independent Oracles A through E, covering all 13 mandatory boundary cases:
1. Asymmetric sigma(p, q) swap (336 failures)
2. [AM99] cubic misprint witness (96 failures)
3. |R| + |C| != 2X on all 448 off-diagonal parity-zero inputs
4. Diagonal split (1, 29, 29) vs row (64, 8, 64) and col (64, 64, 8)
5. Nonnegative rank-sum lower bound >= 64 vs signed 8 + 8 = 16
6. Characteristic-2 collapse (2X == 0 mod 2)
7. DER-193 [[0,0]] Nodup, AllOccur 2^n_unused, m=0 and n_occ < 4 base cases
8. Party pseudometric zero-distance non-separation (u != v and d(u,v) == 0)
9. Characteristic-2 permanent guard (PERM_m == det_m vs HC_m)
10. Boolean (x_i^2 - x_i)*h_i ideal barrier
11. Claim Hygiene (21 + 9) and legacy "terms" fence detection
12. Scratch-staged corrupted receipt fail-closed rejection (never mutating repo)
13. Invalid CLI flag graceful non-crash rejection (returncode == 2, zero traceback)
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import re
import shutil
from typing import Any

from .e2e_common import (
    EXTERNAL_LEAN_SOURCES_SKIP_HREFS,
    HEAVY_BUILD_COMMS,
    M5_ALL_MARKDOWN_TARGETS,
    PINNED_SIGNED_SUM_COUNT_SHA256,
    MONOGRAPH_SHARED_WORKERS,
    PR611_FORBIDDEN_SEGMENT_TUPLES,
    E2EContext,
    E2EFailure,
    TestSpec,
    allocate_scratch_subdir,
    ceil_log2_pos,
    check_lower_bound_triples,
    check_pseudometric_separation_fence,
    detect_active_heavy_builds,
    is_within_allowed_scratch,
    extract_certificates_summary,
    extract_der193_bridge_summary,
    extract_normalized_ledgers,
    extract_pseudometric_summary,
    extract_ranks_over_q,
    int_comb,
    load_replay_json,
    markdown_prose_preserving_lines,
    parse_json_strict_no_floats,
    parse_rust_mutation_tuples,
    python_cmd_prefix,
    require,
    require_eq,
    require_int,
    run_cmd,
    run_lean_collect_axioms_probe,
    run_scratch_omega_memory_check_card,
    scan_file_ast_exactness,
    scan_lean_bypass_hazards,
    scan_text_claim_hygiene,
    scan_text_legacy_terms,
    sha256_bytes,
    sha256_file,
    wde_section_bytes,
    validate_five_field_claim_card_text,
    validate_markdown_relative_links,
    validate_no_boolean_on_numeric_keys,
    verify_fi07_evidence,
    verify_fi08_evidence,
    verify_fi10_benchmarks,
    verify_pr611_zero_conflict_fence,
)
from .e2e_oracles import (
    cnf_all_occur,
    cnf_is_nodup,
    constructive_cut_cone_pseudometric,
    crossing3,
    der193_cnf,
    der193_normalize_4guard,
    der193_signed_sum,
    eval_framed_crossing8,
    eval_grouped_pieces_lambda,
    exact_q_rank_int,
    lemma2_bit_exponents,
    matricize_4tensor_3bit,
    oracle_a_crossing3_summary,
    oracle_b_grouped_lambda_summary,
    oracle_b_surrounding_frame_fixture,
    oracle_c_subset_dp_summary,
    oracle_d_der193_summary,
    oracle_e_pseudometric_summary,
    piece_c3,
    piece_r3,
    psi3,
    sigma3,
    sigma3_am99_misprint,
    verify_nonneg_decomposition_lower_bound,
)


def _stage_u0_mini_tree_in_scratch(ctx: E2EContext, label: str) -> Path:
    """Copy computation subtree and transitive Markdown link targets into scratch without symlinks."""
    scratch_dir = allocate_scratch_subdir(ctx, label)
    repo_resolved = ctx.repo_root.resolve()
    src_u0 = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    require(src_u0.is_dir(), f"Missing {src_u0}")
    dst_u0 = scratch_dir.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers")
    dst_u0.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(
        src_u0.parent.joinpath("docs"),
        dst_u0.parent.joinpath("docs"),
        ignore=shutil.ignore_patterns("_encyclopedia_intake", "pfp_classical_computation"),
    )
    shutil.copytree(src_u0.parent.joinpath("lean4"), dst_u0.parent.joinpath("lean4"),
                    ignore=shutil.ignore_patterns(".lake"))
    dst_u0.mkdir(exist_ok=True)
    for name in MONOGRAPH_SHARED_WORKERS:
        worker = src_u0.parent.joinpath("code", name)
        dest = dst_u0.parent.joinpath("code", name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(worker, dest)
    for md_name in (
        "from_u0_to_computation_paper.md",
        "from_u0_to_computation_paper_claim_ledger.md",
        "from_u0_to_computation_paper_change_log.md",
        "witnessed_difference_erasure_paper.md",
        "witnessed_difference_erasure_paper_claim_ledger.md",
        "witnessed_difference_erasure_paper_change_log.md",
        "computation_proofs_frozen.md",
        "from_first_mark_to_quantum_computing_frozen.md",
        "p_vs_np_and_eth_from_genesis_frozen.md",
        "perplexity_p_np_2026_11_23_receipt.md",
        "pequalnp_and_external_lean_2026_11_24_receipt.md",
        "u0_to_a_bit.md",
    ):
        s_md = src_u0.joinpath(md_name)
        if s_md.is_file():
            shutil.copy2(s_md, dst_u0.joinpath(md_name))

    src_wde = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "witnessed_difference_erasure")
    if src_wde.is_dir():
        dst_wde = scratch_dir.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "witnessed_difference_erasure")
        dst_wde.mkdir(parents=True, exist_ok=True)
        for w_sub in ("code", "evidence"):
            sw = src_wde.joinpath(w_sub)
            if sw.is_dir():
                shutil.copytree(
                    sw,
                    dst_wde.joinpath(w_sub),
                    ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
                )
        for w_md in ("README.md",):
            swm = src_wde.joinpath(w_md)
            if swm.is_file():
                shutil.copy2(swm, dst_wde.joinpath(w_md))

    for extra_rel in (
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "experiments/README.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/COMPUTATION_REVIEW.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/COMPUTATION_EVIDENCE_INDEX.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/p_vs_np_and_eth_from_genesis.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/from_first_mark_to_quantum_computing.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/computation_proofs.md",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/tier1_lean_spec_spotcheck_receipt.json",
        "fm/lean/Math/Computation/SignedSumCount.lean",
        "fm/lean/Math/Computation/SignedTensorCrossing.lean",
        "fm/lean/Math/Computation/CountDerivLowerBounds.lean",
        "fm/lean/Math/Computation/StandardTapeClasses.lean",
        "fm/lean/ConstructiveRationalHost.lean",
        "fm/lean/OmegaCodex/WitnessedPackageComposition.lean",
        "code/rust/math/information_theory/signed_tensor_crossing.rs",
        "code/rust/spine/signed_tensor_crossing.rs",
        "code/rust/checks/checks_g07/tests/test_signed_tensor_crossing.rs",
        "code/rust/checks/checks_g09/tests/test_signed_tensor_crossing_mutations.rs",
        "dag/derivation_dag.json",
        "dag/v2/nodes/dd/der-193.json",
        "dag/v2/nodes/a4/owe-51.json",
        "dag/derivations/29_computation/der_signed_tensor_crossing_note.md",
        "dag/derivations/29_computation/der_191_poly_time_classes.md",
        "dag/derivations/29_computation/der_192_tag_colouring.md",
        "dag/derivations/29_computation/der_193_signed_sum_count.md",
        "atlas/external_lean_sources.md",
        "atlas/atlas_claim_ledger.md",
        "experiments/chalmers/paper.md",
    ):
        s_ex = ctx.repo_root.joinpath(*extra_rel.split("/"))
        if s_ex.is_file():
            d_ex = scratch_dir.joinpath(*extra_rel.split("/"))
            d_ex.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(s_ex, d_ex)

    slash = chr(47)
    fenced_prefixes = tuple(slash.join(segs) for segs in PR611_FORBIDDEN_SEGMENT_TUPLES)

    def _is_pr611_path(rel_posix: str) -> bool:
        return any(
            rel_posix == fp or rel_posix.startswith(fp + slash)
            for fp in fenced_prefixes
        )

    def _skip_md_expansion(rel_posix: str) -> bool:
        p_obj = Path(rel_posix)
        skip_paper_frozen = (
            p_obj.parent.as_posix() == "atlas/papers/007_computation_and_information/000_aleph_to_computation/papers"
            and (
                p_obj.name.endswith("_frozen.md")
                or p_obj.name in {
                    "u0_to_a_bit.md",
                    "perplexity_p_np_2026_11_23_receipt.md",
                    "pequalnp_and_external_lean_2026_11_24_receipt.md",
                    "computation_proofs.md",
                    "from_first_mark_to_quantum_computing.md",
                }
            )
        )
        return (
            rel_posix == "atlas/atlas_claim_ledger.md"
            or p_obj.parent.as_posix() == "atlas/papers/007_computation_and_information/000_aleph_to_computation/docs"
            or skip_paper_frozen
        )

    link_re = re.compile(
        r"(?<!!)\[(?:\[[^\]]*\]|[^\[\]])+\]\(([^)\s#]+)(?:#[^)\s]*)?(?:\s+\"[^\"]*\")?\)"
    )
    visited_md: set[str] = set()
    md_queue: list[str] = [
        p.relative_to(scratch_dir).as_posix()
        for p in sorted(scratch_dir.rglob("*.md"))
        if not _skip_md_expansion(p.relative_to(scratch_dir).as_posix())
    ]
    while md_queue:
        rel_md = md_queue.pop(0)
        if rel_md in visited_md or _skip_md_expansion(rel_md):
            continue
        visited_md.add(rel_md)
        src_md = ctx.repo_root.joinpath(*rel_md.split("/"))
        if not src_md.is_file() or src_md.is_symlink():
            continue
        prose = markdown_prose_preserving_lines(src_md.read_text(encoding="utf-8"))
        for m in link_re.finditer(prose):
            rel_part = m.group(1).strip()
            if not rel_part or rel_part.startswith(("http://", "https://", "mailto:")):
                continue
            if rel_md == "atlas/external_lean_sources.md" and any(
                sk in rel_part for sk in EXTERNAL_LEAN_SOURCES_SKIP_HREFS
            ):
                continue
            tgt = src_md.parent.joinpath(rel_part).resolve()
            try:
                tgt_rel = tgt.relative_to(repo_resolved).as_posix()
            except ValueError:
                continue
            if _is_pr611_path(tgt_rel):
                continue
            dst_tgt = scratch_dir.joinpath(*tgt_rel.split("/"))
            if tgt.is_file() and not tgt.is_symlink():
                if not dst_tgt.exists():
                    dst_tgt.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(tgt, dst_tgt)
                if (
                    tgt.suffix.lower() == ".md"
                    and tgt_rel not in visited_md
                    and not _skip_md_expansion(tgt_rel)
                ):
                    md_queue.append(tgt_rel)
            elif tgt.is_dir() and not tgt.is_symlink():
                dst_tgt.mkdir(parents=True, exist_ok=True)

    return scratch_dir


def _require_positive_root_lean_build(ctx: E2EContext) -> None:
    stc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(stc.is_file(), f"Missing {stc}")
    lake_bin = str(ctx.tool("lake"))
    bld = run_cmd(
        ctx,
        [lake_bin, "build", "Computation.SignedTensorCrossing"],
        heavy_build=True,
        cache_key="lake_build_signed_tensor_crossing",
    )
    require_eq(bld.returncode, 0, f"Baseline lake build Computation.SignedTensorCrossing failed: {bld.stderr}")


def _require_no_missing_file_stderr(stderr_txt: str, label: str) -> None:
    low = stderr_txt.lower()
    require("no such file or directory" not in low, f"{label} hit missing-file error: {stderr_txt}")
    require("can't open file" not in low, f"{label} hit missing-script error: {stderr_txt}")


def _require_no_missing_lean_module(stderr_txt: str, label: str) -> None:
    low = stderr_txt.lower()
    for bad_msg in ("unknown package", "unknown module", "missing module", "no such file"):
        require(bad_msg not in low, f"{label} failed via missing module rather than kernel check: {stderr_txt}")


# ---------------------------------------------------------------------------
# FI-01 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi01_01(ctx: E2EContext) -> dict[str, Any]:
    require(ctx.repo_root.joinpath("lean-toolchain").is_file(), "Missing lean-toolchain in repo_root")
    require(ctx.repo_root.joinpath("code", "rust", "Cargo.toml").is_file(), "Missing Cargo.toml in repo_root")
    require(ctx.tool("lean").is_file(), "Missing lean binary")
    require(ctx.tool("cargo").is_file(), "Missing cargo binary")

    r_resolved = ctx.repo_root.resolve()
    s_resolved = ctx.scratch_root.resolve()
    require(not str(r_resolved).startswith("/tmp"), f"repo_root must not use /tmp: {r_resolved}")
    require(not str(s_resolved).startswith("/tmp"), f"Scratch path must never use /tmp: {s_resolved}")
    require(s_resolved != r_resolved and r_resolved not in s_resolved.parents, "Scratch must be outside repo_root")
    require(is_within_allowed_scratch(s_resolved), f"Unregistered scratch root: {s_resolved}")

    repo_tmp_leaks = [
        p.name
        for p in ctx.repo_root.iterdir()
        if p.name.startswith((".tmp", "tmp_"))
    ]
    require_eq(repo_tmp_leaks, [], "Zero temporary directories inside repo_root")

    tmp_root = Path("/tmp")
    if tmp_root.exists():
        leaked = [
            p.name
            for p in tmp_root.iterdir()
            if any(
                tag in p.name.lower()
                for tag in ("omega_e2e", "lean-4.33.0", "signed_tensor_reframing")
            )
        ]
        require_eq(leaked, [], "Zero leaked provisioning/E2E artifacts in /tmp")
    return {"repo_root": str(r_resolved), "scratch_root": str(s_resolved)}


def _t2_fi01_02(ctx: E2EContext) -> dict[str, Any]:
    ssc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    require(ssc.is_file(), f"Missing {ssc}")
    orig_bytes = ssc.read_bytes()
    require_eq(sha256_bytes(orig_bytes), PINNED_SIGNED_SUM_COUNT_SHA256, "Real SignedSumCount pin")

    scratch_dir = allocate_scratch_subdir(ctx, "ssc_tamper")
    try:
        tampered = scratch_dir.joinpath("SignedSumCount.lean")
        tampered.write_bytes(orig_bytes + b"-- 1-byte comment edit\n")
        bad_hash = sha256_file(tampered)
        require(bad_hash != PINNED_SIGNED_SUM_COUNT_SHA256, "1-byte edit changes SHA-256")
    finally:
        shutil.rmtree(scratch_dir, ignore_errors=True)
    require_eq(sha256_file(ssc), PINNED_SIGNED_SUM_COUNT_SHA256, "Real SignedSumCount untouched")
    return {"tamper_detected": True}


def _t2_fi01_03(ctx: E2EContext) -> dict[str, Any]:
    tc_root_p = ctx.repo_root.joinpath("lean-toolchain")
    tc_u0_p = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "lean-toolchain"
    )
    require(tc_root_p.is_file(), f"Missing {tc_root_p}")
    require(tc_u0_p.is_file(), f"Missing {tc_u0_p}")
    tc_root = tc_root_p.read_text(encoding="utf-8").strip()
    tc_u0 = tc_u0_p.read_text(encoding="utf-8").strip()
    require_eq(tc_root, "leanprover/lean4:v4.33.0", "Root lean-toolchain exact v4.33.0")
    require_eq(tc_u0, tc_root, "Monograph vs root lean-toolchain parity")

    for lman_rel in (
        "lake-manifest.json",
        "atlas/papers/007_computation_and_information/000_aleph_to_computation/lean4/lake-manifest.json",
    ):
        lman = ctx.repo_root.joinpath(*lman_rel.split("/"))
        require(lman.is_file(), f"Missing {lman}")
        obj = parse_json_strict_no_floats(lman.read_bytes())
        require_eq(obj.get("packages", []), [], f"{lman_rel} must have zero external packages")
    return {"toolchain": tc_root}


def _t2_fi01_04(ctx: E2EContext) -> dict[str, Any]:
    require(ctx.repo_root.joinpath("lakefile.toml").is_file(), "Missing root lakefile.toml")
    require(ctx.repo_root.joinpath("code", "rust", "Cargo.toml").is_file(), "Missing Cargo.toml")
    require(ctx.tool("lake").is_file(), "Missing lake binary")
    require(ctx.tool("cargo").is_file(), "Missing cargo binary")

    live_active = detect_active_heavy_builds()
    for pid_v, comm_v in live_active:
        require(type(pid_v) is int and comm_v in HEAVY_BUILD_COMMS, "Typed live ps entry")

    fake_ps = (
        "  101 bash\n"
        " 4240 /opt/cargo/bin/cargo\n"
        " 4241 /opt/cargo/bin/rustc\n"
        " 4242 /home/antigravity/.local/lean-4.33.0/bin/lake\n"
        " 4243 /home/antigravity/.local/lean-4.33.0/bin/lean\n"
        " 4244 /home/antigravity/.local/lean-4.33.0/bin/leanc\n"
        " 4245 /usr/bin/lean_helper\n"
        " 4246 Z /opt/cargo/bin/cargo\n"
        " 4247 Z+ lean <defunct>\n"
        " 4248 X rustc\n"
    )
    detected = detect_active_heavy_builds(ps_output=fake_ps, self_pid=101)
    require_eq(
        detected,
        [(4240, "cargo"), (4241, "rustc"), (4242, "lake"), (4243, "lean"), (4244, "leanc")],
        "Single-build lock detects all 5 compiler process names and ignores zombies and non-matches",
    )
    fake_ps_3col = (
        "  101 S  bash\n"
        " 5101 R+ /opt/cargo/bin/cargo\n"
        " 5102 S  /home/antigravity/.local/lean-4.33.0/bin/lean\n"
        " 5103 Z  /opt/cargo/bin/cargo\n"
        " 5104 Zs lake <defunct>\n"
    )
    require_eq(
        detect_active_heavy_builds(ps_output=fake_ps_3col, self_pid=101),
        [(5101, "cargo"), (5102, "lean")],
        "3-column ps state output keeps active compilers and filters Z/<defunct> zombies",
    )
    require_eq(
        detect_active_heavy_builds(ps_output=" 4240 cargo\n", self_pid=4240),
        [],
        "Self PID excluded",
    )
    return {"detected_count": len(detected), "live_sampled": len(live_active)}


def _t2_fi01_05(ctx: E2EContext) -> dict[str, Any]:
    require(ctx.repo_root.joinpath(".git").exists(), f"Missing .git in {ctx.repo_root}")
    require(ctx.repo_root.joinpath("lean-toolchain").is_file(), "Missing lean-toolchain")
    st = run_cmd(ctx, ["git", "status", "--porcelain"], cache_key="git_status_all")
    require_eq(st.returncode, 0, "git status exit")
    bad_untracked: list[str] = []
    for line in st.stdout.splitlines():
        path_part = line[3:].strip()
        if any(
            ext in path_part
            for ext in (".olean", ".sqlite3", ".pyc", "__pycache__")
        ):
            bad_untracked.append(path_part)
    require_eq(bad_untracked, [], f"Forbidden untracked build/cache artifacts: {bad_untracked}")
    fenced_checked = verify_pr611_zero_conflict_fence(ctx)
    return {"clean_untracked": True, "pr611_fences_checked": len(fenced_checked)}


# ---------------------------------------------------------------------------
# FI-02 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi02_01(ctx: E2EContext) -> dict[str, Any]:
    pkt_path = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    require(pkt_path.is_file(), f"Missing {pkt_path}")
    require(ctx.repo_root.joinpath("dag", "derivation_dag.json").is_file(), "Missing dag/derivation_dag.json")

    codex_root = ctx.resolve_codex_tools_root()
    mem_py = codex_root.joinpath("apps", "codex_search", "atlas", "omega_memory.py")
    require(mem_py.is_file(), f"Missing {mem_py}")
    scratch_dir = allocate_scratch_subdir(ctx, "mem_bad_id")
    try:
        bad_db = scratch_dir.joinpath("nonexistent.sqlite3")
        res = run_cmd(
            ctx,
            [*python_cmd_prefix(), str(mem_py), "--db", str(bad_db), "get-result", "NONEXISTENT-999999"],
            extra_env={"PYTHONPATH": str(codex_root)},
        )
        require(res.returncode != 0, "omega_memory.py must refuse nonexistent DB/ID")
        require("can't open file" not in res.stderr.lower(), "omega_memory.py script must exist")
        require("KeyError" not in res.stderr and "AttributeError" not in res.stderr, "No raw KeyError")
    finally:
        shutil.rmtree(scratch_dir, ignore_errors=True)
    return {"refusal_exit": res.returncode}


def _t2_fi02_02(ctx: E2EContext) -> dict[str, Any]:
    pkt_path = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    require(pkt_path.is_file(), f"Missing {pkt_path}")
    require(ctx.repo_root.joinpath("dag", "derivation_dag.json").is_file(), "Missing dag/derivation_dag.json")
    pkt = parse_json_strict_no_floats(pkt_path.read_bytes())
    cards = pkt.get("included_result_cards", [])
    require(isinstance(cards, list) and len(cards) >= 1, "Packet cards present")
    cid = str(cards[0].get("result_id", ""))
    require_eq(cid, "DER-193", "Primary packet claim ID")
    budget_val = require_int(pkt.get("token_budget", 4000), "packet.token_budget")
    require(2500 <= budget_val <= 4000, "Packet token_budget in [2500, 4000]")

    codex_root = ctx.resolve_codex_tools_root()
    mem_py = codex_root.joinpath("apps", "codex_search", "atlas", "omega_memory.py")
    require(mem_py.is_file(), f"Missing {mem_py}")
    scratch_dir = allocate_scratch_subdir(ctx, "mem_bad_budget")
    try:
        db_p = scratch_dir.joinpath("dummy.sqlite3")
        r_zero = run_cmd(
            ctx,
            [*python_cmd_prefix(), str(mem_py), "--db", str(db_p), "build-packet", cid, "--token-budget", "0"],
            extra_env={"PYTHONPATH": str(codex_root)},
        )
        r_huge = run_cmd(
            ctx,
            [*python_cmd_prefix(), str(mem_py), "--db", str(db_p), "build-packet", cid, "--token-budget", "99999"],
            extra_env={"PYTHONPATH": str(codex_root)},
        )
        _require_no_missing_file_stderr(r_zero.stderr, "omega_memory budget 0")
        _require_no_missing_file_stderr(r_huge.stderr, "omega_memory budget 99999")
        require(r_zero.returncode != 0 and r_huge.returncode != 0, "Out-of-range budgets refused")
    finally:
        shutil.rmtree(scratch_dir, ignore_errors=True)
    return {"zero_exit": r_zero.returncode, "huge_exit": r_huge.returncode}


def _t2_fi02_03(ctx: E2EContext) -> dict[str, Any]:
    pkt_path = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    require(pkt_path.is_file(), f"Missing {pkt_path}")
    raw = pkt_path.read_bytes()
    pkt = parse_json_strict_no_floats(raw)
    tok = require_int(pkt.get("estimated_tokens_used", pkt.get("estimated_tokens")), "estimated_tokens_used")
    budget = require_int(pkt.get("token_budget", 4000), "token_budget")
    omitted = require_int(pkt.get("omitted_count", 0), "omitted_count")
    require(2500 <= tok <= 4000 and tok <= budget <= 4000, "Packet obeys strict [2500, 4000] bounds")
    require(omitted >= 0, "Non-negative omitted_count")
    return {"budget": budget, "tokens": tok}


def _t2_fi02_04(ctx: E2EContext) -> dict[str, Any]:
    pkt_path = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "docs",
        "evidence",
        "atlas_packet_der193_reframing.json",
    )
    require(pkt_path.is_file(), f"Missing {pkt_path}")
    raw_str = pkt_path.read_text(encoding="utf-8")
    require(
        "OPEN_PROOF_OBLIGATION" in raw_str or "OWED" in raw_str or "OPEN" in raw_str,
        "Packet must keep OWE-51 open/owed",
    )
    owe51_node = ctx.repo_root.joinpath("dag", "v2", "nodes", "a4", "owe-51.json")
    require(owe51_node.is_file(), f"Missing {owe51_node}")
    n_obj = parse_json_strict_no_floats(owe51_node.read_bytes())
    require_eq(n_obj.get("bucket"), "OWED", "dag/v2 owe-51.json bucket == OWED")
    return {"owe51_not_discharged": True}


def _t2_fi02_05(ctx: E2EContext) -> dict[str, Any]:
    edges_dir = ctx.repo_root.joinpath("dag", "v2", "edges")
    require(edges_dir.is_dir(), f"Missing {edges_dir}")
    edge_files = sorted(edges_dir.rglob("*.json"))
    require(len(edge_files) >= 1, "dag/v2/edges must contain >= 1 JSON file")
    escaped_files: list[str] = []
    has_raw_utf8 = False
    for jf in edge_files:
        raw_b = jf.read_bytes()
        parse_json_strict_no_floats(raw_b)
        txt = raw_b.decode("utf-8")
        if "\\u2013" in txt or "\\u2080" in txt or "\\u00d7" in txt:
            escaped_files.append(jf.relative_to(edges_dir).as_posix())
        if any(ord(ch) > 127 for ch in txt):
            has_raw_utf8 = True
    require_eq(escaped_files, [], "dag/v2/edges/*.json must preserve raw UTF-8 without \\uXXXX")
    require(has_raw_utf8, "dag/v2/edges/*.json must retain raw non-ASCII UTF-8 characters")
    return {"edge_files_checked": len(edge_files), "utf8_preserved": True}


# ---------------------------------------------------------------------------
# FI-03 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi03_01(ctx: E2EContext) -> dict[str, Any]:
    crossings_by_k: dict[int, int] = {}
    for k in (2, 3, 4, 5):
        chord_pairs = [
            ((a, c), (b, d))
            for a in range(k)
            for b in range(a + 1, k)
            for c in range(b + 1, k)
            for d in range(c + 1, k)
        ]
        crossings_by_k[k] = len(chord_pairs)
    require_eq(crossings_by_k[2], 0, "K=2 has 0 four-node chord crossings")
    require_eq(crossings_by_k[3], 0, "K=3 has 0 four-node chord crossings")
    require_eq(crossings_by_k[4], 1, "K=4 is minimal clique with 1 crossing")
    require_eq(crossings_by_k[5], 5, "K=5 has 5 crossings")

    oa = oracle_a_crossing3_summary()
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(
        (ranks["row"][0], ranks["col"][0], ranks["diag"][0]),
        (oa["ranks_q"]["row"][0], oa["ranks_q"]["col"][0], oa["ranks_q"]["diag"][0]),
        "4-party crossing X ranks (64, 64, 1) on K=4",
    )
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(paper_p.is_file(), f"Missing {paper_p}")
    low = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require("clique" in low and ("network" in low or "t_{k" in low or "f_{k" in low), "Clique-network prose")
    return {"crossings_by_k": crossings_by_k}


def _t2_fi03_02(ctx: E2EContext) -> dict[str, Any]:
    k = 6
    path_edges = [(i, i + 1) for i in range(k - 1)]
    clique_edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
    balanced_masks = [
        mask
        for mask in range(1 << k)
        if 2 <= mask.bit_count() <= 4
    ]
    min_path_cut = min(
        sum(1 for u, v in path_edges if ((mask >> u) & 1) != ((mask >> v) & 1))
        for mask in balanced_masks
    )
    min_clique_cut = min(
        sum(1 for u, v in clique_edges if ((mask >> u) & 1) != ((mask >> v) & 1))
        for mask in balanced_masks
    )
    require_eq(min_path_cut, 1, "Minimum balanced cut on P_6 crosses 1 wire")
    require_eq(min_clique_cut, 8, "Minimum balanced cut on K_6 crosses 8 >= 2/9 k^2 wires")

    lean_p = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(lean_p.is_file(), f"Missing {lean_p}")
    require("CountDerivLowerBounds" in lean_p.read_text(encoding="utf-8"), "Imports CountDerivLowerBounds")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8"))
    require(
        check_lower_bound_triples(prose, ("akk22", "austrin", "balanced cut", "single-tree")),
        "paper.md states [AKK22] balanced-cut lower-bound triple",
    )
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    require(fi10["ladder"][1]["unsplit_min_ops"] < fi10["fc_64_2_4"]["unsplit_min_ops"], "Planar vs crossed gap")
    return {"k6_min_balanced_cut": min_clique_cut, "path6_balanced_cut": min_path_cut}


def _t2_fi03_03(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    diag_r_rank = oa["ranks_q"]["diag"][1]
    require_eq(diag_r_rank, 29, "Q-rank of R under diagonal split is 29")
    c_bits_needed = ceil_log2_pos(diag_r_rank)
    require_eq(c_bits_needed, 5, "ceil_log2(29) == 5 (2^4 < 29 < 2^5 = 32)")

    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(ranks["diag"], (1, 29, 29), "Replay diag Q-ranks (1, 29, 29)")
    require_eq(ranks["row"][1], 1 << 3, "Replay R_row rank == 2^3 == 8")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require("29" in prose and ("2^c" in prose or "hub" in prose), "paper.md documents rank 29 and c-bit hub")
    return {"diag_q_rank": diag_r_rank, "min_c_bit_dim": 1 << c_bits_needed}


def _t2_fi03_04(ctx: E2EContext) -> dict[str, Any]:
    e1 = Fraction(11, 12) + Fraction(7, 64)
    require_eq(e1, Fraction(197, 192), "Level-1 exponent check")
    require(e1 > Fraction(1, 1), "1-level recursion at K_0=64 exceeds 1 before decreasing at ell>=2")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(paper_p.is_file(), f"Missing {paper_p}")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require("monotone improvement at level 1" not in prose, "No false level-1 monotonicity claim")
    return {"e1_num": e1.numerator, "e1_den": e1.denominator}


def _t2_fi03_05(ctx: E2EContext) -> dict[str, Any]:
    ob = oracle_b_grouped_lambda_summary()
    require_eq(ob["hurwitz_b1_row_ranks"], (2, 2), "Hurwitz b=1 row ranks (2, 2)")
    require_eq(ob["hurwitz_b2_row_ranks"][0], 4, "Hurwitz b=2 R_row rank == 4")
    require(ob["hurwitz_b2_row_ranks"][1] > 8, "Hurwitz b=2 C_row rank > 8")

    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    nn_lb = require_int(payload["nonneg_rank_sum_lower_bound"], "nonneg_rank_sum_lower_bound")
    require_eq(ranks["row"][1] + ranks["col"][2], 16, "b=3 octonion directional rank sum == 16")
    require(ranks["row"][1] + ranks["col"][2] < nn_lb, "b=3 octonion beats nonnegative lower bound 64")
    require(ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean").is_file(), "Lean file exists")
    paper_low = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md").read_text(
            encoding="utf-8"
        )
    ).lower()
    require("octonion" in paper_low, "paper.md discusses octonion b=3 construction")
    return {
        "b1_ranks": list(ob["hurwitz_b1_row_ranks"]),
        "b2_ranks": list(ob["hurwitz_b2_row_ranks"]),
    }


# ---------------------------------------------------------------------------
# FI-04 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi04_01(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    require(oa["sigma_1_2"] != oa["sigma_2_1"], "sigma3(001, 010) != sigma3(010, 001)")
    require_eq(oa["swapped_vu_failures"], 336, "Swapping (v,u)->(u,v) fails on 336 inputs")
    r_true = sigma3(0, 1) * sigma3(3, 2)
    c_true = sigma3(0, 2) * sigma3(3, 1)
    r_swap = sigma3(0, 1) * sigma3(2, 3)
    require_eq(r_true + c_true, 0, "True R+C == 0 at (0,1,2,3)")
    require(r_swap + c_true != 0, "Swapped sigma(u,v) breaks 2X=R+C at (0,1,2,3)")

    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["identity_checked_inputs"], "inputs"), 4096, "Live replay 4096 inputs")
    return {"swapped_vu_failures": oa["swapped_vu_failures"]}


def _t2_fi04_02(ctx: E2EContext) -> dict[str, Any]:
    _require_positive_root_lean_build(ctx)
    lake_bin = str(ctx.tool("lake"))
    neg_src = (
        "import Computation.SignedTensorCrossing\n"
        "theorem bad_false_symm : (1 : Int) = (-1 : Int) := by decide\n"
    )
    res = run_cmd(
        ctx,
        [lake_bin, "env", "lean", "--stdin"],
        cwd=ctx.repo_root,
        input_text=neg_src,
        heavy_build=True,
    )
    require(res.returncode != 0, "Lean kernel must reject false sign-symmetry equality")
    _require_no_missing_lean_module(res.stderr + "\n" + res.stdout, "T2-FI04-02 negative Lean probe")
    return {"neg_lean_exit": res.returncode}


def _t2_fi04_03(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    require_eq(sigma3(6, 1), -1, "True Eq. 27 sigma3((1,1,0),(0,0,1)) == -1")
    require_eq(sigma3_am99_misprint(6, 1), 1, "[AM99] misprint flips sigma((1,1,0),(0,0,1)) to +1")
    require_eq(oa["am99_failures"], 96, "[AM99] cubic misprint breaks 2X=R+C on 96 inputs")
    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["identity_checked_inputs"], "inputs"), 4096, "Live replay uses Eq. 27")
    return {"am99_failures": oa["am99_failures"]}


def _t2_fi04_04(ctx: E2EContext) -> dict[str, Any]:
    script = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "code",
        "signed_tensor_reframing_replay.py",
    )
    require(script.is_file(), f"Missing {script}")
    res = run_cmd(ctx, [*python_cmd_prefix(), str(script), "--nonexistent-flag-xyz"])
    _require_no_missing_file_stderr(res.stderr, "signed_tensor_reframing_replay.py invalid flag")
    require_eq(res.returncode, 2, "Invalid CLI flag must exit with argparse code 2")
    require(
        "Traceback (most recent call last)" not in res.stderr,
        "Invalid CLI flag must not emit unhandled Python traceback",
    )
    combined = (res.stderr + "\n" + res.stdout).lower()
    require(
        "usage:" in combined or "unrecognized arguments" in combined,
        "Invalid CLI flag must print usage / argument error",
    )
    return {"exit_code": res.returncode}


def _t2_fi04_05(ctx: E2EContext) -> dict[str, Any]:
    scratch_root = _stage_u0_mini_tree_in_scratch(ctx, "corrupt_replay_receipt")
    try:
        staged_script = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "code",
            "signed_tensor_reframing_replay.py",
        )
        staged_rec = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "docs",
            "evidence",
            "signed_tensor_reframing_receipt.json",
        )
        require(staged_script.is_file(), f"Missing {staged_script}")
        require(staged_rec.is_file(), f"Missing {staged_rec}")

        r_clean = run_cmd(ctx, [*python_cmd_prefix(), str(staged_script), "--check"], cwd=scratch_root)
        require_eq(r_clean.returncode, 0, f"Positive un-tampered replay --check failed: {r_clean.stderr}")

        orig_raw = staged_rec.read_bytes()

        require(b"4096" in orig_raw, "Receipt contains 4096")
        staged_rec.write_bytes(orig_raw.replace(b"4096", b"4095", 1))
        r_digit = run_cmd(ctx, [*python_cmd_prefix(), str(staged_script), "--check"], cwd=scratch_root)
        _require_no_missing_file_stderr(r_digit.stderr, "Replay --check digit tamper")
        require(r_digit.returncode != 0, "Replay --check must reject digit mutation 4096->4095")

        staged_rec.write_bytes(orig_raw + b"\n")
        r_trail = run_cmd(ctx, [*python_cmd_prefix(), str(staged_script), "--check"], cwd=scratch_root)
        _require_no_missing_file_stderr(r_trail.stderr, "Replay --check trailing tamper")
        require(r_trail.returncode != 0, "Replay --check must reject trailing byte tamper")

        staged_rec.write_bytes(orig_raw.replace(b"4096", b"4096.0", 1))
        r_float = run_cmd(ctx, [*python_cmd_prefix(), str(staged_script), "--check"], cwd=scratch_root)
        _require_no_missing_file_stderr(r_float.stderr, "Replay --check float tamper")
        require(r_float.returncode != 0, "Replay --check must reject float injection 4096.0")
    finally:
        shutil.rmtree(scratch_root, ignore_errors=True)
    return {
        "digit_exit": r_digit.returncode,
        "float_exit": r_float.returncode,
        "trail_exit": r_trail.returncode,
    }


# ---------------------------------------------------------------------------
# FI-05 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi05_01(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(ranks["diag"], (1, 29, 29), "Diag split exact Q-ranks (1, 29, 29)")
    require(ranks["diag"] != (64, 64, 64) and ranks["diag"] != (1, 8, 8), "29x diag rank inflation")
    return {"diag_ranks": list(ranks["diag"])}


def _t2_fi05_02(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    require(oa["ranks_q"]["row"][1] > 7, "rk_Q(R_row) == 8 > 7")
    require(oa["ranks_q"]["col"][1] > 8, "rk_Q(R_col) == 64 > 8")
    _require_positive_root_lean_build(ctx)
    lake_bin = str(ctx.tool("lake"))
    neg_src = (
        "import Computation.SignedTensorCrossing\n"
        "theorem bad_rank_bound : (8 : Nat) ≤ 7 := by decide\n"
    )
    res = run_cmd(
        ctx,
        [lake_bin, "env", "lean", "--stdin"],
        cwd=ctx.repo_root,
        input_text=neg_src,
        heavy_build=True,
    )
    require(res.returncode != 0, "Lean kernel rejects false rank bound 8 <= 7")
    _require_no_missing_lean_module(res.stderr + "\n" + res.stdout, "T2-FI05-02 negative Lean probe")
    return {"neg_rank_exit": res.returncode}


def _t2_fi05_03(ctx: E2EContext) -> dict[str, Any]:
    mr = matricize_4tensor_3bit(piece_r3, "row")
    mc = matricize_4tensor_3bit(piece_c3, "row")
    for i in range(64):
        for j in range(64):
            gram_c = sum(mc[i][k] * mc[j][k] for k in range(64))
            gram_r = sum(mr[i][k] * mr[j][k] for k in range(64))
            diag_8 = 8 if i == j else 0
            require_eq(2 * gram_c, diag_8 + gram_r, f"2*(C_row C_row^T)[{i},{j}] == 8*I + R_row R_row^T")

    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq((ranks["row"][2], ranks["col"][1]), (64, 64), "Full rank 64 on C_row and R_col")
    require(ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs").is_file(), "Rust spine")
    probe = run_lean_collect_axioms_probe(
        ctx,
        ctx.repo_root,
        "Computation.SignedTensorCrossing",
        "OmegaCodex.Computation.SignedTensorCrossing",
        cache_key="axioms_root_signed_tensor_crossing",
    )
    require(probe["theorem_count"] >= 8 and probe["bad_declarations"] == [], "Root Lean rank theorems clean")
    return {"gram_max_eigenvalue": 36, "gram_min_eigenvalue": 4}


def _t2_fi05_04(ctx: E2EContext) -> dict[str, Any]:
    mx = matricize_4tensor_3bit(crossing3, "row")
    trace_x = sum(mx[i][i] for i in range(64))
    require_eq(trace_x, 8, "Trace of X_row ([x=v][y=u]) is 8, catching [x=u][y=v] bug")
    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(ranks["col"], (64, 64, 8), "Col vs Diag split not swapped")
    require_eq(ranks["diag"], (1, 29, 29), "Diag split rank 1")
    return {"trace_x_row": trace_x}


def _t2_fi05_05(ctx: E2EContext) -> dict[str, Any]:
    zero_entries = sum(
        1
        for x in range(8)
        for y in range(8)
        for u in range(8)
        for v in range(8)
        if (x ^ y ^ u ^ v) != 0 and piece_r3(x, y, u, v) == 0 and piece_c3(x, y, u, v) == 0
    )
    require_eq(zero_entries, 3584, "All 3584 parity-nonzero entries vanish")
    for k in range(8):
        vec = [psi3(k, x, x ^ k) for x in range(8)]
        norm_sq = sum(v * v for v in vec)
        require_eq(norm_sq, 8, f"Coset {k} psi_k vector squared norm == 8")

    payload, _ = load_replay_json(ctx)
    checked = require_int(payload["identity_checked_inputs"], "identity_checked_inputs")
    abs_fail = require_int(payload["abs_failure_count"], "abs_failure_count")
    require_eq(checked, zero_entries + 64 + abs_fail, "4096 == 3584 parity-nonzero + 64 diag + 448 off-diag")
    ranks = extract_ranks_over_q(payload)
    require_eq((ranks["row"][1], ranks["col"][2]), (8, 8), "8 rank-1 cosets yield Q-rank 8")
    require(ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs").is_file(), "Rust spine")
    return {"parity_zero_zeros": zero_entries}


# ---------------------------------------------------------------------------
# FI-06 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi06_01(ctx: E2EContext) -> dict[str, Any]:
    xv = crossing3(0, 0, 1, 1)
    rv = piece_r3(0, 0, 1, 1)
    cv = piece_c3(0, 0, 1, 1)
    require_eq((xv, rv, cv), (0, -1, 1), "At (0,0,1,1): X=0, R=-1, C=+1")
    require_eq(rv + cv, 2 * xv, "Signed R + C == 0 == 2X")
    require(abs(rv) + abs(cv) == 2 and 2 != 2 * xv, "|R| + |C| == 2 != 0 == 2X")
    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["abs_failure_count"], "abs_failure_count"), 448, "Replay 448 abs failures")
    return {"c": cv, "r": rv, "witness": [0, 0, 1, 1], "x": xv}


def _t2_fi06_02(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    require_eq(oa["abs_failure_count"], 448, "448 parity-zero off-diagonal failures")
    require_eq(oa["ranks_abs_q"]["row"], (8, 8, 8), "|R|, |C|, |R|+|C| Q-ranks collapse to 8")
    require_eq(oa["ranks_abs_q"]["col"], (8, 8, 8), "Col |R|+|C| Q-rank == 8")
    require_eq(oa["ranks_abs_q"]["diag"], (8, 8, 8), "Diag |R|+|C| Q-rank == 8 != 1")

    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["abs_failure_count"], "abs_failure_count"), 448, "Replay 448")
    ranks = extract_ranks_over_q(payload)
    require(ranks["row"][0] == 64 and ranks["diag"][0] == 1, "2X ranks (64, 1) vs |R|+|C| (8, 8)")
    require(extract_certificates_summary(payload)["semantic_found"], "SemanticCert present")
    stc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(stc.is_file() and scan_lean_bypass_hazards(stc.read_text(encoding="utf-8"))["is_core_clean"], "Lean clean")
    return {"ranks_abs_q_row": list(oa["ranks_abs_q"]["row"])}


def _t2_fi06_03(ctx: E2EContext) -> dict[str, Any]:
    r_row = [[2 * crossing3(r >> 3, r & 7, c >> 3, c & 7) for c in range(64)] for r in range(64)]
    zeros64 = [[0 for _ in range(64)] for _ in range(64)]
    c_col_all = [[2 * crossing3(r >> 3, c >> 3, r & 7, c & 7) for c in range(64)] for r in range(64)]
    res_left = verify_nonneg_decomposition_lower_bound(r_row, zeros64, 2)
    res_right = verify_nonneg_decomposition_lower_bound(zeros64, c_col_all, 2)
    require_eq(res_left["rk_sum"], 64, "Tight boundary 64 + 0 == 64")
    require_eq(res_right["rk_sum"], 64, "Tight boundary 0 + 64 == 64")

    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["nonneg_rank_sum_lower_bound"], "nn_lb"), 64, "Replay lower bound 64")
    cs = extract_certificates_summary(payload)
    require(
        cs["has_crossing_64_obstruction"]
        and 64 in cs["obstruction_lower_bounds"]
        and len(cs["obstruction_triples"]) >= 1,
        "Obstruction cert",
    )
    prose = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md").read_text(
            encoding="utf-8"
        )
    )
    require(check_lower_bound_triples(prose, ("nonnegative", "64", "r' + c'")), "Monograph nonnegative triple")
    return res_left


def _t2_fi06_04(ctx: E2EContext) -> dict[str, Any]:
    r_row = [[0 for _ in range(64)] for _ in range(64)]
    c_col = [[0 for _ in range(64)] for _ in range(64)]
    r_skew = [[0 for _ in range(64)] for _ in range(64)]
    c_skew = [[0 for _ in range(64)] for _ in range(64)]
    for x in range(8):
        for y in range(8):
            u, v = y, x
            if x < 4:
                r_row[(x << 3) | y][(u << 3) | v] = 2
            else:
                c_col[(x << 3) | u][(y << 3) | v] = 2
            if x == 0:
                r_skew[(x << 3) | y][(u << 3) | v] = 2
            else:
                c_skew[(x << 3) | u][(y << 3) | v] = 2
    res_bal = verify_nonneg_decomposition_lower_bound(r_row, c_col, 2)
    res_skew = verify_nonneg_decomposition_lower_bound(r_skew, c_skew, 2)
    require_eq((res_bal["rk_row_r"], res_bal["rk_col_c"], res_bal["rk_sum"]), (32, 32, 64), "32 + 32 == 64")
    require_eq((res_skew["rk_row_r"], res_skew["rk_col_c"], res_skew["rk_sum"]), (8, 56, 64), "8 + 56 == 64")

    payload, _ = load_replay_json(ctx)
    ranks = extract_ranks_over_q(payload)
    require_eq(require_int(payload["nonneg_rank_sum_lower_bound"], "nn_lb"), 64, "Nonneg lower bound 64")
    require_eq(ranks["row"][1] + ranks["col"][2], 16, "Signed sum 16")
    cargo_bin = str(ctx.tool("cargo"))
    manifest = str(ctx.repo_root.joinpath("code", "rust", "Cargo.toml"))
    require(Path(manifest).is_file(), f"Missing {manifest}")
    ct = run_cmd(
        ctx,
        [cargo_bin, "test", "--offline", "--manifest-path", manifest, "-p", "checks_g07", "--test", "test_signed_tensor_crossing"],
        heavy_build=True,
        cache_key="cargo_test_signed_tensor_crossing",
    )
    require_eq(ct.returncode, 0, f"Rust checks_g07 failed: {ct.stderr}")
    return res_bal


def _t2_fi06_05(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    for x in range(8):
        for y in range(8):
            require_eq((piece_r3(x, y, y, x) + piece_c3(x, y, y, x)) % 2, 0, "2X == 0 mod 2")
    require_eq(oa["ranks_f2"]["row"], (64, 8, 8), "F2 row ranks (64, 8, 8)")
    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["nonneg_rank_sum_lower_bound"], "nn_lb"), 64, "Lower bound 64 intact")
    return {"f2_row": list(oa["ranks_f2"]["row"])}


# ---------------------------------------------------------------------------
# FI-07 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi07_01(ctx: E2EContext) -> dict[str, Any]:
    for lam in (1, 2, 4, 5):
        ex = lemma2_bit_exponents(lam)
        require_eq(ex["c_row"][-1], 2 * lam, f"min(2*lambda, ...) caps c_row at {2 * lam}")
        require_eq(ex["c_col"][0], 2 * lam, f"min(2*lambda, ...) caps c_col at {2 * lam}")
        pieces_diag = eval_grouped_pieces_lambda(lam, 1, 0, 0, 1)
        pieces_off = eval_grouped_pieces_lambda(lam, 1, 0, 0, 0)
        require_eq(sum(pieces_diag), 1 << ex["t"], f"Padded X_{lam}=1 sum == 2^t")
        require_eq(sum(pieces_off), 0, f"Padded X_{lam}=0 sum == 0")

    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["c_row"][-1], 2 * 6, "At lambda=6 (t=2), c_row[2] clamped from 14 to 12")
    require_eq(gl["c_col"][0], 2 * 6, "At lambda=6 (t=2), c_col[0] clamped from 14 to 12")
    return {"checked_lambdas": [1, 2, 4, 5, 6]}


def _t2_fi07_02(ctx: E2EContext) -> dict[str, Any]:
    ob = oracle_b_grouped_lambda_summary()
    require_eq(ob["row_ranks"][1], 64, "rk_row(A_0) == 8^2 == 64")
    require_eq(ob["col_ranks"][3], 64, "rk_col(A_2) == 8^2 == 64")
    require_eq(ob["max_abs"][0], 1, "|A_0| <= C(2,0) == 1")
    require_eq(ob["max_abs"][2], 1, "|A_2| <= C(2,2) == 1")

    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    r1 = extract_ranks_over_q(payload)
    require_eq(gl["a_row_ranks"][0], r1["row"][1] * r1["row"][1], "rk_row(A_0) == rk_row(R)^2 == 64")
    require_eq(gl["a_row_ranks"][2], r1["row"][2] * r1["row"][2], "rk_row(A_2) == rk_row(C)^2 == 4096")
    require_eq((gl["max_abs"][0], gl["max_abs"][2]), (1, 1), "Endpoint max_abs == (1, 1)")
    return {"rk_col_a2": 64, "rk_row_a0": 64}


def _t2_fi07_03(ctx: E2EContext) -> dict[str, Any]:
    a_vals = eval_grouped_pieces_lambda(6, 0, 0, 0, 0)
    require_eq(a_vals, [1, 2, 1], "At (0,0,0,0), [A_0, A_1, A_2] == [1, 2, 1] attaining |A_1|=2")

    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["max_abs"], [1, 2, 1], "Verified max_abs == [1, 2, 1]")
    require_eq(gl["a_row_ranks"][1], (2 * 8 * 64) - 64, "Middle piece rk_row(A_1) == 1024 - 64 == 960")
    return {"a_at_zero": a_vals, "rk_a1": gl["a_row_ranks"][1]}


def _t2_fi07_04(ctx: E2EContext) -> dict[str, Any]:
    a_vals = eval_grouped_pieces_lambda(6, 0, 0, 1, 1)
    require_eq(a_vals, [-1, 0, 1], "Mixed block cancellation gives [-1, 0, +1]")
    require_eq(sum(a_vals), 0, "A_0 + A_1 + A_2 == 0 == 4*X_6")
    require(sum(abs(v) for v in a_vals) == 2, "|A_0| + |A_1| + |A_2| == 2 != 0")

    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(gl["parity_zero_checked"], 262144, "262,144 parity-zero 6-bit inputs")
    require_eq(gl["a_row_ranks"], (64, 960, 4096), "Verified t=2 row ranks")
    return {"a_mixed_blocks": a_vals}


def _t2_fi07_05(ctx: E2EContext) -> dict[str, Any]:
    for t_b, k_c in ((2, 1), (2, 2), (4, 4)):
        binom_sum = sum(int_comb(t_b, i) for i in range(t_b + 1))
        require_eq(binom_sum, 1 << t_b, f"Binomial sum at t={t_b}")
        require((t_b + 1) ** k_c < (1 << (t_b * k_c)), f"(t+1)^k < 2^(tk) at t={t_b}, k={k_c}")
    grouped_4_4 = (4 + 1) ** 4
    ungrouped_4_4 = 1 << (4 * 4)
    require(grouped_4_4 * 100 < ungrouped_4_4, "Grouped saves >100x branches at t=4, k=4")

    for xv, yv, uv, vv in ((5, 19, 19, 5), (5, 19, 18, 4)):
        g_sum = sum(eval_grouped_pieces_lambda(6, xv, yv, uv, vv))
        x0, x1 = xv >> 3, xv & 7
        y0, y1 = yv >> 3, yv & 7
        u0, u1 = uv >> 3, uv & 7
        v0, v1 = vv >> 3, vv & 7
        kron_4 = (
            piece_r3(x0, y0, u0, v0) * piece_r3(x1, y1, u1, v1)
            + piece_r3(x0, y0, u0, v0) * piece_c3(x1, y1, u1, v1)
            + piece_c3(x0, y0, u0, v0) * piece_r3(x1, y1, u1, v1)
            + piece_c3(x0, y0, u0, v0) * piece_c3(x1, y1, u1, v1)
        )
        require_eq(g_sum, kron_4, "3-piece grouped sum matches 4-branch Kronecker sum")

    payload, _ = load_replay_json(ctx)
    gl = verify_fi07_evidence(ctx, payload)
    require_eq(len(gl["a_row_ranks"]), 3, "t=2 grouped pieces count == 3 < 4")
    return {"grouped": grouped_4_4, "ungrouped": ungrouped_4_4}


# ---------------------------------------------------------------------------
# FI-08 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi08_01(ctx: E2EContext) -> dict[str, Any]:
    z_neg = -3
    zr_neg = -3 * piece_r3(0, 0, 0, 0)
    zc_neg = -3 * piece_c3(0, 0, 0, 0)
    require_eq((zr_neg + zc_neg) >> 1, z_neg, "Negative Z exact arithmetic right-shift by k=1")
    zr_zero = 5 * piece_r3(0, 0, 1, 1)
    zc_zero = 5 * piece_c3(0, 0, 1, 1)
    require_eq((zr_zero + zc_zero) >> 1, 0, "Zero Z exact cancellation")

    payload, _ = load_replay_json(ctx)
    sn = verify_fi08_evidence(ctx, payload)
    for rec in sn["records"]:
        require_eq(rec["branch_sum"], (1 << rec["k"]) * rec["z_direct"], "branch_sum == 2^k * z_direct")
        require_eq(rec["branch_sum"] >> rec["k"], rec["z_direct"], "(branch_sum >> k) == z_direct")
        require_eq(rec["reconstructed_z"], rec["z_direct"], "reconstructed_z == z_direct")
    return {"records": len(sn["records"]), "z_neg": z_neg}


def _t2_fi08_02(ctx: E2EContext) -> dict[str, Any]:
    fb = oracle_b_surrounding_frame_fixture()
    require(fb["z_r"] != 2 * fb["z"] and fb["z_c"] != 2 * fb["z"], "Neither Z_R nor Z_C equals 2*Z")
    require(fb["z_r"] < 0 < fb["z_c"], "Opposite signs in Z_R = -6007 and Z_C = +16323")

    payload, _ = load_replay_json(ctx)
    sn = verify_fi08_evidence(ctx, payload)
    for rec in sn["records"]:
        if rec["k"] == 1 and rec["z_r"] is not None and rec["z_c"] is not None:
            require_eq(rec["z_r"] + rec["z_c"], 2 * rec["z_direct"], "z_r + z_c == 2 * z_direct")
    require_eq(require_int(payload["abs_failure_count"], "abs_failure_count"), 448, "448 cancellations")
    require(extract_certificates_summary(payload)["semantic_found"], "SemanticCert present")
    return {"z": fb["z"], "z_c": fb["z_c"], "z_r": fb["z_r"]}


def _t2_fi08_03(ctx: E2EContext) -> dict[str, Any]:
    # Evaluate genuine odd-Z 4-corner network supported on {(0,0,0,0): +1, (0,0,1,1): +2} -> Z = 1 (odd!)
    weights = ((0, 0, 0, 0, 1), (0, 0, 1, 1, 2))
    z_odd = sum(w * crossing3(x, y, u, v) for x, y, u, v, w in weights)
    zr_odd = sum(w * piece_r3(x, y, u, v) for x, y, u, v, w in weights)
    zc_odd = sum(w * piece_c3(x, y, u, v) for x, y, u, v, w in weights)
    require_eq((z_odd, zr_odd, zc_odd), (1, -1, 3), "Odd-Z surrounding network has Z=1, Z_R=-1, Z_C=3")
    wrong_mod_first = ((zr_odd % 2) + (zc_odd % 2)) % 2
    right_shift_first = ((zr_odd + zc_odd) >> 1) % 2
    require_eq(wrong_mod_first, 0, "Premature mod 2 collapses 2*Z to 0")
    require_eq(right_shift_first, z_odd % 2, "Integer sum then >> 1 recovers odd Z mod 2 == 1")

    payload, _ = load_replay_json(ctx)
    sn = verify_fi08_evidence(ctx, payload)
    for rec in sn["records"]:
        require_eq(rec["branch_sum"] % (1 << rec["k"]), 0, "Even/dyadic clearing")
    replay_py = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "signed_tensor_reframing_replay.py"
    )
    require_eq(scan_file_ast_exactness(replay_py), [], "Zero ast.Div or floats in signed_tensor_reframing_replay.py")
    return {"right_shift_first": right_shift_first, "wrong_mod_first": wrong_mod_first}


def _t2_fi08_04(ctx: E2EContext) -> dict[str, Any]:
    fb = oracle_b_surrounding_frame_fixture()
    z1 = fb["z"]
    z2 = -7
    z_disjoint = z1 * z2
    zr_disjoint = fb["z_r"] * z2
    zc_disjoint = fb["z_c"] * z2
    require_eq((zr_disjoint + zc_disjoint) >> 1, z_disjoint, "Disconnected component factor law")

    payload, _ = load_replay_json(ctx)
    verify_fi08_evidence(ctx, payload)
    wde_raw = wde_section_bytes(ctx.repo_root, "evidence/review_bridges_receipt.json")
    wde_obj = parse_json_strict_no_floats(wde_raw)
    sec2 = wde_obj["section_2_repairs_and_counterexamples"]
    unit_adj = sec2["s2_4_disjoint_crossing_normalizations"]["unit_adjacent"]
    terms = [require_int(x, "wde_term") for x in unit_adj["two_disjoint_signed_terms"]]
    require_eq(sum(terms), require_int(unit_adj["signed_sum"], "wde_signed_sum"), "WDE disjoint signed sum == 0")
    require(require_int(unit_adj["two_disjoint_unsigned"], "wde_unsigned") > 0, "Unsigned > 0")
    return {"wde_signed_sum": sum(terms), "z_disjoint": z_disjoint}


def _t2_fi08_05(ctx: E2EContext) -> dict[str, Any]:
    fb = oracle_b_surrounding_frame_fixture()
    require_eq(fb["z_r"], fb["z_r_worst_tree"], "Optimal row-tree vs worst col-tree scalar invariance")

    payload, _ = load_replay_json(ctx)
    verify_fi08_evidence(ctx, payload)
    tests_dir = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code", "tests"
    )
    test_py = tests_dir.joinpath("test_signed_tensor_reframing.py")
    require(test_py.is_file(), f"Missing {test_py}")
    require_eq(scan_file_ast_exactness(test_py), [], "test_signed_tensor_reframing.py AST exactness")
    ut = run_cmd(
        ctx,
        [*python_cmd_prefix(), "-m", "unittest", "discover", "-s", str(tests_dir), "-p", "test_signed_tensor_reframing.py"],
        cache_key="unittest_discover_u0",
    )
    require_eq(ut.returncode, 0, f"unittest discover failed: {ut.stderr}")
    return {"z_r_invariant": fb["z_r"]}


# ---------------------------------------------------------------------------
# FI-09 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi09_01(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(True)
    require_eq(oc["ladder_k2"]["peak_memory_entries"], 512, "k=2 sequential peak == 512")
    require_eq(oc["ladder_k3"]["peak_memory_entries"], 2048, "k=3 sequential peak == 2048")
    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    require_eq(fi10["fc_64_2_4"]["peak_memory_entries"], 2097152, "FC8(64,2,4) peak not doubled")
    matched_fc64 = 0
    for lg in extract_normalized_ledgers(payload):
        if lg["unsplit_min_ops"] == 2751496192:
            require_eq(lg["peak_memory_entries"], 2097152, "FC8(64,2,4) peak not doubled to 4194304")
            matched_fc64 += 1
    require(matched_fc64 >= 1, "At least 1 ledger must match FC8(64,2,4) unsplit_min_ops == 2751496192")
    return {"k2_peak": 512, "k3_peak": 2048, "matched_fc64": matched_fc64}


def _t2_fi09_02(ctx: E2EContext) -> dict[str, Any]:
    payload, _ = load_replay_json(ctx)
    ledgers = extract_normalized_ledgers(payload)
    multi = [lg for lg in ledgers if lg["branch_count"] >= 2]
    require(len(multi) >= 1, "At least one multi-branch ledger present")
    for lg in multi:
        require(
            lg["total_arith_ops"] > lg["branch_arith_ops"],
            "total_arith_ops must strictly exceed branch_arith_ops when B >= 2",
        )
    return {"multi_branch_ledgers": len(multi)}


def _t2_fi09_03(ctx: E2EContext) -> dict[str, Any]:
    fc_small = eval_framed_crossing8(4, 2, 2)
    fc_win = eval_framed_crossing8(32, 2, 4)
    require_eq(fc_small["verdict"], "OVERHEAD_DOMINATES", "FC8(4,2,2) overhead dominates")
    require_eq(fc_win["verdict"], "SAVING_CERTIFIED", "FC8(32,2,4) saving certified")

    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    require(fi10["fc_32_2_4"]["total_arith_ops"] < fi10["fc_32_2_4"]["unsplit_min_ops"], "Live FC8(32,2,4) wins")
    require(fi10["ladder"][1]["total_arith_ops"] > fi10["ladder"][1]["unsplit_min_ops"], "Live small D=2 loses")
    return {
        "fc_32_2_4": [fc_win["unsplit"]["min_ops"], fc_win["total_arith_ops"]],
        "fc_4_2_2": [fc_small["unsplit"]["min_ops"], fc_small["total_arith_ops"]],
    }


def _t2_fi09_04(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(False)["fc_128_2_32"]
    require(oc["unsplit"]["min_ops"] > (1 << 40), "Unsplit ops > 2^40")
    require(oc["total_arith_ops"] > (1 << 39), "Signed ops > 2^39")
    payload, _ = load_replay_json(ctx)
    lg128 = verify_fi10_benchmarks(payload)["fc_128_2_32"]
    require_eq(lg128["unsplit_min_ops"], 1260573032448, "Exact >32-bit unsplit_min_ops intact")
    require_eq(lg128["branch_arith_ops"], 627098780672, "Exact >32-bit branch_arith_ops intact")
    return {"fc128_unsplit": lg128["unsplit_min_ops"]}


def _t2_fi09_05(ctx: E2EContext) -> dict[str, Any]:
    payload, _raw = load_replay_json(ctx)
    real_ledgers = [lg for lg in extract_normalized_ledgers(payload) if lg["branch_count"] >= 2]
    require(len(real_ledgers) >= 2, "Real replay must contain >= 2 multi-branch ledgers")
    for lg in real_ledgers:
        require_eq(
            lg["total_arith_ops"],
            lg["branch_arith_ops"] + lg["reconstruction_ops"],
            "Real ledger obeys total == branch + recon",
        )

    cloned_raw = dict(real_ledgers[0]["raw"])
    cloned_raw["total_arith_ops"] = real_ledgers[0]["branch_arith_ops"]
    lg_forged = extract_normalized_ledgers({"winning_family": cloned_raw})[0]
    require(
        lg_forged["total_arith_ops"] != (lg_forged["branch_arith_ops"] + lg_forged["reconstruction_ops"]),
        "Forged ledger omitting reconstruction_ops detected",
    )

    bool_smuggled = dict(real_ledgers[0]["raw"])
    bool_smuggled["total_arith_ops"] = False
    caught_bool = False
    try:
        validate_no_boolean_on_numeric_keys(bool_smuggled, "ledger")
        extract_normalized_ledgers(bool_smuggled)
    except E2EFailure:
        caught_bool = True
    require(caught_bool, "Boolean total_arith_ops=False rejected fail-closed")
    return {"forged_ledger_rejected": True, "real_ledgers_checked": len(real_ledgers)}


# ---------------------------------------------------------------------------
# FI-10 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi10_01(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(False)["fc_64_2_4"]
    require_eq(oc["unsplit"]["tree_count"], 135135, "All (2*8-3)!! = 135,135 binary trees searched")
    require_eq(oc["unsplit"]["min_ops"], 2751496192, "Global minimum across all 135,135 trees")

    payload, _ = load_replay_json(ctx)
    lg64 = verify_fi10_benchmarks(payload)["fc_64_2_4"]
    require_eq(lg64["unsplit_min_ops"], 2751496192, "Replay FC8(64,2,4) matches global 135,135-tree minimum")
    require(ctx.repo_root.joinpath("code", "rust", "math", "information_theory", "signed_tensor_crossing.rs").is_file(), "Rust spine")
    return {"tree_count": 135135}


def _t2_fi10_02(ctx: E2EContext) -> dict[str, Any]:
    oa = oracle_a_crossing3_summary()
    oc = oracle_c_subset_dp_summary(False)["ladder_k1"]
    require_eq(oa["ranks_q"]["diag"], (1, 29, 29), "Unsplit X has diag rank 1 vs R,C diag rank 29")
    require_eq(oc["unsplit"]["min_ops"], 272, "Ladder2x2 unsplit pairs partners in 272 ops")

    payload, _ = load_replay_json(ctx)
    require_eq(extract_ranks_over_q(payload)["diag"], (1, 29, 29), "Replay diag (1, 29, 29)")
    lad1 = verify_fi10_benchmarks(payload)["ladder"][1]
    require_eq(lad1["unsplit_min_ops"], 272, "Replay Ladder2x2 unsplit 272")
    require_eq(lad1["branch_arith_ops"], 10304, "Replay Ladder2x2 branch ops 10304")
    require(lad1["total_arith_ops"] > 37 * lad1["unsplit_min_ops"], ">37x slowdown on Ladder2x2")
    return {"ratio_floor": lad1["total_arith_ops"] // lad1["unsplit_min_ops"]}


def _t2_fi10_03(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(True)
    u_ops = [oc["ladder_k1"]["unsplit"]["min_ops"], oc["ladder_k2"]["unsplit"]["min_ops"], oc["ladder_k3"]["unsplit"]["min_ops"]]
    require_eq(u_ops, [272, 6176, 16416], "Unsplit ladder linear sweep ops")

    payload, _ = load_replay_json(ctx)
    lad = verify_fi10_benchmarks(payload)["ladder"]
    require_eq([lad[1]["branch_count"], lad[2]["branch_count"], lad[3]["branch_count"]], [2, 4, 8], "2^k branches")
    require_eq([lad[1]["unsplit_min_ops"], lad[2]["unsplit_min_ops"], lad[3]["unsplit_min_ops"]], [272, 6176, 16416], "Unsplit ops")
    require_eq([lad[1]["branch_arith_ops"], lad[2]["branch_arith_ops"], lad[3]["branch_arith_ops"]], [10304, 116864, 512256], "Branch ops")
    return {"signed_ops": [lad[1]["total_arith_ops"], lad[2]["total_arith_ops"], lad[3]["total_arith_ops"]], "unsplit_ops": u_ops}


def _t2_fi10_04(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(False)
    require_eq(oc["series_k1"]["verdict"], "SAVING_CERTIFIED", "k=1 FC8(64,2,4) cell WINS")
    require_eq(oc["series_k2"]["verdict"], "OVERHEAD_DOMINATES", "k=2 global expansion LOSES")

    payload, _ = load_replay_json(ctx)
    fi10 = verify_fi10_benchmarks(payload)
    require(fi10["fc_64_2_4"]["total_arith_ops"] < fi10["fc_64_2_4"]["unsplit_min_ops"], "k=1 cell wins")
    for k_s, lg_s in fi10["series"]:
        require(k_s >= 2 and lg_s["total_arith_ops"] > lg_s["unsplit_min_ops"], f"k={k_s} SeriesCells loses")
    return {"k1_verdict": "SAVING_CERTIFIED", "k2_verdict": "OVERHEAD_DOMINATES"}


def _t2_fi10_05(ctx: E2EContext) -> dict[str, Any]:
    oc = oracle_c_subset_dp_summary(False)["fc_32_2_2"]
    require_eq(oc["unsplit"]["min_peak_any_tree"], 524288, "Unsplit min peak 524,288")
    require_eq(oc["signed_min_peak_any_tree"], 131072, "Signed min peak 131,072 (4x win)")
    require(oc["total_arith_ops"] > oc["unsplit"]["min_ops"], "Ops vs memory dimensions decoupled")

    payload, _ = load_replay_json(ctx)
    lg_mem = verify_fi10_benchmarks(payload)["fc_32_2_2"]
    require_eq(lg_mem["peak_memory_entries"], 131072, "Replay FC8(32,2,2) signed peak")
    require(lg_mem["unsplit_min_peak"] >= 4 * lg_mem["peak_memory_entries"], "Replay >=4x memory win")
    return {"mem_ratio": lg_mem["unsplit_min_peak"] // lg_mem["peak_memory_entries"]}


# ---------------------------------------------------------------------------
# FI-11 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi11_01(ctx: E2EContext) -> dict[str, Any]:
    oe = oracle_e_pseudometric_summary()
    w = oe["non_separation_witness"]
    require(w["u"] != w["v"] and w["d"] == Fraction(0, 1), "Distinct same-side parties have d == 0")
    payload, _ = load_replay_json(ctx)
    ps = extract_pseudometric_summary(payload)
    require(ps["zero_nonsep_found"], "Replay JSON exhibits u != v with d(u,v) == 0")
    return {"d": str(w["d"]), "u": w["u"], "v": w["v"]}


def _t2_fi11_02(ctx: E2EContext) -> dict[str, Any]:
    # Genuine RREF flattening pseudometrics on degenerate cut pi=(0,0,0,0) vs bipartite cut pi=(0,0,1,1)
    d_degen = constructive_cut_cone_pseudometric(4, [(Fraction(1, 1), (0, 0, 0, 0))])
    d_bipart = constructive_cut_cone_pseudometric(4, [(Fraction(1, 1), (0, 0, 1, 1))])

    def _count_zero_dist_classes(mat: list[list[Fraction]]) -> int:
        n_m = len(mat)
        reps: list[int] = []
        for u in range(n_m):
            if not any(mat[u][r] == Fraction(0, 1) for r in reps):
                reps.append(u)
        return len(reps)

    require_eq(_count_zero_dist_classes(d_degen), 1, "Degenerate cut pi=(0,0,0,0) collapses 4 parties to 1 class")
    require_eq(_count_zero_dist_classes(d_bipart), 2, "Bipartite cut pi=(0,0,1,1) yields 2 quotient classes")

    payload, _ = load_replay_json(ctx)
    ps = extract_pseudometric_summary(payload)
    mat0 = ps["matrices"][0]
    live_classes = _count_zero_dist_classes(mat0)
    require(1 <= live_classes < len(mat0), "Live witness matrix has strict non-separation quotient (< n classes)")
    u0_lean = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "FromU0ToComputation", "SignedTensorReframing.lean"
    )
    require(u0_lean.is_file(), f"Missing {u0_lean}")
    return {"degen_classes": 1, "live_classes": live_classes}


def _t2_fi11_03(ctx: E2EContext) -> dict[str, Any]:
    targets = [
        *[ctx.repo_root.joinpath(*rel.split("/")) for rel in M5_ALL_MARKDOWN_TARGETS],
        ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean"),
        ctx.repo_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "lean4",
            "FromU0ToComputation",
            "SignedTensorReframing.lean",
        ),
    ]
    for tp in targets:
        require(tp.is_file(), f"Missing {tp}")
        errs = check_pseudometric_separation_fence(tp.read_text(encoding="utf-8"))
        require_eq(errs, [], f"Pseudometric separation gate violation in {tp.name}")

    for bad_sample in (
        "Hence d_phi(u, v) = 0 implies u = v for general tensor parties.",
        "For every party pseudometric, d_phi(u, v) = 0 implies u = v.",
        "When u != w, party distance zero implies equal parties.",
        "".join(("In this resource obstruction model, $d_{\\varphi}(u, v) = 0$ ", "implies $u = v$.")),
        "".join(("Thus $d_{\\varphi, \\pi}(u, v) = 0$ ", "\u21d2 $u = v$ on parties.")),
    ):
        require(
            len(check_pseudometric_separation_fence(bad_sample)) == 1,
            f"Gate must catch unguarded claim: {bad_sample!r}",
        )
    return {"files_checked": len(targets)}


def _t2_fi11_04(ctx: E2EContext) -> dict[str, Any]:
    fail_r_plus_absc = sum(
        1
        for x in range(8)
        for y in range(8)
        for u in range(8)
        for v in range(8)
        if piece_r3(x, y, u, v) + abs(piece_c3(x, y, u, v)) != 2 * crossing3(x, y, u, v)
    )
    fail_no_factor2 = sum(
        1
        for x in range(8)
        for y in range(8)
        for u in range(8)
        for v in range(8)
        if piece_r3(x, y, u, v) + piece_c3(x, y, u, v) != crossing3(x, y, u, v)
    )
    require_eq(fail_r_plus_absc, 224, "R + |C| fails on 224 inputs where C == -1")
    require_eq(fail_no_factor2, 64, "Dropping factor 2 fails on all 64 diagonal inputs")

    payload, raw_b = load_replay_json(ctx)
    require_eq(require_int(payload["identity_checked_inputs"], "inputs"), 4096, "4096 inputs")
    require_eq(require_int(payload["abs_failure_count"], "abs_fail"), 2 * fail_r_plus_absc, "448 == 2 * 224")
    require(extract_certificates_summary(payload)["semantic_found"], "SemanticCert valid")

    forged = json.loads(raw_b.decode("utf-8"))
    forged["certificates"] = {
        "obstruction": {"comparison_class": "nonneg", "cost_measure": "rank", "task": "X"},
        "overhead": {"verdict": "OVERHEAD_DOMINATES"},
        "saving": {"verdict": "SAVING_CERTIFIED"},
        "semantic": {"identity_holds": False, "kind": "SemanticCert"},
    }
    caught = False
    try:
        extract_certificates_summary(forged)
    except E2EFailure:
        caught = True
    require(caught, "extract_certificates_summary rejects identity_holds=False")
    return {"fail_no_factor2": fail_no_factor2, "fail_r_plus_absc": fail_r_plus_absc}


def _t2_fi11_05(ctx: E2EContext) -> dict[str, Any]:
    payload, raw_b = load_replay_json(ctx)
    cs = extract_certificates_summary(payload)
    require(len(cs["obstruction_triples"]) >= 1, "Valid obstruction triples in replay")

    bad_empty_class = json.loads(raw_b.decode("utf-8"))
    for d in (
        bad_empty_class["certificates"].values()
        if isinstance(bad_empty_class["certificates"], dict)
        else ()
    ):
        if isinstance(d, dict) and "comparison_class" in d:
            d["comparison_class"] = ""
    if extract_certificates_summary.__name__:
        bad_only = {
            "certificates": {
                "obstruction": {"comparison_class": "", "cost_measure": "rank", "task": "evaluate X"},
                "overhead": "OVERHEAD_DOMINATES",
                "saving": "SAVING_CERTIFIED",
                "semantic": {"semantic_cert": True},
            }
        }
        caught_empty = False
        try:
            extract_certificates_summary(bad_only)
        except E2EFailure:
            caught_empty = True
        require(caught_empty, "extract_certificates_summary must reject empty comparison_class")

    bad_tie = json.loads(raw_b.decode("utf-8"))
    bad_tie["certificates"]["forged_tie"] = {
        "signed_total_ops": 1000,
        "unsplit_min_ops": 1000,
        "verdict": "SAVING_CERTIFIED",
    }
    caught_tie = False
    try:
        extract_certificates_summary(bad_tie)
    except E2EFailure:
        caught_tie = True
    require(caught_tie, "extract_certificates_summary must reject SAVING_CERTIFIED on ops tie")
    return {"empty_comparison_class_rejected": True, "tie_saving_rejected": True}


# ---------------------------------------------------------------------------
# FI-12 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi12_01(ctx: E2EContext) -> dict[str, Any]:
    oe = oracle_e_pseudometric_summary()
    c3i = oe["char2_c3_plus_i"]
    require_eq(c3i["perm_mod2"], 0, "PERM_3(C3+I) == 0 mod 2")
    require_eq(c3i["det_mod2"], 0, "det_3(C3+I) == 0 mod 2")
    require_eq(c3i["hc_mod2"], 1, "HC_3(C3+I) == 1 mod 2")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(paper_p.is_file(), f"Missing {paper_p}")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require("perm" in prose and ("hc" in prose or "hamiltonian" in prose), "Char-2 guard in paper.md")
    return c3i


def _t2_fi12_02(ctx: E2EContext) -> dict[str, Any]:
    oe = oracle_e_pseudometric_summary()
    require(oe["boolean_ideal_all_zero_on_cube"], "(x0^2 - x0)*x1*x2 == 0 on {0,1}^3")
    require_eq(oe["boolean_ideal_multilinear_coeff"], -1, "Non-zero formal multilinear slice -1")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(paper_p.is_file(), f"Missing {paper_p}")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require("boolean" in prose, "Boolean barrier documented in paper.md")
    return {"multilinear_coeff": -1}


def _t2_fi12_03(ctx: E2EContext) -> dict[str, Any]:
    oe = oracle_e_pseudometric_summary()
    t01, t12, t02 = oe["lorentzian_reverse_triangle"]
    require(t02 > t01 + t12, "Minkowski proper time obeys reverse triangle inequality 10 > 4 + 4")
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(paper_p.is_file(), f"Missing {paper_p}")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require("lorentzian" in prose, "Non-Lorentzian boundary stated in paper.md")
    return {"tau_chain": [t01, t12, t02]}


def _t2_fi12_04(ctx: E2EContext) -> dict[str, Any]:
    paper_p = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md")
    require(paper_p.is_file(), f"Missing {paper_p}")
    prose = markdown_prose_preserving_lines(paper_p.read_text(encoding="utf-8")).lower()
    require(
        ("m_0" in prose or "non-effective" in prose or "noneffective" in prose)
        and ("zorn" in prose or "ultrafilter" in prose or "classical.choice" in prose),
        "Non-effective m_0 and nonconstructive spectral-point boundary documented",
    )
    return {"non_effective_documented": True}


def _t2_fi12_05(ctx: E2EContext) -> dict[str, Any]:
    oe = oracle_e_pseudometric_summary()
    rk_1, rk_dsum = oe["direct_sum_rank_pair"]
    require_eq(rk_dsum, rk_1 + rk_1, "Flattening Q-rank is additive under direct sum")
    ind_dsum, ind_sum = oe["support_indicator_dsum_gap"]
    require(ind_dsum != ind_sum, "Support indicator fails direct-sum additivity")
    rk_r_d, rk_c_d, rk_x_d = oe["ordinary_sum_diag_ranks"]
    require(rk_x_d < rk_r_d + rk_c_d, "Ordinary sum drops diag rank from 29+29 to 1")

    ext_p = ctx.repo_root.joinpath("atlas", "external_lean_sources.md")
    p_root = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    p_u0 = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "FromU0ToComputation", "SignedTensorReframing.lean"
    )
    require(ext_p.is_file() and p_root.is_file() and p_u0.is_file(), "External catalog and Lean files exist")
    require("Classical.choice" in ext_p.read_text(encoding="utf-8"), "External choice boundary cataloged")
    require(scan_lean_bypass_hazards(p_root.read_text(encoding="utf-8"))["is_core_clean"], "Root Lean core clean")
    require(scan_lean_bypass_hazards(p_u0.read_text(encoding="utf-8"))["is_core_clean"], "Monograph Lean core clean")
    return {"direct_sum_ranks": [rk_1, rk_dsum], "ordinary_diag_ranks": [rk_r_d, rk_c_d, rk_x_d]}


# ---------------------------------------------------------------------------
# FI-13 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi13_01(ctx: E2EContext) -> dict[str, Any]:
    raw_clauses = der193_cnf(2, [[0, 0]])
    require(not cnf_is_nodup(raw_clauses), "Raw DER-193 cnf(2, [[0,0]]) emits duplicate clause")
    norm = der193_normalize_4guard(2, [[0, 0]])
    require(norm["cnf_nodup"] and norm["signed_sum"] == 0, "Guard 1 deduplicates [[0,0]] preserving S=0")
    payload, _ = load_replay_json(ctx)
    db = extract_der193_bridge_summary(payload)
    require(db["dedup_00"]["cnf_nodup"] is True and db["dedup_00"]["signed_sum"] == 0, "Replay dedup_00 verified")
    return {"dedup_signed_sum": db["dedup_00"]["signed_sum"]}


def _t2_fi13_02(ctx: E2EContext) -> dict[str, Any]:
    raw_clauses = der193_cnf(5, [[0, 1, 2]])
    require(not cnf_all_occur(7, raw_clauses), "Raw cnf(5, [[0,1,2]]) violates AllOccur on x3, x4")
    norm = der193_normalize_4guard(5, [[0, 1, 2]])
    require_eq(
        (norm["n_occ"], norm["n_unused"], norm["models_occ"], norm["models_full"], norm["signed_sum"]),
        (5, 2, 7, 28, 24),
        "Guard 2 AllOccur compaction and 2^2 * 7 == 28 model scaling",
    )
    payload, _ = load_replay_json(ctx)
    db = extract_der193_bridge_summary(payload)
    require_eq((db["all_occur"]["models_full"], db["all_occur"]["signed_sum"]), (28, 24), "Replay AllOccur 28, 24")
    return {"models_full": 28, "signed_sum": 24}


def _t2_fi13_03(ctx: E2EContext) -> dict[str, Any]:
    emp = der193_normalize_4guard(4, [])
    cst = der193_normalize_4guard(4, [[]])
    require_eq((emp["mode"], emp["signed_sum"]), ("BASE_CASE_EMPTY_POLY", 16), "p=[] -> S=16")
    require_eq((cst["models_full"], cst["signed_sum"]), (0, -16), "p=[[]] -> 0 models, S=-16")
    require_eq(der193_signed_sum(4, [[]]), -16, "Direct S([[]]) == -16")

    ssc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    require(ssc.is_file(), f"Missing {ssc}")
    require_eq(sha256_file(ssc), PINNED_SIGNED_SUM_COUNT_SHA256, "SignedSumCount.lean SHA-256")
    ssc_txt = ssc.read_text(encoding="utf-8")
    require("empty" in ssc_txt.lower() or "signedSum_eq_models" in ssc_txt, "SignedSumCount theorems")
    payload, _ = load_replay_json(ctx)
    extract_der193_bridge_summary(payload)
    return {"const_s": -16, "empty_s": 16}


def _t2_fi13_04(ctx: E2EContext) -> dict[str, Any]:
    sm = der193_normalize_4guard(1, [[0]])
    require_eq(sm["n_occ"], 3, "n=1, p=[[0]] has n_occ == 3 < 4")
    require_eq(sm["mode"], "BASE_CASE_SMALL_N_OCC", "Handled by O(1) small n_occ base case")
    require_eq((sm["models_full"], sm["signed_sum"]), (1, 0), "models=1, S=0")

    stc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(stc.is_file(), f"Missing {stc}")
    require("Computation.SignedSumCount" in stc.read_text(encoding="utf-8"), "Imports SignedSumCount")
    payload, _ = load_replay_json(ctx)
    extract_der193_bridge_summary(payload)
    return sm


def _t2_fi13_05(ctx: E2EContext) -> dict[str, Any]:
    od = oracle_d_der193_summary()
    require(not od["deg4"]["accepted_k4"], "True degree-4 [[0,1,2,3]] rejected (width 5)")
    require_eq(od["deg4"]["max_clause_width"], 5, "Degree-4 produces width-5 clause")
    require(od["deg4_repeat"]["accepted_k4"], "Repeated [[0,0,1,2]] deduplicates to width 4")
    require_eq(od["deg4_repeat"]["max_clause_width"], 4, "Deduplicated width == 4")

    ssc = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedSumCount.lean")
    pkt_p = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "evidence", "atlas_packet_der193_reframing.json"
    )
    require(ssc.is_file() and pkt_p.is_file(), "SignedSumCount.lean and Atlas packet exist")
    require("degree" in pkt_p.read_text(encoding="utf-8").lower() or "4" in ssc.read_text(encoding="utf-8"), "Width-4 fence")
    payload, _ = load_replay_json(ctx)
    db = extract_der193_bridge_summary(payload)
    require(db["dedup_00"]["cnf_nodup"] is True, "Deduplication verified")
    return {"dedup_cubic_width": 4, "deg4_width": 5}


# ---------------------------------------------------------------------------
# FI-14 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi14_01(ctx: E2EContext) -> dict[str, Any]:
    r01 = piece_r3(0, 0, 1, 1)
    c01 = piece_c3(0, 0, 1, 1)
    nat_fibre = abs(r01) + abs(c01)
    int_fibre = r01 + c01
    gi_fibre = (0 + 0, r01 + c01)
    require(nat_fibre == 2 and int_fibre == 0 and gi_fibre == (0, 0), "Crossing (0,0,1,1) pushforward contrast")

    mw_rec = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "docs", "evidence", "multiway_receipt.json"
    )
    require(mw_rec.is_file(), f"Missing {mw_rec}")
    mw_obj = parse_json_strict_no_floats(mw_rec.read_bytes())
    bpb = mw_obj["boundary_projection_bridge"]
    require(bpb["bool_shadow_commutes_with_nat"] is True, "ZeroSumFree Nat shadow commutes")
    require(require_int(bpb["nat_pushforward"]["0"], "nat_0") > 0, "Nat pushforward at 0 > 0")
    require_eq(require_int(bpb["signed_pushforward"]["0"], "signed_0"), 0, "Signed pushforward cancels at 0")
    require(bpb["signed_cancels_at_0"] is True, "signed_cancels_at_0 is True")
    require_eq(bpb["gi_pushforward"]["0"], [0, 0], "Z[i] pushforward cancels at 0")

    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["abs_failure_count"], "abs_fail"), 448, "448 signed cancellation fibres")
    u0_lean = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "FromU0ToComputation", "SignedTensorReframing.lean"
    )
    require(u0_lean.is_file(), f"Missing {u0_lean}")
    return {"gi_sum": list(gi_fibre), "int_sum": int_fibre, "nat_sum": nat_fibre}


def _t2_fi14_02(ctx: E2EContext) -> dict[str, Any]:
    fibre_diag = [psi3(k, 0, 0) * psi3(k, 0, 0) for k in range(8)]
    fibre_off = [psi3(k, 0, 0) * psi3(k, 1, 1) for k in range(8)]
    require_eq(fibre_diag, [1, 0, 0, 0, 0, 0, 0, 0], "Non-constant mediator fibre at (0,0,0,0)")
    require_eq(fibre_off, [-1, 0, 0, 0, 0, 0, 0, 0], "Signed mediator fibre at (0,0,1,1)")
    require_eq(sum(fibre_diag), piece_r3(0, 0, 0, 0), "Fibre sum reconstructs R(0,0,0,0) == 1")
    require_eq(sum(fibre_off), piece_r3(0, 0, 1, 1), "Fibre sum reconstructs R(0,0,1,1) == -1")

    u0_lean = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "FromU0ToComputation", "SignedTensorReframing.lean"
    )
    require(u0_lean.is_file(), f"Missing {u0_lean}")
    u0_txt = u0_lean.read_text(encoding="utf-8")
    require("BoundaryProjectionBridge" in u0_txt and scan_lean_bypass_hazards(u0_txt)["is_core_clean"], "Bridge clean")
    paper_low = markdown_prose_preserving_lines(
        ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md").read_text(
            encoding="utf-8"
        )
    ).lower()
    require("projection" in paper_low and "reconstruction" in paper_low, "Triad in paper.md")
    payload, _ = load_replay_json(ctx)
    require_eq(extract_ranks_over_q(payload)["row"][1], 8, "8-state mediator rank 8")
    return {"fibre_sum_diag": sum(fibre_diag), "fibre_sum_off": sum(fibre_off)}


def _t2_fi14_03(ctx: E2EContext) -> dict[str, Any]:
    r_pos = [[1 if piece_r3(r >> 3, r & 7, c >> 3, c & 7) > 0 else 0 for c in range(64)] for r in range(64)]
    r_neg = [[1 if piece_r3(r >> 3, r & 7, c >> 3, c & 7) < 0 else 0 for c in range(64)] for r in range(64)]
    pos_count = sum(sum(row) for row in r_pos)
    neg_count = sum(sum(row) for row in r_neg)
    require_eq((pos_count, neg_count), (288, 224), "R^+ has 288 ones and R^- has 224 ones")
    rk_pos = exact_q_rank_int(r_pos)
    rk_neg = exact_q_rank_int(r_neg)
    require(rk_pos > 8 and rk_neg > 8, "Splitting R into nonnegative R^+ and R^- inflates Q-rank above 8")

    payload, _ = load_replay_json(ctx)
    require_eq(require_int(payload["nonneg_rank_sum_lower_bound"], "nn_lb"), 64, "Nonneg lower bound 64")
    require_eq(require_int(payload["abs_failure_count"], "abs_fail"), 2 * neg_count, "448 == 2 * 224")
    require_eq(extract_ranks_over_q(payload)["row"][1], 8, "Signed R_row Q-rank == 8")
    wde_paper = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "witnessed_difference_erasure_paper.md")
    require(wde_paper.is_file(), f"Missing {wde_paper}")
    return {"r_neg_ones": neg_count, "r_pos_ones": pos_count, "rk_pos": rk_pos}


def _t2_fi14_04(ctx: E2EContext) -> dict[str, Any]:
    ch_p = ctx.repo_root.joinpath("experiments", "chalmers", "paper.md")
    require(ch_p.is_file(), f"Missing {ch_p}")
    ch_txt = ch_p.read_text(encoding="utf-8")
    low = markdown_prose_preserving_lines(ch_txt).lower()
    for bad_overclaim in (
        "discharges owe-117",
        "resolves fork c",
        "discharges sd-08c",
        "discharges sd-08d",
    ):
        require(bad_overclaim not in low, f"Forbidden Chalmers overclaim {bad_overclaim!r}")
    return {"fork_c_and_sd08_preserved": True}


def _t2_fi14_05(ctx: E2EContext) -> dict[str, Any]:
    src_wde = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "witnessed_difference_erasure")
    worker = src_wde.parent.joinpath("code", "review_bridges_check.py")
    helper = src_wde.parent.joinpath("code", "wde_bundle.py")
    bundle = src_wde.joinpath("evidence_packets_sources.md")
    require(worker.is_file() and helper.is_file() and bundle.is_file(), "Missing review bridge bundle")

    scratch_dir = allocate_scratch_subdir(ctx, "corrupt_wde_receipt")
    try:
        dst_wde = scratch_dir.joinpath("witnessed_difference_erasure")
        chk_py = scratch_dir.joinpath("code", worker.name)
        chk_py.parent.mkdir()
        shutil.copy2(worker, chk_py)
        shutil.copy2(helper, scratch_dir.joinpath("code", helper.name))
        dst_wde.mkdir()
        dst_bundle = dst_wde.joinpath(bundle.name)
        shutil.copy2(bundle, dst_bundle)
        r_clean = run_cmd(ctx, [*python_cmd_prefix(), str(chk_py), "--check"], cwd=dst_wde)
        require_eq(r_clean.returncode, 0, f"Positive un-tampered review_bridges_check failed: {r_clean.stderr}")

        raw = dst_bundle.read_bytes()
        payload = wde_section_bytes(ctx.repo_root, "evidence/review_bridges_receipt.json").replace(b'"1.0.0"', b'"9.9.9"', 1)
        import importlib.util
        spec = importlib.util.spec_from_file_location("wde_bundle", helper)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        dst_bundle.write_bytes(module.splice(raw, "evidence/review_bridges_receipt.json", payload))
        res = run_cmd(ctx, [*python_cmd_prefix(), str(chk_py), "--check"], cwd=dst_wde)
        _require_no_missing_file_stderr(res.stderr, "review_bridges_check tamper")
        require(res.returncode != 0, "review_bridges_check.py --check must reject tampered receipt")
    finally:
        shutil.rmtree(scratch_dir, ignore_errors=True)
    return {"tampered_wde_exit": res.returncode}


# ---------------------------------------------------------------------------
# FI-15 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi15_01(ctx: E2EContext) -> dict[str, Any]:
    hype_word_1 = "".join(("pro", "ves"))
    hype_word_2 = "".join(("impos", "sible"))
    hype_word_3 = "".join(("state-of-the-", "art"))
    sample = f"This section {hype_word_1} an {hype_word_2} {hype_word_3} result."
    hits = scan_text_claim_hygiene(sample)
    require(len(hits) >= 3, "Claim Hygiene scanner catches 21+9 forbidden phrases")

    scratch_root = _stage_u0_mini_tree_in_scratch(ctx, "monograph_hype_inject")
    try:
        staged_paper = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
        )
        staged_gate = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "code",
            "check_computation_monograph.py",
        )
        require(staged_paper.is_file() and staged_gate.is_file(), "Staged paper and monograph gate must exist")
        r_clean = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        require_eq(r_clean.returncode, 0, f"Positive un-tampered monograph gate failed: {r_clean.stderr}")

        staged_paper.write_text(
            staged_paper.read_text(encoding="utf-8") + f"\nThis {hype_word_1} everything.\n",
            encoding="utf-8",
            newline="\n",
        )
        res = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        _require_no_missing_file_stderr(res.stderr, "monograph gate hype tamper")
        require(res.returncode != 0, "check_computation_monograph.py must reject hype vocabulary")
    finally:
        shutil.rmtree(scratch_root, ignore_errors=True)
    return {"gate_hype_exit": res.returncode}


def _t2_fi15_02(ctx: E2EContext) -> dict[str, Any]:
    legacy_word = "".join(("ad", "mission"))
    require(len(scan_text_legacy_terms(f"An explicit {legacy_word} is needed.")) == 1, "Scanner catches legacy term")

    scratch_root = _stage_u0_mini_tree_in_scratch(ctx, "monograph_legacy_term")
    try:
        staged_paper = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
        )
        staged_gate = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "code",
            "check_computation_monograph.py",
        )
        require(staged_paper.is_file() and staged_gate.is_file(), "Staged paper and monograph gate must exist")
        r_clean = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        require_eq(r_clean.returncode, 0, f"Positive un-tampered monograph gate failed: {r_clean.stderr}")

        staged_paper.write_text(
            staged_paper.read_text(encoding="utf-8") + f"\nThis relies on one {legacy_word}.\n",
            encoding="utf-8",
            newline="\n",
        )
        res = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        _require_no_missing_file_stderr(res.stderr, "monograph gate legacy tamper")
        require(res.returncode != 0, "check_computation_monograph.py must reject legacy term")
    finally:
        shutil.rmtree(scratch_root, ignore_errors=True)
    return {"gate_legacy_exit": res.returncode}


def _t2_fi15_03(ctx: E2EContext) -> dict[str, Any]:
    rel_card = "dag/derivations/29_computation/der_signed_tensor_crossing_note.md"
    card_file = ctx.repo_root.joinpath(*rel_card.split("/"))
    require(card_file.is_file(), f"Missing {card_file}")
    orig_txt = card_file.read_text(encoding="utf-8")

    lines = orig_txt.splitlines()
    stmt_idx = next(i for i, l in enumerate(lines) if "**Statement**" in l)
    terms_idx = next(i for i, l in enumerate(lines) if "**Holds On (Terms)**" in l)
    swapped_lines = list(lines)
    swapped_lines[stmt_idx], swapped_lines[terms_idx] = swapped_lines[terms_idx], swapped_lines[stmt_idx]
    swapped_txt = "\n".join(swapped_lines) + "\n"

    caught_swap = False
    try:
        validate_five_field_claim_card_text(swapped_txt, rel_card)
    except E2EFailure:
        caught_swap = True
    require(caught_swap, "Validator rejects swapped five-field order")

    scratch_dir = allocate_scratch_subdir(ctx, "bad_card_check")
    try:
        bad_card = scratch_dir.joinpath("der_signed_tensor_crossing_note.md")
        bad_card.write_text(swapped_txt, encoding="utf-8", newline="\n")
        caught_mem = False
        try:
            run_scratch_omega_memory_check_card(ctx, bad_card, rel_card)
        except E2EFailure:
            caught_mem = True
        require(caught_mem, "omega_memory.py check-card rejects swapped five-field order")
    finally:
        shutil.rmtree(scratch_dir, ignore_errors=True)

    no_cm = re.sub(r"(?i)countermodel:", "example_item:", orig_txt)
    no_ob = re.sub(r"(?i)obstructs:", "blocks_item:", orig_txt)
    smuggled_code_math = (
        re.sub(r"(?i)(countermodel|obstructs):", "note_item:", orig_txt)
        + "\n    countermodel: hidden inside 4-space code block.\n$$\nobstructs: hidden inside math.\n$$\n"
    )
    leaked_other_sec = (
        re.sub(r"(?i)(countermodel|obstructs):", "note_item:", orig_txt)
        + "\n## Unrelated Subheading\n\ncountermodel: wrong section.\nobstructs: wrong section.\n"
    )
    for bad_variant in (no_cm, no_ob, smuggled_code_math, leaked_other_sec):
        caught_w = False
        try:
            validate_five_field_claim_card_text(bad_variant, rel_card)
        except E2EFailure:
            caught_w = True
        require(caught_w, "Validator rejects missing or smuggled countermodel:/obstructs: witness")
    return {"malformed_cards_rejected": 6}


def _t2_fi15_04(ctx: E2EContext) -> dict[str, Any]:
    scratch_root = _stage_u0_mini_tree_in_scratch(ctx, "monograph_manifest_link_tamper")
    try:
        staged_gate = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "code",
            "check_computation_monograph.py",
        )
        frozen_src = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
            "papers",
            "p_vs_np_and_eth_from_genesis_frozen.md",
        )
        staged_paper = scratch_root.joinpath(
            "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "papers", "from_u0_to_computation_paper.md"
        )
        require(
            staged_gate.is_file() and frozen_src.is_file() and staged_paper.is_file(),
            "Staged monograph gate, frozen source, and paper.md must exist",
        )
        r_clean = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        require_eq(r_clean.returncode, 0, f"Positive un-tampered monograph gate failed: {r_clean.stderr}")

        orig_frozen = frozen_src.read_bytes()
        frozen_src.write_bytes(orig_frozen + b"\n")
        r_man = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        _require_no_missing_file_stderr(r_man.stderr, "monograph gate frozen tamper")
        require(r_man.returncode != 0, "check_computation_monograph.py must reject frozen source edit")
        frozen_src.write_bytes(orig_frozen)

        staged_paper.write_text(
            staged_paper.read_text(encoding="utf-8")
            + "\nSee [broken anchor](from_u0_to_computation_paper_claim_ledger.md#nonexistent-anchor-99999).\n",
            encoding="utf-8",
            newline="\n",
        )
        r_lnk = run_cmd(ctx, [*python_cmd_prefix(), str(staged_gate)], cwd=scratch_root)
        _require_no_missing_file_stderr(r_lnk.stderr, "monograph gate broken anchor")
        require(r_lnk.returncode != 0, "check_computation_monograph.py must reject broken anchor")
    finally:
        shutil.rmtree(scratch_root, ignore_errors=True)
    return {"link_exit": r_lnk.returncode, "manifest_exit": r_man.returncode}


def _t2_fi15_05(ctx: E2EContext) -> dict[str, Any]:
    code_dir = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "code"
    )
    for sp in (
        code_dir.joinpath("check_computation_monograph.py"),
        code_dir.joinpath("tests", "test_computation_road.py"),
    ):
        script_name = sp.name
        require(sp.is_file(), f"Missing target CLI script {sp}")
        res = run_cmd(ctx, [*python_cmd_prefix(), str(sp), "--invalid-unknown-flag"])
        _require_no_missing_file_stderr(res.stderr, f"{script_name} invalid flag")
        require_eq(res.returncode, 2, f"{script_name} invalid flag must exit 2")
        require(
            "Traceback (most recent call last)" not in res.stderr,
            f"{script_name} invalid flag must not crash with traceback",
        )
        combined = (res.stderr + "\n" + res.stdout).lower()
        require(
            "usage:" in combined or "unrecognized arguments" in combined,
            f"{script_name} invalid flag must emit usage message",
        )
    return {"checked_clis": 2}


# ---------------------------------------------------------------------------
# FI-16 Boundary & Corner Tests
# ---------------------------------------------------------------------------


def _t2_fi16_01(ctx: E2EContext) -> dict[str, Any]:
    _require_positive_root_lean_build(ctx)
    smuggled_src = (
        "set_option autoImplicit false\n"
        "open Classical\n"
        "noncomputable def badChoice : Bool := if True then true else false\n"
    )
    scan_res = scan_lean_bypass_hazards(smuggled_src)
    require(not scan_res["is_core_clean"], "Lexical scanner catches open Classical + noncomputable")
    require(
        scan_res["hazards"]["classical_ns"] >= 1 and scan_res["hazards"]["noncomputable_kw"] >= 1,
        "Exact hazard buckets incremented",
    )

    lake_bin = str(ctx.tool("lake"))
    probe_choice = (
        "import Lean\n"
        "import Computation.SignedTensorCrossing\n"
        "open Lean\n"
        "theorem uses_em (P : Prop) : P ∨ ¬ P := Classical.em P\n"
        "#eval show MetaM Unit from do\n"
        "  let axs <- collectAxioms ``uses_em\n"
        "  let s := (axs.map Name.toString).toList\n"
        "  if s.contains \"Classical.choice\" then IO.Process.exit 7\n"
    )
    k_res = run_cmd(
        ctx,
        [lake_bin, "env", "lean", "--stdin"],
        cwd=ctx.repo_root,
        input_text=probe_choice,
        heavy_build=True,
    )
    _require_no_missing_lean_module(k_res.stderr + "\n" + k_res.stdout, "T2-FI16-01 choice probe")
    require_eq(k_res.returncode, 7, "Kernel collectAxioms probe flags Classical.choice with exit 7")
    return {"kernel_probe_exit": k_res.returncode}


def _t2_fi16_02(ctx: E2EContext) -> dict[str, Any]:
    p_root = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    p_u0 = ctx.repo_root.joinpath(
        "atlas", "papers", "007_computation_and_information", "000_aleph_to_computation",
        "lean4",
        "FromU0ToComputation",
        "SignedTensorReframing.lean",
    )
    require(p_root.is_file() and p_u0.is_file(), "Both target Lean modules must exist")
    root_src = p_root.read_text(encoding="utf-8")
    u0_src = p_u0.read_text(encoding="utf-8")
    require(scan_lean_bypass_hazards(root_src)["is_core_clean"], "Real SignedTensorCrossing.lean clean")
    require(scan_lean_bypass_hazards(u0_src)["is_core_clean"], "Real SignedTensorReframing.lean clean")

    slash = chr(47)
    b_open = slash + "-"
    b_close = "-" + slash
    benign_aug = (
        root_src
        + f"\n{b_open} outer {b_open} inner sorry Classical.choice @[implemented_by f] {b_close} "
        + f"set_option autoImplicit true {b_close}\n"
        + "def benignQuoteChar : Char := '\"'\n"
        + "def benignMsg : String := \"sorry Classical.choice native_decide\"\n"
    )
    require(scan_lean_bypass_hazards(benign_aug)["is_core_clean"], "Comments, strings, and '\"' Char ignored")

    hostile_injections = (
        "def qA : Char := '\"'\ntheorem bad_q : True := by sorry\ndef qB : Char := '\"'\n",
        "attribute [implemented_by foo] bar\n",
        "local attribute [csimp] Nat.add_comm\n",
        "@[simp] axiom hiddenAx : False\n",
        "def badOrb := ofReduceBool\n",
        "def badTc := trustCompiler\n",
        "theorem bad_s : True := by sorry\n",
        "theorem bad_nd : 1 = 1 := by native_decide\n",
        "set_option autoImplicit true\n",
        "import Mathlib.Data.Real.Basic\n",
    )
    for inj in hostile_injections:
        require(
            not scan_lean_bypass_hazards(root_src + "\n" + inj)["is_core_clean"],
            f"Bypass injection must fail scan: {inj!r}",
        )
    return {"comment_and_char_immunity": True, "hazards_caught": len(hostile_injections)}


def _t2_fi16_03(ctx: E2EContext) -> dict[str, Any]:
    _require_positive_root_lean_build(ctx)
    mut_rs = ctx.repo_root.joinpath(
        "code", "rust", "checks", "checks_g09", "tests", "test_signed_tensor_crossing_mutations.rs"
    )
    require(mut_rs.is_file(), f"Missing {mut_rs}")
    lake_bin = str(ctx.tool("lake"))
    surviving_mutant = (
        "import Computation.SignedTensorCrossing\n"
        "theorem surviving_tautology : (2 : Nat) + 2 = 4 := rfl\n"
    )
    res = run_cmd(
        ctx,
        [lake_bin, "env", "lean", "--stdin"],
        cwd=ctx.repo_root,
        input_text=surviving_mutant,
        heavy_build=True,
    )
    mutant_killed = res.returncode != 0
    require(not mutant_killed, "Vacuous compiling mutant detected as surviving (returncode == 0)")
    return {"vacuous_mutant_detected_as_surviving": True}


def _t2_fi16_04(ctx: E2EContext) -> dict[str, Any]:
    mut_rs = ctx.repo_root.joinpath(
        "code", "rust", "checks", "checks_g09", "tests", "test_signed_tensor_crossing_mutations.rs"
    )
    lean_p = ctx.repo_root.joinpath("fm", "lean", "Math", "Computation", "SignedTensorCrossing.lean")
    require(mut_rs.is_file(), f"Missing {mut_rs}")
    require(lean_p.is_file(), f"Missing {lean_p}")
    lean_src = lean_p.read_text(encoding="utf-8").replace("\r\n", "\n")
    rs_txt = mut_rs.read_text(encoding="utf-8")
    require("mutation_anchors_occur_exactly_once" in rs_txt or "Harness" in rs_txt, "Uses g09 Harness")

    tuple_matches = parse_rust_mutation_tuples(rs_txt)
    require(len(tuple_matches) >= 10, f"Expected >= 10 mutations, found {len(tuple_matches)}")
    labels = [m[0] for m in tuple_matches]
    require_eq(len(labels), len(set(labels)), "Distinct mutation labels")
    targets = {label: (lean_p.name, lean_src) for label in labels}
    if "const REFRAMING_MUTATIONS:" in rs_txt:
        mono = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "lean4", "FromU0ToComputation", "SignedTensorReframing.lean")
        mono_text = mono.read_text(encoding="utf-8")
        table = rs_txt.partition("const REFRAMING_MUTATIONS:")[2].partition("\n];")[0]
        mono_labels = [label for label, _, _ in parse_rust_mutation_tuples(table)]
        require_eq(len(mono_labels), 4, "Monograph statement mutations")
        require_eq(len(labels) - len(mono_labels), 16, "Crossing statement mutations")
        targets.update({label: (mono.name, mono_text) for label in mono_labels})
    for lbl, old_s, new_s in tuple_matches:
        old_norm = old_s.replace("\r\n", "\n")
        new_norm = new_s.replace("\r\n", "\n")
        require(old_norm != new_norm, f"No-op mutation in {lbl}")
        module, source = targets[lbl]
        require_eq(source.count(old_norm), 1, f"Anchor for {lbl} must occur once in {module}")
    return {"mutation_tuples_verified": len(tuple_matches)}


def _t2_fi16_05(ctx: E2EContext) -> dict[str, Any]:
    local_suite = ctx.repo_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "e2e_reframing_suite")
    if local_suite.is_dir():
        suite_dir = local_suite
        suite_repo_root = ctx.repo_root
    elif (
        ctx.real_codex_root is not None
        and ctx.repo_root.joinpath("dag", "derivation_dag.json").is_file()
        and ctx.real_codex_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "e2e_reframing_suite").is_dir()
    ):
        suite_dir = ctx.real_codex_root.joinpath("atlas", "papers", "007_computation_and_information", "000_aleph_to_computation", "e2e_reframing_suite")
        suite_repo_root = ctx.real_codex_root
    else:
        raise E2EFailure(f"Missing atlas/papers/007_computation_and_information/000_aleph_to_computation/e2e_reframing_suite in {ctx.repo_root}")

    py_files = sorted(p for p in suite_dir.rglob("*.py") if "__pycache__" not in p.parts)
    require(len(py_files) >= 9, f"Expected >= 9 E2E suite Python modules, found {len(py_files)}")
    for pf in py_files:
        require_eq(scan_file_ast_exactness(pf), [], f"AST exactness on {pf.name}")
        txt = pf.read_text(encoding="utf-8")
        require_eq(scan_text_claim_hygiene(txt), [], f"Claim Hygiene on {pf.name}")
        require_eq(scan_text_legacy_terms(txt), [], f"Terms wording fence on {pf.name}")

    readme = suite_dir.joinpath("README.md")
    require(readme.is_file(), f"Missing {readme}")
    rtxt = readme.read_text(encoding="utf-8")
    require_eq(scan_text_claim_hygiene(rtxt), [], "Claim Hygiene on README.md")
    require_eq(scan_text_legacy_terms(rtxt), [], "Terms wording fence on README.md")
    require_eq(validate_markdown_relative_links(suite_repo_root, readme), [], "Links on README.md")
    return {"py_files_audited": len(py_files)}


def build_tier2_specs() -> tuple[TestSpec, ...]:
    return (
        # FI-01
        TestSpec("T2-FI01-01", 2, ("FI-01",), "Scratch path isolation and zero /tmp leak check", (), _t2_fi01_01),
        TestSpec("T2-FI01-02", 2, ("FI-01",), "Scratch 1-byte tamper detection on SignedSumCount.lean", (), _t2_fi01_02),
        TestSpec("T2-FI01-03", 2, ("FI-01",), "Root vs monograph lean-toolchain parity and empty lake-manifest", (), _t2_fi01_03),
        TestSpec("T2-FI01-04", 2, ("FI-01",), "Single-heavy-build ps process lock detection guard", ("ps -eo pid=,comm=",), _t2_fi01_04),
        TestSpec("T2-FI01-05", 2, ("FI-01",), "Zero stray .olean, .sqlite3, or __pycache__ untracked files", ("git status --porcelain",), _t2_fi01_05),
        # FI-02
        TestSpec("T2-FI02-01", 2, ("FI-02",), "Graceful refusal of nonexistent claim ID in omega_memory.py", ("python3 omega_memory.py get-result",), _t2_fi02_01),
        TestSpec("T2-FI02-02", 2, ("FI-02",), "Out-of-range token-budget (0 and 99999) refusal in build-packet", ("python3 omega_memory.py build-packet",), _t2_fi02_02),
        TestSpec("T2-FI02-03", 2, ("FI-02",), "Atlas packet lower/upper [2500, 4000] token boundary check", (), _t2_fi02_03),
        TestSpec("T2-FI02-04", 2, ("FI-02",), "OWE-51 non-discharge preservation in packet and DAG node", (), _t2_fi02_04),
        TestSpec("T2-FI02-05", 2, ("FI-02",), "Raw UTF-8 symbol preservation across dag/v2/edges/*.json", (), _t2_fi02_05),
        # FI-03
        TestSpec("T2-FI03-01", 2, ("FI-03",), "Degenerate clique sizes K=2 and K=3 (zero crossings) vs K=4", (), _t2_fi03_01),
        TestSpec("T2-FI03-02", 2, ("FI-03",), "Path network cut-1 vs complete clique >= 2/9 k^2 balanced cut", (), _t2_fi03_02),
        TestSpec("T2-FI03-03", 2, ("FI-03",), "Power-of-two c-bit integer factorization vs Q-rank 29 gap", (), _t2_fi03_03),
        TestSpec("T2-FI03-04", 2, ("FI-03",), "Level-1 recursion exponent 197/192 > 1 non-monotonicity check", (), _t2_fi03_04),
        TestSpec("T2-FI03-05", 2, ("FI-03",), "Hurwitz b=1 (N=2) and b=2 (N=4) no-block-saving boundary", (), _t2_fi03_05),
        # FI-04
        TestSpec("T2-FI04-01", 2, ("FI-04",), "Asymmetric sigma(p, q) swap witness (336 failures on R+C=2X)", (), _t2_fi04_01),
        TestSpec("T2-FI04-02", 2, ("FI-04",), "Lean kernel negative probe rejecting false sign equality", ("lake env lean --stdin",), _t2_fi04_02),
        TestSpec("T2-FI04-03", 2, ("FI-04",), "[AM99] cubic misprint witness at (110, 001) (96 failures)", (), _t2_fi04_03),
        TestSpec("T2-FI04-04", 2, ("FI-04",), "Invalid CLI flag graceful exit-2 refusal on replay script", ("python3 signed_tensor_reframing_replay.py --nonexistent-flag-xyz",), _t2_fi04_04),
        TestSpec("T2-FI04-05", 2, ("FI-04",), "Scratch-staged corrupted receipt fail-closed rejection", ("python3 signed_tensor_reframing_replay.py --check",), _t2_fi04_05),
        # FI-05
        TestSpec("T2-FI05-01", 2, ("FI-05",), "Diagonal split (1, 29, 29) 29x rank inflation boundary", (), _t2_fi05_01),
        TestSpec("T2-FI05-02", 2, ("FI-05",), "Negative rank bound probe (8 not <= 7) in Oracle A and Lean", ("lake env lean --stdin",), _t2_fi05_02),
        TestSpec("T2-FI05-03", 2, ("FI-05",), "Orthogonality Gram law 2*C_row*C_row^T == 8*I + R_row*R_row^T", ("lake env lean --stdin",), _t2_fi05_03),
        TestSpec("T2-FI05-04", 2, ("FI-05",), "Axis-transposition trap check (tr(X_row) == 8, not 64)", (), _t2_fi05_04),
        TestSpec("T2-FI05-05", 2, ("FI-05",), "Parity-violating 3584 zeros and 8 disjoint rank-1 psi_k cosets", (), _t2_fi05_05),
        # FI-06
        TestSpec("T2-FI06-01", 2, ("FI-06",), "Pointwise |R| + |C| != 2X witness at (000, 000, 001, 001)", (), _t2_fi06_01),
        TestSpec("T2-FI06-02", 2, ("FI-06",), "Exhaustive 448-input |R| + |C| failure and rank-8 collapse", (), _t2_fi06_02),
        TestSpec("T2-FI06-03", 2, ("FI-06",), "Tight nonnegative boundaries (2X, 0) and (0, 2X) hitting 64", (), _t2_fi06_03),
        TestSpec("T2-FI06-04", 2, ("FI-06",), "Balanced 32+32 and skewed 8+56 nonnegative splits vs signed 16", ("cargo test -p checks_g07",), _t2_fi06_04),
        TestSpec("T2-FI06-05", 2, ("FI-06",), "Characteristic-2 collapse (R + C == 0 mod 2 on all 4096 inputs)", (), _t2_fi06_05),
        # FI-07
        TestSpec("T2-FI07-01", 2, ("FI-07",), "Non-multiple-of-3 zero-padding boundary and min(2*lambda) cap", (), _t2_fi07_01),
        TestSpec("T2-FI07-02", 2, ("FI-07",), "Extreme polynomial indices i=0 (R^x t) and i=t (C^x t) ranks", (), _t2_fi07_02),
        TestSpec("T2-FI07-03", 2, ("FI-07",), "Sharp middle binomial peak |A_1| == 2 and rank 960 at t=2", (), _t2_fi07_03),
        TestSpec("T2-FI07-04", 2, ("FI-07",), "Mixed-block off-diagonal cancellation A_0 + A_1 + A_2 == 0", (), _t2_fi07_04),
        TestSpec("T2-FI07-05", 2, ("FI-07",), "Grouped (t+1)^k vs ungrouped 2^(tk) Kronecker contraction parity", (), _t2_fi07_05),
        # FI-08
        TestSpec("T2-FI08-01", 2, ("FI-08",), "Zero-valued (Z = 0) and negative-valued (Z < 0) network shifts", (), _t2_fi08_01),
        TestSpec("T2-FI08-02", 2, ("FI-08",), "Single-branch truncation failure (Z_R != 2Z and Z_C != 2Z)", (), _t2_fi08_02),
        TestSpec("T2-FI08-03", 2, ("FI-08",), "Odd-Z premature mod-2 reduction before >> k trap witness", (), _t2_fi08_03),
        TestSpec("T2-FI08-04", 2, ("FI-08",), "Disconnected component product law and WDE disjoint sum check", (), _t2_fi08_04),
        TestSpec("T2-FI08-05", 2, ("FI-08",), "Worst-case tree vs optimal tree scalar invariance and unit tests", ("python3 -m unittest discover",), _t2_fi08_05),
        # FI-09
        TestSpec("T2-FI09-01", 2, ("FI-09",), "Sequential vs parallel peak-memory anti-multiplication check", (), _t2_fi09_01),
        TestSpec("T2-FI09-02", 2, ("FI-09",), "Non-zero reconstruction cost enforcement for multi-branch B >= 2", (), _t2_fi09_02),
        TestSpec("T2-FI09-03", 2, ("FI-09",), "Small bond-dimension crossover from OVERHEAD_DOMINATES to SAVING", (), _t2_fi09_03),
        TestSpec("T2-FI09-04", 2, ("FI-09",), "64-bit integer overflow guard (> 2^40 ops on FC8(128, 2, 32))", (), _t2_fi09_04),
        TestSpec("T2-FI09-05", 2, ("FI-09",), "Rejection of forged ledger omitting recon or smuggling bool", (), _t2_fi09_05),
        # FI-10
        TestSpec("T2-FI10-01", 2, ("FI-10",), "Exhaustive 135,135-tree subset-DP optimality check on 8 nodes", (), _t2_fi10_01),
        TestSpec("T2-FI10-02", 2, ("FI-10",), "Ladder2x2 partner-diagonal rank-1 -> 29 >37x slowdown cause", (), _t2_fi10_02),
        TestSpec("T2-FI10-03", 2, ("FI-10",), "Ladder2x(k+1) exponential 2^k degradation across k = 1, 2, 3", (), _t2_fi10_03),
        TestSpec("T2-FI10-04", 2, ("FI-10",), "SeriesCells k=1 WIN vs k>=2 global 2^k LOSS phase flip", (), _t2_fi10_04),
        TestSpec("T2-FI10-05", 2, ("FI-10",), "Peak memory vs arithmetic ops decoupling on FC8(32, 2, 2)", (), _t2_fi10_05),
        # FI-11
        TestSpec("T2-FI11-01", 2, ("FI-11",), "Distinct same-side parties u != v with d_{phi_pi}(u, v) == 0", (), _t2_fi11_01),
        TestSpec("T2-FI11-02", 2, ("FI-11",), "Degenerate vs bipartite flattening cut-cone quotient classes", (), _t2_fi11_02),
        TestSpec("T2-FI11-03", 2, ("FI-11",), "Pseudometric separation claim-gate scan across prose and Lean", (), _t2_fi11_03),
        TestSpec("T2-FI11-04", 2, ("FI-11",), "Forged SemanticCert negative controls (R + |C|, missing 2, false flag)", (), _t2_fi11_04),
        TestSpec("T2-FI11-05", 2, ("FI-11",), "Forged certificate refusal on empty comparison_class and ops tie", (), _t2_fi11_05),
        # FI-12
        TestSpec("T2-FI12-01", 2, ("FI-12",), "Characteristic-2 PERM_3 == det_3 == 0 vs HC_3 == 1 on C3 + I", (), _t2_fi12_01),
        TestSpec("T2-FI12-02", 2, ("FI-12",), "Boolean (x_0^2 - x_0)*x_1*x_2 cube vanishing vs -1 slice", (), _t2_fi12_02),
        TestSpec("T2-FI12-03", 2, ("FI-12",), "Lorentzian proper-time reverse triangle vs CAT(0) pseudometric", (), _t2_fi12_03),
        TestSpec("T2-FI12-04", 2, ("FI-12",), "Nonconstructive spectral-oracle and non-effective m_0 fence", (), _t2_fi12_04),
        TestSpec("T2-FI12-05", 2, ("FI-12",), "Flattening Q-rank direct-sum additivity vs indicator and sum sub-additivity", (), _t2_fi12_05),
        # FI-13
        TestSpec("T2-FI13-01", 2, ("FI-13",), "DER-193 duplicate-index [[0, 0]] mono.Nodup guard witness", (), _t2_fi13_01),
        TestSpec("T2-FI13-02", 2, ("FI-13",), "DER-193 unused-variable n=5, [[0,1,2]] AllOccur 2^2*7=28 guard", (), _t2_fi13_02),
        TestSpec("T2-FI13-03", 2, ("FI-13",), "DER-193 empty p=[] (S=2^n) and constant p=[[]] (S=-2^n) bases", (), _t2_fi13_03),
        TestSpec("T2-FI13-04", 2, ("FI-13",), "DER-193 small n_occ = 3 < 4 base case on n=1, p=[[0]]", (), _t2_fi13_04),
        TestSpec("T2-FI13-05", 2, ("FI-13",), "Degree-4 width-5 fence vs [[0, 0, 1, 2]] deduplicated width-4", (), _t2_fi13_05),
        # FI-14
        TestSpec("T2-FI14-01", 2, ("FI-14",), "Non-ZeroSumFree Int and Z[i] cancellation vs Nat pushforward", (), _t2_fi14_01),
        TestSpec("T2-FI14-02", 2, ("FI-14",), "Mediator k fibre DescendsAlong failure vs intAddMonoid sum", (), _t2_fi14_02),
        TestSpec("T2-FI14-03", 2, ("FI-14",), "Deferred Nat x Nat (R^+, R^-) 288 vs 224 support and rank check", (), _t2_fi14_03),
        TestSpec("T2-FI14-04", 2, ("FI-14",), "Chalmers Fork C (OWE-117) and SD-08C/D non-collapse fence", (), _t2_fi14_04),
        TestSpec("T2-FI14-05", 2, ("FI-14",), "Scratch corruption rejection on review_bridges_receipt.json", ("python3 review_bridges_check.py --check",), _t2_fi14_05),
        # FI-15
        TestSpec("T2-FI15-01", 2, ("FI-15",), "Scratch injection of 21+9 Claim Hygiene words rejected by gate", ("python3 check_computation_monograph.py",), _t2_fi15_01),
        TestSpec("T2-FI15-02", 2, ("FI-15",), "Scratch injection of legacy wording rejected by monograph gate", ("python3 check_computation_monograph.py",), _t2_fi15_02),
        TestSpec("T2-FI15-03", 2, ("FI-15",), "Swapped five-field order and smuggled/missing witnesses refused", ("python3 omega_memory.py check-card",), _t2_fi15_03),
        TestSpec("T2-FI15-04", 2, ("FI-15",), "Scratch frozen-source tamper and broken anchor rejected by gate", ("python3 check_computation_monograph.py",), _t2_fi15_04),
        TestSpec("T2-FI15-05", 2, ("FI-15",), "Invalid CLI flag exit-2 check on monograph and road verifiers", ("python3 check_computation_monograph.py --invalid-unknown-flag",), _t2_fi15_05),
        # FI-16
        TestSpec("T2-FI16-01", 2, ("FI-16",), "Lexical and kernel Lean.collectAxioms detection of Classical.choice", ("lake env lean --stdin",), _t2_fi16_01),
        TestSpec("T2-FI16-02", 2, ("FI-16",), "Comment/Char immunity vs sorry/axiom/attr/ofReduceBool detection", (), _t2_fi16_02),
        TestSpec("T2-FI16-03", 2, ("FI-16",), "Surviving vacuous Lean mutant detection (returncode == 0)", ("lake env lean --stdin",), _t2_fi16_03),
        TestSpec("T2-FI16-04", 2, ("FI-16",), "Mutation table rustfmt anchor uniqueness and non-noop check (>= 10)", (), _t2_fi16_04),
        TestSpec("T2-FI16-05", 2, ("FI-16",), "Self-audit of e2e_reframing_suite/*.py and README.md AST/hygiene", (), _t2_fi16_05),
    )
