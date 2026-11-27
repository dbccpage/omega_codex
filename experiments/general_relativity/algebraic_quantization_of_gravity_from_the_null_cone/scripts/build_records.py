"""Generate records/typed_claim_reviews.json and records/claim_dag.json with exact file hashes."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import sys
import uuid

HERE = pathlib.Path(__file__).resolve().parent.parent
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from apps.codex_papers.domain.models.paper_typing import (
    ArtifactFormat,
    ClaimReview,
    FailureReason,
    PaperArtifact,
    ReviewEvidence,
    ReviewStatus,
    TypedClaim,
    review_summary,
)

REL_DIR = "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone"
NS = uuid.UUID("7f3b8c90-9f5c-4c36-8a2b-1c82b6f4e901")


def sha(rel: str) -> str:
    return hashlib.sha256((HERE / rel).read_bytes()).hexdigest()


def _load_checks_module():
    checks_path = HERE / "8_checks.py"
    spec = importlib.util.spec_from_file_location("null_cone_8_checks", str(checks_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {checks_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["null_cone_8_checks"] = mod
    spec.loader.exec_module(mod)
    return mod


def build_live_typed_claims(dag: dict) -> list[TypedClaim]:
    kind_map = {
        "number": "empirical",
        "derived": "theorem",
        "reading": "contract",
        "lean": "theorem",
    }
    out: list[TypedClaim] = []
    for c in dag["claims"]:
        cid = uuid.uuid5(NS, f"claim:{c['id']}")
        out.append(
            TypedClaim(
                claim_id=cid,
                statement=c["says"],
                kind=kind_map.get(c["kind"], "contract"),
                domain="quantum_gravity_null_cone",
                assumptions=(c["rests_on"],),
                depends_on=(),
                critical=c["id"] in ("C7", "C8", "C9", "C11", "C12", "C13"),
            )
        )
    return out


def main() -> None:
    dag = json.loads((HERE / "2_dag.json").read_text(encoding="utf-8"))
    checks_mod = _load_checks_module()
    paper_id = uuid.uuid5(NS, "paper:chandrasekaran_2026")
    edition_id = uuid.uuid5(NS, "edition:chandrasekaran_2026_v1")
    pdf_sha = sha("3_paper.pdf")
    checks_sha = sha("8_checks.py")
    lean_sha = sha("8_proofs.lean")
    diss_sha = sha("5_dissection.md")
    ref_sha = sha("records/reference_ledger.yaml")

    artifact = PaperArtifact(
        paper_id=paper_id,
        edition_id=edition_id,
        format=ArtifactFormat.PDF,
        sha256=pdf_sha,
        media_type="application/pdf",
        source_artifact_sha256=pdf_sha,
    )

    import subprocess

    typed_claims = build_live_typed_claims(dag)
    deferred_post_write = {"pydantic_typing_and_staleness", "lean_kernel_and_rust_dag"}
    claim_reviews: list[ClaimReview] = []
    for c, tc in zip(dag["claims"], typed_claims):
        chk_name = c["check"]
        chk_fn = checks_mod.CHECKS.get(chk_name)
        if chk_fn is None:
            raise RuntimeError(f"Cannot build SUPPORTED review for {c['id']}: missing check function `{chk_name}`")
        if chk_name in deferred_post_write:
            expl = f"Verified in post-write replay pass via 8_checks.py::{chk_name} ({c['role']} / {c['basis']})."
        else:
            rows = chk_fn()
            failing = [msg for ok, msg in rows if not ok]
            if failing:
                raise RuntimeError(f"Check `{chk_name}` failed for {c['id']}: {failing}")
            expl = f"Replayed {len(rows)}/{len(rows)} passing checks via 8_checks.py::{chk_name} ({c['role']} / {c['basis']})."
        ev = ReviewEvidence(
            locator=f"{REL_DIR}/8_checks.py#{chk_name}",
            sha256=checks_sha,
            method="lean_kernel" if c["kind"] == "lean" else "finite_test",
            scope=c["rests_on"],
        )
        cr = ClaimReview(
            claim_id=tc.claim_id,
            claim_content_sha256=tc.content_sha256,
            reviewer="null_cone_ripper_replay",
            status=ReviewStatus.SUPPORTED,
            evidence=(ev,),
            reasons=(),
            explanation=expl,
        )
        claim_reviews.append(cr)

    summary = review_summary(tuple(typed_claims), tuple(claim_reviews))
    typed_payload = {
        "paper_artifact": json.loads(artifact.model_dump_json()),
        "claims": [json.loads(tc.model_dump_json()) for tc in typed_claims],
        "reviews": [json.loads(cr.model_dump_json()) for cr in claim_reviews],
        "summary": summary,
    }
    (HERE / "records" / "typed_claim_reviews.json").write_bytes(
        (json.dumps(typed_payload, indent=2) + "\n").encode("utf-8")
    )

    # Build strict DagRecord list for code/rust/src/wdp_engine/src/examples/validate_claim_dag.rs
    py_owner = {"path": f"{REL_DIR}/8_checks.py", "sha256": checks_sha, "anchor": "main_replay"}
    lean_oracle = {"path": f"{REL_DIR}/8_proofs.lean", "sha256": lean_sha, "anchor": "NullConeAudit"}
    pdf_art = {"path": f"{REL_DIR}/3_paper.pdf", "sha256": pdf_sha, "anchor": "pp.1-83"}
    diss_art = {"path": f"{REL_DIR}/5_dissection.md", "sha256": diss_sha, "anchor": "sections_1_to_6"}
    ref_art = {"path": f"{REL_DIR}/records/reference_ledger.yaml", "sha256": ref_sha, "anchor": "refs_1_to_84"}

    records = [
        {
            "type": "node",
            "id": "paper_source",
            "title": "Chandrasekaran 2026 null-cone paper (3_paper.pdf)",
            "kind": "paper",
            "artifact": pdf_art,
            "scope": "Pinned 83-page source PDF (arXiv:2611.34924v1).",
        },
        {
            "type": "node",
            "id": "paper_dissection",
            "title": "Six-section back-to-front reader dissection (5_dissection.md)",
            "kind": "paper",
            "artifact": diss_art,
            "scope": "Reader-facing dissection bound to 3_paper.md and 8_checks.py.",
        },
        {
            "type": "node",
            "id": "ref_ledger_node",
            "title": "Bidirectional 84-reference ledger",
            "kind": "paper",
            "artifact": ref_art,
            "scope": "Pointer resolution only; primary-source support separate.",
        },
        {
            "type": "node",
            "id": "py_checker_owner",
            "title": "Deterministic SymPy/NumPy/SciPy replay suite (8_checks.py)",
            "kind": "python",
            "artifact": py_owner,
            "scope": "Executable symbolic, numerical, and quote-fidelity replay.",
        },
        {
            "type": "node",
            "id": "obl_uv_clock_domain",
            "title": "Close uniform (L, K) cutoff removal, occupation budget, and fn. 18 bound in (4.22)/(5.16)",
            "kind": "obligation",
            "artifact": None,
            "scope": "Requires mode-normalization lemma, confining/occupation budget, and uniform bound beyond fn. 18 heuristic.",
        },
        {
            "type": "node",
            "id": "obl_angular_focusing_projector",
            "title": "Reconcile transverse Q[h] (D.40) with P_D (5.2) via joint subspace and spectral Markov bound",
            "kind": "obligation",
            "artifact": None,
            "scope": "Addresses [P_clock, P_Q] != 0 and spectral Markov rank bound on orthogonal high-l states.",
        },
        {
            "type": "node",
            "id": "obl_ads_disjoint_and_wormhole",
            "title": "Independent AdS trace-class proof and Schur Gram completeness S = 0",
            "kind": "obligation",
            "artifact": None,
            "scope": "Removes disjoint-union circularity (5.44) and single-boundary ansatz (5.71) with Schur residual S.",
        },
        {
            "type": "node",
            "id": "obl_hadamard_counterterms",
            "title": "Full tensor prescription, ambiguity control, Ward/Bianchi, and smearing kernel in (6.13)-(6.15)",
            "kind": "obligation",
            "artifact": None,
            "scope": "Extends App. D.2 p. 71 local subtraction to full tensor (6.13) and checks S(ker E^(1)) <= ker E^(1).",
        },
        {
            "type": "edge",
            "id": "edge_source_to_dissection",
            "from": "paper_source",
            "to": "paper_dissection",
            "kind": "source_relationship",
            "owner": None,
            "input_contract": "Pinned 83-page PDF",
            "output_contract": "6-section reader dissection",
            "oracle": None,
            "negative_control": "Quote/label mismatch caught by 8_checks.py",
            "premises": None,
            "scope": "Reading edition and quote-fidelity extraction.",
            "added_since_baseline": False,
        },
        {
            "type": "edge",
            "id": "edge_source_to_refs",
            "from": "paper_source",
            "to": "ref_ledger_node",
            "kind": "source_relationship",
            "owner": None,
            "input_contract": "Bibliography pp.80-83 and in-text citations",
            "output_contract": "Bidirectional 84-entry ledger",
            "oracle": None,
            "negative_control": "Unreferenced bibliography entry check",
            "premises": None,
            "scope": "Pointer matching only.",
            "added_since_baseline": False,
        },
        {
            "type": "edge",
            "id": "edge_dissection_to_checker",
            "from": "paper_dissection",
            "to": "py_checker_owner",
            "kind": "implemented_finite_route",
            "owner": py_owner,
            "input_contract": "18 claims + 5_dissection.md + 6_review_for_the_authors.md",
            "output_contract": "ALL PASS exit 0 and Lean 4 standard-axiom check",
            "oracle": lean_oracle,
            "negative_control": "8_checks.py --selftest catches quote drop, banned term, >500 char, 5%-tightened bound, STALE claim mutation, and indefinite Gram matrix",
            "premises": {
                "question": "Do the algebraic identities, numerical integrals, finite-carrier obstructions, and citation pointers hold as stated?",
                "scalar": "Exact rationals (SymPy/Lean 4 Nat/Int) and IEEE-754 quadrature to 1e-10",
                "quotient": "Modulo pure-state extension and fixed-resolution cutoff L",
                "positivity": "Cauchy-Schwarz and positive DeWitt metric (4.21c) verified",
                "composition": "Checked claims compose into 6 goals in 2_dag.json",
                "availability": "8_checks.py, 7_paper_rewritten_checks.py, and 8_proofs.lean run locally offline"
            },
            "scope": "Finite/symbolic verification of local calculations and bounded countermodels.",
            "added_since_baseline": False,
        },
        {
            "type": "edge",
            "id": "edge_obl_uv_clock",
            "from": "paper_dissection",
            "to": "obl_uv_clock_domain",
            "kind": "open_obligation",
            "owner": None,
            "input_contract": "Un-normal-ordered (4.22) and fn. 18 heuristic (5.16)",
            "output_contract": "Uniform (L, K) cutoff-removal bound and occupation budget on full Fock space",
            "oracle": lean_oracle,
            "negative_control": "zero_point_angular_sum_diverges and infinite_mean_finite_cutoff_mass in 8_proofs.lean",
            "premises": None,
            "scope": "Open operator-domain and uniform cutoff-removal gap in Sections 4.3 & 5.1.",
            "added_since_baseline": False,
        },
        {
            "type": "edge",
            "id": "edge_obl_angular_focus",
            "from": "paper_dissection",
            "to": "obl_angular_focusing_projector",
            "kind": "open_obligation",
            "owner": None,
            "input_contract": "Clock projector P_D (5.2) without transverse Theta_(n)",
            "output_contract": "Joint subspace or combined constraint incorporating Q[h] <= Q_* from (D.40)",
            "oracle": lean_oracle,
            "negative_control": "second_arg_invariant_pred_unbounded_and_penalty_bound, two_cutoff_mode_cost_bounds, and spectral_markov_rank_bound in 8_proofs.lean",
            "premises": None,
            "scope": "Open transverse-focusing and noncommuting projector gap between (5.2) and Appendix D.3.",
            "added_since_baseline": False,
        },
        {
            "type": "edge",
            "id": "edge_obl_ads_wormhole",
            "from": "paper_dissection",
            "to": "obl_ads_disjoint_and_wormhole",
            "kind": "open_obligation",
            "owner": None,
            "input_contract": "Disjoint net (5.44) and single-boundary trace ansatz (5.71)",
            "output_contract": "Direct AdS trace-class proof and vanishing Schur Gram residual S = 0",
            "oracle": lean_oracle,
            "negative_control": "nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below, disjoint_product_l1_sum_factorizes, gram_orthogonal_residual_iff_in_span, and gram_example_schur_witness",
            "premises": None,
            "scope": "Open global-spectrum and Schur completeness gaps in Sections 5.2 & 5.4.",
            "added_since_baseline": False,
        },
        {
            "type": "edge",
            "id": "edge_obl_hadamard",
            "from": "paper_dissection",
            "to": "obl_hadamard_counterterms",
            "kind": "open_obligation",
            "owner": None,
            "input_contract": "App. D.2 p. 71 local subtraction for (6.14) and conservation (6.15)",
            "output_contract": "Full tensor prescription, ambiguity control, Ward/Bianchi, and S(ker E^(1)) <= ker E^(1)",
            "oracle": None,
            "negative_control": "non-kernel-preserving spacetime smearing vs on-shell mode filter in 8_checks.py",
            "premises": None,
            "scope": "Open full-tensor renormalization and smearing kernel gap in Section 6.2.",
            "added_since_baseline": False,
        },
    ]
    claim_dag_path = HERE / "records" / "claim_dag.json"
    claim_dag_path.write_bytes((json.dumps(records, indent=2) + "\n").encode("utf-8"))

    # Refresh Rust claim_dag validation receipt against the newly written claim_dag.json
    cargo_toml = REPO_ROOT / "code" / "rust" / "Cargo.toml"
    receipt_path = HERE / "records" / "claim_dag_validation_receipt.json"
    dag_proc = subprocess.run(
        [
            "cargo", "run", "--offline", "--manifest-path", str(cargo_toml),
            "-p", "engine_wdp", "--example", "validate_claim_dag", "--", str(claim_dag_path),
        ],
        capture_output=True, text=True, check=False,
    )
    if dag_proc.returncode != 0:
        raise RuntimeError(f"Rust validate_claim_dag failed:\n{dag_proc.stdout}\n{dag_proc.stderr}")
    receipt_path.write_bytes((dag_proc.stdout.rstrip() + "\n").encode("utf-8"))

    # Post-write replay pass for C17 (live 2_dag.json staleness) and C18 (Lean + Rust DAG receipt)
    for post_chk in ("pydantic_typing_and_staleness", "lean_kernel_and_rust_dag"):
        post_rows = checks_mod.CHECKS[post_chk]()
        post_failing = [msg for ok, msg in post_rows if not ok]
        if post_failing:
            raise RuntimeError(f"Post-write check `{post_chk}` failed: {post_failing}")

    print(f"Wrote typed_claim_reviews.json ({len(typed_claims)} claims), claim_dag.json ({len(records)} records), and claim_dag_validation_receipt.json")


if __name__ == "__main__":
    main()
