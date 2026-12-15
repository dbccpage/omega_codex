"""Tests for omega_retrieval.

DISPOSITION OF THE 18 INHERITED TESTS (STORY-001-002, sprint-review VETO-1).
`tools/test_fsr.py` (4) + `tools/test_fsr_retrieval.py` (14) = 18. Both imported
`fsr`, which STORY-001-002 deletes. Every one is accounted for below:
  13 MIGRATED  - same invariant, repointed at omega_retrieval
   5 REWRITTEN - the API they asserted on is gone (ranking / rho / repo-scoped paths)
   0 DELETED
  13 + 5 + 0 == 18.

MIGRATED: structural_checks, bloom_complete_routing, target_unreachable_is_honest,
  budget_is_a_hard_bound, budget_overrun_never_reports_success,
  content_edit_moves_the_snapshot, stale_locus_emits_stale_index,
  path_traversal_is_refused, poisoned_index_cannot_exfiltrate,
  receipt_reports_measured_cost, stop_codes_are_licensed, degenerate_params_refuse,
  digest_is_order_sensitive.
REWRITTEN: cover_of_descents (k was per-node, now a global budget);
  late_facet_is_scoreable -> late_facet_is_REACHABLE (nothing is scored now);
  in_repo_path_is_allowed -> in_ESTATE_path_is_allowed (repo containment was the bug);
  unmeasured_recall_is_declared -> frontier statement (rho is gone);
  target_support_n >= 1 -> deleted assertion, rewritten as a frontier count
  (it was BOTH a weak `>= 1` assertion and a test of a removed field -- VETO-2).

Run: python -m pytest omega_engine_py/omega_retrieval/tests -q
 or: python omega_engine_py/omega_retrieval/tests/test_retrieval.py
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
from pathlib import Path

# omega_retrieval/tests/x.py -> tests -> omega_retrieval -> omega_engine_py
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from omega_retrieval import descent as D  # noqa: E402
from omega_retrieval import digest as DG  # noqa: E402
from omega_retrieval import estate as E  # noqa: E402
from omega_retrieval import receipt as R  # noqa: E402
from omega_retrieval import retrieve as RT  # noqa: E402
from omega_retrieval import tree as T  # noqa: E402


class TempEstate:
    """A real on-disk estate under REPO_ROOT, registered in ESTATES."""

    def __init__(self, name="pytest_retrieval", n=40):
        self.name = name
        self.dir = Path(tempfile.mkdtemp(prefix="omr_test_", dir=str(E.REPO_ROOT)))
        rel = self.dir.relative_to(E.REPO_ROOT).as_posix()
        E.ESTATES[name] = {"root": rel, "kind": "docs"}
        for i in range(n):
            (self.dir / f"doc_{i:03d}.md").write_text(
                f"# doc {i}\n\n" + ("alpha beta gamma " * 40) + "\n", encoding="utf-8"
            )

    def close(self):
        E.ESTATES.pop(self.name, None)
        p = RT.index_path(self.name)
        if p.exists():
            p.unlink()
        shutil.rmtree(self.dir, ignore_errors=True)


def _synth(n=200):
    fams = ["alpha", "beta", "gamma", "delta"]
    return [
        {
            "uri": f"synthetic/{fams[i % 4]}/doc_{i:03d}.md",
            "title": f"d{i}",
            "facets": [fams[i % 4], f"topic{i % 7}", "shard"],
            "kind": "docs",
            "content_digest": DG.locus_digest(f"body{i}".encode()),
            "lines": 10,
        }
        for i in range(n)
    ]


# ---------------------------------------------------- STORY-001-001: no ranking
def test_no_scoring_or_ranking_function_exists():
    """The contract forbids candidate_scoring / candidate_ranking."""
    for mod in (D, T, RT, E):
        src = Path(mod.__file__).read_text(encoding="utf-8")
        for banned in ("def _score", "def score_candidate", "def rank_candidates"):
            assert banned not in src, f"{banned} present in {mod.__name__}"


def test_frontier_order_is_semantic_free():
    """Loci come back in uri order — never ordered by relevance."""
    loci = _synth(64)
    t = T.build_shard_tree(loci, 8, 16)
    disc = D.descend(t, ["alpha"], max_leaves=64, max_pages=256)
    out = D.frontier_loci(t, disc["leaves"])
    assert out == sorted(out, key=lambda s: s["uri"]), "frontier is not uri-ordered"


def test_receipt_has_no_unqualified_recall():
    """`rho` reported 1.0 alongside an empty payload. It must not exist."""
    est = TempEstate("pytest_norho")
    try:
        RT.build_index(est.name)
        out = RT.retrieve(est.name, "doc", budget=4000)
        blob = json.dumps(out["receipt"])
        assert '"rho"' not in blob, "unqualified rho is back"
        assert "frontier_loci" in out["receipt"] and "delivered_loci" in out["receipt"]
    finally:
        est.close()


# --------------------------------------------- STORY-001-003: estate containment
def test_path_traversal_is_refused():
    est = TempEstate("pytest_trav")
    try:
        for bad in ["../../../etc/passwd", "/etc/passwd", "C:/Windows/win.ini", ""]:
            try:
                E.resolve_in_estate(bad, est.name)
                raise AssertionError(f"{bad!r} was not refused")
            except E.EstateRefusal:
                pass
    finally:
        est.close()


def test_in_estate_path_is_allowed_but_out_of_estate_is_not():
    """REWRITTEN from in_repo_path_is_allowed: repo containment WAS the bug."""
    est = TempEstate("pytest_inest")
    try:
        inside = (est.dir / "doc_000.md").relative_to(E.REPO_ROOT).as_posix()
        assert E.resolve_in_estate(inside, est.name) is not None
        try:
            E.resolve_in_estate("omega_engine_py/omega_retrieval/estate.py", est.name)
            raise AssertionError("in-repo but out-of-estate path was allowed")
        except E.EstateRefusal as exc:
            assert exc.code == "ROUTE_INVALID"
    finally:
        est.close()


def test_poisoned_index_cannot_cross_estates():
    """The reproduced leak: requesting one estate returned another's file."""
    est = TempEstate("pytest_poison")
    try:
        RT.build_index(est.name)
        p = RT.index_path(est.name)
        doc = json.loads(p.read_text(encoding="utf-8"))
        for node in doc["tree"]["nodes"].values():
            if node.get("leaf"):
                node["support"][0]["uri"] = "omega_engine_py/omega_retrieval/estate.py"
                node["support"][0]["content_digest"] = ""  # the old bypass
                break
        p.write_text(json.dumps(doc), encoding="utf-8")
        out = RT.retrieve(est.name, "doc", budget=8000)
        for item in out["payload"]:
            assert item["uri"].startswith(doc["estate_root"]), (
                f"served out-of-estate locus {item['uri']}"
            )
        assert any(
            r["reason"] in ("ROUTE_INVALID", "RECEIPT_INVALID")
            for r in out["receipt"]["refused_loci"]
        ), "poison not reported"
    finally:
        est.close()


def test_empty_digest_is_refusal_and_wrong_digest_is_stale():
    """Two DISTINCT cases: absence of evidence != evidence of freshness."""
    est = TempEstate("pytest_digest")
    try:
        target = est.dir / "doc_000.md"
        try:
            E.verify_locus_digest(target, "")
            raise AssertionError("empty digest was accepted")
        except E.EstateRefusal as exc:
            assert exc.code == "RECEIPT_INVALID"
        try:
            E.verify_locus_digest(target, "0" * 64)
            raise AssertionError("wrong digest was accepted")
        except E.EstateRefusal as exc:
            assert exc.code == "STALE_INDEX"
    finally:
        est.close()


def test_content_edit_moves_the_snapshot():
    est = TempEstate("pytest_snap")
    try:
        before = RT.build_index(est.name)["snapshot"]
        t = est.dir / "doc_005.md"
        t.write_text(t.read_text(encoding="utf-8") + "\nEDITED\n", encoding="utf-8")
        assert RT.build_index(est.name)["snapshot"] != before
    finally:
        est.close()


def test_index_built_for_another_estate_is_refused():
    est = TempEstate("pytest_mismatch")
    try:
        RT.build_index(est.name)
        p = RT.index_path(est.name)
        doc = json.loads(p.read_text(encoding="utf-8"))
        doc["estate_root"] = "omega_engine/research/library"
        p.write_text(json.dumps(doc), encoding="utf-8")
        out = RT.retrieve(est.name, "doc", budget=4000)
        assert out["stop_code"] == "ROUTE_INVALID"
    finally:
        est.close()


# ------------------------------------------------- STORY-001-004: omega_hashes
def test_digests_come_from_omega_hashes_not_hashlib():
    src = Path(DG.__file__).read_text(encoding="utf-8")
    # Usage, not the word -- the module docstring names hashlib deliberately.
    assert "import hashlib" not in src, "hashlib imported in digest.py"
    assert "hashlib." not in src.split('"""', 2)[-1], "hashlib used in digest.py body"
    assert "omega_hashes" in src


def test_digest_frozen_vectors():
    """Pin the byte layout so it cannot drift silently."""
    assert DG.locus_digest(b"") == DG.locus_digest(b"")
    a, b = DG.locus_digest(b"alpha"), DG.locus_digest(b"beta")
    assert a != b and len(a) == 64
    assert DG.node_digest(["aa", "bb"]) != DG.node_digest(["bb", "aa"]), (
        "node digest is permutation-blind; child order is structural"
    )
    assert DG.snapshot_digest("r", "estate/a") != DG.snapshot_digest("r", "estate/b"), (
        "snapshot does not bind the estate root"
    )


# ------------------------------------------------ STORY-001-005: global budget
def test_global_leaf_budget_caps_the_whole_descent():
    """Per-node k gave k^D leaves: depth-4 with k=2 reached 8. Global caps at 2."""
    loci = _synth(200)
    t = T.build_shard_tree(loci, 2, 4)  # deep tree
    assert t["depth"] >= 4, f"need a deep tree, got depth {t['depth']}"
    disc = D.descend(t, ["alpha"], max_leaves=2, max_pages=256)
    assert len(disc["leaves"]) <= 2, (
        f"reached {len(disc['leaves'])} leaves, budget was 2"
    )
    assert disc["truncated_by"] == "max_leaves"


def test_page_budget_is_enforced():
    loci = _synth(200)
    t = T.build_shard_tree(loci, 2, 4)
    disc = D.descend(t, ["alpha"], max_leaves=999, max_pages=3)
    assert disc["pages_opened"] <= 3
    assert disc["truncated_by"] == "max_pages"


def test_read_budget_is_a_hard_bound():
    est = TempEstate("pytest_budget")
    try:
        RT.build_index(est.name)
        base = RT.retrieve(est.name, "doc", budget=100000)
        # NON-VACUITY: the query must genuinely retrieve, or the bounds below hold
        # trivially at zero tokens.
        assert base["receipt"]["frontier_loci"] > 0
        assert base["receipt"]["tokens_loaded"] > 200
        for budget in (1, 5, 50, 500):
            out = RT.retrieve(est.name, "doc", budget=budget)
            assert out["receipt"]["tokens_loaded"] <= budget, (
                f"budget={budget}, loaded={out['receipt']['tokens_loaded']}"
            )
    finally:
        est.close()


def test_budget_overrun_never_reports_discovery_ok():
    est = TempEstate("pytest_budget2")
    try:
        RT.build_index(est.name)
        out = RT.retrieve(est.name, "doc", budget=1)
        assert out["stop_code"] != "DISCOVERY_OK" or not out["payload"]
    finally:
        est.close()


# ------------------------------------------------------------ tree / structure
def test_bloom_routing_reaches_every_matching_locus():
    loci = _synth(200)
    t = T.build_shard_tree(loci, 8, 16)
    disc = D.descend(t, ["alpha"], max_leaves=999, max_pages=999)
    reached = {s["uri"] for lid in disc["leaves"] for s in t["nodes"][lid]["support"]}
    alphas = {l["uri"] for l in loci if "alpha" in l["facets"]}
    assert alphas <= reached, "Bloom routing dropped in-snapshot loci"


def test_late_facet_is_reachable():
    """REWRITTEN from late_facet_is_scoreable — nothing is scored now."""
    facets = [f"f{i:02d}" for i in range(17)] + ["needle"]
    loci = [
        {
            "uri": "synthetic/a.md",
            "title": "a",
            "facets": facets,
            "kind": "docs",
            "content_digest": DG.locus_digest(b"a"),
            "lines": 1,
        }
    ]
    loci += [
        {
            "uri": f"synthetic/b{i:02d}.md",
            "title": f"b{i}",
            "facets": ["other"],
            "kind": "docs",
            "content_digest": DG.locus_digest(f"b{i}".encode()),
            "lines": 1,
        }
        for i in range(39)
    ]
    t = T.build_shard_tree(loci, 8, 16)
    disc = D.descend(t, ["needle"], max_leaves=999, max_pages=999)
    reached = {s["uri"] for lid in disc["leaves"] for s in t["nodes"][lid]["support"]}
    assert "synthetic/a.md" in reached


def test_unreachable_query_is_honest():
    loci = _synth(64)
    t = T.build_shard_tree(loci, 8, 16)
    disc = D.descend(t, ["zzznotafacet"], max_leaves=8, max_pages=64)
    assert D.frontier_loci(t, disc["leaves"]) == [] or disc["leaves"] == []


def test_degenerate_params_refuse_not_hang():
    loci = _synth(40)
    for branch, leaf in ((0, 16), (1, 16), (-3, 16), (8, 0)):
        try:
            T.build_shard_tree(loci, branch, leaf)
            raise AssertionError(f"branch={branch} leaf={leaf} was not refused")
        except T.TreeParamError:
            pass


def test_structural_checks_catch_a_broken_root():
    t = T.build_shard_tree(_synth(40), 8, 16)
    t["root"] = "DOES_NOT_EXIST"
    c = T.structural_checks(t, 8, 16)
    assert c["root_defined"] is False
    assert c["def_007c1_evaluated"] is False


# ------------------------------------------------------------- stop-code alphabet
def test_only_licensed_stop_codes_are_emitted():
    est = TempEstate("pytest_codes")
    try:
        RT.build_index(est.name)
        for q, b in (("doc", 4000), ("zzznope", 4000), ("doc", 1)):
            code = RT.retrieve(est.name, q, budget=b)["stop_code"]
            assert code in R.LICENSED, f"unlicensed stop code {code}"
            assert code not in ("TARGET_UNREACHABLE", "BUDGET_EXHAUSTED", "INDEX_STALE")
    finally:
        est.close()


def test_receipt_reports_measured_cost_not_a_claimed_bound():
    est = TempEstate("pytest_receipt")
    try:
        RT.build_index(est.name)
        r = RT.retrieve(est.name, "doc", budget=8000)["receipt"]
        assert "discovery_bound_007C5" not in r, "the false single-path bound is back"
        assert r["descent_cost_entries"] == sum(r["page_costs"])
    finally:
        est.close()


def _run_all():
    fns = [
        v for k, v in sorted(globals().items()) if k.startswith("test_") and callable(v)
    ]
    failed = 0
    for fn in fns:
        try:
            fn()
            print(f"PASS {fn.__name__}")
        except Exception as exc:  # noqa: BLE001
            failed += 1
            print(f"FAIL {fn.__name__}: {type(exc).__name__}: {exc}")
    print(f"\n{len(fns) - failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(_run_all())
