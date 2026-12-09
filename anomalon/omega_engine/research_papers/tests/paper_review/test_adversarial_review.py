"""Negative controls for custody, graph closure and independent adjudication."""

from __future__ import annotations

import copy
import hashlib
import json
from dataclasses import FrozenInstanceError, replace
from pathlib import Path

import pytest

from anomalon.omega_engine.research_papers.domain.models.paper_review import ReviewBundle
from anomalon.omega_engine.research_papers.use_cases.paper_review.adversarial import load_bundle, replay
from anomalon.omega_engine.research_papers.use_cases.paper_review.adversarial_cli import main


def make_campaign(root: Path) -> dict:
    """One container and one internal paper, with an explicit written-argument scope."""
    source = root / "paper.md"
    source.write_text("# Conditional result\n\nUnder P, Q.\n", encoding="utf-8")
    argument = root / "argument.md"
    argument.write_text(
        "Independent review: the declared premise P implies Q in this fixture.\n", encoding="utf-8"
    )

    def bind(path):
        return {"path": path.name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}

    raw = {
        "schema_version": "omega.paper_adversarial_review.v1",
        "root_paper_ids": ["P"],
        "papers": [
            {
                "paper_id": "P",
                "title": "Container",
                "author_ids": ["author"],
                "child_ids": ["P.core"],
                "source_paths": [source.name],
                "review_scope": "Composition metadata",
                "unreviewed_scope": [],
            },
            {
                "paper_id": "P.core",
                "title": "Internal paper",
                "author_ids": ["author"],
                "child_ids": [],
                "source_paths": [source.name],
                "review_scope": "Conditional implication",
                "unreviewed_scope": [],
            },
        ],
        "sources": [bind(source)],
        "claims": [
            {
                "claim_id": "C1",
                "paper_id": "P.core",
                "statement": "P implies Q",
                "assumptions": ["P"],
                "scope": "Written conditional implication only",
                "evidence_grade": "written_argument",
                "source_paths": [source.name],
                "dependency_ids": [],
            }
        ],
        "evidence": [],
        "challenges": [],
        "responses": [],
        "rechecks": [],
        "coverage": [],
    }
    snapshot = ReviewBundle.from_dict(raw).snapshot_sha256
    raw["evidence"] = [
        {
            "evidence_id": "E1",
            "claim_ids": ["C1"],
            "grade": "written_argument",
            "status": "pass",
            "scope": "Independent written argument review",
            "snapshot_sha256": snapshot,
            "artifacts": [bind(argument)],
            "command": [],
            "tool_versions": [],
            "exit_code": None,
        }
    ]
    raw["challenges"] = [
        {
            "challenge_id": "A1",
            "claim_id": "C1",
            "attacker_id": "critic",
            "snapshot_sha256": snapshot,
            "statement": "Is premise P required?",
            "blocking": True,
            "evidence_ids": ["E1"],
        }
    ]
    raw["responses"] = [
        {
            "response_id": "R1",
            "challenge_id": "A1",
            "responder_id": "author",
            "snapshot_sha256": snapshot,
            "disposition": "rebut",
            "rationale": "P is explicitly retained.",
            "evidence_ids": ["E1"],
        }
    ]
    raw["rechecks"] = [
        {
            "recheck_id": "V1",
            "response_id": "R1",
            "reviewer_id": "reviewer",
            "snapshot_sha256": snapshot,
            "verdict": "resolved",
            "rationale": "The conditional scope retains P.",
            "evidence_ids": ["E1"],
        }
    ]
    raw["coverage"] = [
        {
            "paper_id": paper["paper_id"],
            "reviewer_id": "reviewer",
            "snapshot_sha256": snapshot,
            "claim_ids": ["C1"] if paper["paper_id"] == "P.core" else [],
            "scope": paper["review_scope"],
            "evidence_ids": ["E1"],
        }
        for paper in raw["papers"]
    ]
    return raw


@pytest.fixture
def campaign(tmp_path: Path) -> dict:
    return make_campaign(tmp_path)


def result(raw: dict, root: Path) -> dict:
    return replay(ReviewBundle.from_dict(raw), root)


def test_scoped_review_is_not_publication_authority(campaign: dict, tmp_path: Path):
    bundle = ReviewBundle.from_dict(campaign)
    receipt = replay(bundle, tmp_path)
    assert receipt["status"] == "READY_FOR_HUMAN_REVIEW"
    assert receipt["publication_authorized"] is False
    assert receipt["challenges"][0]["status"] == "RESOLVED_ATTESTATION"
    assert receipt["components"][1]["declared_claim_ids"] == ["C1"]
    with pytest.raises(FrozenInstanceError):
        bundle.papers[0].paper_id = "changed"
    with pytest.raises(TypeError, match="immutable"):
        replace(bundle.papers[0], author_ids=["mutable-author"])


def test_repaired_revision_requires_current_challenge_restatement(campaign: dict, tmp_path: Path):
    historical_challenge = copy.deepcopy(campaign["challenges"][0])
    old_snapshot = campaign["challenges"][0]["snapshot_sha256"]
    (tmp_path / "paper.md").write_text("# Repaired statement\n\nAssuming P, Q.\n", encoding="utf-8")
    campaign["sources"][0]["sha256"] = hashlib.sha256(
        (tmp_path / "paper.md").read_bytes()
    ).hexdigest()
    new_snapshot = ReviewBundle.from_dict(campaign).snapshot_sha256
    for field in ("evidence", "responses", "rechecks", "coverage"):
        for event in campaign[field]:
            event["snapshot_sha256"] = new_snapshot
    campaign["responses"][0]["disposition"] = "concede"
    assert new_snapshot != old_snapshot
    assert result(campaign, tmp_path)["challenges"][0]["status"] == "STALE_CHALLENGE"
    campaign["challenges"][0].update(
        challenge_id="A2",
        snapshot_sha256=new_snapshot,
        statement="Current applicability restatement of A1: is premise P now explicit?",
    )
    campaign["responses"][0]["challenge_id"] = "A2"
    assert historical_challenge["snapshot_sha256"] == old_snapshot
    assert result(campaign, tmp_path)["status"] == "READY_FOR_HUMAN_REVIEW"


def test_stale_challenge_cannot_close_with_fresh_response_and_recheck(
    campaign: dict, tmp_path: Path
):
    campaign["challenges"][0]["snapshot_sha256"] = "0" * 64
    receipt = result(campaign, tmp_path)
    assert receipt["status"] == "BLOCKED"
    assert "CHALLENGE:A1:STALE_CHALLENGE" in receipt["blockers"]


@pytest.mark.parametrize(
    "mutation",
    [
        lambda raw: raw["papers"][1].update(child_ids=["P"]),
        lambda raw: raw["claims"][0].update(dependency_ids=["C1"]),
        lambda raw: raw["claims"][0].update(dependency_ids=["missing"]),
        lambda raw: raw["papers"][0].update(child_ids=[]),
        lambda raw: raw["challenges"][0].update(blocking=1),
        lambda raw: raw["evidence"][0].update(exit_code=False),
        lambda raw: raw["rechecks"][0].update(response_id="missing"),
        lambda raw: raw["coverage"][0].update(claim_ids=["C1"]),
        lambda raw: raw["evidence"][0].update(claim_ids=["missing"]),
        lambda raw: raw["evidence"][0].update(artifacts=[]),
        lambda raw: raw["evidence"][0].update(grade="lean_check"),
        lambda raw: raw["sources"][0].update(path="../escape.md"),
    ],
)
def test_malformed_or_disconnected_records_rejected(campaign: dict, mutation):
    mutation(campaign)
    with pytest.raises(ValueError):
        ReviewBundle.from_dict(campaign)


@pytest.mark.parametrize(
    "mutation",
    [
        lambda raw: raw.update(rechecks=[]),
        lambda raw: raw["rechecks"][0].update(reviewer_id="author"),
        lambda raw: raw["responses"][0].update(responder_id="reviewer"),
        lambda raw: raw["rechecks"][0].update(verdict="not_verified"),
        lambda raw: raw["evidence"][0].update(status="not_verified"),
        lambda raw: raw["evidence"][0].update(grade="attestation"),
        lambda raw: raw["evidence"][0].update(claim_ids=[]),
        lambda raw: raw.update(coverage=[]),
        lambda raw: raw["coverage"][1].update(claim_ids=[]),
        lambda raw: raw["coverage"][1].update(scope="A smaller scope"),
        lambda raw: raw["coverage"][1].update(reviewer_id="author"),
        lambda raw: raw["papers"][1].update(unreviewed_scope=["Remaining theorem proof"]),
        lambda raw: raw["responses"][0].update(evidence_ids=[]),
    ],
)
def test_incomplete_unverified_and_self_reviews_cannot_close(
    campaign: dict, tmp_path: Path, mutation
):
    mutation(campaign)
    assert result(campaign, tmp_path)["status"] == "BLOCKED"


def test_new_response_reopens_previously_resolved_challenge(campaign: dict, tmp_path: Path):
    response = copy.deepcopy(campaign["responses"][0])
    response.update(
        response_id="R2", disposition="concede", rationale="A further correction is needed."
    )
    campaign["responses"].append(response)
    assert result(campaign, tmp_path)["challenges"][0]["status"] == "AWAITING_INDEPENDENT_RECHECK"


def test_latest_recheck_failure_overrides_old_success(campaign: dict, tmp_path: Path):
    recheck = copy.deepcopy(campaign["rechecks"][0])
    recheck.update(recheck_id="V2", verdict="unresolved", rationale="The argument omits a premise.")
    campaign["rechecks"].append(recheck)
    assert result(campaign, tmp_path)["challenges"][0]["status"] == "UNRESOLVED"


def test_current_source_and_evidence_bytes_are_required(campaign: dict, tmp_path: Path):
    (tmp_path / "paper.md").write_text("# Changed source\n", encoding="utf-8")
    (tmp_path / "argument.md").unlink()
    blockers = result(campaign, tmp_path)["blockers"]
    assert "STALE_ARTIFACT:paper.md" in blockers
    assert any(item.startswith("UNREADABLE_ARTIFACT:argument.md:") for item in blockers)


def test_refreshed_source_hash_does_not_reuse_old_review(campaign: dict, tmp_path: Path):
    (tmp_path / "paper.md").write_text("# Repaired source\n", encoding="utf-8")
    campaign["sources"][0]["sha256"] = hashlib.sha256(
        (tmp_path / "paper.md").read_bytes()
    ).hexdigest()
    receipt = result(campaign, tmp_path)
    assert receipt["status"] == "BLOCKED"
    assert receipt["challenges"][0]["status"] == "STALE_CHALLENGE"


def test_changed_premise_invalidates_reviews_even_when_source_bytes_match(
    campaign: dict, tmp_path: Path
):
    campaign["claims"][0]["assumptions"] = ["P", "Unproved R"]
    assert result(campaign, tmp_path)["status"] == "BLOCKED"


def test_symlink_source_refused(campaign: dict, tmp_path: Path):
    original = tmp_path / "paper.md"
    relocated = tmp_path / "actual.md"
    original.rename(relocated)
    original.symlink_to(relocated)
    assert any("symlink" in item for item in result(campaign, tmp_path)["blockers"])


def test_duplicate_json_keys_and_unknown_fields_rejected(campaign: dict, tmp_path: Path):
    manifest = tmp_path / "campaign.json"
    text = json.dumps(campaign)
    manifest.write_text(
        text.replace('"root_paper_ids":', '"root_paper_ids": [], "root_paper_ids":'),
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="duplicate JSON key"):
        load_bundle(manifest)
    campaign["papers"][0]["is_verified"] = True
    with pytest.raises(ValueError, match="missing or unknown fields"):
        ReviewBundle.from_dict(campaign)


def test_cli_replay_and_snapshot(campaign: dict, tmp_path: Path, capsys):
    manifest = tmp_path / "campaign.json"
    manifest.write_text(json.dumps(campaign), encoding="utf-8")
    assert main(["snapshot", "--manifest", str(manifest)]) == 0
    assert capsys.readouterr().out.strip() == ReviewBundle.from_dict(campaign).snapshot_sha256
    output = tmp_path / "receipt.json"
    args = [
        "replay",
        "--manifest",
        str(manifest),
        "--repo-root",
        str(tmp_path),
        "--output",
        str(output),
    ]
    assert main(args) == 0
    assert json.loads(output.read_text())["publication_authorized"] is False
    assert main(args) == 2


def test_cli_refuses_source_as_database(campaign: dict, tmp_path: Path):
    manifest = tmp_path / "campaign.json"
    manifest.write_text(json.dumps(campaign), encoding="utf-8")
    assert (
        main(
            [
                "replay",
                "--manifest",
                str(manifest),
                "--repo-root",
                str(tmp_path),
                "--output",
                str(tmp_path / "receipt.json"),
                "--database",
                str(tmp_path / "paper.md"),
                "--run-id",
                "R",
            ]
        )
        == 2
    )
    assert (tmp_path / "paper.md").read_text().startswith("# Conditional result")
