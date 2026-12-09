"""Tests for packaging gate rules with mutation injection and recovery."""

import hashlib
from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.packaging_rules import (
    ManifestBijectionRule,
    NoInternalReviewDossiersRule,
    RestrictedDirectoryStructureRule,
    WindowsMaxPathRule,
)


def _make_valid_context() -> PaperContext:
    f1 = "README.md"
    c1 = "# Demo Paper\n"
    h1 = hashlib.sha256(c1.encode("utf-8")).hexdigest()

    f2 = "code/core.py"
    c2 = "x = 1\n"
    h2 = hashlib.sha256(c2.encode("utf-8")).hexdigest()

    sums = f"{h1}  {f1}\n{h2}  {f2}\n"
    return PaperContext.from_dict({
        f1: c1,
        f2: c2,
        "SHA256SUMS": sums,
    })


def test_manifest_bijection_mutations_and_recovery() -> None:
    rule = ManifestBijectionRule()
    ctx = _make_valid_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: File byte tampered
    tampered = ctx.with_mutation("code/core.py", "x = 2\n")
    res1 = rule.evaluate(tampered)
    assert not res1.passed
    assert any("Hash mismatch" in f.message for f in res1.findings)

    # Recovery from mutation 1
    recovered1 = tampered.with_mutation("code/core.py", "x = 1\n")
    assert rule.evaluate(recovered1).passed

    # Mutation 2: Unmanifested file added
    with_unmanifested = ctx.with_mutation("stray.txt", "unrecorded bytes")
    res2 = rule.evaluate(with_unmanifested)
    assert not res2.passed
    assert any("Unmanifested file present" in f.message for f in res2.findings)

    # Recovery from mutation 2
    recovered2 = with_unmanifested.without_file("stray.txt")
    assert rule.evaluate(recovered2).passed

    # Mutation 3: Self-hash in manifest
    bad_manifest = ctx.read_text("SHA256SUMS") + "0" * 64 + "  SHA256SUMS\n"
    with_self_hash = ctx.with_mutation("SHA256SUMS", bad_manifest)
    res3 = rule.evaluate(with_self_hash)
    assert not res3.passed
    assert any("illegally contains self-hash" in f.message for f in res3.findings)


def test_windows_max_path_mutations_and_recovery() -> None:
    rule = WindowsMaxPathRule()
    ctx = _make_valid_context()
    assert rule.evaluate(ctx).passed

    # Mutation: path exceeds 250 characters
    deep_path = "a/" * 125 + "deep_file.txt"
    assert len(deep_path) > 250
    mutated = ctx.with_mutation(deep_path, "too deep")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("exceeds 250 character limit" in f.message for f in res.findings)

    # Recovery
    recovered = mutated.without_file(deep_path)
    assert rule.evaluate(recovered).passed


def test_restricted_dir_structure_mutations_and_recovery() -> None:
    rule = RestrictedDirectoryStructureRule()
    ctx = _make_valid_context()
    assert rule.evaluate(ctx).passed

    # Mutation: forbidden dist/ directory
    mutated = ctx.with_mutation("dist/package.zip", b"fake zip")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Forbidden ephemeral or build directory" in f.message for f in res.findings)

    # Recovery
    recovered = mutated.without_file("dist/package.zip")
    assert rule.evaluate(recovered).passed


def test_no_internal_review_dossiers_mutations_and_recovery() -> None:
    rule = NoInternalReviewDossiersRule()
    ctx = _make_valid_context()
    assert rule.evaluate(ctx).passed

    # Mutation: leaked publication review
    mutated = ctx.with_mutation("publication_review_round_1.md", "# Internal Review")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Internal review document leaked" in f.message for f in res.findings)

    # Recovery
    recovered = mutated.without_file("publication_review_round_1.md")
    assert rule.evaluate(recovered).passed
