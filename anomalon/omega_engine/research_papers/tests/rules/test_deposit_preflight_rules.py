"""Tests for standalone release verifier and dual witness certificate rules."""

from __future__ import annotations

import hashlib

from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.packaging_rules import (
    DualWitnessCertificateRule,
    RestrictedDirectoryStructureRule,
    StandaloneReleaseVerifierRule,
    WindowsMaxPathRule,
)


def _make_clean_preflight_context() -> PaperContext:
    f1 = "README.md"
    c1 = "# Finite Difference Paper\n"
    h1 = hashlib.sha256(c1.encode("utf-8")).hexdigest()

    f2 = "verify_deposit.py"
    c2 = "#!/usr/bin/env python3\nprint('OK')\n"
    h2 = hashlib.sha256(c2.encode("utf-8")).hexdigest()

    sums = f"{h1}  {f1}\n{h2}  {f2}\n"
    return PaperContext.from_dict({
        f1: c1,
        f2: c2,
        "SHA256SUMS": sums,
    })


def test_standalone_release_verifier_rule() -> None:
    rule = StandaloneReleaseVerifierRule()
    ctx = _make_clean_preflight_context()
    res = rule.evaluate(ctx)
    assert res.passed
    assert "verify_deposit.py" in res.details["verifiers_found"]

    # Mutation: remove verifier script
    no_verifier = ctx.without_file("verify_deposit.py")
    res_fail = rule.evaluate(no_verifier)
    assert not res_fail.passed
    assert any("[UNVERIFIED_RELEASE_SCRIPT]" in f.message for f in res_fail.findings)

    # Recovery: add tools/rebuild_release.py
    recovered = no_verifier.with_mutation("tools/rebuild_release.py", "#!/usr/bin/env python3\n")
    assert rule.evaluate(recovered).passed


def test_dual_witness_certificate_rule() -> None:
    rule = DualWitnessCertificateRule()
    ctx = _make_clean_preflight_context()

    # Case 1: No exactness claimed in prose
    res1 = rule.evaluate(ctx)
    assert res1.passed
    assert not res1.details["exactness_claimed"]

    # Case 2: Exactness claimed but no witness artifacts present
    claimed_ctx = ctx.with_mutation(
        "monograph.md",
        "# Theorem\nWe prove exactness of the discrete coboundary operator Phi_1 = 0.\n",
    )
    res2 = rule.evaluate(claimed_ctx)
    assert not res2.passed
    assert any("[EXACTNESS_WITHOUT_DUAL_WITNESS_CERTIFICATE]" in f.message for f in res2.findings)

    # Case 3: Recovery by providing witness certificate
    with_witness = claimed_ctx.with_mutation(
        "witnesses/exact_coboundary_certificate.json",
        '{"status": "PASS", "duality_gap": 0}\n',
    )
    res3 = rule.evaluate(with_witness)
    assert res3.passed
    assert res3.details["exactness_claimed"]
    assert res3.details["has_witness"]


def test_transient_directories_pollution() -> None:
    rule = RestrictedDirectoryStructureRule()
    ctx = _make_clean_preflight_context()
    assert rule.evaluate(ctx).passed

    # Mutation: transient .tox directory
    mutated = ctx.with_mutation(".tox/env/bin/activate", "# env")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("[DEPOSIT_MAXPATH_OVERFLOW_AND_DIR_POLLUTION]" in f.message for f in res.findings)


def test_windows_max_path_rule() -> None:
    rule = WindowsMaxPathRule()
    ctx = _make_clean_preflight_context()
    assert rule.evaluate(ctx).passed

    # Mutation: path exceeding 250 characters
    long_path = "sub/" * 60 + "very_long_file_name_that_exceeds_max_path.txt"
    assert len(long_path) > 250
    mutated = ctx.with_mutation(long_path, "deep")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("[DEPOSIT_MAXPATH_OVERFLOW_AND_DIR_POLLUTION]" in f.message for f in res.findings)
