"""Tests for the deposit-consistency gate rules.

AuthorityEffect: None.

Each rule gets a harmful fixture built from a defect found in the 2026-10-12
review of ``F004_papers/010_mub6`` and a benign control that must pass.
"""

from __future__ import annotations

import json

import pytest

from anomalon.omega_engine.research_papers.domain.rules import ALL_RULES
from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext, RuleStatus
from anomalon.omega_engine.research_papers.domain.rules.deposit_consistency_rules import (
    DEPOSIT_CONSISTENCY_RULES,
    ClaimLedgerEvidenceResolvesRule,
    DepositRelativeLinksResolveRule,
    LicenseDeclarationConsistencyRule,
    ManifestCountProseMatchesRule,
    NoAbsoluteHostPathsRule,
    NoFloorAssertionsOnCustodyCountsRule,
    NoSessionNarrationInManuscriptRule,
    OpenGapResolutionProseRule,
    VerifierNoFailOpenRule,
)

LEAN_MODULE = (
    "namespace MubMinorChart\n"
    "theorem exists_minor_norm_ge : True := trivial\n"
    "lemma inverse_entry_normSq_le : True := trivial\n"
    "end MubMinorChart\n"
)
TEST_FILE = "def test_formatter_reproduces_the_kernel_checked_source():\n    assert True\n"


def _ledger(module: str, theorem: str, test_ref: str, lean_root: str = "lean4") -> str:
    return (
        f'lean4_root: "{lean_root}"\n'
        "claims:\n"
        '  - id: "MUB6-C10"\n'
        "    lean4:\n"
        f'      module: "{module}"\n'
        "      theorems:\n"
        f'        - "{theorem}"\n'
        "    code_evidence:\n"
        "      tests:\n"
        f'        - "{test_ref}"\n'
    )


def _ledger_ctx(ledger: str) -> PaperContext:
    return PaperContext.from_dict({
        "papers/mub6_claim_ledger.yaml": ledger,
        "papers/lean4/MubMinorChart.lean": LEAN_MODULE,
        "tests/test_rect.py": TEST_FILE,
    })


def _status(rule_cls: type, ctx: PaperContext) -> RuleStatus:
    return rule_cls().evaluate(ctx).status


def test_all_deposit_rules_registered() -> None:
    assert set(DEPOSIT_CONSISTENCY_RULES) <= set(ALL_RULES)
    ids = [rule().rule_id for rule in DEPOSIT_CONSISTENCY_RULES]
    assert len(ids) == len(set(ids)) == 9


# 1. Claim-ledger evidence -------------------------------------------------


def test_ledger_benign_control_passes() -> None:
    ledger = _ledger("MubMinorChart", "exists_minor_norm_ge",
                     "tests/test_rect.py::test_formatter_reproduces_the_kernel_checked_source")
    assert _status(ClaimLedgerEvidenceResolvesRule, _ledger_ctx(ledger)) == RuleStatus.PASS


@pytest.mark.parametrize(
    ("module", "theorem", "test_ref", "needle"),
    [
        ("CauchyBinetMinor", "exists_minor_norm_ge", "tests/test_rect.py", "CauchyBinetMinor"),
        ("MubMinorChart", "minor_bound_unconditional", "tests/test_rect.py", "minor_bound_unconditional"),
        ("MubMinorChart", "exists_minor_norm_ge", "tests/test_missing.py", "test_missing.py"),
        ("MubMinorChart", "exists_minor_norm_ge", "tests/test_rect.py::test_old_name", "test_old_name"),
    ],
)
def test_ledger_harmful_references_fail(module: str, theorem: str, test_ref: str, needle: str) -> None:
    result = ClaimLedgerEvidenceResolvesRule().evaluate(_ledger_ctx(_ledger(module, theorem, test_ref)))
    assert result.status == RuleStatus.FAIL
    assert any(needle in f.message for f in result.findings)


def test_ledger_lean_root_outside_package_fails() -> None:
    ledger = _ledger("MubMinorChart", "exists_minor_norm_ge", "tests/test_rect.py",
                     lean_root="../../../../lean4/research_programs/mub6")
    result = ClaimLedgerEvidenceResolvesRule().evaluate(_ledger_ctx(ledger))
    assert result.status == RuleStatus.FAIL
    assert any("leaves the package" in f.message for f in result.findings)


# 2. Unconditional prose with OPEN gaps ------------------------------------

GAPS_OPEN = json.dumps({"gaps": [{"id": "G1", "status": "OPEN"}]})
UNCONDITIONAL = "**Status:** `NoCompleteMUB6` unconditionally mechanized in Lean 4.\n"


def test_open_gap_unconditional_prose_fails() -> None:
    ctx = PaperContext.from_dict({"research/mub6_gap_registry.json": GAPS_OPEN, "research/mub6.md": UNCONDITIONAL})
    assert _status(OpenGapResolutionProseRule, ctx) == RuleStatus.FAIL


def test_open_gap_superseded_or_archived_or_negated_passes() -> None:
    ctx = PaperContext.from_dict({
        "research/mub6_gap_registry.json": GAPS_OPEN,
        "research/mub6.md": UNCONDITIONAL,
        "research/archive/old.md": UNCONDITIONAL,
        "research/superseded_notice.md": "| `research/mub6.md` | 5 | withdrawn |\n",
        "README.md": "Route C is not unconditionally established; G1 is open.\n",
    })
    assert _status(OpenGapResolutionProseRule, ctx) == RuleStatus.PASS


def test_closed_gaps_allow_the_wording() -> None:
    closed = json.dumps({"gaps": [{"id": "G1", "status": "CLOSED"}]})
    ctx = PaperContext.from_dict({"research/gap_registry.json": closed, "paper.md": UNCONDITIONAL})
    assert _status(OpenGapResolutionProseRule, ctx) == RuleStatus.PASS


# 3. Relative links ---------------------------------------------------------


def test_broken_and_escaping_links_fail() -> None:
    ctx = PaperContext.from_dict({
        "completion_supplement.md": "See [receipt](../completion_receipt.json) and [x](code/missing.py).\n",
        "code/mub_verify/__init__.py": "",
    })
    result = DepositRelativeLinksResolveRule().evaluate(ctx)
    assert result.status == RuleStatus.FAIL
    assert len(result.findings) == 2


def test_resolving_links_and_code_spans_pass() -> None:
    ctx = PaperContext.from_dict({
        "README.md": "See [code](code/mub_verify) and [paper](papers/paper.md#refs), `[x](../nope)`, [w](https://a.b).\n",
        "papers/paper.md": "x",
        "code/mub_verify/__init__.py": "",
        "research/archive/old.md": "[gone](../../nowhere.md)\n",
    })
    assert _status(DepositRelativeLinksResolveRule, ctx) == RuleStatus.PASS


# 4. Absolute host paths ----------------------------------------------------


def test_receipt_with_host_path_fails() -> None:
    receipt = json.dumps({"path": "C:\\Users\\alice\\source\\repos\\the_symbol_game\\x.json"})
    ctx = PaperContext.from_dict({"artifacts/receipt.json": receipt})
    assert _status(NoAbsoluteHostPathsRule, ctx) == RuleStatus.FAIL


def test_repo_relative_paths_pass() -> None:
    ctx = PaperContext.from_dict({
        "artifacts/receipt.json": json.dumps({"path": "<repo>/omega_engine/x.json"}),
        "SHA256SUMS": "abc  C:/Users/ignored\n",
    })
    assert _status(NoAbsoluteHostPathsRule, ctx) == RuleStatus.PASS


# 5. License consistency ----------------------------------------------------

APACHE = "                                 Apache License\n                           Version 2.0, January 2004\n"
PAPER_HEADER = "# T\n\n**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)\n"


def test_license_missing_from_readme_fails() -> None:
    ctx = PaperContext.from_dict({"LICENSE": APACHE, "papers/paper.md": PAPER_HEADER, "README.md": "# Readme\n"})
    result = LicenseDeclarationConsistencyRule().evaluate(ctx)
    assert result.status == RuleStatus.FAIL
    assert {f.message.split(" declares ")[1].split(",")[0] for f in result.findings} == {"Apache-2.0", "CC-BY-4.0"}


def test_license_map_in_readme_passes() -> None:
    readme = "| Text | CC-BY-4.0 |\n| Code | Apache-2.0 |\n"
    ctx = PaperContext.from_dict({"LICENSE": APACHE, "papers/paper.md": PAPER_HEADER, "README.md": readme})
    assert _status(LicenseDeclarationConsistencyRule, ctx) == RuleStatus.PASS


# 6. Floor assertions -------------------------------------------------------

FLOOR_TEST = (
    "def test_manifest(lines, extracted_count):\n"
    "    assert len(lines) >= 477\n"
    "    assert extracted_count >= 474\n"
)
EXACT_TEST = (
    "def test_manifest(lines, expected, path):\n"
    "    assert len(lines) == expected\n"
    "    assert path.stat().st_size > 1_000_000\n"
)


def test_floor_assertions_fail() -> None:
    ctx = PaperContext.from_dict({"tests/test_zenodo_release_archive.py": FLOOR_TEST})
    result = NoFloorAssertionsOnCustodyCountsRule().evaluate(ctx)
    assert result.status == RuleStatus.FAIL
    assert len(result.findings) == 2


def test_exact_assertions_and_unrelated_tests_pass() -> None:
    ctx = PaperContext.from_dict({
        "tests/test_zenodo_release_archive.py": EXACT_TEST,
        "tests/test_route_c.py": "def test_x(n_dita):\n    assert len(n_dita) >= 15\n",
    })
    assert _status(NoFloorAssertionsOnCustodyCountsRule, ctx) == RuleStatus.PASS


# 7. Session narration ------------------------------------------------------


def test_session_narration_fails() -> None:
    text = "Its full build was stopped while still running at the instruction to publish the changes and stop.\n"
    ctx = PaperContext.from_dict({"papers/paper.md": text})
    assert _status(NoSessionNarrationInManuscriptRule, ctx) == RuleStatus.FAIL


def test_neutral_validation_prose_passes() -> None:
    text = "The full `lake build` was not completed for this version; see section 6.\n"
    ctx = PaperContext.from_dict({"papers/paper.md": text})
    assert _status(NoSessionNarrationInManuscriptRule, ctx) == RuleStatus.PASS


# 8. Manifest counts in prose -----------------------------------------------

SHA_LINES = "".join(f"{i:064x}  f{i}\n" for i in range(5))


def test_stale_count_prose_fails() -> None:
    ctx = PaperContext.from_dict({"zenodo/release_manifest.sha256": SHA_LINES,
                                  "papers/paper.md": "`release_manifest.sha256` contains 477 entries.\n"})
    assert _status(ManifestCountProseMatchesRule, ctx) == RuleStatus.FAIL


def test_matching_count_prose_passes() -> None:
    ctx = PaperContext.from_dict({"zenodo/release_manifest.sha256": SHA_LINES,
                                  "papers/paper.md": "`release_manifest.sha256` contains 5 entries.\n"})
    assert _status(ManifestCountProseMatchesRule, ctx) == RuleStatus.PASS


# 9. Fail-open verifiers ----------------------------------------------------

FAIL_OPEN = (
    "def check():\n"
    "    try:\n"
    "        from kit import parse\n"
    "    except ImportError:\n"
    "        pass\n"
)
FAIL_CLOSED = (
    "def check(errors, skip):\n"
    "    try:\n"
    "        from kit import parse\n"
    "    except ImportError as exc:\n"
    "        if skip:\n"
    "            print('SKIPPED')\n"
    "        else:\n"
    "            errors.append(str(exc))\n"
)


def test_fail_open_verifier_fails() -> None:
    ctx = PaperContext.from_dict({"verify_deposit.py": FAIL_OPEN})
    assert _status(VerifierNoFailOpenRule, ctx) == RuleStatus.FAIL


def test_fail_closed_verifier_and_tests_pass() -> None:
    ctx = PaperContext.from_dict({"verify_deposit.py": FAIL_CLOSED, "tests/verify_helper.py": FAIL_OPEN})
    assert _status(VerifierNoFailOpenRule, ctx) == RuleStatus.PASS
