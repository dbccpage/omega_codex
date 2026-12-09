"""OP-18 subcolours, C_10 ports, TermsFacet, and BirthCustody tests for woland_swarm.

AuthorityEffect: None.
authorized_by: None.
"""

from __future__ import annotations

import sys
from pathlib import Path

_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

import pytest

from woland_swarm.operad_eis_pciv import (
    BIRTH_CUSTODY,
    C_10_COLOURS,
    FACET_NAMES,
    SETTLED_SUBCOLOURS,
    BirthCustody,
    OperationalWorkflowQuotient,
    TermsFacet,
    WorkflowStageSpec,
    check_exact_subcolour,
    create_prompt_genome,
    erase_port,
    normalize_birth_custody,
    parse_c10_port,
    parse_terms_facet,
)


def test_c10_and_op18_subcolours_and_swap_falsifier() -> None:
    assert len(C_10_COLOURS) == 10
    assert len(SETTLED_SUBCOLOURS) == 8
    assert parse_c10_port("Code") == ("Code", None)
    assert parse_c10_port("Audit.verdict") == ("Audit", "Audit.verdict")
    assert erase_port("Audit.hype_hits") == "Audit"
    assert erase_port("Audit.verdict") == "Audit"

    with pytest.raises(ValueError, match="OI2_PORT"):
        parse_c10_port("Spec")
    with pytest.raises(ValueError, match="OI2_PORT"):
        parse_c10_port("Audit.unknown")
    with pytest.raises(ValueError, match="COLOUR_MISMATCH"):
        check_exact_subcolour("Audit.verdict", "Audit.hype_hits")
    assert check_exact_subcolour("Audit.verdict", "Audit.verdict") == ("Audit", "Audit.verdict")


def test_terms_facet_and_birth_custody_held_alignment() -> None:
    assert FACET_NAMES == (
        "Declaration",
        "SchemaBinding",
        "ExecutorBinding",
        "Validation",
        "Terms",
    )
    assert parse_terms_facet("Unheld") is TermsFacet.UNHELD
    assert parse_terms_facet("Held") is TermsFacet.HELD
    assert parse_terms_facet("Retired") is TermsFacet.RETIRED
    with pytest.raises(ValueError, match="FACET_INVALID"):
        parse_terms_facet("Legacy")

    assert "Held" in BIRTH_CUSTODY
    assert BirthCustody.HELD.value == "Held"
    assert normalize_birth_custody("Held") == "Held"
    assert normalize_birth_custody("Admitted") == "Held"
    with pytest.raises(ValueError, match="BIRTH_CUSTODY_UNKNOWN"):
        normalize_birth_custody("Unknown")

    genome = create_prompt_genome(
        source_packet_refs=(("pkt", "sha256:" + "11" * 32, "prompt"),),
        domain_model=(("terms", "Held"),),
        parents=(),
        declared_generation=0,
        birth_custody=BirthCustody.HELD.value,
    )
    assert genome.birth_custody == "Held"
    assert genome.authority_effect is None


def test_workflow_quotient_enforces_c10_and_op18_ports() -> None:
    s_purge = WorkflowStageSpec(
        op_id="purge",
        op_kind="shift",
        input_colour="Code",
        output_colour="Code.purged",
        instruction_or_checker_id="chk-purge",
        idempotent=False,
    )
    s_idem = WorkflowStageSpec(
        op_id="normalize_purged",
        op_kind="projector",
        input_colour="Code.purged",
        output_colour="Code.purged",
        instruction_or_checker_id="chk-norm",
        idempotent=True,
    )
    s_hash = WorkflowStageSpec(
        op_id="hash",
        op_kind="shift",
        input_colour="Code.purged",
        output_colour="Ledger.source_hashes",
        instruction_or_checker_id="chk-hash",
        idempotent=False,
    )
    rcpt = OperationalWorkflowQuotient.validate_and_reduce_c10_stages(
        (s_purge, s_idem, s_idem, s_hash)
    )
    assert rcpt.accepted is True
    assert rcpt.code == "OPERATIONAL_WORKFLOW_QUOTIENT_C10"
    assert rcpt.authority_effect is None
    assert rcpt.authorized_by is None
    assert rcpt.payload[0] == ("reduced_op_ids", ("purge", "normalize_purged", "hash"))

    # Even though Audit.hype_hits and Audit.verdict both erase to Audit, exact port mismatch refuses.
    a = WorkflowStageSpec("a", "shift", "Code", "Audit.hype_hits", "chk-a", False)
    b = WorkflowStageSpec("b", "shift", "Audit.verdict", "Ledger", "chk-b", False)
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        OperationalWorkflowQuotient.validate_and_reduce_c10_stages((a, b))

    undeclared = WorkflowStageSpec("bad", "shift", "Spec", "Code", "chk-bad", False)
    with pytest.raises(ValueError, match="OI2_PORT"):
        OperationalWorkflowQuotient.validate_and_reduce_c10_stages((undeclared,))
