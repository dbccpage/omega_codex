"""U2 -- terminal-status normalization (spine §3.1-3.3).

Surjection onto {Certificate, Refusal, Repair, OracleNeeded}, first-match policy
table, and the contradiction-repair step. FIREWALL: a Certificate terminal is an
evidence certificate, NOT Omega authority.
"""

from omega_mvp import (
    Seed,
    Packet,
    Terminal,
    TerminalOutcome,
    ValidatorReport,
    normalize_terminal,
    terminalize_substatus,
    repair_on_contradiction,
    certify_text,
    public_certificate,
)


# §3.1 surjection: all four terminals are reachable from sub-statuses.
def test_substatus_surjection_covers_all_terminals():
    assert terminalize_substatus("ValidCertificate").terminal is Terminal.CERTIFICATE
    assert terminalize_substatus("MalformedPacket").terminal is Terminal.REFUSAL
    assert terminalize_substatus("Suboptimal").terminal is Terminal.REPAIR
    assert (
        terminalize_substatus("UnsupportedSemantics").terminal is Terminal.ORACLE_NEEDED
    )
    reached = {
        terminalize_substatus(s).terminal
        for s in (
            "ValidCertificate",
            "MalformedPacket",
            "Suboptimal",
            "UnsupportedSemantics",
        )
    }
    assert reached == set(Terminal)  # surjective onto the full terminal set


# §3.3 row 1: parse/schema error -> Refusal (highest priority).
def test_table_row1_parse_error_refusal():
    out = normalize_terminal(ValidatorReport(parse_error=True))
    assert out.terminal is Terminal.REFUSAL


# §3.3 row 2: unsupported semantics WITH oracle route -> OracleNeeded.
def test_table_row2_oracle_needed_routed():
    out = normalize_terminal(
        ValidatorReport(unsupported_semantics=True, oracle_route=True)
    )
    assert out.terminal is Terminal.ORACLE_NEEDED


# §3.3 row 3: evidence ceiling exceeded -> Repair.
def test_table_row3_ceiling_exceeded_repair():
    out = normalize_terminal(ValidatorReport(evidence_ceiling_exceeded=True))
    assert out.terminal is Terminal.REPAIR


# §3.3 row 7: local green + global green + claim ok -> Certificate.
def test_table_row7_certificate():
    out = normalize_terminal(
        ValidatorReport(local_green=True, global_green=True, terminal_claim_ok=True)
    )
    assert out.terminal is Terminal.CERTIFICATE


# Corollary: a repairable violation cannot bypass to Certificate (first-match).
def test_certificate_cannot_bypass_repair_rows():
    out = normalize_terminal(
        ValidatorReport(
            tie_policy_missing=True,
            local_green=True,
            global_green=True,
            terminal_claim_ok=True,
        )
    )
    assert out.terminal is Terminal.REPAIR  # row 5 wins over row 7


# §3.3 row 8 fallback: unmatched with oracle route -> OracleNeeded.
def test_table_row8_fallback_oracle_route():
    out = normalize_terminal(ValidatorReport(oracle_route=True))
    assert out.terminal is Terminal.ORACLE_NEEDED


# §3.3 row 8 fallback: unmatched without oracle route -> Refusal.
def test_table_row8_fallback_no_oracle():
    out = normalize_terminal(ValidatorReport())
    assert out.terminal is Terminal.REFUSAL


# §3.2 contradiction-repair: a known conflict -> Repair(TerminalStatusMismatch).
def test_contradiction_maps_to_repair():
    out = repair_on_contradiction(False, ["ValidCertificate", "MalformedPacket"])
    assert isinstance(out, TerminalOutcome)
    assert out.terminal is Terminal.REPAIR
    assert "TerminalStatusMismatch" in out.detail
    # Consistent state => no repair injected.
    assert repair_on_contradiction(True, ["ValidCertificate"]) is None


# FIREWALL: a Certificate terminal never mints authority on the hot path.
def test_certificate_terminal_is_not_authority():
    cert = certify_text(
        "The integral equals pi/4. Evidence: substitution.",
        input_id="cert-fw",
        kind="llm_response",
    )
    assert cert.authority.is_auth is False
    # Normalizing to a Certificate terminal does not change the auth firewall.
    out = normalize_terminal(
        ValidatorReport(local_green=True, global_green=True, terminal_claim_ok=True)
    )
    assert out.terminal is Terminal.CERTIFICATE
    assert cert.authority.is_auth is False


# FIREWALL: fidelity-gated certify path keeps is_auth False on a violation.
def test_fidelity_gated_path_keeps_auth_false():
    seed = Seed(
        family="lp",
        instance="i",
        carrier="R3",
        terminal_target=frozenset({"Certificate"}),
    )
    bad_packet = Packet(
        family="graph",
        instance="i",
        carrier="R3",  # clause-1 violation
        terminal_target=frozenset({"Certificate"}),
    )
    cert = certify_text(
        "solve it on domain Omega with viscosity nu and a norm",
        input_id="fid-fw",
        seed=seed,
        packet=bad_packet,
    )
    assert cert.authority.is_auth is False
    assert public_certificate(cert)["authority"]["is_authoritative"] is False
    assert any(v.startswith("fidelity:") for v in cert.qm.violations)
