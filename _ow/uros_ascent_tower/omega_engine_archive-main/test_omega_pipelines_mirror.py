"""Smoke tests: Python omega_pipelines mirrors the Rust crate surface."""

from omega_pipelines import (
    finite_lambda_adapter,
    gtlanf,
    gtoc_gtla,
    kleisli,
    loop_step,
    pipeline,
)
from omega_runtimes import omega_runtime as runtime
from omega_types.refusal import Refusal


def test_kleisli_short_circuits_on_refusal():
    def ok(x: int):
        return x + 1

    def refuse(_x: int):
        return Refusal("stop")

    def boom(_x: int):
        raise AssertionError("downstream must not run")

    composed = kleisli.then(ok, kleisli.then(refuse, boom))
    out = composed(1)
    assert isinstance(out, Refusal)
    assert out.reason == "stop"


def test_pi_sharp_composes_five_stages():
    def rho(p: pipeline.Proposal):
        return pipeline.Sector(f"r:{p.value}")

    def eta(s: pipeline.Sector):
        return pipeline.Realized(f"e:{s.value}")

    def descent(r: pipeline.Realized):
        return pipeline.DescentAssigned(f"d:{r.value}")

    def verify(d: pipeline.DescentAssigned):
        return pipeline.VerifiedFiber("ok")

    def tau(v: pipeline.VerifiedFiber):
        return pipeline.TerminalKind("scoped_negative", v.terminal)

    run = pipeline.pi_sharp(rho, eta, descent, verify, tau)
    result = run(pipeline.Proposal("p"))
    assert isinstance(result, pipeline.TerminalKind)
    assert result.label == "ok"


def test_gtlanf_is_idempotent_on_payload():
    class NormStr:
        def __init__(self, s: str):
            self.s = s

        def normalize(self):
            return NormStr(self.s.strip().lower())

        def __eq__(self, other):
            return isinstance(other, NormStr) and self.s == other.s

    claim = gtlanf.FinClaim(terminal="Refused", payload=NormStr("  AbC  "))
    once = gtlanf.complete_t(claim)
    twice = gtlanf.complete_t(once)
    assert once.payload == twice.payload
    assert once.terminal == "Refused"


def test_gtoc_bind_and_evaluate_are_evidence_only():
    binding = gtoc_gtla.bind_domain_evidence("demo", b"carrier", b"evidence")
    assert binding.carrier_hash
    ev = gtoc_gtla.evaluate_exact(
        gtoc_gtla.GtocExactInput(
            carrier_manifest=b"carrier",
            evidence_manifest=b"evidence",
            namespace="demo",
        )
    )
    assert ev.authority_effect == "None"
    assert ev.replay_hex


def test_loop_step_refuses_phi1_increase():
    row = loop_step.TerminalizedRow(
        manifest_hash_hex="aa",
        phi1="1",
        gamma2="0",
        face="f",
    )
    cand = loop_step.MetaCandidate(proposed_phi1_delta="1.5", face="f")
    out = loop_step.loop_step(row, cand)
    assert isinstance(out, Refusal)


def test_runtime_refuses_authority_request():
    packet = runtime.ProblemPacket.from_prompt(
        "hello",
        carrier="c",
        regime="r",
        observer="o",
        budgets=runtime.OmegaBudgets(1, 1),
        permitted_operators=["op"],
        requested_effect=runtime.RequestedEffect.Authority,
    )
    assert packet is not None
    result = runtime.run_omega(packet)
    assert result.terminal == runtime.OmegaTerminal.Refused
    assert result.authority_effect == runtime.AuthorityEffect.None_


def test_finite_lambda_schema_matches_rust_crate_name():
    assert finite_lambda_adapter.SCHEMA_V1.startswith("omega_pipelines::")
    assert "omega_pipeline::" not in finite_lambda_adapter.SCHEMA_V1
