"""Fresh-interpreter type-admission probe; never a semantic or native verdict."""
from __future__ import annotations

import json
from pathlib import Path
import sys


def main() -> int:
    root = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(root))
    from omega_engine_governance.contracts.ddc_packets import (
        CochainComplexData, DDAPacketTypeError, FidelityPacket,
        ObstructionDescentPacket, ProposalEnvelope, assert_packet_type_separation,
    )

    pe = ProposalEnvelope("p", "f", "0" * 64, "1" * 64, "fixture://p")
    fp = FidelityPacket(pe, "fixture", False, False, "unverified fixture")
    odp = ObstructionDescentPacket("o", CochainComplexData([], [], {}), "fixture")

    class ChildProposal(ProposalEnvelope):
        pass

    class SpoofProposal:
        @property
        def __class__(self):
            return ProposalEnvelope

    class NoAttributeAccess:
        def __getattribute__(self, name):
            raise RuntimeError("TYPE_FENCE_READ_UNTRUSTED_ATTRIBUTE")

    cases = [
        ("valid_exact_types", (pe, fp, odp), None),
        ("missing_proposal", (None, fp, odp), "proposal"),
        ("missing_fidelity", (pe, None, odp), "fidelity"),
        ("missing_obstruction", (pe, fp, None), "obstruction"),
        ("alias_roles", (pe, pe, odp), "fidelity"),
        ("swapped_roles", (pe, odp, fp), "fidelity"),
        ("subclass", (ChildProposal("p", "f", "0"*64, "1"*64, "fixture://p"), fp, odp), "proposal"),
        ("spoofed_class", (SpoofProposal(), fp, odp), "proposal"),
        ("no_attribute_access", (NoAttributeAccess(), fp, odp), "proposal"),
    ]
    rows = []
    for name, args, role in cases:
        try:
            returned = assert_packet_type_separation(*args)
        except DDAPacketTypeError as error:
            matched = (
                role is not None and error.role == role
                and error.code == "DDA_PACKET_TYPE_MISMATCH"
                and error.authority_effect == "None"
                and str(error) == "DDA_PACKET_TYPE_MISMATCH:" + role
            )
            rows.append({"case": name, "matched": matched, "role": error.role,
                         "code": error.code, "accepted": False})
        else:
            rows.append({"case": name, "matched": role is None and returned is None,
                         "accepted": True})
    if "--consumer" in sys.argv[2:]:
        from omega_engine.crates.discrete_deformation_algebra.pfp import PfpFrontendEngine
        engine = PfpFrontendEngine()
        actual = engine.verify_proposal(pe, "trusted local fixture")
        rows.append({"case": "consumer_exact_type", "matched": (
            type(actual) is FidelityPacket and actual.proposal_envelope is pe
            and actual.authority_effect == "None")})
        for name, value in (("consumer_subclass", cases[6][1][0]),
                            ("consumer_no_attribute_access", NoAttributeAccess())):
            try:
                engine.verify_proposal(value, NoAttributeAccess())
            except DDAPacketTypeError as error:
                matched = (error.role == "proposal"
                           and error.code == "DDA_PACKET_TYPE_MISMATCH")
            else:
                matched = False
            rows.append({"case": name, "matched": matched})
    failed = [row["case"] for row in rows if not row["matched"]]
    print(json.dumps({
        "schema": "omega.dda-packet-type-probe.v2", "authority_effect": "None",
        "optimization": sys.flags.optimize, "observations": rows, "failures": failed,
        "status": "TYPE_FENCE_ENFORCED" if not failed else "FENCE_FAILURE",
    }, sort_keys=True))
    # No assert: the probe's own verdict must survive -O and -OO too.
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
