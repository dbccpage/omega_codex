"""Run the historical and caller-bound controllers on the same pinned inputs."""

import argparse
import json
import subprocess
import sys
import tempfile
from dataclasses import replace
from pathlib import Path


REVISION = "8050c66900899771766f33e8f5fdd200b7dd9120"
HERE = Path(__file__).resolve().parent


def load_bridge(pfp, directory):
    # Keep the original fully qualified dataclass names used by domain_digest.
    # The upstream serialization facade also imports an unavailable BytePayload.
    for rel in ("pfp/infrastructure/adapters/retained_profile_cec_bridge.py",
                "pfp/infrastructure/serialization/canonical.py",
                "pfp/domain/shared_kernel/canonical.py", "pfp/domain/exceptions.py"):
        path = directory / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(subprocess.check_output(["git", "-C", str(pfp), "show", f"{REVISION}:{rel}"]))
    (directory / "pfp/__init__.py").touch()
    (directory / "pfp/infrastructure/serialization/__init__.py").write_text(
        "from .canonical import CanonicalizationError, domain_digest\n", encoding="utf-8")
    sys.path.insert(0, str(directory))
    import controller
    return controller


def check(actual, expected, name):
    if actual != expected:
        raise AssertionError(f"{name}: expected {expected!r}, got {actual!r}")


def run(corrected):
    b = corrected.bridge
    states = ("a", "b")
    pair = (states,)

    def observer(carrier, name, signature, profiles):
        return b.ObserverPresentationV1(
            carrier.primitive_id, name, signature,
            tuple(b.ProfileRowV1(s, p) for s, p in zip(states, profiles, strict=True)),
            tuple(b.TransitionRowV1(op, s, s) for op in signature for s in states), pair)

    primitive = b.PrimitiveCarrierV1("P", states, (b.RetainedDiffV1("a", "b", "w"),))
    parent = b.BridgeProblemV1(primitive, observer(primitive, "S", ("s",), (("s",), ("s",))))
    other = replace(parent, observer=replace(parent.observer, signature_id="other"))
    extended = replace(primitive, carrier_id="Q")
    presentation = observer(extended, "T", ("s", "u"), (("s",), ("u",)))

    def child(problem):
        orbits = b.demand_orbits(problem)
        check(len(orbits), 1, "active orbit")
        proposal = b.ConservativeExtensionProposalV1(
            problem.problem_id, extended, presentation, tuple(b.StateMapRowV1(s, s) for s in states),
            tuple(b.RetractionRowV1(s, s) for s in states), (b.SignatureMapRowV1("s", "s"),),
            (b.RetractionRowV1("s", "s"), b.RetractionRowV1("u", "s")), (orbits[0].orbit_id,), "fixture")
        return b.CECChildPacketV1(problem, orbits, proposal)

    packet, foreign = child(parent), child(other)
    receipt, foreign_receipt = map(b.evaluate_cec_child_packet, (packet, foreign))
    repair = b.SameLevelRepairCandidateV1(
        parent.problem_id, "P", "S", (b.ProfileRowV1("a", ()), b.ProfileRowV1("b", ("s",))),
        receipt.resolved_orbit_ids, "fixture")

    def terminal(model, problem, repairs, children, same_complete, cec_complete, ids=None):
        ex = b.SearchExhaustionV1(same_complete, cec_complete, tuple(c.candidate_id for c in repairs),
                                  tuple(dict.fromkeys(c.packet_id for c in children)) if ids is None else ids)
        return model.terminalize_declared_search(problem, repairs, children, ex)

    def label(result):
        return result.code.value if type(result) is b.TypedRefusal else type(result).__name__

    fixtures = {
        "no_demand": (replace(parent, observer=replace(parent.observer, protected_pairs=())), (), (), True, True),
        "incomplete": (parent, (), (), False, True),
        "exhausted": (parent, (), (), True, True),
        "repair_priority": (parent, (repair,), (packet,), False, False),
        "replayed_child": (parent, (), (packet,), True, False),
        "missing_same_level_exhaustion": (parent, (), (packet,), False, True),
        "different_outer_problem": (other, (), (packet,), True, False),
    }
    frozen = json.loads((HERE.parent / "controller-fixtures.json").read_text(encoding="utf-8"))
    check({name: label(terminal(b, *inputs)) for name, inputs in fixtures.items()}, frozen, "historical verdicts")
    for name, inputs in fixtures.items():
        result = terminal(corrected, *inputs)
        expected = "INCOMPLETE_SEARCH_EVIDENCE" if name == "different_outer_problem" else frozen[name]
        check(label(result), expected, name)
        print(f"{name}: {frozen[name]} -> {expected}")

    for p, c, r in ((parent, packet, receipt), (other, foreign, foreign_receipt)):
        check(b.replay_cec_child_packet(c, r), True, "independent source replay")
        check(corrected.replay_child_for(p, c, r), True, "matching caller and receipt")
    check(corrected.replay_child_for(replace(parent, observer=replace(parent.observer)), packet, receipt),
          True, "equal reconstructed caller")
    changed = replace(parent.observer.transitions[0], result="b")
    same_labels = replace(parent, observer=replace(parent.observer, transitions=(changed, *parent.observer.transitions[1:])))
    check(same_labels.problem_id == parent.problem_id, False, "different transition table")
    check(corrected.replay_child_for(same_labels, packet, receipt), False, "same display IDs, different caller value")
    check(corrected.replay_child_for(other, packet, receipt), False, "valid child from foreign problem")
    check(corrected.replay_child_for(parent, packet, foreign_receipt), False, "substituted receipt")
    check(corrected.replay_child_for(parent, packet, replace(receipt, packet_id=foreign.packet_id)),
          False, "modified packet digest")
    rejected = replace(packet, proposal=replace(packet.proposal, parent_problem_id=other.problem_id))
    rejection = b.evaluate_cec_child_packet(rejected)
    check(rejection.accepted, False, "source rejected the mismatched proposal")
    check(b.replay_cec_child_packet(rejected, rejection), True, "truthful rejection replays")
    check(corrected.replay_child_for(parent, rejected, rejection), False, "rejected receipt cannot pass")
    for inputs in ((None, packet, receipt), (parent, None, receipt), (parent, packet, None)):
        check(corrected.replay_child_for(*inputs), False, "missing caller, packet or receipt")

    second = replace(packet, parent_event_id="second")
    second_receipt = b.evaluate_cec_child_packet(second)
    check(receipt.packet_id == second_receipt.packet_id, False, "distinct packet receipts")
    check(corrected.replay_child_for(parent, second, receipt), False, "same caller, wrong packet receipt")
    batch = terminal(corrected, parent, (), (foreign, second, packet, second, foreign), True, False)
    check(batch.evaluations, (second_receipt, receipt), "mixed family order and duplicate packets")
    complete_foreign = (parent, (), (foreign,), True, True)
    check(label(terminal(b, *complete_foreign)), "ConservativeExtensionProposal",
          "historical foreign child under complete exhaustion")
    check(label(terminal(corrected, parent, (), (foreign, foreign), True, True)),
          "INCOMPLETE_SEARCH_EVIDENCE", "duplicate foreign packets cannot certify exhaustion")
    check(label(terminal(corrected, *complete_foreign)), "NO_ADMISSIBLE_RESPONSE",
          "foreign-only declared family exhausted")
    check(label(terminal(corrected, parent, (), (foreign,), True, True, ids=())),
          "INCOMPLETE_SEARCH_EVIDENCE", "foreign packet still counts toward exhaustion")
    print("Caller, packet, receipt, mixed-family and exhaustion controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pfp", type=Path, help="local PFP Git repository containing the pinned revision")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(load_bridge(args.pfp.resolve(), Path(tmp)))
