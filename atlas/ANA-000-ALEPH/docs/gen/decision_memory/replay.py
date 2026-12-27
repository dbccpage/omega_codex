"""Disposable Unpointed integration study. Requires the Anomalon Woland Python package and native host."""

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from argparse import Namespace
from dataclasses import dataclass, replace
from pathlib import Path
from tempfile import TemporaryDirectory

import yaml
from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.entrypoints.researcher_cli import _swarm
from omega_engine_woland.infrastructure.researcher.native_research_host import NativeResearchLoopHost


RUN = "U0_TEST"
CLAIM = "OBJECTION_FIELDS"
TARGET = "disposable-checkout"
GRAPH = {"source": [], "candidate": [], "policy": [], "question": [],
         "finding": ["source", "candidate", "policy", "question"],
         "liv": ["finding"], "tom": ["finding"], "grant": [],
         "decision": ["liv", "tom", "finding", "grant"]}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def value(reply):
    if isinstance(reply, Err):
        raise ValueError(f"{reply.error.code}: {reply.error.message}")
    return reply.value


def wire(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode()


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def bindings(root):
    return {node: digest((root / node).read_bytes()) for node in ("source", "candidate", "policy")}


def study_loop(root, pack):
    return _swarm(root, Namespace(workflow_dir=str(pack), command="submit"))


def response(pack, stage, question):
    schema = json.loads((pack / "contracts" / f"response_p_research_{stage:02}.schema.json").read_bytes())
    sections = schema["properties"]["sections"]["prefixItems"]
    return {"derived_under_policy": "SPK-001",
            "summary": {"narrowest_defensible_thesis": question,
                        "evidence_scope": "One supplied schema for stage-six objection rows.",
                        "next_concrete_test": "Inspect the required keys in the actual schema."},
            "sections": [{"name": s["properties"]["name"]["const"], "rows": []} for s in sections],
            "process_integrity": {"seed_allows_theory_refutation": True, "should_continue": True}}


def inspect_schema(root, question):
    schema = json.loads((root / "source").read_bytes())
    required = json.loads((root / "policy").read_bytes())
    sections = schema["properties"]["sections"]["prefixItems"]
    names, = [s["properties"]["rows"]["items"]["required"] for s in sections
              if s["properties"]["name"]["const"] == "objections"]
    candidate = json.loads((root / "candidate").read_bytes())
    return (question == "Does every stage-six objection require " + " and ".join(required) + "?"
            and candidate["summary"]["narrowest_defensible_thesis"] == question
            and all(field in names for field in required))


def prepare(root, pack, required, *, evidence_ref=None):
    root.mkdir()
    question = "Does every stage-six objection require " + " and ".join(required) + "?"
    shutil.copyfile(pack / "contracts/response_p_research_06.schema.json", root / "source")
    (root / "policy").write_bytes(wire(required))
    (root / "candidate").write_bytes(wire(response(pack, 4, question)))
    loop = study_loop(root, pack)
    mission = yaml.safe_load((pack / "examples/mission.yaml").read_bytes())
    mission.update(run_id=RUN, original_question=question, required_claim_ids=[CLAIM],
                   done_predicates=[CLAIM], verifier_routes={CLAIM: "inspect_schema"})
    value(loop.start(mission))
    execute_round(root, pack, question, evidence_ref=evidence_ref)
    return question


def execute_round(root, pack, question, *, evidence_ref=None):
    captured = bindings(root)
    loop = study_loop(root, pack)
    value(loop.begin_round(RUN, captured["source"]))
    finding = inspect_schema(root, question)
    evidence = wire({"question": question, "bindings": captured, "pass": finding})
    evidence_path = f"finding-{hashlib.sha256(evidence).hexdigest()}.json"
    (root / evidence_path).write_bytes(evidence)
    for stage in range(1, 9):
        if stage == 5:
            value(loop.evaluate(RUN, [{"check_id": CLAIM, "status": "PASS" if finding else "FAIL",
                                       "evidence_refs": [evidence_path if evidence_ref is None else evidence_ref]}],
                                captured["policy"]))
        else:
            raw = (root / "candidate").read_bytes() if stage == 4 else wire(response(pack, stage, question))
            submitted = value(loop.submit(RUN, stage=stage, attempt=1, raw=raw))
            require(submitted.accepted, f"Stage {stage} refused: {submitted.violations}")
    state = value(loop.status(RUN)).checkpoint["state"]
    require(state["frozen_sha256"] == captured["candidate"], "Wrong candidate frozen")
    return finding


@dataclass(frozen=True)
class Key:
    question: str
    candidate: str
    source: str
    policy: str
    target: str = TARGET
    terms: str = "current Liv and Tom; matching finding and test grant; shared allowance"


class Sheet:
    def __init__(self):
        self.entries = []
        self.current = {}

    def receive(self, participant, key, raw):
        event = json.loads(raw)
        if event == {"statement": "keep"}:
            return self.file(participant, key)
        require(isinstance(event, dict) and set(event) == {"statement", "cite"}
                and event["statement"] == "withdraw" and type(event["cite"]) is int,
                "Malformed endorsement event")
        return self.file(participant, key, event["cite"])

    def file(self, participant, key, cite=None):
        require(participant in ("liv", "tom"), "Unknown reviewer")
        slot = participant, key
        if cite is not None:
            require(type(cite) is int and self.current.get(slot) == cite, "Withdrawal must cite current keep")
        entry = len(self.entries)
        self.entries.append((participant, key, cite))
        self.current[slot] = entry if cite is None else None
        return entry


def check_citations(key):
    keep = wire({"statement": "keep"})
    cite_zero = wire({"statement": "withdraw", "cite": 0})
    forward, reverse = Sheet(), Sheet()
    for sheet, order in ((forward, ("liv", "tom")), (reverse, ("tom", "liv"))):
        for person in order:
            sheet.receive(person, key, keep)
    require(forward.receive("liv", key, cite_zero) == 2, "Withdrawal must consume ID 2")
    require(forward.receive("liv", key, keep) == 3, "Replacement keep must receive ID 3")
    for sheet, case, event in ((reverse, key, cite_zero), (forward, key, cite_zero),
                               (forward, replace(key, target="other"), wire({"statement": "withdraw", "cite": 3})),
                               (forward, key, wire({"statement": "withdraw", "cite": True}))):
        before = (list(sheet.entries), dict(sheet.current))
        try:
            sheet.receive("liv", case, event)
        except ValueError:
            require(before == (sheet.entries, sheet.current), "Rejected filing changed the sheet")
        else:
            raise ValueError("Accepted a stale, foreign or malformed citation")


def observed_changes(original, current, question, previous_keeps, sheet, grants):
    changed = {node for node, binding in current.items() if binding != getattr(original, node)}
    changed.update(person for (person, key), prior in previous_keeps.items()
                   if sheet.current.get((person, key)) != prior)
    if question != original.question:
        changed.add("question")
    if original not in grants:
        changed.add("grant")
    return changed


def plan(host, changes):
    return value(host._invoke("research_invalidated", graph=GRAPH, changed=sorted(changes),
                              question_or_policy_changed=bool(changes & {"question", "policy"}),
                              local_patch="candidate" in changes))


def route(root, pack, current):
    observation = {"accounted_critic_objections": True, "current_candidate_sha256": current["candidate"],
                   "current_source_sha256": current["source"], "current_checker_policy_sha256": current["policy"]}
    result = value(study_loop(root, pack).route(RUN, observation))
    disposition = result.terminal or result.output["disposition"]
    checks = result.checkpoint["state"]["checks"]
    check, = [item for item in checks if item["check_id"] == CLAIM]
    return disposition, check["evidence_refs"] if check["status"] == "PASS" else []


def apply_test(root, key, granted, sheet, routed, requests, *, lose_ack=False):
    disposition, refs = routed
    if disposition != "Verified" or key not in granted or key.target != TARGET:
        return "WITHHELD"
    evidence = wire({"question": key.question, "pass": True,
                     "bindings": {n: getattr(key, n) for n in ("source", "candidate", "policy")}})
    if refs != [f"finding-{hashlib.sha256(evidence).hexdigest()}.json"]:
        return "WITHHELD"
    reference = root / refs[0]
    if not reference.is_file() or reference.read_bytes() != evidence:
        return "WITHHELD"
    if any(sheet.current.get((person, key)) is None for person in ("liv", "tom")):
        return "WITHHELD"
    if any(type(n) is not int or n < 0 for n in requests) or sum(requests) > 3:
        return "WITHHELD"
    effect = root / "applied-test-record"
    expected = wire({"case": vars(key), "requests": requests})
    try:
        with effect.open("xb") as out:
            out.write(expected)
    except FileExistsError:
        return reconcile(root, key, requests)
    return "ACK_MISSING" if lose_ack else "APPLIED"


def reconcile(root, key, requests):
    effect = root / "applied-test-record"
    expected = wire({"case": vars(key), "requests": requests})
    return "RECONCILED" if effect.is_file() and effect.read_bytes() == expected else "UNRESOLVED"


def run(work, pack):
    baseline = work / "baseline"
    question = prepare(baseline, pack, ["candidate_sha256"])
    finding_path, = baseline.glob("finding-*.json")
    finding = json.loads(finding_path.read_bytes())
    require(finding["pass"], "Expected a positive schema finding")
    original = Key(question, **finding["bindings"])
    check_citations(original)
    host = NativeResearchLoopHost(pack)
    results = {}
    for name in ("current", "liv_withdraws", "both_withdraw", "liv_reendorses",
                 "both_then_liv", "candidate_changes", "source_changes", "policy_changes",
                 "grant_revoked", "wrong_target", "shared_allowance", "missing_ack", "bad_evidence",
                 "concern_only", "question_revision", "wrong_reference"):
        root = work / name
        if name == "wrong_reference":
            prepare(root, pack, ["candidate_sha256"], evidence_ref="source")
            require((root / finding_path.name).read_bytes() == finding_path.read_bytes(),
                    "Expected the correct unreferenced finding to remain available")
        else:
            shutil.copytree(baseline, root)
        sheet = Sheet()
        liv = sheet.receive("liv", original, b'{"statement":"keep"}')
        tom = sheet.receive("tom", original, b'{"statement":"keep"}')
        starting_keeps = dict(sheet.current)
        grants = {original}
        current_question = question
        if name in {"liv_withdraws", "both_withdraw", "liv_reendorses", "both_then_liv"}:
            sheet.receive("liv", original, wire({"statement": "withdraw", "cite": liv}))
        if name in {"both_withdraw", "both_then_liv"}:
            sheet.receive("tom", original, wire({"statement": "withdraw", "cite": tom}))

        if name in {"liv_reendorses", "both_then_liv"}:
            sheet.receive("liv", original, b'{"statement":"keep"}')
        if name == "grant_revoked":
            grants.clear()
        if name == "candidate_changes":
            candidate = json.loads((root / "candidate").read_bytes())
            candidate["summary"]["next_concrete_test"] += " Inspect again."
            (root / "candidate").write_bytes(wire(candidate))
        if name == "source_changes":
            schema = json.loads((root / "source").read_bytes())
            objection, = schema["properties"]["sections"]["prefixItems"]
            objection["properties"]["rows"]["items"]["required"].remove("candidate_sha256")
            (root / "source").write_bytes(wire(schema))
        if name == "policy_changes":
            (root / "policy").write_bytes(wire(["candidate_sha256", "repair_test"]))
        if name == "bad_evidence":
            (root / finding_path.name).write_bytes(b"{}")
        revision_grants = set()
        if name in {"question_revision", "concern_only"}:
            correction = {"speaker": "liv", "fields": ["candidate_sha256", "repair_test"],
                          "question": "Does every stage-six objection require candidate_sha256 and repair_test?"}
            (root / "correction.json").write_bytes(wire(correction))
            if name == "question_revision":
                revision_grants.add((original, correction["question"]))
        if (root / "correction.json").exists():
            recorded = json.loads((root / "correction.json").read_bytes())
            if (original, recorded["question"]) in revision_grants:
                current_question = recorded["question"]

        now = bindings(root)
        changes = observed_changes(original, now, current_question, starting_keeps, sheet, grants)
        repair = plan(host, changes)
        expected_plan = ("EXPLICIT_REVISION_REQUIRED" if changes & {"question", "policy"} else
                         "NEW_CANDIDATE_AND_RECHECK" if "candidate" in changes else
                         "INVALIDATE_TRANSITIVE_DEPENDENTS" if changes else "PRESERVE_WITH_FRESH_BINDING")
        require(repair["route"] == expected_plan, (name, repair))
        if changes == {"liv"}:
            require(set(repair["invalidated"]) == {"liv", "decision"}, repair)
        key = Key(current_question, **now, target="production" if name == "wrong_target" else TARGET)
        routed = route(root, pack, now)
        disposition, refs = routed
        if name == "wrong_reference":
            require(refs == ["source"], "Native evaluation lost its supplied reference")
        if name in {"candidate_changes", "policy_changes", "source_changes"}:
            require(disposition == "InvalidateAndRecheck", (name, disposition))
        else:
            require(disposition == "Verified", (name, disposition))
        if repair["route"] == "EXPLICIT_REVISION_REQUIRED":
            outcome = "REVISION_REQUIRED"
        else:
            requests = [2, 2] if name == "shared_allowance" else [2]
            outcome = apply_test(root, key, grants, sheet, routed, requests, lose_ack=name == "missing_ack")
        expected = {"current": "APPLIED", "liv_reendorses": "APPLIED", "concern_only": "APPLIED", "missing_ack": "ACK_MISSING",
                    "question_revision": "REVISION_REQUIRED", "policy_changes": "REVISION_REQUIRED"}
        require(outcome == expected.get(name, "WITHHELD"), (name, outcome))
        require((root / "applied-test-record").exists() == (outcome in {"APPLIED", "ACK_MISSING"}), name)
        if name == "missing_ack":
            require(reconcile(root, key, [2]) == "RECONCILED", name)
            require(reconcile(root, key, [1]) == "UNRESOLVED", "Different effect misidentified")
        if name in {"candidate_changes", "source_changes"}:
            passed_again = execute_round(root, pack, question)
            rechecked = route(root, pack, bindings(root))
            require(passed_again == (name == "candidate_changes"), "Recheck ignored changed bytes")
            require(rechecked[0] == ("Verified" if passed_again else "OpenObstruction"), rechecked)
            require(apply_test(root, key, grants, sheet, rechecked, [2]) == "WITHHELD",
                    "New case reused the old authorization")
        results[name] = {"repair": repair["route"], "finding": disposition, "effect": outcome}
        if name in {"candidate_changes", "source_changes"}:
            results[name]["recheck"] = rechecked[0]
        if name == "missing_ack":
            results[name]["reconciled"] = True
    revised = work / "revised"
    revision = json.loads((work / "question_revision" / "correction.json").read_bytes())
    new_question = prepare(revised, pack, revision["fields"])
    require(new_question == revision["question"] and inspect_schema(revised, new_question),
            "Revised finding missing")
    require(route(revised, pack, bindings(revised))[0] == "Verified", "Revised round failed")
    require(json.loads(finding_path.read_bytes()) == finding, "Original finding mutated")
    require(plan(host, {"unknown"})["route"] == "CONSERVATIVE_FULL_RECOMPUTE", "Unknown dependency")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pack", type=Path, help="Anomalon tests/fixtures/research_pack_v1")
    parser.add_argument("--work", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.work:
        print(json.dumps(run(args.work, args.pack.resolve()), indent=2))
    else:
        # Some Woland ports retain SQLite handles until process exit on Windows.
        with TemporaryDirectory(prefix="Unpointed-woland-") as tmp:
            subprocess.run([sys.executable, "-B", __file__, str(args.pack.resolve()), "--work", tmp],
                           check=True)
