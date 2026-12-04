# -*- coding: utf-8 -*-
"""Recompute the rewrite receipts and the response-schema fences for this packet."""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[5] / "atlas" / "archive" / "007_computation_and_information" / "000_from_u0_to_computation" / "docs" / "pfp_classical_computation"
LAM = "\u039b"
DEMO = "z_jhc_classical_computation"
QUESTION = "What is a classical computation?\n"
BANNED = (
    "priced sequence of finite local rewrites",
    "boolOrMonoid",
    "natAddMonoid",
    "fnModel",
    "bqModel",
    "BoundaryProjectionBridge",
    "HistoryEqv",
    "tape-and-head",
    "Church-Turing",
    "von Neumann",
)
REQUIRES = {
    1: [],
    2: [1],
    3: [1, 2],
    4: [2, 3],
    5: [2, 4],
    6: [2, 4, 5],
    7: [4, 5, 6],
    8: [5, 7],
    9: [1, 5, 7],
    10: [9],
    11: [9],
}
ROLE_TOKEN = {
    "task": "q",
    "constraint": "c",
    "context": "context",
    "output": "output",
    "unresolved": "unresolved",
}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load(path: Path) -> dict:
    return yaml.safe_load(path.read_text(encoding="utf-8"))


def fail(message: str) -> None:
    print(f"FAIL {message}")
    raise SystemExit(1)


def split_roles(prompt: str) -> list[tuple[str, str]]:
    if prompt.startswith("No model prompt is dispatched"):
        return [("unresolved", prompt)]
    decl = prompt.find("\nDeclaration. ")
    ctx = prompt.find("\nContext. ")
    out = prompt.find("\nOutput. ")
    if min(decl, ctx, out) < 0 or not (decl < ctx < out):
        fail("model user_prompt is missing Declaration / Context / Output spans")
    return [
        ("task", prompt[: decl + 1]),
        ("constraint", prompt[decl + 1 : ctx + 1]),
        ("context", prompt[ctx + 1 : out + 1]),
        ("output", prompt[out + 1 :]),
    ]


def wire_term(roles: list[str]) -> str:
    inner = "".join(f"<<{ROLE_TOKEN[role]}><s{i}>>" for i, role in enumerate(roles))
    return f"<<p><v1>{inner}>"


def main() -> None:
    packet = load(ROOT / "packet.yaml")
    if packet["status"] != "PLANNED" or packet["authority_effect"] != "None":
        fail("packet status or authority_effect")
    if packet["demo_id"] != DEMO or packet["model"] is not None:
        fail("demo_id or unbound model")
    shared = load(ROOT / "system_prompt.yaml")["system_prompt"]
    if not shared.startswith("[TWO-LEVEL PFP CONTRACT]"):
        fail("shared system prompt")

    rendered = packet["rendered_to_model"]
    hidden = set(packet["not_rendered_to_model"])
    for name in ("host/checker.yaml", "host/lift_decision.yaml", "rewriting/lineage.yaml"):
        if name not in hidden:
            fail(f"{name} must stay off the model prompt")
        if name in rendered:
            fail(f"{name} is listed as rendered")

    decision = load(ROOT / "host" / "lift_decision.yaml")
    if decision["decision"] != "PENDING" or decision["authorized_by"] is not None:
        fail("lift decision must start PENDING with authorized_by null")
    if decision["decision_enum"] != ["PENDING", "GRANT", "REFUSE"]:
        fail("human decision enum")

    seed = load(ROOT / "seed.yaml")
    if seed["question"] != "What is a classical computation?":
        fail("seed question")
    if seed["declaration"]["coefficient_profile"] != "none":
        fail("seed profile")

    lineage = load(ROOT / "rewriting" / "lineage.yaml")
    by_id = {entry["rewrite_id"]: entry for entry in lineage["entries"]}
    if len(by_id) != 11:
        fail("lineage count")

    stage_files = sorted((ROOT / "stages").glob("stage_*.yaml"))
    if len(stage_files) != 11:
        fail("stage file count")

    constraint_hash = None
    for path in stage_files:
        doc = load(path)
        keys = list(doc)
        if keys[:3] != ["system_prompt", "user_prompt", "response_schema"]:
            fail(f"{path.name} does not open with system, user, response")
        stage = doc["stage"]
        if doc["requires"] != REQUIRES[stage]:
            fail(f"stage {stage} requires")
        if not doc["system_prompt"].startswith(shared):
            fail(f"stage {stage} system prompt drifted from system_prompt.yaml")
        schema = doc["response_schema"]
        if schema["additionalProperties"] is not False:
            fail(f"stage {stage} schema is open")
        props = schema["properties"]
        if props["derived_under_policy"]["const"] != "SPK-001":
            fail(f"stage {stage} policy")
        if props["demo_id"]["const"] != DEMO or props["authority_effect"]["const"] != "None":
            fail(f"stage {stage} identity")
        modelish = doc["dispatch"] in {"model", "model_if_diagnostic", "held"}
        if modelish:
            status_enum = props["lift_request"]["properties"]["status"]["enum"]
            if status_enum != ["NONE", "PENDING_HOST"]:
                fail(f"stage {stage} lift enum")
            if "GRANT" in status_enum or props["disposition"]["enum"] != [
                "PROPOSAL",
                "LIFT_REQUEST",
                "TYPED_REFUSAL",
            ]:
                fail(f"stage {stage} disposition")
            if LAM not in props["glyph_tape"]["pattern"]:
                fail(f"stage {stage} tape alphabet")
        else:
            if "glyph_tape" in props or props.get("filled_by", {}).get("const") != "host":
                fail(f"stage {stage} host fence")
        if stage == 10 and props["authorized_by"]["const"] is not None:
            fail("stage 10 authorizes")

        prompt = doc["user_prompt"]
        raw = prompt.encode("utf-8")
        parts = split_roles(prompt)
        entry = by_id[doc["rewrite_id"]]
        if entry["prompt_sha256"] != sha256(raw) or entry["prompt_byte_length"] != len(raw):
            fail(f"{doc['rewrite_id']} sha or length")
        cursor = 0
        roles = []
        for span, symbol, (role, piece) in zip(entry["partition"]["spans"], entry["symbols"], parts):
            blob = piece.encode("utf-8")
            end = cursor + len(blob)
            if (span["start_byte"], span["end_byte"], span["role"]) != (cursor, end, role):
                fail(f"{doc['rewrite_id']} span {role}")
            sliced = raw[cursor:end]
            if sliced != blob or symbol["text_sha256"] != sha256(blob):
                fail(f"{doc['rewrite_id']} symbol {role}")
            roles.append(role)
            cursor = end
        if cursor != len(raw):
            fail(f"{doc['rewrite_id']} coverage")
        if entry["wire"]["term"] != wire_term(roles):
            fail(f"{doc['rewrite_id']} wire")
        if roles[0] == "task" and parts[0][1] != QUESTION:
            fail(f"{doc['rewrite_id']} task bytes")
        if len(parts) == 4:
            digest = sha256(parts[1][1].encode("utf-8"))
            if constraint_hash is None:
                constraint_hash = digest
            elif digest != constraint_hash:
                fail(f"{doc['rewrite_id']} constraint drift")

        blob_text = path.read_text(encoding="utf-8")
        for phrase in BANNED:
            if phrase in doc["system_prompt"] or phrase in doc["user_prompt"] or phrase in blob_text:
                fail(f"{path.name} contains a stored thesis phrase: {phrase}")

    for rel in rendered + ["seed.yaml", "system_prompt.yaml", "README.md"]:
        text = (ROOT / rel).read_text(encoding="utf-8")
        for phrase in BANNED:
            if phrase in text:
                fail(f"{rel} contains a stored thesis phrase: {phrase}")

    try:
        import jsonschema
    except ImportError:
        print("PASS structural checks. jsonschema is not installed, so example objects were not validated.")
        return

    stage2 = load(ROOT / "stages" / "stage_02_ideation.yaml")["response_schema"]
    validator = jsonschema.Draft202012Validator(stage2)

    def candidate(index: int, kind: str, check: bool) -> dict:
        return {
            "candidate_id": f"c{index}",
            "kind": kind,
            "statement": "reading",
            "assumptions": [],
            "check_without_llm": check,
            "needs_lift": False,
        }

    good = {
        "derived_under_policy": "SPK-001",
        "demo_id": DEMO,
        "stage": 2,
        "authority_effect": "None",
        "candidates": [
            candidate(1, "refutation", True),
            candidate(2, "construction", True),
            candidate(3, "weakening", False),
            candidate(4, "construction", False),
            candidate(5, "construction", False),
        ],
        "glyph_tape": "T",
        "scratchpad": [
            {
                "step_id": "s1",
                "premise_refs": ["declaration"],
                "certificate": "The declaration states coefficient profile none.",
                "claim": "reading",
            }
        ],
        "disposition": "PROPOSAL",
        "lift_request": {
            "status": "NONE",
            "missing_license": "",
            "obstruction": "",
            "requested_operation": "",
        },
        "should_continue": False,
    }
    if list(validator.iter_errors(good)):
        fail("valid proposal was rejected: " + "; ".join(e.message for e in validator.iter_errors(good)))

    smuggled = dict(good)
    smuggled["glyph_tape"] = f"{LAM}T"
    if not list(validator.iter_errors(smuggled)):
        fail("proposal tape containing Lambda was accepted")

    asking = dict(good)
    asking["disposition"] = "LIFT_REQUEST"
    asking["glyph_tape"] = LAM
    asking["lift_request"] = {
        "status": "PENDING_HOST",
        "missing_license": "a carrier the declaration does not state",
        "obstruction": "the reading does not fit the admitted tape",
        "requested_operation": "name the missing carrier and stop",
    }
    if list(validator.iter_errors(asking)):
        fail("lift request was rejected: " + "; ".join(e.message for e in validator.iter_errors(asking)))

    invented = dict(asking)
    invented["lift_request"] = dict(asking["lift_request"])
    invented["lift_request"]["status"] = "GRANT"
    if not list(validator.iter_errors(invented)):
        fail("GRANT was accepted as a model lift status")

    print("PASS 11 stages, rewrite spans, schema fences, and four example objects.")


if __name__ == "__main__":
    main()
