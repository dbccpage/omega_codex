#!/usr/bin/env python3
"""SPK-001-D1 Round 1 dispatch packet builder + response validator.

BAOL-15 obligation 2. AuthorityEffect: None.

The contract is `delusional_idea/001_delusion_idea_prompt_v001.md`
(schema `delusion-idea-prompt-v001`, policy `SPK-001-D1`). This tool:

  --make-packet   extract system_prompt / user_prompt / response_schema
                  verbatim from the contract file and emit the dispatch
                  packet JSON, with a host calibration annex recording
                  that CAL1-CAL3 are now compiled (the contract text,
                  drafted earlier, says UNCOMPILED; the annex supersedes
                  that status line and nothing else). Model, budget, and
                  seed are NOT specified by the contract and are left as
                  explicit nulls for Jeremy to set: this tool makes no
                  live model call and spends nothing.
  --validate F    check a candidate response JSON against the contract
                  response_schema: exact keys, derived_under_policy
                  const, summary keys, the 8 named sections,
                  process_integrity types. Shape/policy validation only;
                  it establishes nothing about the truth of the content.
  (no args)       self-test: synthetic compliant fixture accepted
                  (labelled synthetic, not a model response), the two
                  recorded SPK-001-UAWD responses in
                  delusional_idea/002_delusion_response_v001.md rejected
                  on policy, and mutation controls rejected.
"""

import hashlib
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
CONTRACT = HERE.parent / "delusional_idea" / "001_delusion_idea_prompt_v001.md"
RESPONSES_002 = HERE.parent / "delusional_idea" / "002_delusion_response_v001.md"

EXPECTED_SECTIONS = [
    "Delusion audit",
    "Calibration corpus and manifest status",
    "One-Aleph candidate / codec",
    "Compression certificate or obstruction",
    "Omega Engine minimal interface",
    "Countermodels and attacks",
    "What remains OPEN for all-Lean compression",
    "Next concrete host test",
]


def extract_block(text, key):
    """Extract a YAML block scalar (`key: |` or `key: |-`) verbatim."""
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if re.match(r"^%s:\s*\|-?\s*$" % re.escape(key), line):
            indent = None
            block = []
            for follow in lines[i + 1:]:
                if follow.strip():
                    cur = len(follow) - len(follow.lstrip())
                    if indent is None:
                        indent = cur
                    if cur < indent:
                        break
                    block.append(follow[indent:])
                else:
                    block.append("")
            while block and block[-1] == "":
                block.pop()
            return "\n".join(block) + "\n"
    raise KeyError("block %r not found in contract" % key)


def file_sha256(path):
    """Return SHA-256 hex digest of file bytes (AD06 index)."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def make_packet(contract_text):
    f_fiber = HERE.parent / "lean4" / "ReportDecoderFiberLaw.lean"
    f_pr = HERE.parent / "lean4" / "DeterministicLocalPRBox.lean"
    sha_fiber = file_sha256(f_fiber)
    sha_pr = file_sha256(f_pr)
    return {
        "packet": "spk001d1_round1_dispatch",
        "schema": "delusion-idea-prompt-v001",
        "round": 1,
        "authority_effect": "none",
        "derived_under_policy_required": "SPK-001-D1",
        "contract_source": "delusional_idea/001_delusion_idea_prompt_v001.md",
        "contract_sha256_index": hashlib.sha256(
            contract_text.encode("utf-8")
        ).hexdigest(),
        "system_prompt": extract_block(contract_text, "system_prompt"),
        "user_prompt": extract_block(contract_text, "user_prompt"),
        "response_schema": extract_block(contract_text, "response_schema"),
        "calibration_annex": {
            "supersedes": "the contract's drafting-time UNCOMPILED status "
                          "for CAL1-CAL3, and the old namespace names "
                          "Operational/Round003 (renamed 2026-12-24; "
                          "theorem names unchanged)",
            "CAL1": {
                "theorem": "ReportDecoder.decoder_preserves_fibers",
                "file": "lean4/ReportDecoderFiberLaw.lean",
                "file_sha256": sha_fiber,
                "status": "COMPILED",
                "axioms": "none",
            },
            "CAL2": {
                "theorem": "ReportDecoder.finite_no_decoder",
                "file": "lean4/ReportDecoderFiberLaw.lean",
                "file_sha256": sha_fiber,
                "status": "COMPILED",
                "axioms": "none",
            },
            "CAL3": {
                "theorem": "DeterministicLocalPRBox.no_local_pr_box",
                "file": "lean4/DeterministicLocalPRBox.lean",
                "file_sha256": sha_pr,
                "status": "COMPILED",
                "axioms": ["propext"],
                "scope": "deterministic-local boundary only",
            },
            "toolchains_verified": ["lean 4.33.0", "lean 4.35.0"],
            "command_shape": "lean -DwarningAsError=true <file>",
        },
        "dispatch_parameters_unspecified_by_contract": {
            "model": None,
            "budget": None,
            "seed": None,
            "note": "Set by Jeremy before any live dispatch. No live "
                    "model call has been made by this packet.",
        },
        "response_validation": "py -3.12 spk001d1_validate.py --validate "
                               "<response.json>",
    }


def validate_response(obj):
    """Return a list of schema/policy violations (empty = conforming)."""
    errors = []
    if not isinstance(obj, dict):
        return ["response is not a JSON object"]
    if set(obj) != {"derived_under_policy", "summary", "sections",
                    "process_integrity"}:
        errors.append("top-level keys must be exactly derived_under_policy, "
                      "summary, sections, process_integrity; got %s"
                      % sorted(obj))
    if obj.get("derived_under_policy") != "SPK-001-D1":
        errors.append("derived_under_policy must be SPK-001-D1, got %r"
                      % obj.get("derived_under_policy"))
    summary = obj.get("summary")
    if not isinstance(summary, dict) or set(summary) != {
        "narrowest_defensible_thesis", "evidence_scope", "next_concrete_test"
    } or not all(isinstance(v, str) and v for v in summary.values()):
        errors.append("summary must carry exactly the three nonempty "
                      "string fields")
    sections = obj.get("sections")
    if not isinstance(sections, list) or len(sections) != 8:
        errors.append("sections must be a list of 8")
    else:
        names = []
        for section in sections:
            if not isinstance(section, dict) or set(section) != {"name", "rows"}:
                errors.append("each section must have exactly name and rows")
                break
            if not isinstance(section["rows"], list):
                errors.append("section rows must be a list")
                break
            names.append(section["name"])
        else:
            if names != EXPECTED_SECTIONS:
                errors.append("section names/order must match the contract; "
                              "got %r" % names)
    integrity = obj.get("process_integrity")
    allowed_integrity = {
        "seed_allows_theory_refutation",
        "detected_prompt_biases",
        "should_continue",
    }
    if not isinstance(integrity, dict) or not {
        "seed_allows_theory_refutation", "should_continue"
    } <= set(integrity) or not set(integrity) <= allowed_integrity or not all(
        isinstance(integrity.get(k), bool)
        for k in ("seed_allows_theory_refutation", "should_continue")
    ):
        errors.append("process_integrity must carry the declared fields with "
                      "boolean required flags")
    elif "detected_prompt_biases" in integrity:
        biases = integrity["detected_prompt_biases"]
        if not isinstance(biases, list) or not all(
            isinstance(item, str) for item in biases
        ):
            errors.append(
                "process_integrity.detected_prompt_biases must be a list of "
                "strings"
            )
    return errors


def recorded_002_responses():
    """Parse the two recorded responses out of 002 (both SPK-001-UAWD)."""
    text = RESPONSES_002.read_text(encoding="utf-8")
    decoder = json.JSONDecoder()
    responses = []
    match = re.search(r'\{\s*\n\s*"derived_under_policy"', text)
    if match:
        obj, _ = decoder.raw_decode(text[match.start():])
        responses.append(("Flint 1.1 (recorded)", obj))
    for line in text.splitlines():
        if line.startswith('{"response":'):
            outer = json.loads(line)
            responses.append(
                ("Gemini 4 Helium Extra High (recorded)",
                 json.loads(outer["response"]))
            )
    return responses


def synthetic_fixture():
    """Shape-conforming fixture. NOT a model response; checks that
    the validator can accept, so its rejections are meaningful."""
    return {
        "derived_under_policy": "SPK-001-D1",
        "summary": {
            "narrowest_defensible_thesis": "SYNTHETIC FIXTURE, not a model "
                                          "response.",
            "evidence_scope": "Validator self-test only.",
            "next_concrete_test": "Live dispatch awaiting Jeremy's word.",
        },
        "sections": [
            {"name": name, "rows": [{"status": "synthetic"}]}
            for name in EXPECTED_SECTIONS
        ],
        "process_integrity": {
            "seed_allows_theory_refutation": True,
            "detected_prompt_biases": [],
            "should_continue": False,
        },
    }


def self_test():
    results = {}
    results["synthetic_fixture_accepted"] = (
        validate_response(synthetic_fixture()) == []
    )
    recorded = recorded_002_responses()
    results["recorded_002_count_is_two"] = len(recorded) == 2
    for label, obj in recorded:
        errors = validate_response(obj)
        results["recorded_rejected_on_policy:" + label] = any(
            "SPK-001-D1" in e for e in errors
        )
    mutations = {}
    bad = synthetic_fixture()
    bad["derived_under_policy"] = "SPK-001-UAWD"
    mutations["wrong_policy"] = bad
    bad = synthetic_fixture()
    bad["extra_key"] = True
    mutations["extra_top_level_key"] = bad
    bad = synthetic_fixture()
    bad["sections"] = bad["sections"][:7]
    mutations["missing_section"] = bad
    bad = synthetic_fixture()
    bad["sections"][0], bad["sections"][1] = (
        bad["sections"][1], bad["sections"][0])
    mutations["section_reorder"] = bad
    bad = synthetic_fixture()
    del bad["summary"]["evidence_scope"]
    mutations["summary_missing_field"] = bad
    bad = synthetic_fixture()
    bad["process_integrity"]["should_continue"] = "yes"
    mutations["integrity_not_boolean"] = bad
    bad = synthetic_fixture()
    bad["process_integrity"]["extra_flag"] = True
    mutations["integrity_extra_key"] = bad
    bad = synthetic_fixture()
    bad["process_integrity"]["detected_prompt_biases"] = [123]
    mutations["biases_not_str_list"] = bad
    for name, obj in mutations.items():
        results["mutation_rejected:" + name] = validate_response(obj) != []
    # Packet extraction is reproducible from the contract file.
    packet = make_packet(CONTRACT.read_text(encoding="utf-8"))
    results["packet_prompts_extracted"] = (
        "SPK-001-D1" in packet["system_prompt"]
        and "ROUND 001" in packet["user_prompt"]
        and "derived_under_policy" in packet["response_schema"]
        and all(
            len(packet["calibration_annex"][cal]["file_sha256"]) == 64
            for cal in ("CAL1", "CAL2", "CAL3")
        )
    )
    return results


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--make-packet":
        print(json.dumps(make_packet(CONTRACT.read_text(encoding="utf-8")),
                         indent=2, sort_keys=True))
        sys.exit(0)
    if len(sys.argv) == 3 and sys.argv[1] == "--validate":
        obj = json.loads(
            pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
        )
        errors = validate_response(obj)
        print(json.dumps({"conforming": not errors, "errors": errors},
                         indent=2))
        sys.exit(0 if not errors else 1)
    results = self_test()
    print(json.dumps({"self_test": results,
                      "all_pass": all(results.values())},
                     indent=2, sort_keys=True))
    sys.exit(0 if all(results.values()) else 1)
