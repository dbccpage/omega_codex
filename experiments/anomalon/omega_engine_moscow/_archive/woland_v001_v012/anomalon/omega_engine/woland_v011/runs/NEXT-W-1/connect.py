"""Replay fresh template declarations and independently reconstruct each operad."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
sys.path.insert(0, str(ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1"))
from replay import Case, refused, run, sha, success, wire

VERSION = "v011"
CMD = "mine-operads"
REVISION = "9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e"
SOURCE_ROOT = "omega_engine_pfp/infrastructure/yaml/"
TEMPLATES = {
    "omega.pfp.finite-qm.prompt-template.v2": ("prompts/finite_qm/prompt_template.yaml",
        "5396ed91b11201170093b6c7bd5759aefaa3b590"),
    "operad_categorical": ("prompts/templates/template_operad_categorical.yaml",
        "1c9de1e14492b5c7900922455a5b027fca64615d"),
    "operad_compressed": ("prompts/templates/template_operad_compressed.yaml",
        "00a996b225cbb41515d0fbee959a33b2adc91313"),
    "p_star_family": ("prompts/templates/template_p_star_family.yaml",
        "92066952074cec04c0e6b738771e0f5b42b62a70"),
    "p_subprompt_family": ("prompts/templates/template_p_subprompt_family.yaml",
        "dcb0b667f612a35d3bc94a0cacddd89df8027ff6"),
    "pfp_r0001": ("prompts/templates/template_pfp_r0001.yaml",
        "6f1796a986bc894039bad56c5369ab8c5a65ce50"),
    "pfp_t0001": ("prompts/templates/template_pfp_t0001.yaml",
        "3243e7bd94c6372d95b1985b6aab5eddf17f4875"),
    "pfp_t0002": ("prompts/templates/template_pfp_t0002.yaml",
        "6c17a9b5c9b06cfd2a7bebd2f6fd456c680a9943"),
    "pfp_t0003": ("prompts/templates/template_pfp_t0003.yaml",
        "a53231640e2b0c56ba1323e295c078545073a154"),
    "role_registry": ("prompts/templates/template_role_registry.yaml",
        "a8ce37c837ef8e81f35e70351067e21a66a40b48"),
    "single_slot": ("prompts/templates/template_single_slot.yaml",
        "d4458694f12cc3cb419b6f64b0e2f09b1b194319"),
    "standard_base": ("prompts/templates/template_standard_base.yaml",
        "f90cb2f95c8e58031339d25588ec2d0afbb8c2cf"),
    "typed_contract": ("prompts/templates/template_typed_contract.yaml",
        "bbc772baaf9111b89ad755d84bdeaf04341a291d"),
}
IDENTITY = ("arity", "input_colours", "output_colour", "stage_sequence")


def trace(name, stages, passed):
    return {"trace_id": name, "stage_sequence": stages, "input_colours": ["Prompt"],
            "output_colour": "Audit", "arity": 1, "check_passed": passed}


def expected_operads(traces):
    groups = {}
    for item in traces:
        fields = {key: item[key] for key in IDENTITY}
        material = wire(fields, sort=True)
        if material not in groups:
            groups[material] = {**fields, "operad_id": "op_" + sha(material), "trace_ids": [],
                                "outcome_count": 0, "residual_note": ""}
        groups[material]["trace_ids"].append(item["trace_id"])
        groups[material]["outcome_count"] += int(item["check_passed"] is True)
    return list(groups.values())


def registered(template, traces):
    path, blob = TEMPLATES[template]
    body = {"prompt_template_id": template, "traces": traces}
    reply = success({"prompt_template_id": template, "operads": expected_operads(traces),
                     "source": {"repository": "dbccpage/anomalon", "revision": REVISION,
                                "path": SOURCE_ROOT + path, "blob": blob}})
    return Case("template_" + template, VERSION, CMD, body, reply)


def cases(_profile):
    # Fresh fixture. Interleaving distinguishes first-seen group order from sorting.
    a = trace("fresh-α", ["INTAKE", "CHECK"], True)
    b = trace("fresh-b", ["CHECK", "INTAKE"], False)
    c = trace("fresh-γ", ["INTAKE", "CHECK"], None)
    traces = [a, b, c]
    template = "operad_compressed"
    valid = {"prompt_template_id": template, "traces": traces}
    rows = [Case("previous_command", "v010", CMD, valid, refused("unknown command: mine-operads"), 1),
            Case("original_miner", "v001", CMD, {"traces": traces},
                 {"ok": True, "operads": expected_operads(traces)}),
            Case("original_rejects_template", "v001", CMD, valid,
                 {"ok": False, "error": "extra property: prompt_template_id"}, 1)]
    rows.extend(registered(name, traces if name in (template, "typed_contract") else [])
                for name in TEMPLATES)
    for label, body, error in [
        ("missing_template", {"traces": [None], "extra": 1}, "missing property: prompt_template_id"),
        ("unknown_before_trace", {"prompt_template_id": "other", "traces": [None]}, "unknown prompt_template_id"),
        ("wrong_case", {**valid, "prompt_template_id": "Operad_compressed"}, "unknown prompt_template_id"),
        ("null_id", {**valid, "prompt_template_id": None}, "property prompt_template_id must be a string"),
        ("extra_field", {**valid, "render": True}, "extra property: render"),
        ("missing_traces", {"prompt_template_id": template}, "missing property: traces"),
        ("no_trace_array", {**valid, "traces": {}}, "property traces must be an array"),
        ("bad_last_trace", {**valid, "traces": [a, {**b, "arity": 1.0}]}, "float in hashed field"),
        ("pfp_stage_in_trace", {**valid, "traces": [{**a, "stage_sequence": ["stage_2_ideation.yaml"]}]},
         "undeclared stage: stage_2_ideation.yaml"),
    ]:
        rows.append(Case(label, VERSION, CMD, body, refused(error), 1))
    return rows


def validate(case, payload):
    if case.exit:
        return []
    container = payload.get("row") if case.version == VERSION else payload
    if not isinstance(container, dict) or not isinstance(container.get("operads"), list):
        return ["missing operads array"]
    for row in container["operads"]:
        if not isinstance(row, dict) or not all(key in row for key in IDENTITY):
            return ["missing operad identity fields"]
        material = wire({key: row[key] for key in IDENTITY}, sort=True)
        if row.get("operad_id") != "op_" + sha(material):
            return ["operad id disagrees with returned identity fields"]
    return []


def self_cases():
    rows = {case.label: case for case in cases("offline")}
    def substitute(reply):
        reply["row"]["operads"][0]["trace_ids"].reverse()
    return rows["template_operad_compressed"], rows["unknown_before_trace"], substitute


if __name__ == "__main__":
    run(__file__, VERSION, cases, validate, self_cases)
