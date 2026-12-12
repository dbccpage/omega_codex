"""Read-only W01 inventory of the selected research, teamwork and provider boundaries."""

from __future__ import annotations

import ast
import hashlib
import json
import re
from pathlib import Path

from .inventory_git import read_blobs

# This v1 map describes one reviewed tree. New evidence or a different scope needs a new map.
REVISION = "47ea67f90983dbe590c0fbea7325b1f17f17f9e6"
WOLAND = "omega_engine_woland/"
RUNTIME = WOLAND + "runtime.py"
PROFILES = WOLAND + "use_cases/base_swarm/specializations.py"
CLI = WOLAND + "entrypoints/teamwork_cli.py"
RETINUE = WOLAND + "infrastructure/teamwork_retinue.py"
OPERAD = WOLAND + "infrastructure/operad_binding.py"
TEAMWORK_RUN = WOLAND + "use_cases/teamwork/run.py"
TEAMWORK_STATE = WOLAND + "infrastructure/teamwork_state.py"
HOST = WOLAND + "infrastructure/teamwork_intelligence_host.py"
RELAY = "omega_engine/crates_rs/omega_woland/src/providers/transport.rs"
RUST_DISPATCH = "omega_engine/crates_rs/omega_symbol_game/src/port_host.rs"
EPIC = "omega_engine_ppo/plans/epics/oewoland/epic_oe_woland_050_rc_plan.md"
SAGA = "omega_engine_ppo/plans/epics/oewoland/woland_swarm_saga.md"
HISTORICAL_CHECK = "omega_engine_ppo/swarm/docs/reproduction.md"
PROTOTYPE = "8c245c764c994711419e533de8499c79bcf72f18"
CHECK_REVISION = "989e1e9d6314017f56c186859ada6685b6b627f4"

# The scope reviewer freezes the UTF-8 text for each W01 evidence obligation.
# Changing a boundary or handing an obligation to a different writer requires review.
SCOPE_NOTE_SHA256 = "2b2fabcb7870e10f9ac7292e9e2e45207d758eb1800dbd50f769d2d19ed7dde4"
OBLIGATION_SHA256 = {
    "host_acceptance": "dbe192d9500f603ffaaf8bff8ee35b80c0c791db9fa15291e67d8688af499e00",
    "host_verdict": "a8fea175756106872fd60fc98127080d742c7eb6fd7eee35901cc5a62ad77e36",
    "learning": "68ffafbb04d92106e6efed648086fcf6892352d0fd68f2734204a0aecb6d84f7",
    "ddc": "b86ab6e2ac860667dee12e834ce59d0df362984757fc506f84cce2d5edb7b218",
    "native_gates": "85929405bff692268967b99a058de23b4b3b0ae214729209e3daa1229a465794",
    "pfp": "0e2c1f3b2000c29e52e464a33aea5a721cc1563a9c07c9a8cfb50276009bb207",
    "pciv": "373fc2522333fa9c617a9026648f3abfb31e99f4de2a6ec0b6e77c8289996361",
    "eis": "c935ce9b693cb8d92d3b6efa47e8cf78643e5087b5975ab20f1ea933b7ef0b87",
    "operads": "066ab9a7d3ed1fc59ee91e4fa1285aa0ed63a9606522c03146b5423f6ecb6d96",
    "cognitive_operations": "dd7ffa1b126954908161124423eb349fccb33af8d94e63166157f9be402153a1",
    "retained_v3_triangle": "7048f048d04440665dfeb0c49a492bb5b951814b92ab1d109ed549528cd97496",
    "native_v4_triangle": "4152066b85c21a36e4fe8035824821dd303f244645583e4a95cf8bf55874466e",
}

# Interfaces are specified by the saga independently of the inventory being checked.
# Each entry names its authoritative schema writer and the source to inspect at this revision.
INTERFACES = {
    "host_acceptance": ("Woland", HOST, "bind_acceptance"),
    "host_verdict": ("Woland", WOLAND + "use_cases/teamwork/verdict.py", "checker_verdict"),
    "learning": ("Woland", HOST, "validate_learning_context"),
    "ddc": ("Woland", HOST, "validate_ddc_context"),
    "native_gates": (
        "Woland",
        WOLAND + "infrastructure/teamwork_native_gates.py",
        "execute_native_gates",
    ),
    "pfp": ("PFP", WOLAND + "use_cases/teamwork_pfp.py", "prepare_teamwork_turn"),
    "pciv": (
        "PCIV",
        WOLAND + "infrastructure/estates/prompt_civ_genealogy.py",
        "PromptCivGenealogyAdapter",
    ),
    "eis": ("EIS", WOLAND + "infrastructure/estates/oeeis_immune.py", "OeeisImmuneAdapter"),
    "operads": ("Operads", WOLAND + "infrastructure/operad_binding.py", "operation_binding"),
    "cognitive_operations": (
        "Cognitive Operations",
        "omega_engine_cognitive_operations/use_cases/provenance_output_gate.py",
        "evaluate_provenance_output_gate",
    ),
    "retained_v3_triangle": ("Woland", SAGA, None),
    "native_v4_triangle": ("Woland", SAGA, None),
}


# Each source edge is attributed to the contract it calls. The empty sets name
# proposed or off-main joins, which have no observed call in this worktree.
INTERFACE_ROUTES = {
    "host_acceptance": {"teamwork_intake.bind_acceptance", "host.recheck"},
    "host_verdict": {"verdict.checker_verdict", "host.recheck"},
    "learning": {"teamwork_turn.validate_learning_context", "host.digest"},
    "ddc": {
        "teamwork.validate_ddc_context",
        "ddc.load_ddc_program",
        "host.ddc_store",
        "host.ddc_complete",
    },
    "native_gates": {"teamwork_intake._bind_native_check", "host.native_gates"},
    "pfp": {
        "teamwork_turn.prepared_saved_turn",
        "pfp.prepare_teamwork_turn",
        "relay.provider_http",
        "relay.provider_http_schema",
        "relay.provider_http_check",
        "relay.post_with_status",
        "relay.verified_body",
        "relay.verify_pfp_post",
    },
    "pciv": {"spine.PROMPT_GENEALOGY"},
    "eis": {"spine.IMMUNE_ANTIBODIES"},
    "operads": {"teamwork_roster.bind_retinue_plan", "operad.operation_binding"},
    "cognitive_operations": set(),
    "retained_v3_triangle": set(),
    "native_v4_triangle": set(),
}


def _named_function(tree, name):
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and name.startswith(node.name + "."):
            return _named_function(node, name.partition(".")[2])
        if isinstance(node, ast.FunctionDef) and node.name == name:
            return node
    raise ValueError(f"SCOPE_SOURCE_SYMBOL: {name}")


def _observed_calls(tree, function, selected, prefix):
    definition = _named_function(tree, function)
    return {
        f"{prefix}.{node.func.id}": node.func.id
        for node in ast.walk(definition)
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id in selected
    }


def _spine_routes(runtime):
    spine = _named_function(runtime, "build_woland_spine")
    ports = next(
        (
            node.value
            for node in spine.body
            if isinstance(node, ast.AnnAssign)
            and isinstance(node.target, ast.Name)
            and node.target.id == "ports"
        ),
        None,
    )
    if not isinstance(ports, ast.Dict):
        raise ValueError("SCOPE_SOURCE_SHAPE: build_woland_spine.ports")
    routes = {}
    for key, value in zip(ports.keys, ports.values, strict=True):
        if not isinstance(key, ast.Attribute) or ast.unparse(key.value) != "PortName":
            raise ValueError("SCOPE_SOURCE_SHAPE: unrecognized spine port")
        target = value.func if isinstance(value, ast.Call) else value
        if not isinstance(target, ast.Name):
            raise ValueError(f"SCOPE_SOURCE_SHAPE: {key.attr} adapter")
        record = f"spine.{key.attr}"
        if record in routes:
            raise ValueError(f"SCOPE_DUPLICATE_ROUTE: {record}")
        routes[record] = target.id
    return routes


def _host_routes(host):
    routes = {}
    for statement in _named_function(host, "execute_host_action").body:
        if not isinstance(statement, ast.If):
            continue
        test = statement.test
        if not (
            isinstance(test, ast.Compare)
            and ast.unparse(test.left) == "action.kind"
            and len(test.ops) == 1
            and isinstance(test.ops[0], ast.Eq)
            and isinstance(test.comparators[0], ast.Constant)
            and isinstance(test.comparators[0].value, str)
        ):
            raise ValueError("SCOPE_SOURCE_SHAPE: host dispatch predicate")
        returns = [node for node in statement.body if isinstance(node, ast.Return)]
        if len(returns) != 1 or not isinstance(returns[0].value, ast.Call):
            raise ValueError("SCOPE_SOURCE_SHAPE: host handler")
        key = f"host.{test.comparators[0].value}"
        if key in routes:
            raise ValueError(f"SCOPE_DUPLICATE_ROUTE: {key}")
        routes[key] = ast.unparse(returns[0].value.func)
    return routes


def _relay_routes(source, dispatch):
    # This selected Rust boundary has two short file-level functions. Match their actual
    # return/call expressions on the pinned source, excluding tests and documentation.
    def body(name):
        match = re.search(
            rf"^(?:pub )?fn {name}\([^\n]+\{{\n(.*?)^\}}", source, re.MULTILINE | re.DOTALL
        )
        if match is None:
            raise ValueError(f"SCOPE_SOURCE_SYMBOL: Rust {name}")
        return match[1]

    pre_send = re.search(
        r"^\s*(verify_pfp_post\w*)\(&bytes\)\?;", body("verified_body"), re.MULTILINE
    )
    check = re.fullmatch(r"\s*(\w+\(body,\s*\w+\))\s*", body("verify_pfp_post"))
    native_client = re.search(
        r"^impl HttpClient for VerifiedHttpClient \{\n(.*?)^\}", source, re.MULTILINE | re.DOTALL
    )
    if native_client is None:
        raise ValueError("SCOPE_SOURCE_SYMBOL: VerifiedHttpClient HTTP implementation")
    method = re.search(
        r"^    fn post_with_status\(.*?^    \}", native_client[1], re.MULTILINE | re.DOTALL
    )
    if method is None:
        raise ValueError("SCOPE_SOURCE_SYMBOL: VerifiedHttpClient.post_with_status")
    direct = re.search(r"^\s*let bytes = (\w+\(body\))\?;", method[0], re.MULTILINE)
    entry = re.search(r'^\s*"provider_http"\s*=>\s*([\w:]+)\(payload\)', dispatch, re.MULTILINE)

    # provider_http passes its independently supplied optional schema to the custody
    # check. The native HTTP client's short verified_body path supplies None.
    relay = body("relay")
    input_schema = re.search(
        r'let answer_schema = match (payload\.get\("\w+"\)) \{(.*?)^\s*\};',
        relay,
        re.MULTILINE | re.DOTALL,
    )
    custody = re.search(r"\.map\(\|bytes\| (\w+\(bytes,\s*answer_schema,\s*routed\))\)", relay)
    if (
        not pre_send
        or not check
        or not direct
        or not entry
        or not custody
        or not input_schema
        or "None | Some(Value::Null) => None," not in input_schema[2]
        or "Some(schema @ Value::Object(_)) => Some(schema)," not in input_schema[2]
    ):
        raise ValueError("SCOPE_SOURCE_SHAPE: Rust pre-send PFP boundary")
    return {
        "relay.provider_http": entry[1],
        "relay.provider_http_schema": input_schema[1],
        "relay.provider_http_check": custody[1],
        "relay.post_with_status": direct[1],
        "relay.verified_body": pre_send[1],
        "relay.verify_pfp_post": check[1],
    }


def _profile(tree):
    for node in tree.body:
        if not isinstance(node, ast.Assign) or not isinstance(node.value, ast.Call):
            continue
        if any(
            isinstance(target, ast.Name) and target.id == "RESEARCH_PROFILE_V01"
            for target in node.targets
        ):
            for keyword in node.value.keywords:
                if keyword.arg == "specialization_id" and isinstance(keyword.value, ast.Constant):
                    return keyword.value.value
    raise ValueError("SCOPE_SOURCE_SYMBOL: RESEARCH_PROFILE_V01.specialization_id")


def _observed_routes(trees, relay, dispatch):
    routes = _spine_routes(trees[RUNTIME])
    routes.update(_host_routes(trees[HOST]))
    routes.update(_relay_routes(relay, dispatch))
    # Bridge calls are bounded to the named entry points. The port map and host
    # dispatch enumerate every entry at those particular boundaries.
    boundaries = (
        (RUNTIME, "build_woland_swarm", {"build_woland_spine", "check_specialization"}, "research"),
        (RUNTIME, "build_woland_spine", {"build_woland_service"}, "research"),
        (
            RUNTIME,
            "build_woland_service",
            {"NativeBoutExecutionAdapter", "build_learning_completion"},
            "service",
        ),
        (
            CLI,
            "_new_task",
            {"bind_acceptance", "create_teamwork_run", "_bind_native_check"},
            "teamwork_intake",
        ),
        (
            CLI,
            "_command_host_action",
            {"admitted_recheck", "execute_host_action", "validate_ddc_context"},
            "teamwork",
        ),
        (HOST, "validate_ddc_context", {"load_ddc_program"}, "ddc"),
        (
            CLI,
            "_prepare_pfp_turn",
            {"validate_learning_context", "validate_ddc_context", "prepared_saved_turn"},
            "teamwork_turn",
        ),
        (TEAMWORK_STATE, "prepared_saved_turn", {"prepare_teamwork_turn"}, "pfp"),
        (RETINUE, "create_teamwork_run", {"bind_retinue_plan"}, "teamwork_roster"),
        (OPERAD, "bind_retinue_plan", {"operation_binding"}, "operad"),
        (TEAMWORK_RUN, "TeamworkRun.verdict_record", {"checker_verdict"}, "verdict"),
    )
    for path, function, selected, prefix in boundaries:
        routes.update(_observed_calls(trees[path], function, selected, prefix))
    return routes


def _set_check(expected, actual, code):
    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    if missing or extra:
        raise ValueError(f"{code}: missing={','.join(missing)} extra={','.join(extra)}")


def _unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"SCOPE_DUPLICATE_FIELD: {key}")
        result[key] = value
    return result


def _record(value, name):
    if type(value) is not dict:
        raise ValueError(f"SCOPE_RECORD_INVALID: {name}")
    return value


def _route_writer(route):
    if route.startswith("relay.") or route == "spine.SEAT_TRANSPORT":
        return "PFP"
    return {
        "spine.PROMPT_GENEALOGY": "PCIV",
        "spine.IMMUNE_ANTIBODIES": "EIS",
        "teamwork_turn.prepared_saved_turn": "PFP",
        "pfp.prepare_teamwork_turn": "PFP",
        "teamwork_roster.bind_retinue_plan": "Operads",
        "operad.operation_binding": "Operads",
        "spine.OEWAS_ANTI_SKILL": "Operads",
        "service.build_learning_completion": "Operads",
    }.get(route, "Woland")


def _check_routes(value, observed):
    routes = _record(value, "routes")
    _set_check(observed, routes, "SCOPE_ROUTE_SET_MISMATCH")
    for edge, item in routes.items():
        row = _record(item, edge)
        _set_check({"target", "writer"}, row, f"SCOPE_ROUTE_FIELDS: {edge}")
        if row.get("target") != observed.get(edge):
            raise ValueError(f"SCOPE_ROUTE_TARGET: {edge}")
        if row.get("writer") != _route_writer(edge):
            raise ValueError(f"SCOPE_ROUTE_WRITER: {edge}")


def _grade(name, sources):
    if name == "host_verdict":
        record = sources[HISTORICAL_CHECK].text
        if not all(
            text in record
            for text in (
                CHECK_REVISION,
                "omega_engine_woland/tests/test_teamwork_verdict.py",
                "| 0 | `40 passed in 209.04s`",
            )
        ):
            raise ValueError("SCOPE_HISTORICAL_EVIDENCE: host_verdict")
        return "checked_host_behavior"
    if name == "retained_v3_triangle":
        if PROTOTYPE not in sources[SAGA].text:
            raise ValueError("SCOPE_OFF_MAIN_REFERENCE: retained_v3_triangle")
        return "off_main_reference"
    if name in {"native_v4_triangle", "cognitive_operations"}:
        return "pending_wiring"
    return "available_symbol"


def _reviewed_text_digest(value, expected, diagnostic):
    if not isinstance(value, str):
        raise ValueError(diagnostic)
    try:
        digest = hashlib.sha256(value.encode("utf-8")).hexdigest()
    except UnicodeEncodeError as exc:
        raise ValueError(diagnostic) from exc
    if digest != expected:
        raise ValueError(diagnostic)
    return digest


def _check_interfaces(value, trees, sources, observed):
    supplied = _record(value, "interfaces")
    _set_check(INTERFACES, supplied, "SCOPE_INTERFACE_SET_MISMATCH")
    grades = {}
    revisions = {}
    obligations = {}
    for name, (writer, path, symbol) in INTERFACES.items():
        row = _record(supplied[name], name)
        fields = {
            "writer",
            "source",
            "symbol",
            "grade",
            "routes",
            "obligation",
            "rc_enabled",
            "evidence_revision",
        }
        _set_check(fields, row, f"SCOPE_INTERFACE_FIELDS: {name}")
        if row["rc_enabled"] is not False:
            raise ValueError(f"SCOPE_RC_UNQUALIFIED: {name}")
        obligations[name] = _reviewed_text_digest(
            row["obligation"], OBLIGATION_SHA256[name], f"SCOPE_INTERFACE_OBLIGATION: {name}"
        )
        if row.get("writer") != writer or row.get("source") != path or row.get("symbol") != symbol:
            raise ValueError(f"SCOPE_INTERFACE_BINDING: {name}")
        if symbol and not any(
            isinstance(node, (ast.ClassDef, ast.FunctionDef)) and node.name == symbol
            for node in trees[path].body
        ):
            raise ValueError(f"SCOPE_SOURCE_SYMBOL: {path}#{symbol}")
        grade = _grade(name, sources)
        if row.get("grade") != grade:
            raise ValueError(f"SCOPE_EVIDENCE_GRADE: {name} requires {grade}")
        edges = row["routes"]
        required = INTERFACE_ROUTES[name]
        if (
            not isinstance(edges, list)
            or not all(isinstance(edge, str) for edge in edges)
            or len(edges) != len(required)
            or set(edges) != required
            or not required.issubset(observed)
        ):
            raise ValueError(f"SCOPE_INTERFACE_ROUTES: {name}")
        revision = {
            "checked_host_behavior": CHECK_REVISION,
            "off_main_reference": PROTOTYPE,
            "pending_wiring": None,
            "available_symbol": REVISION,
        }[grade]
        if row["evidence_revision"] != revision:
            raise ValueError(f"SCOPE_EVIDENCE_REVISION: {name}")
        grades[name] = grade
        revisions[name] = revision
    return grades, revisions, obligations


def verify_scope(anomalon_root: Path, scope: Path) -> dict:
    """Check source bindings and evidence obligations for the frozen W01 scope."""
    document = _record(json.loads(scope.read_bytes(), object_pairs_hook=_unique_keys), "scope")
    _set_check(
        {
            "schema",
            "anomalon_revision",
            "profile",
            "scope_note",
            "off_main_commit",
            "host_verdict_record_revision",
            "release_gates",
            "routes",
            "interfaces",
        },
        document,
        "SCOPE_FIELDS",
    )
    summary_digest = _reviewed_text_digest(
        document["scope_note"], SCOPE_NOTE_SHA256, "SCOPE_BOUNDARY_DESCRIPTION"
    )
    if (
        document.get("schema") != "woland.swarm-rc-scope.v1"
        or document.get("anomalon_revision") != REVISION
    ):
        raise ValueError("SCOPE_REVISION_MISMATCH: expected the reviewed v1 source revision")
    paths = {
        RUNTIME,
        PROFILES,
        CLI,
        HOST,
        RETINUE,
        OPERAD,
        TEAMWORK_RUN,
        TEAMWORK_STATE,
        RELAY,
        RUST_DISPATCH,
        EPIC,
        SAGA,
        HISTORICAL_CHECK,
    }
    paths.update(path for _, path, _ in INTERFACES.values())
    sources = read_blobs(anomalon_root, REVISION, sorted(paths))
    trees = {path: ast.parse(blob.text) for path, blob in sources.items() if path.endswith(".py")}
    profile = _profile(trees[PROFILES])
    if document.get("profile") != profile:
        raise ValueError("SCOPE_PROFILE_MISMATCH")
    observed = _observed_routes(trees, sources[RELAY].text, sources[RUST_DISPATCH].text)
    _check_routes(document.get("routes"), observed)
    grades, revisions, obligations = _check_interfaces(
        document.get("interfaces"), trees, sources, observed
    )
    gates = re.findall(r"^\| (RC-\d\d) \|", sources[EPIC].text, re.MULTILINE)
    if document.get("release_gates") != gates:
        raise ValueError("SCOPE_RELEASE_GATE_SET_MISMATCH")
    if (
        document.get("off_main_commit") != PROTOTYPE
        or document.get("host_verdict_record_revision") != CHECK_REVISION
    ):
        raise ValueError("SCOPE_EVIDENCE_REVISION_MISMATCH")
    return {
        "profile": profile,
        "anomalon_revision": REVISION,
        "observed_routes": observed,
        "route_writers": {edge: _route_writer(edge) for edge in observed},
        "interface_grades": grades,
        "interface_evidence_revisions": revisions,
        "interface_obligation_sha256": obligations,
        "scope_note_sha256": summary_digest,
        "release_gates": gates,
    }
