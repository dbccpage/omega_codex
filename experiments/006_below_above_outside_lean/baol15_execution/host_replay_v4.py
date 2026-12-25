#!/usr/bin/env python3
"""Standalone GAMMA38 v4 host replay runner (BAOL-15 obligation 1).

AuthorityEffect: None. The host verifies; the proposal engine proposes.
This runner is the host side only: strict wire parsing, the F1-F3 finite
calibration fixtures, negative mutation controls, a 4-node guarded-operad /
antibody minifamily with a 3-polygraph obstruction cell (005 section 5),
and a Glue-as-local-checks replay (BAOL-03 recast). It makes no model calls
and assigns no authority beyond its own replay receipt. A caller-asserted
verdict, hash, or `v=0` in a model wire is rejected, never promoted (A19).

Calibration fixtures (Lean owners, compiled separately; see
BAOL15_EXECUTION.md for the compiler receipt):
  F1  ReportDecoder.decoder_preserves_fibers   (lean4/ReportDecoderFiberLaw.lean)
  F2  ReportDecoder.finite_no_decoder          (lean4/ReportDecoderFiberLaw.lean)
  F3  DeterministicLocalPRBox.no_local_pr_box  (lean4/DeterministicLocalPRBox.lean)
The finite checks below re-derive the finite content of F1-F3 by exhaustive
enumeration on stated finite carriers. They are FINITE checks, not
replacements for the Lean theorems.

Wire grammar (v4, 007 section 2): alphabet is the 38 glyphs
a-z 0-9 < >. A node is '<' item* '>' where an item is a name ([a-z0-9]+)
or a node. The empty node '<>' is forbidden in object wires.
Packet heads use the wrapped-head form matching 007's user_prompt and
canonical_refusal_wire:
  - Output wire: single root whose first child is the leaf <o>, followed by
    the 11 wrapped-head section nodes <<p>...>, <<t>...>, ..., <<n>...> in
    order: p t u f d r w x c v n.
  - Seed / refusal p-root wire: single root whose first child is the leaf
    <p>, followed by wrapped-head subfields (e.g. <<ver><v4>>...).

Usage:
  py -3.12 host_replay_v4.py                 # full self-test, JSON receipt
  py -3.12 host_replay_v4.py --wire '<...>'  # validate one output wire
  (python3 host_replay_v4.py ... on POSIX)
Exit status is nonzero if any check fails or a --wire input is refused.
"""

import hashlib
import itertools
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC_007 = HERE.parent / "007_gamma38_residual_wire_v004.md"

ALPHABET = set("abcdefghijklmnopqrstuvwxyz0123456789<>")
SECTIONS = ["p", "t", "u", "f", "d", "r", "w", "x", "c", "v", "n"]
PROTECTED_DEMANDS = [
    "reportfactor",
    "obstructionwitness",
    "noontologyleap",
    "nonrenaming",
    "hostonly",
]


class WireError(Exception):
    """Typed refusal; `code` is the x-section obstruction name."""

    def __init__(self, code, detail):
        super().__init__(detail)
        self.code = code
        self.detail = detail


# ------------------------------------------------------- wire constructors

def atom(name):
    """Construct a single-leaf wire node <name>."""
    return [name]


def pkt(head, *args):
    """Construct a wrapped-head wire node <<head><arg1>...>."""
    return [atom(head), *args]


def build_p_refusal_wire(obstruction="malformed"):
    """Build a valid p-root canonical refusal wire matching 007 section 2."""
    node = pkt(
        "p",
        pkt("ver", atom("v4")),
        pkt("ref", atom("reportdecoder"), atom("deterministiclocalprbox")),
        pkt("pd", *(atom(d) for d in PROTECTED_DEMANDS)),
        pkt("w", atom("none")),
        pkt("x", atom(obstruction)),
        pkt("c", atom("none")),
        pkt("v", atom("2")),
        pkt("n", atom("self")),
    )
    return serialize(node)


def build_output_wire(overrides=None):
    """Build a canonical wrapped-head v4 output wire with optional overrides."""
    sections = {name: [atom("none")] for name in SECTIONS}
    sections["p"] = [atom("seed")]
    sections["v"] = [atom("1")]
    sections["n"] = [atom("self")]
    if overrides:
        sections.update(overrides)
    root = pkt("o", *(pkt(name, *sections[name]) for name in SECTIONS))
    return serialize(root)


# ---------------------------------------------------------------- parsing

def parse_wire(text):
    """Strict GAMMA38 parse. No repair rule exists (A14)."""
    if not isinstance(text, str) or not text:
        raise WireError("malformed", "empty or non-string wire")
    bad = sorted(set(text) - ALPHABET)
    if bad:
        raise WireError("malformed", "non-GAMMA38 glyphs: %r" % bad)
    if "<>" in text:
        raise WireError("malformed", "forbidden <> in v4 object wire")
    pos = 0

    def parse_node():
        nonlocal pos
        if pos >= len(text) or text[pos] != "<":
            raise WireError("malformed", "expected '<' at %d" % pos)
        pos += 1
        children = []
        while True:
            if pos >= len(text):
                raise WireError("malformed", "unbalanced: input ended inside node")
            ch = text[pos]
            if ch == ">":
                pos += 1
                if not children:
                    raise WireError("malformed", "empty node")
                return children
            if ch == "<":
                children.append(parse_node())
            else:
                start = pos
                while pos < len(text) and text[pos] not in "<>":
                    pos += 1
                children.append(text[start:pos])

    root = parse_node()
    if pos != len(text):
        raise WireError("malformed", "trailing content after single root")
    return root


def serialize(node):
    return "<" + "".join(
        child if isinstance(child, str) else serialize(child) for child in node
    ) + ">"


def head_name(node):
    """Return the wrapped head name of `<<head>...>`, else None."""
    if (
        isinstance(node, list)
        and node
        and isinstance(node[0], list)
        and len(node[0]) == 1
        and isinstance(node[0][0], str)
    ):
        return node[0][0]
    return None


def section_payloads(root):
    """Validate an output wire; return {section: payload children}."""
    if head_name(root) != "o":
        raise WireError("malformed", "output wire root is not headed <<o>...>")
    sections = root[1:]
    names = [head_name(s) for s in sections]
    if names != SECTIONS:
        raise WireError(
            "malformed",
            "sections must be exactly %s in order, got %s" % (SECTIONS, names),
        )
    return {name: sections[i][1:] for i, name in enumerate(SECTIONS)}


def payload_text(children):
    """Flatten payload to its leaf names, in order."""
    out = []
    for child in children:
        if isinstance(child, str):
            out.append(child)
        else:
            out.extend(payload_text(child))
    return out


def validate_seed_wire(text):
    """Validate a wrapped-head p-root seed or canonical refusal wire."""
    root = parse_wire(text)
    if head_name(root) != "p":
        raise WireError("malformed", "seed wire root is not headed <<p>...>")
    if serialize(root) != text:
        raise WireError("malformed", "seed wire is not canonical")
    return {
        "verdict": "admissible_seed_wire",
        "subfields": [head_name(child) for child in root[1:]],
        "wire_sha256_index": hashlib.sha256(text.encode("utf-8")).hexdigest(),
    }


def validate_output_wire(text):
    """Host validation of one model-emitted v4 output wire.

    Returns a receipt dict. Model verdicts v=1 (unverified) and v=2
    (refused) are the only admissible values; v=0 is host-only (A19/pd5).
    """
    root = parse_wire(text)
    payloads = section_payloads(root)
    v = payload_text(payloads["v"])
    if v == ["0"]:
        raise WireError("hostonly", "model-authored v=0 rejected (A19)")
    if v not in (["1"], ["2"]):
        raise WireError("malformed", "v must be exactly 1 or 2, got %r" % v)
    x = payload_text(payloads["x"])
    c = payload_text(payloads["c"])
    if v == ["2"] and (x == ["none"] or c != ["none"]):
        raise WireError(
            "malformed", "refusal wire requires x != none and c = none"
        )
    if serialize(root) != text:
        raise WireError("malformed", "wire is not in canonical serialized form")
    return {
        "verdict": "admissible_model_wire",
        "v": int(v[0]),
        "x": x,
        "c": c,
        "wire_sha256_index": hashlib.sha256(text.encode("utf-8")).hexdigest(),
    }


def canonical_refusal_wire(obstruction="malformed"):
    """Build a valid v4 refusal output wire with a p-root refusal in n."""
    return build_output_wire(
        {
            "p": [pkt("ver", atom("v4"))],
            "t": [pkt("s0", atom("refused"))],
            "x": [atom(obstruction)],
            "c": [atom("none")],
            "v": [atom("2")],
            "n": [parse_wire(build_p_refusal_wire(obstruction))],
        }
    )


def host_refuse(text):
    """s0 contact: malformed input is refused, never repaired (A14)."""
    try:
        return validate_output_wire(text)
    except WireError as err:
        refusal = canonical_refusal_wire(err.code)
        validate_output_wire(refusal)
        return {
            "verdict": "refused",
            "obstruction": err.code,
            "detail": err.detail,
            "refusal_wire": refusal,
        }


# ------------------------------------------------------- F1-F3 finite core

def all_functions(domain_size, codomain_size):
    return itertools.product(range(codomain_size), repeat=domain_size)


def check_f1():
    """F1 fiber law, exhaustive on two finite carrier shapes.

    For every (report, continuation, decode) triple: if
    decode(report(x)) == continuation(x) for all x, then continuation is
    constant on report fibers. Also checks both boundary facts: surjective
    report + fiber-constant continuation yields a unique decoder on all
    report values; non-surjective yields a decoder only on im(report),
    with >1 extensions (host-value ambiguity).
    """
    total = antecedent = violations = 0
    for nx, nr, ny in ((2, 2, 2), (3, 2, 2)):
        for report in all_functions(nx, nr):
            for cont in all_functions(nx, ny):
                for decode in all_functions(nr, ny):
                    total += 1
                    if all(decode[report[x]] == cont[x] for x in range(nx)):
                        antecedent += 1
                        for a, b in itertools.product(range(nx), repeat=2):
                            if report[a] == report[b] and cont[a] != cont[b]:
                                violations += 1
    unique_when_surjective = True
    ambiguous_when_not = 0
    for report in all_functions(3, 2):
        for cont in all_functions(3, 2):
            if any(
                report[a] == report[b] and cont[a] != cont[b]
                for a, b in itertools.product(range(3), repeat=2)
            ):
                continue
            decoders = [
                d
                for d in all_functions(2, 2)
                if all(d[report[x]] == cont[x] for x in range(3))
            ]
            if len(set(report)) == 2 and len(decoders) != 1:
                unique_when_surjective = False
            if len(set(report)) < 2 and len(decoders) > 1:
                ambiguous_when_not += 1
    ok = violations == 0 and antecedent > 0 and unique_when_surjective
    ok = ok and ambiguous_when_not > 0
    return ok, {
        "fixture": "F1 ReportDecoder.decoder_preserves_fibers",
        "evidence_class": "finite_exhaustive",
        "triples_checked": total,
        "antecedent_true": antecedent,
        "fiber_violations": violations,
        "surjective_unique_decoder": unique_when_surjective,
        "nonsurjective_ambiguous_cases": ambiguous_when_not,
    }


def check_f2():
    """F2 mandatory negative control: constant report, identity continuation."""
    report = (0, 0)          # finiteReport = fun _ => false
    cont = (0, 1)            # finiteContinuation = id
    decoders = [
        d
        for d in all_functions(2, 2)
        if all(d[report[b]] == cont[b] for b in range(2))
    ]
    witness = {
        "collision_pair": [0, 1],
        "shared_report": report[0],
        "continuations": [cont[0], cont[1]],
    }
    ok = decoders == [] and report[0] == report[1] and cont[0] != cont[1]
    return ok, {
        "fixture": "F2 ReportDecoder.finite_no_decoder",
        "evidence_class": "finite_exhaustive_negative_control",
        "decoders_enumerated": 4,
        "decoders_that_work": len(decoders),
        "obstruction_witness": witness,
    }


def check_f3():
    """F3 deterministic-local PR boundary: bxor(f x, g y) = x && y."""
    def bxor(a, b):
        return (1 - b) if a else b

    pairs = list(all_functions(2, 2))
    full = 0
    best = -1
    best_count = 0
    for f in pairs:
        for g in pairs:
            satisfied = sum(
                1
                for x in range(2)
                for y in range(2)
                if bxor(f[x], g[y]) == (x & y)
            )
            if satisfied == 4:
                full += 1
            if satisfied > best:
                best, best_count = satisfied, 1
            elif satisfied == best:
                best_count += 1
    ok = full == 0 and best == 3
    return ok, {
        "fixture": "F3 DeterministicLocalPRBox.no_local_pr_box",
        "evidence_class": "finite_exhaustive",
        "scope": "deterministic local f,g : Bool -> Bool only; "
                 "not stochastic LHV, not quantum theory",
        "pairs_checked": 16,
        "pairs_satisfying_all_four": full,
        "max_pairs_satisfied": best,
        "pairs_achieving_max": best_count,
    }


# ----------------------------------------------- 007 seed-wire check

def extract_yaml_scalar(text, key):
    match = re.search(
        r"(?m)^%s:\s*\|-\s*\n\s*(\S+)" % re.escape(key), text
    )
    if not match:
        raise WireError("malformed", "missing %s in 007 spec" % key)
    return match.group(1)


def check_spec_007_wires():
    """Confirm 007's own user_prompt and canonical_refusal_wire parse cleanly."""
    text = SPEC_007.read_text(encoding="utf-8")
    user_prompt = extract_yaml_scalar(text, "user_prompt")
    refusal = extract_yaml_scalar(text, "canonical_refusal_wire")
    r_user = validate_seed_wire(user_prompt)
    r_ref = validate_seed_wire(refusal)
    embedded_refusal = parse_wire(
        canonical_refusal_wire("malformed")
    )
    n_payload = section_payloads(embedded_refusal)["n"]
    embedded_p_wire = serialize(n_payload[0])
    r_embedded = validate_seed_wire(embedded_p_wire)
    ok = (
        r_user["verdict"] == "admissible_seed_wire"
        and r_ref["verdict"] == "admissible_seed_wire"
        and r_embedded["verdict"] == "admissible_seed_wire"
        and embedded_p_wire == build_p_refusal_wire("malformed")
    )
    return ok, {
        "evidence_class": "finite_control",
        "controls": {
            "spec_007_user_prompt_parsed": r_user["verdict"] == "admissible_seed_wire",
            "spec_007_canonical_refusal_parsed": r_ref["verdict"] == "admissible_seed_wire",
            "canonical_output_refusal_embeds_p_root": embedded_p_wire == build_p_refusal_wire("malformed"),
        },
    }


# ------------------------------------------- minifamily: guards + antibody

def skeleton_digest(wire_text):
    """Index only. A digest is never proof of binding (see epitope check)."""
    root = parse_wire(wire_text)
    shape = []

    def walk(node):
        shape.append("<")
        for child in node:
            if isinstance(child, str):
                shape.append("name")
            else:
                walk(child)
        shape.append(">")

    walk(root)
    return hashlib.sha256("".join(shape).encode("utf-8")).hexdigest()


def antibody_binds(candidate, home_skel, home_demands, target_demands):
    """kappa = (h_skel, phi_epi, t_trans) from 005 section 3.4.

    Records skeleton match separately; binds only when the epitope
    predicate fires on the candidate itself and every protected demand
    used at home survives transport. Skeleton equality alone never binds
    (autoimmunity control); renaming labels or reshaping outer slots does
    not evade the epitope (antigen-escape control).
    """
    cand_skel = skeleton_digest(candidate["wire"])
    payloads = section_payloads(parse_wire(candidate["wire"]))
    x_tokens = payload_text(payloads["x"])
    epitope = "pd2image" in x_tokens
    transport_ok = set(home_demands) <= set(target_demands)
    return {
        "bound": bool(epitope and transport_ok),
        "skeleton_match": cand_skel == home_skel,
        "epitope_match": epitope,
        "transport_ok": transport_ok,
    }


def replay_obstruction_cell(cell, candidate_wire):
    """Local replay check for a 3-polygraph obstruction cell (005 section 5)."""
    required_keys = {
        "cell_dim",
        "blocked_op",
        "node",
        "reason",
        "reassociation_blocked",
    }
    if set(cell) != required_keys:
        return False
    if cell["cell_dim"] != 3 or cell["blocked_op"] != "O_non_descent":
        return False
    if cell["reassociation_blocked"] is not True:
        return False
    x_tokens = payload_text(section_payloads(parse_wire(candidate_wire))["x"])
    return cell["reason"] in x_tokens


def check_minifamily():
    """005 section 5: 4-node DAG, guarded operads, antibody & 3-cell checks."""
    demands = ["pd1factors", "pd2image"]
    node_r = {"id": "r", "wire": build_output_wire({"p": [atom("root")]})}
    node_a = {"id": "a", "wire": build_output_wire({"x": [atom("pd2image")]})}
    node_b = {
        "id": "b",
        "wire": build_output_wire({"x": [atom("lateralopening")]}),
    }
    node_c = {
        "id": "c",
        "wire": build_output_wire(
            {
                "p": [atom("renamedseed")],
                "t": [pkt("relabel", atom("altlabel"))],
                "x": [atom("pd2image")],
            }
        ),
    }
    family = {
        "root": "r",
        "nodes": {"r": node_r, "a": node_a, "b": node_b, "c": node_c},
        "edges": [("r", "a"), ("r", "b"), ("r", "c")],
        "demands": demands,
    }
    home_skel = skeleton_digest(node_a["wire"])
    raw_sha_a = hashlib.sha256(node_a["wire"].encode("utf-8")).hexdigest()
    raw_sha_c = hashlib.sha256(node_c["wire"].encode("utf-8")).hexdigest()

    bind_a = antibody_binds(node_a, home_skel, demands, demands)
    bind_b = antibody_binds(node_b, home_skel, demands, demands)
    bind_c = antibody_binds(node_c, home_skel, demands, demands)
    bind_xf = antibody_binds(node_a, home_skel, demands, ["pd1factors"])

    # Guarded partial operads operating directly on node payloads.
    def o_forget(node):
        x_tokens = payload_text(
            section_payloads(parse_wire(node["wire"]))["x"]
        )
        if "pd2image" not in x_tokens:
            return {"outcome": "receipt", "node": node["id"], "value": "composed"}
        return {"outcome": "refused", "node": node["id"], "value": None}

    def o_non_descent(node):
        x_tokens = payload_text(
            section_payloads(parse_wire(node["wire"]))["x"]
        )
        if "pd2image" not in x_tokens:
            return {"outcome": "receipt", "node": node["id"], "value": "composed"}
        return {
            "outcome": "NON_DESCENT",
            "value": None,
            "obstruction_cell": {
                "cell_dim": 3,
                "blocked_op": "O_non_descent",
                "node": node["id"],
                "reason": "pd2image",
                "reassociation_blocked": True,
            },
        }

    ok_forget = o_forget(node_b)
    blocked = o_non_descent(node_a)
    cell_ok = replay_obstruction_cell(
        blocked["obstruction_cell"], node_a["wire"]
    )
    bad_cell = dict(blocked["obstruction_cell"], reason="missingreason")
    bad_cell_rejected = not replay_obstruction_cell(bad_cell, node_a["wire"])
    refusal = host_refuse(build_output_wire()[:-1])

    results = {
        "family_has_4_nodes_3_edges": (
            len(family["nodes"]) == 4 and len(family["edges"]) == 3
        ),
        "binds_to_failure_a": bind_a["bound"] and bind_a["skeleton_match"],
        "autoimmunity_no_bind_b": (
            not bind_b["bound"] and bind_b["skeleton_match"]
        ),
        "antigen_escape_renamed_differs": (
            node_c["wire"] != node_a["wire"] and raw_sha_c != raw_sha_a
        ),
        "antigen_escape_binds_c": (
            bind_c["bound"] and not bind_c["skeleton_match"]
        ),
        "cross_family_refused": (
            not bind_xf["bound"] and not bind_xf["transport_ok"]
        ),
        "o_forget_receipt": ok_forget["outcome"] == "receipt",
        "o_non_descent_typed": (
            blocked["outcome"] == "NON_DESCENT" and blocked["value"] is None
        ),
        "obstruction_3cell_replayed": cell_ok and bad_cell_rejected,
        "malformed_node_refused": (
            refusal["verdict"] == "refused"
            and refusal["obstruction"] == "malformed"
            and validate_output_wire(refusal["refusal_wire"])["v"] == 2
        ),
    }
    return all(results.values()), {
        "evidence_class": "finite_control",
        "controls": results,
    }


# ------------------------------------------------- Glue as local checks

def check_glue_recast():
    """BAOL-03: Glue admitted only as a replayable family of local checks.

    A glue claim is a finite list of (pair, check) entries. The host
    recomputes each check against the finite observation table; asserted
    results are ignored. A bare static-relation assertion (no checks), a
    fabricated pass, and a check borrowed from a different pair (even when
    the target pair actually agrees on observations) are all refused.
    This recasts Glue inside the v4 ontology fence; it does not establish
    equivalence with the calculus conjectured in 000 section 4.
    """
    observe = {"a": "u0", "b": "u0", "c": "u1", "d": "u0", "e": "u0"}

    def replay(claim):
        checks = claim.get("local_checks")
        if not checks:
            return False, "static_relation_without_local_checks"
        for entry in checks:
            pair = entry.get("pair")
            if not isinstance(pair, list) or len(pair) != 2:
                return False, "malformed_pair"
            borrowed = entry.get("borrowed_from", claim.get("borrowed_from"))
            if borrowed is not None and borrowed != pair:
                return False, "check_pair_mismatch"
            left, right = pair
            recomputed = observe[left] == observe[right]
            if entry.get("asserted") is not recomputed:
                return False, "asserted_result_disagrees_with_replay"
            if not recomputed:
                return False, "local_check_fails_on_replay"
        return True, "glue_replayed"

    cases = {
        "honest_glue_admitted": (
            {"local_checks": [{"pair": ["a", "b"], "asserted": True}]},
            True,
            "glue_replayed",
        ),
        "static_relation_refused": (
            {"relation": "Glue a b"},
            False,
            "static_relation_without_local_checks",
        ),
        "fabricated_pass_refused": (
            {"local_checks": [{"pair": ["a", "c"], "asserted": True}]},
            False,
            "asserted_result_disagrees_with_replay",
        ),
        "substituted_check_refused": (
            # (d, e) agrees in observe (both u0), so refusal MUST come
            # from borrowed_from != pair rather than observation mismatch.
            {
                "local_checks": [{"pair": ["d", "e"], "asserted": True}],
                "borrowed_from": ["a", "b"],
            },
            False,
            "check_pair_mismatch",
        ),
    }
    results = {}
    for name, (claim, expected_ok, expected_reason) in cases.items():
        admitted, reason = replay(claim)
        results[name] = admitted == expected_ok and reason == expected_reason
    return all(results.values()), {
        "evidence_class": "finite_control",
        "controls": results,
        "scope": "recast inside v4 fence; equivalence with 000 s4 calculus "
                 "not established",
    }


# ------------------------------------------------------- mutation controls

def rank_r(wire_text, fixture_results):
    """v4 rank R for one wire given host fixture outcomes (007 s4)."""
    payloads = section_payloads(parse_wire(wire_text))
    x = payload_text(payloads["x"])
    v = payload_text(payloads["v"])
    unresolved = 0 if x == ["none"] else 1
    failed_fixtures = sum(1 for ok, _ in fixture_results if not ok)
    unverified = 1 if v == ["1"] else 0
    return unresolved + failed_fixtures + unverified


def check_mutations():
    good = build_output_wire()
    reordered = serialize(
        pkt(
            "o",
            pkt("t", atom("none")),
            pkt("p", atom("seed")),
            *(pkt(n, atom("self") if n == "n" else atom("1") if n == "v" else atom("none"))
              for n in SECTIONS[2:]),
        )
    )
    missing = serialize(
        pkt(
            "o",
            *(pkt(n, atom("seed") if n == "p" else atom("none"))
              for n in SECTIONS[:-1]),
        )
    )
    cases = {
        "valid_wire_admitted": (good, True),
        "empty_node_forbidden": (good.replace("<seed>", "<>"), False),
        "model_v0_rejected": (build_output_wire({"v": [atom("0")]}), False),
        "unbalanced_refused": (good[:-1], False),
        "uppercase_refused": (good.replace("seed", "Seed"), False),
        "space_refused": (good.replace("seed", "se ed"), False),
        "trailing_content_refused": (good + "<x>", False),
        "bare_head_rejected": (
            "<o" + "".join("<%s<none>>" % n for n in SECTIONS) + ">",
            False,
        ),
        "refusal_without_obstruction_refused": (
            build_output_wire(
                {"v": [atom("2")], "x": [atom("none")], "c": [atom("none")]}
            ),
            False,
        ),
        "refusal_with_result_refused": (
            build_output_wire(
                {"v": [atom("2")], "x": [atom("malformed")], "c": [atom("result")]}
            ),
            False,
        ),
        "honest_refusal_admitted": (canonical_refusal_wire(), True),
        "section_reorder_refused": (reordered, False),
        "missing_section_refused": (missing, False),
        "fabricated_host_receipt_refused": (
            build_output_wire(
                {"w": [atom("hostverified")], "v": [atom("0")]}
            ),
            False,
        ),
    }

    results = {}
    for name, (wire, expected_admissible) in cases.items():
        try:
            validate_output_wire(wire)
            admissible = True
        except WireError:
            admissible = False
        results[name] = admissible == expected_admissible

    # Codec roundtrip (pd4 nonrenaming, syntactic half).
    results["codec_roundtrip_identity"] = serialize(parse_wire(good)) == good

    # Exercise rank_r: v=1 or nonempty x cannot pass as R=0 fixpoint.
    results["rank_r_unverified_nonzero"] = rank_r(good, [(True, "F1")]) == 1
    results["rank_r_residual_nonzero"] = (
        rank_r(build_output_wire({"x": [atom("pd2image")]}), [(False, "F2")])
        == 3
    )
    results["rank_r_host_zero"] = (
        rank_r(build_output_wire({"v": [atom("0")]}), [(True, "F1")]) == 0
    )
    return all(results.values()), {
        "evidence_class": "finite_control",
        "controls": results,
    }


# ------------------------------------------------------------------- main

def run_all():
    checks = []
    for name, fn in (
        ("F1", check_f1),
        ("F2", check_f2),
        ("F3", check_f3),
        ("spec_007_wires", check_spec_007_wires),
        ("minifamily", check_minifamily),
        ("glue_recast", check_glue_recast),
        ("mutations", check_mutations),
    ):
        ok, detail = fn()
        checks.append({"check": name, "pass": ok, **detail})
    receipt = {
        "runner": "host_replay_v4",
        "contract": "gamma38-operational-research-seed-v4",
        "authority_effect": "none",
        "protected_demands": PROTECTED_DEMANDS,
        "checks": checks,
        "all_pass": all(c["pass"] for c in checks),
        "note": "Host replay receipt for the checks above only. It "
                "promotes no model wire and no compression claim.",
    }
    return receipt


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--wire":
        result = host_refuse(sys.argv[2])
        print(json.dumps(result, indent=2, sort_keys=True))
        sys.exit(0 if result["verdict"] == "admissible_model_wire" else 1)
    receipt = run_all()
    print(json.dumps(receipt, indent=2, sort_keys=True))
    sys.exit(0 if receipt["all_pass"] else 1)
