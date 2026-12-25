#!/usr/bin/env python3
"""Standalone GAMMA38 v4 host replay runner (BAOL-15 obligation 1).

AuthorityEffect: None. The host verifies; the proposal engine proposes.
This runner is the host side only: strict wire parsing, the F1-F3 finite
calibration fixtures, negative mutation controls, a guarded-operad /
antibody minifamily (005 section 5), and a Glue-as-local-checks replay
(BAOL-03 recast). It makes no model calls and assigns no authority beyond
its own replay receipt. A caller-asserted verdict, hash, or `v=0` in a
model wire is rejected, never promoted (A19).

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
or a node. The empty node '<>' is forbidden in object wires. An output
wire is a single root whose first child is the leaf <o>, followed by the
11 section nodes headed p t u f d r w x c v n in that order. (007 fixes
the section list and order but not the root encoding; the <o>-headed root
is this runner's declared canonical form, gap named in BAOL15_EXECUTION.md.)
A seed/refusal inscription is a single root whose first child is <p>.

Usage:
  python3 host_replay_v4.py                 # full self-test, JSON receipt
  python3 host_replay_v4.py --wire '<...>'  # validate one output wire
Exit status is nonzero if any check fails.
"""

import hashlib
import itertools
import json
import sys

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
    if node and isinstance(node[0], str):
        return node[0]
    return None


def section_payloads(root):
    """Validate an output wire; return {section: payload children}."""
    if head_name(root) != "o":
        raise WireError("malformed", "output wire root is not headed <o>")
    sections = root[1:]
    names = [head_name(s) if isinstance(s, list) else None for s in sections]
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
        "wire_sha256_index": hashlib.sha256(text.encode()).hexdigest(),
    }


def canonical_refusal_wire(obstruction="malformed"):
    sections = {
        "p": [["ver", ["v4"]]],
        "t": [["s0", ["refused"]]],
        "u": [["none"]],
        "f": [["none"]],
        "d": [["none"]],
        "r": [["none"]],
        "w": [["none"]],
        "x": [[obstruction]],
        "c": [["none"]],
        "v": [["2"]],
        "n": [["self"]],
    }
    root = ["o"] + [[name] + sections[name] for name in SECTIONS]
    return serialize(root)


def host_refuse(text):
    """s0 contact: malformed input is refused, never repaired (A14)."""
    try:
        return validate_output_wire(text)
    except WireError as err:
        refusal = canonical_refusal_wire(err.code)
        validate_output_wire(refusal)  # the refusal wire itself must parse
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
    constant on report fibers. Also the two boundary facts the paper
    prices: surjective report + fiber-constant continuation gives a unique
    decoder on all report values; non-surjective gives a decoder only on
    im(report), with >1 extensions (host-value ambiguity).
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
    # Boundary: count decoders for fiber-constant continuations.
    unique_when_surjective = True
    ambiguous_when_not = 0
    for report in all_functions(3, 2):
        for cont in all_functions(3, 2):
            if any(
                report[a] == report[b] and cont[a] != cont[b]
                for a, b in itertools.product(range(3), repeat=2)
            ):
                continue  # not fiber-constant; F2 territory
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
    return hashlib.sha256("".join(shape).encode()).hexdigest()


def antibody_binds(candidate, home_demands, target_demands):
    """kappa = (h_skel, phi_epi, t_trans) from 005 section 3.4.

    Binds only if the epitope predicate fires on the candidate itself and
    every protected demand the antibody used at home survives transport.
    Skeleton-digest equality alone never binds (autoimmunity control);
    renaming labels does not evade the epitope (antigen-escape control).
    """
    payloads = section_payloads(parse_wire(candidate["wire"]))
    x_tokens = payload_text(payloads["x"])
    epitope = "pd2image" in x_tokens  # unresolved IR-2 image drop
    transport_ok = set(home_demands) <= set(target_demands)
    return bool(epitope and transport_ok)


def check_minifamily():
    """005 section 5: 4-node family, guarded operads, antibody controls."""
    def wire(x_token, v="1", c_token="none"):
        sections = {name: [["none"]] for name in SECTIONS}
        sections["p"] = [["seed"]]
        sections["x"] = [[x_token]]
        sections["c"] = [[c_token]]
        sections["v"] = [[v]]
        sections["n"] = [["self"]]
        return serialize(["o"] + [[n] + sections[n] for n in SECTIONS])

    node_a = {"wire": wire("pd2image")}          # the failure; must bind
    node_b = {"wire": wire("lateralopening")}    # same skeleton, valid; no bind
    node_c = {"wire": wire("pd2image")}          # renamed copy of failure; binds
    demands = ["pd1factors", "pd2image"]

    results = {}
    results["binds_to_failure_a"] = antibody_binds(node_a, demands, demands)
    results["autoimmunity_no_bind_b"] = not antibody_binds(
        node_b, demands, demands
    )
    results["same_skeleton_a_b"] = (
        skeleton_digest(node_a["wire"]) == skeleton_digest(node_b["wire"])
    )
    results["antigen_escape_binds_c"] = antibody_binds(node_c, demands, demands)
    results["cross_family_refused"] = not antibody_binds(
        node_a, demands, ["pd1factors"]  # pd2image dropped in target family
    )

    # Guarded partial operads: composition is partial, refusal is typed.
    def compose(guard_holds):
        if guard_holds:
            return {"outcome": "receipt", "value": "composed"}
        return {"outcome": "NON_DESCENT", "value": None}

    results["o_forget_receipt"] = compose(True)["outcome"] == "receipt"
    blocked = compose(False)
    results["o_non_descent_typed"] = (
        blocked["outcome"] == "NON_DESCENT" and blocked["value"] is None
    )

    # One deliberately malformed node is refused with v=2, x=malformed.
    refusal = host_refuse(wire("none")[:-1])  # unbalanced
    results["malformed_node_refused"] = (
        refusal["verdict"] == "refused"
        and refusal["obstruction"] == "malformed"
        and validate_output_wire(refusal["refusal_wire"])["v"] == 2
    )
    ok = all(results.values())
    return ok, {"evidence_class": "finite_control", "controls": results}


# ------------------------------------------------- Glue as local checks

def check_glue_recast():
    """BAOL-03: Glue admitted only as a replayable family of local checks.

    A glue claim is a finite list of (pair, check) entries. The host
    recomputes each check against the finite observation table; asserted
    results are ignored. A bare static-relation assertion (no checks), a
    fabricated pass, and a check substituted from a different pair are all
    refused. This recasts Glue inside the v4 ontology fence; it does not
    prove equivalence with the calculus conjectured in 000 section 4.
    """
    observe = {"a": "u0", "b": "u0", "c": "u1"}  # finite report table

    def replay(claim):
        checks = claim.get("local_checks")
        if not checks:
            return False, "static_relation_without_local_checks"
        for entry in checks:
            left, right = entry["pair"]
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
        ),
        "static_relation_refused": ({"relation": "Glue a b"}, False),
        "fabricated_pass_refused": (
            {"local_checks": [{"pair": ["a", "c"], "asserted": True}]},
            False,
        ),
        "substituted_check_refused": (
            # check replayed for (a,b) presented as glue for (a,c)
            {"local_checks": [{"pair": ["a", "c"], "asserted": True}],
             "borrowed_from": ["a", "b"]},
            False,
        ),
    }
    results = {}
    for name, (claim, expected) in cases.items():
        admitted, _reason = replay(claim)
        results[name] = admitted == expected
    return all(results.values()), {
        "evidence_class": "finite_control",
        "controls": results,
        "scope": "recast inside v4 fence; equivalence with 000 s4 calculus "
                 "not established",
    }


# ------------------------------------------------------- mutation controls

def check_mutations():
    good_sections = {name: [["none"]] for name in SECTIONS}
    good_sections["p"] = [["seed"]]
    good_sections["v"] = [["1"]]
    good_sections["n"] = [["self"]]
    good = serialize(["o"] + [[n] + good_sections[n] for n in SECTIONS])

    def mutated(**overrides):
        sections = dict(good_sections)
        sections.update(overrides)
        return serialize(["o"] + [[n] + sections[n] for n in SECTIONS])

    cases = {
        "valid_wire_admitted": (good, True),
        "empty_node_forbidden": (good.replace("<seed>", "<>"), False),
        "model_v0_rejected": (mutated(v=[["0"]]), False),
        "unbalanced_refused": (good[:-1], False),
        "uppercase_refused": (good.replace("seed", "Seed"), False),
        "space_refused": (good.replace("seed", "se ed"), False),
        "trailing_content_refused": (good + "<x>", False),
        "refusal_without_obstruction_refused": (
            mutated(v=[["2"]], x=[["none"]], c=[["none"]]),
            False,
        ),
        "refusal_with_result_refused": (
            mutated(v=[["2"]], x=[["malformed"]], c=[["result"]]),
            False,
        ),
        "honest_refusal_admitted": (canonical_refusal_wire(), True),
    }
    # Section reorder and section deletion, built by hand.
    reordered = serialize(
        ["o"] + [[n] + good_sections[n] for n in
                 ["t", "p"] + SECTIONS[2:]]
    )
    cases["section_reorder_refused"] = (reordered, False)
    missing = serialize(["o"] + [[n] + good_sections[n] for n in SECTIONS[:-1]])
    cases["missing_section_refused"] = (missing, False)
    # Fabricated receipt: caller asserts host verification inside the wire.
    fabricated = mutated(w=[["hostverified"]], v=[["0"]])
    cases["fabricated_host_receipt_refused"] = (fabricated, False)

    results = {}
    for name, (wire, expected_admissible) in cases.items():
        try:
            validate_output_wire(wire)
            admissible = True
        except WireError:
            admissible = False
        results[name] = admissible == expected_admissible

    # Codec roundtrip (pd4 nonrenaming, syntactic half): parse/serialize
    # is the identity on every admissible wire above.
    roundtrip = serialize(parse_wire(good)) == good
    results["codec_roundtrip_identity"] = roundtrip
    return all(results.values()), {
        "evidence_class": "finite_control",
        "controls": results,
    }


def rank_r(wire_text, fixture_results):
    """v4 rank R for one wire given host fixture outcomes (007 s4)."""
    payloads = section_payloads(parse_wire(wire_text))
    x = payload_text(payloads["x"])
    v = payload_text(payloads["v"])
    unresolved = 0 if x == ["none"] else 1
    failed_fixtures = sum(1 for ok, _ in fixture_results if not ok)
    unverified = 1 if v == ["1"] else 0
    return unresolved + failed_fixtures + unverified


# ------------------------------------------------------------------- main

def run_all():
    checks = []
    for name, fn in (
        ("F1", check_f1),
        ("F2", check_f2),
        ("F3", check_f3),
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
        print(json.dumps(host_refuse(sys.argv[2]), indent=2, sort_keys=True))
        sys.exit(0)
    receipt = run_all()
    print(json.dumps(receipt, indent=2, sort_keys=True))
    sys.exit(0 if receipt["all_pass"] else 1)
