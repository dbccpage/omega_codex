#!/usr/bin/env python3
"""Independent checker for MUSE-IR-004 CP2 quotient receipts.

Takes only the input system JSON and a receipt JSON. It does NOT import
the solver (quotient.py); validation, simulation, refinement replay and
the shortest-witness BFS are reimplemented here from SPEC.md, so a solver
bug cannot rubber-stamp itself through shared code.

Exit codes: 0 = receipt accepted, 2 = receipt/input rejected (reason on
stdout as JSON), 1 = usage / IO error.
AuthorityEffect: None. Read-only.
"""
import hashlib
import json
import sys
from collections import deque


class Reject(Exception):
    pass


def _bad_float(text):
    raise Reject("float literal not allowed (exact arithmetic only): " + text)


def _bad_constant(text):
    raise Reject("non-JSON constant not allowed: " + text)


def _dup_keys(pairs):
    seen = {}
    for key, value in pairs:
        if key in seen:
            raise Reject("duplicate JSON object key: " + repr(key))
        seen[key] = value
    return seen


def load_json(text, what):
    try:
        return json.loads(text, parse_float=_bad_float,
                          parse_constant=_bad_constant,
                          object_pairs_hook=_dup_keys)
    except Reject:
        raise
    except Exception as exc:
        raise Reject(what + " is not valid JSON: " + str(exc))


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def require(cond, reason):
    if not cond:
        raise Reject(reason)


def exact_fields(obj, fields, where):
    require(isinstance(obj, dict), where + " must be a JSON object")
    require(set(obj.keys()) == set(fields),
            where + " must have exactly fields " + repr(sorted(fields)) +
            ", got " + repr(sorted(obj.keys())))


# ---------------------------------------------------------------- input ---

def check_system(obj):
    exact_fields(obj, ["schema_version", "kind", "states", "readouts",
                       "operations"], "input")
    require(is_int(obj["schema_version"]) and obj["schema_version"] == 1,
            "schema_version must be the integer 1")
    require(obj["kind"] == "finite_system",
            "kind must be 'finite_system'; samples of an infinite system "
            "cannot support a coarseness claim")
    states = obj["states"]
    require(isinstance(states, list) and len(states) > 0,
            "states must be a non-empty list (empty carrier rejected)")
    for s in states:
        require(isinstance(s, str) and s != "",
                "every state must be a non-empty string")
    require(len(set(states)) == len(states), "duplicate states")
    carrier = set(states)

    readouts = obj["readouts"]
    require(isinstance(readouts, dict) and len(readouts) > 0,
            "readouts must be a non-empty object")
    values_by_readout = {}
    for name, spec in readouts.items():
        require(isinstance(name, str) and name != "",
                "readout names must be non-empty strings")
        exact_fields(spec, ["values", "equality"], "readout " + repr(name))
        require(spec["equality"] == "exact_json_scalar",
                "readout " + repr(name) + " equality must be declared "
                "'exact_json_scalar'")
        vals = spec["values"]
        require(isinstance(vals, dict), "readout values must be an object")
        require(set(vals.keys()) == carrier,
                "readout " + repr(name) + " must cover exactly the carrier")
        for s in states:
            v = vals[s]
            require(v is None or isinstance(v, (str, bool)) or is_int(v),
                    "readout " + repr(name) + " value at " + repr(s) +
                    " must be a JSON scalar (no floats/arrays/objects)")
        values_by_readout[name] = vals

    require(isinstance(obj["operations"], list),
            "operations must be a list (possibly empty)")
    transitions_by_op = {}
    for entry in obj["operations"]:
        exact_fields(entry, ["name", "applicability", "transitions",
                             "refusal_semantics"], "operation")
        name = entry["name"]
        require(isinstance(name, str) and name != "",
                "operation names must be non-empty strings")
        require(name not in transitions_by_op,
                "duplicate operation name: " + repr(name))
        trans = entry["transitions"]
        require(isinstance(trans, dict),
                "operation " + repr(name) + " transitions must be an object")
        for src, dst in trans.items():
            require(src in carrier,
                    "operation " + repr(name) + " source outside carrier: "
                    + repr(src))
            require(dst in carrier,
                    "operation " + repr(name) + " target outside carrier: "
                    + repr(dst))
        if entry["applicability"] == "total":
            require(entry["refusal_semantics"] == "none_total",
                    "total operation " + repr(name) + " must declare "
                    "refusal_semantics 'none_total'")
            require(set(trans.keys()) == carrier,
                    "total operation " + repr(name) +
                    " must transition from every state")
        elif entry["applicability"] == "partial":
            require(entry["refusal_semantics"] ==
                    "missing_transition_is_refusal",
                    "partial operation " + repr(name) + " must declare "
                    "refusal_semantics 'missing_transition_is_refusal'")
        else:
            raise Reject("operation " + repr(name) +
                         " applicability must be 'total' or 'partial'")
        transitions_by_op[name] = trans

    return {
        "states": list(states),
        "carrier": carrier,
        "readout_names": sorted(values_by_readout.keys()),
        "readouts": values_by_readout,
        "op_names": sorted(transitions_by_op.keys()),
        "transitions": transitions_by_op,
    }


def readout_vec(sysm, state):
    return tuple(canon(sysm["readouts"][r][state])
                 for r in sysm["readout_names"])


def readout_map(sysm, state):
    return {r: sysm["readouts"][r][state] for r in sysm["readout_names"]}


def successor(sysm, state, op):
    return sysm["transitions"][op].get(state)  # None means refusal


def simulate(sysm, state, sequence):
    current = state
    for pos, op in enumerate(sequence):
        nxt = successor(sysm, current, op)
        if nxt is None:
            return {"outcome": "refusal", "refused_op": op,
                    "at_step": pos + 1}
        current = nxt
    return {"outcome": "state", "state": current,
            "readouts": readout_map(sysm, current)}


def observations_differ(a, b):
    if a["outcome"] != b["outcome"]:
        return True
    if a["outcome"] == "refusal":
        return a["at_step"] != b["at_step"]
    return canon(a["readouts"]) != canon(b["readouts"])


def shortest_witness(sysm, start_a, start_b):
    """Recompute BFS distance + lexicographic tie-break winner.

    Returns the lexicographically smallest shortest distinguishing
    sequence, or None when the two states are indistinguishable.
    """
    if readout_vec(sysm, start_a) != readout_vec(sysm, start_b):
        return []
    seen = {(start_a, start_b)}
    frontier = deque([(start_a, start_b, ())])
    while frontier:
        x, y, path = frontier.popleft()
        for op in sysm["op_names"]:  # lexicographic expansion order
            dx = successor(sysm, x, op)
            dy = successor(sysm, y, op)
            if (dx is None) != (dy is None):
                return list(path) + [op]
            if dx is None:
                continue  # both refused at the same step: dead end
            if readout_vec(sysm, dx) != readout_vec(sysm, dy):
                return list(path) + [op]
            if (dx, dy) not in seen:
                seen.add((dx, dy))
                frontier.append((dx, dy, path + (op,)))
    return None


# -------------------------------------------------------------- receipt ---

def canon_blocks(blocks):
    return sorted([sorted(b) for b in blocks])


def check_blocks(sysm, receipt):
    blocks = receipt["blocks"]
    require(isinstance(blocks, list) and len(blocks) > 0,
            "blocks must be a non-empty list")
    flat = []
    for block in blocks:
        require(isinstance(block, list) and len(block) > 0,
                "every block must be a non-empty list (missing/empty block)")
        for s in block:
            require(s in sysm["carrier"],
                    "block contains state outside carrier: " + repr(s))
        flat.extend(block)
    require(len(flat) == len(set(flat)),
            "blocks are not disjoint (a state appears in two blocks)")
    require(set(flat) == sysm["carrier"],
            "blocks do not cover the carrier (missing block/state)")
    require(blocks == canon_blocks(blocks),
            "blocks must be in canonical order (each sorted, list sorted)")
    return blocks


def check_image(sysm, receipt, blocks):
    index_of = {}
    for i, block in enumerate(blocks):
        for s in block:
            index_of[s] = i
    block_readouts = receipt["block_readouts"]
    block_transitions = receipt["block_transitions"]
    require(isinstance(block_readouts, list) and
            len(block_readouts) == len(blocks),
            "block_readouts must align with blocks")
    require(isinstance(block_transitions, list) and
            len(block_transitions) == len(blocks),
            "block_transitions must align with blocks")
    for i, block in enumerate(blocks):
        # readout agreement within the block + image readout realizability
        expected_readout = readout_map(sysm, block[0])
        for s in block:
            require(canon(readout_map(sysm, s)) == canon(expected_readout),
                    "readout disagreement inside block " + str(i) +
                    " at state " + repr(s))
        require(canon(block_readouts[i]) == canon(expected_readout),
                "block_readouts[" + str(i) + "] does not match the "
                "readouts realized by its states")
        row = block_transitions[i]
        require(isinstance(row, dict) and
                set(row.keys()) == set(sysm["op_names"]),
                "block_transitions[" + str(i) + "] must give exactly one "
                "entry per operation")
        for op in sysm["op_names"]:
            # transition congruence + realizability: every member must
            # refuse together, or land together in the claimed block.
            outcomes = set()
            for s in block:
                dst = successor(sysm, s, op)
                outcomes.add(None if dst is None else index_of[dst])
            require(len(outcomes) == 1,
                    "transition incongruence: block " + str(i) + " under "
                    "operation " + repr(op) + " reaches " +
                    repr(sorted(str(o) for o in outcomes)))
            realized = outcomes.pop()
            require(row[op] == realized and
                    (row[op] is None or is_int(row[op])),
                    "block_transitions[" + str(i) + "][" + repr(op) +
                    "] is not the transition realized by its states")
    return index_of


def check_witnesses(sysm, receipt, blocks):
    witnesses = receipt["distinguishing_witnesses"]
    require(isinstance(witnesses, list),
            "distinguishing_witnesses must be a list")
    expected_pairs = [(i, j) for i in range(len(blocks))
                      for j in range(i + 1, len(blocks))]
    require(len(witnesses) == len(expected_pairs),
            "exactly one distinguishing witness per pair of distinct "
            "blocks is required (missing or extra witness)")
    for witness, (i, j) in zip(witnesses, expected_pairs):
        exact_fields(witness,
                     ["block_a", "block_b", "state_a", "state_b", "sequence",
                      "endpoint_a", "endpoint_b"], "witness")
        require(is_int(witness["block_a"]) and is_int(witness["block_b"])
                and witness["block_a"] == i and witness["block_b"] == j,
                "witnesses must be ordered by (block_a, block_b) covering "
                "every pair; expected " + repr((i, j)))
        require(witness["state_a"] == blocks[i][0] and
                witness["state_b"] == blocks[j][0],
                "witness states must be the lexicographically smallest "
                "representatives of their blocks")
        seq = witness["sequence"]
        require(isinstance(seq, list), "witness sequence must be a list")
        for op in seq:
            require(op in sysm["transitions"],
                    "witness uses unknown/invalid operation: " + repr(op))
        ep_a = simulate(sysm, witness["state_a"], seq)
        ep_b = simulate(sysm, witness["state_b"], seq)
        require(canon(witness["endpoint_a"]) == canon(ep_a),
                "false endpoint_a for block pair " + repr((i, j)) +
                ": claimed " + repr(witness["endpoint_a"]) +
                ", recomputed " + repr(ep_a))
        require(canon(witness["endpoint_b"]) == canon(ep_b),
                "false endpoint_b for block pair " + repr((i, j)) +
                ": claimed " + repr(witness["endpoint_b"]) +
                ", recomputed " + repr(ep_b))
        require(observations_differ(ep_a, ep_b),
                "witness for block pair " + repr((i, j)) +
                " does not distinguish (endpoints agree); the split is "
                "unnecessary / partition is over-refined")
        best = shortest_witness(sysm, witness["state_a"], witness["state_b"])
        require(best is not None,
                "no distinguishing sequence exists for block pair " +
                repr((i, j)) + "; partition is over-refined")
        require(seq == best,
                "witness for block pair " + repr((i, j)) +
                " is not the lexicographically smallest shortest sequence: "
                "claimed " + repr(seq) + ", recomputed " + repr(best))


def check_refinement_log(sysm, receipt, blocks):
    log = receipt["refinement_log"]
    require(isinstance(log, list) and len(log) > 0,
            "refinement_log must be a non-empty list")
    # initial partition must be exactly the readout-signature partition
    groups = {}
    for s in sysm["states"]:
        groups.setdefault(readout_vec(sysm, s), []).append(s)
    expected_initial = canon_blocks(list(groups.values()))
    previous_after = None
    for pos, entry in enumerate(log):
        exact_fields(entry, ["iteration", "blocks_before", "signatures",
                             "blocks_after"], "refinement_log entry")
        require(is_int(entry["iteration"]) and entry["iteration"] == pos,
                "refinement_log iterations must be 0,1,2,... in order")
        before = entry["blocks_before"]
        require(before == canon_blocks(before) and
                sorted(s for b in before for s in b) ==
                sorted(sysm["states"]),
                "refinement_log blocks_before at iteration " + str(pos) +
                " is not a canonical partition of the carrier")
        if pos == 0:
            require(before == expected_initial,
                    "refinement must start from the readout-signature "
                    "partition")
        else:
            require(before == previous_after,
                    "refinement_log does not chain at iteration " + str(pos))
        index_of = {}
        for i, block in enumerate(before):
            for s in block:
                index_of[s] = i
        signatures = entry["signatures"]
        require(isinstance(signatures, dict) and
                set(signatures.keys()) == sysm["carrier"],
                "refinement_log signatures must cover exactly the carrier")
        recomputed = {}
        for s in sysm["states"]:
            trans = []
            for op in sysm["op_names"]:
                dst = successor(sysm, s, op)
                trans.append([op, None if dst is None else index_of[dst]])
            recomputed[s] = [[sysm["readouts"][r][s]
                              for r in sysm["readout_names"]], trans]
            require(canon(signatures[s]) == canon(recomputed[s]),
                    "refinement_log signature mismatch at iteration " +
                    str(pos) + " for state " + repr(s))
        split = []
        for block in before:
            sub = {}
            for s in block:
                sub.setdefault(canon(recomputed[s]), []).append(s)
            split.extend(sub.values())
        require(entry["blocks_after"] == canon_blocks(split),
                "refinement_log blocks_after at iteration " + str(pos) +
                " is not the signature split of blocks_before")
        previous_after = entry["blocks_after"]
    require(previous_after == blocks,
            "refinement_log final partition does not equal receipt blocks")
    require(log[-1]["blocks_before"] == log[-1]["blocks_after"],
            "refinement_log must end at a stable partition "
            "(last split changes nothing)")


def check_receipt(system_obj, receipt):
    sysm = check_system(system_obj)
    exact_fields(receipt,
                 ["schema_version", "kind", "status", "input_digest",
                  "budget", "work_used", "blocks", "block_readouts",
                  "block_transitions", "distinguishing_witnesses",
                  "refinement_log"], "receipt")
    require(is_int(receipt["schema_version"]) and
            receipt["schema_version"] == 1,
            "receipt schema_version must be the integer 1")
    require(receipt["kind"] == "quotient_receipt",
            "receipt kind must be 'quotient_receipt'")
    require(receipt["status"] == "SUCCESS",
            "receipt status is not SUCCESS (got " +
            repr(receipt["status"]) + "); no quotient claim to accept")
    digest = "sha256:" + hashlib.sha256(canon(system_obj)).hexdigest()
    require(receipt["input_digest"] == digest,
            "input_digest mismatch: receipt was not produced from this "
            "input (altered input or altered receipt)")
    require(is_int(receipt["budget"]) and receipt["budget"] > 0,
            "budget must be a positive integer")
    require(is_int(receipt["work_used"]) and
            0 < receipt["work_used"] <= receipt["budget"],
            "work_used must be a positive integer within budget")
    blocks = check_blocks(sysm, receipt)
    check_image(sysm, receipt, blocks)
    check_witnesses(sysm, receipt, blocks)
    check_refinement_log(sysm, receipt, blocks)
    return {"status": "ACCEPTED", "blocks": len(blocks),
            "witnesses": len(receipt["distinguishing_witnesses"]),
            "input_digest": digest}


def main(argv):
    if len(argv) != 3:
        sys.stderr.write("usage: checker.py INPUT.json RECEIPT.json\n")
        return 1
    try:
        with open(argv[1], "r", encoding="utf-8") as fh:
            system_obj = load_json(fh.read(), "input")
        with open(argv[2], "r", encoding="utf-8") as fh:
            receipt = load_json(fh.read(), "receipt")
    except Reject as exc:
        sys.stdout.write(json.dumps(
            {"status": "REJECTED", "reason": str(exc)}, sort_keys=True) + "\n")
        return 2
    except OSError as exc:
        sys.stderr.write("io error: " + str(exc) + "\n")
        return 1
    try:
        verdict = check_receipt(system_obj, receipt)
    except Reject as exc:
        sys.stdout.write(json.dumps(
            {"status": "REJECTED", "reason": str(exc)}, sort_keys=True) + "\n")
        return 2
    sys.stdout.write(json.dumps(verdict, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
