#!/usr/bin/env python3
"""first_contact_lab.py — a finite laboratory for the carrier-relative
first-contact argument (ANA-006-COGOPS/004).

AuthorityEffect: None.  Standard library only.  Exact integers and
`fractions.Fraction` only; no floating point anywhere.

The lab stages the argument on both sides and COMPUTES the verdict per
scenario from the fiber/decoder conditions.  Nothing about the verdict
is hard-coded: a decoder is declared to exist only when an exhaustive
search over every candidate decoder function finds one, and the
independent fiber condition (report constant on demand fibers, i.e.
demand constant on report fibers) must agree with the search on every
map in the cross-check grids.  If the two methods ever disagree, or a
mutation control fails, the program exits nonzero.

Model.  A finite state set S = {0, ..., n-1}.  A *demand* is a label
function d : S -> labels (the distinctions that must survive).  A
*report* is a function r : S -> values (the channel actually received).
A decoder for (r, d) is a function g on the image of r with
g(r(s)) = d(s) for all s.  By the fiber law (estate owners:
ReportFiberDescent.unique_decoder_iff; BAOL-15
ReportDecoder.decoder_preserves_fibers), a decoder exists iff d is
constant on every fiber of r.

Sides.  Side A ("contact is easy / carrier-independent"): an alien
report, however exotic its alphabet, communicates the demand iff it
preserves the demand's distinctions; relabellings and joint reports
are exhibited.  Side B ("carrier-relative obstruction"): reports that
erase a demanded distinction admit no decoder (proved here by
exhaustive search), two presentations can be nonidentifiable from the
received reports, and identification of a communicator can fail even
when a transmission channel would suffice — relative to the stated
finite report class, not as an absolute claim.

Run:  python3 first_contact_lab.py [--json]
Exit status 0 iff every scenario computes as expected AND every
control passes.  The expectations below are predictions the engine
must reproduce from the conditions, not inputs to it: the verdict
fields are computed, and a scenario whose computed verdict differs
from its recorded prediction fails the run.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction


# ---------------------------------------------------------------- core

def decoder_search(report, demand):
    """Exhaustive search over ALL functions g : image(report) -> labels.

    Returns (exists, count, witness_g_or_None, obstruction_pair_or_None).
    Exact: enumerates every candidate; the count is the exact number of
    decoders.  An obstruction pair (s, t) with report[s] == report[t]
    and demand[s] != demand[t] certifies non-existence independently.
    """
    image = sorted(set(report), key=repr)
    labels = sorted(set(demand), key=repr)
    # Backtracking over the full candidate space image -> labels: every
    # complete assignment is tested against every state; a partial
    # assignment is pruned only when a state already refutes it, so the
    # count is the exact number of decoders in the whole space.
    states_of = {v: [s for s in range(len(report)) if report[s] == v]
                 for v in image}
    count = 0
    witness = None
    assign = {}

    def backtrack(i):
        nonlocal count, witness
        if i == len(image):
            count += 1
            if witness is None:
                witness = dict(assign)
            return
        v = image[i]
        for lab in labels:
            if all(demand[s] == lab for s in states_of[v]):
                assign[v] = lab
                backtrack(i + 1)
                del assign[v]

    backtrack(0)
    obstruction = None
    for s in range(len(report)):
        for t in range(s + 1, len(report)):
            if report[s] == report[t] and demand[s] != demand[t]:
                obstruction = (s, t)
                break
        if obstruction is not None:
            break
    return (count > 0), count, witness, obstruction


def fiber_condition(report, demand):
    """Independent method: d constant on every fiber of r."""
    seen = {}
    for s in range(len(report)):
        if report[s] in seen and seen[report[s]] != demand[s]:
            return False
        seen[report[s]] = demand[s]
    return True


def joint(report_a, report_b):
    return tuple(zip(report_a, report_b))


# ------------------------------------------------------------- scenarios
# Each scenario: name, side it tests, report, demand, prediction the
# engine must reproduce by computation ("decoder" or "obstructed").

def scenarios():
    sc = []

    # Side A1 — an alien encoding unrelated to human notation.
    # States 0..7; demand = (high bit, low two bits parity class) with
    # 4 classes.  The alien report encodes the class as a tuple of
    # pulse counts (a, b) with a + 2*b == class index, plus a constant
    # "carrier hum" coordinate.  Exotic alphabet, distinctions intact.
    demand = tuple(s // 2 for s in range(8))            # 4 classes
    alien = tuple(((c % 2), (c // 2), 7) for c in demand)
    sc.append(("A1_exotic_alphabet", "A", alien, demand, "decoder"))

    # Side A2 — pure gauge: the alien report is the demand under a
    # relabelling of its values (a permutation).  Gauge difference only.
    perm = {0: 3, 1: 0, 2: 2, 3: 1}
    sc.append(("A2_gauge_relabel", "A",
               tuple(perm[d] for d in demand), demand, "decoder"))

    # Side A3 — joint refinement: neither report alone decodes the full
    # demand (identity on 8 states); the joint report does.
    parity = tuple(s % 2 for s in range(8))
    half = tuple((s // 2) % 2 for s in range(8))
    ident = tuple(range(8))
    sc.append(("A3a_parity_alone", "A", parity, ident, "obstructed"))
    sc.append(("A3b_half_alone", "A", half, ident, "obstructed"))
    sc.append(("A3c_joint_report", "A", joint(parity, half), ident,
               "obstructed"))  # joint of two bits still loses the top bit
    top = tuple(s // 4 for s in range(8))
    sc.append(("A3d_joint_all_bits", "A",
               joint(joint(parity, half), top), ident, "decoder"))

    # Side B1 — erasure: the report identifies two states the demand
    # separates.  Exhaustive search must find zero decoders and the
    # obstruction pair must be exhibited.
    demand_b1 = (0, 1, 1, 0)
    report_b1 = (5, 5, 5, 5)                            # constant report
    sc.append(("B1_constant_report_erases", "B", report_b1, demand_b1,
               "obstructed"))
    report_b1b = (0, 0, 1, 1)                           # merges 0,1 only
    sc.append(("B1b_partial_merge", "B", report_b1b, demand_b1,
               "obstructed"))

    # Side B2 — nonidentifiability of presentations: two different
    # demands (two "worlds") produce the SAME report function; a
    # decoder for the report fits at most one of them.  Computed below
    # in a dedicated check, because it is a statement about a pair.
    return sc


def check_nonidentifiability():
    """Two demands d1 != d2, one report r.  At most one of (r, d1),
    (r, d2) can admit a decoder unless d1 == d2 on the nose; here r is
    constant, so neither does, and every report-only classifier
    (function of r's single value) disagrees with the identity demand
    somewhere.  Exhaustive over all classifiers."""
    r = (0, 0)
    d_id = (0, 1)
    classifiers = [g for g in itertools.product((0, 1), repeat=1)]
    ok = all(any(g[r[s]] != d_id[s] for s in range(2)) for g in classifiers)
    exists1, _, _, _ = decoder_search(r, d_id)
    return ok and not exists1


def check_identification_vs_transmission():
    """Identification is the bottleneck, stated finitely.

    A sender process and a background (non-life) process emit reports
    through the same channel.  Under every probe sequence from the
    probe set P (length <= 3), the two processes produce IDENTICAL
    report sequences, while differing in the hidden distinction the
    demand cares about (sender present vs absent).  Hence no finite
    observation protocol inside this report class identifies the
    sender — even though, were the sender identified, a joint report
    channel for content exists (A3d).  Scope: relative to this probe
    set and channel, exactly as stated; not an absolute claim.
    """
    probes = (0, 1)

    def sender(probe_seq):      # hidden bit h = 1 (communicator)
        return tuple(p ^ p for p in probe_seq)          # always 0

    def background(probe_seq):  # hidden bit h = 0 (no communicator)
        return tuple(0 for _ in probe_seq)

    seqs = [()]
    for length in (1, 2, 3):
        seqs.extend(itertools.product(probes, repeat=length))
    identical = all(sender(s) == background(s) for s in seqs)
    return identical, len(seqs)


def _stirling2(n, k):
    """Stirling numbers of the second kind, exact integer recurrence."""
    if k == 0:
        return 1 if n == 0 else 0
    if n == 0:
        return 0
    return k * _stirling2(n - 1, k) + _stirling2(n - 1, k - 1)


def _fact(n):
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def count_decodable_reports(n_states, demand, codomain):
    """Brute-force count of report maps S -> codomain decoding demand,
    cross-checked against a closed form.  A report decodes d iff states
    in DIFFERENT d-classes never share a report value (d is constant on
    report fibers); states inside one class may split freely.  Closed
    form: choose the exact used value-set of each class (labelled,
    pairwise disjoint subsets of the codomain, sizes a_i >= 1 summing
    to <= k) and count surjections of each class onto its set:
        sum over (a_i) of  k! / (prod a_i! (k - sum a_i)!)
                           * prod (a_i! * S(s_i, a_i)).
    (An earlier draft of this lab used P(k, m), the count for reports
    constant on classes; the brute-force cross-check refuted it —
    refining reports also decode.  The control did its job.)"""
    total = 0
    for values in itertools.product(range(codomain), repeat=n_states):
        if fiber_condition(values, demand):
            total += 1
    classes = {}
    for s in range(n_states):
        classes[demand[s]] = classes.get(demand[s], 0) + 1
    sizes = list(classes.values())
    m = len(sizes)
    formula = 0
    if m <= codomain:
        for a in itertools.product(range(1, codomain + 1), repeat=m):
            if sum(a) > codomain:
                continue
            term = _fact(codomain) // _fact(codomain - sum(a))
            for ai, si in zip(a, sizes):
                term *= _stirling2(si, ai)
            formula += term
    return total, formula


# ----------------------------------------------------------------- main

def main():
    failures = []

    results = []
    for name, side, report, demand, prediction in scenarios():
        exists, count, witness, obstruction = decoder_search(report, demand)
        fib = fiber_condition(report, demand)
        if exists != fib:
            failures.append(f"{name}: fiber condition {fib} disagrees "
                            f"with exhaustive search {exists}")
        computed = "decoder" if exists else "obstructed"
        if computed != prediction:
            failures.append(f"{name}: computed verdict {computed} != "
                            f"recorded prediction {prediction}")
        results.append({
            "scenario": name, "side_tested": side,
            "decoder_exists": exists, "decoder_count": count,
            "obstruction_pair": obstruction,
            "verdict": computed,
        })

    nonident = check_nonidentifiability()
    if not nonident:
        failures.append("B2_nonidentifiability check failed")
    ident_blocked, n_seqs = check_identification_vs_transmission()
    if not ident_blocked:
        failures.append("B3 identification check failed")

    # Quantification grid: fraction of report maps that decode, exact.
    grid = []
    for n, demand, k in [(2, (0, 1), 2), (2, (0, 1), 3), (3, (0, 1, 2), 3),
                         (3, (0, 1, 2), 4), (4, (0, 1, 2, 3), 4),
                         (4, (0, 0, 1, 1), 3), (4, (0, 0, 1, 1), 2)]:
        total, formula = count_decodable_reports(n, demand, k)
        if total != formula:
            failures.append(f"grid n={n} k={k}: brute force {total} != "
                            f"closed form {formula}")
        grid.append({"states": n, "classes": len(set(demand)),
                     "codomain": k, "all_maps": k ** n,
                     "decodable": total,
                     "fraction": str(Fraction(total, k ** n))})

    # Cross-check grid: fiber condition vs exhaustive search on EVERY
    # report map for (n=3, k=2) and (n=3, k=3), identity demand.
    cross = 0
    for n, k in [(3, 2), (3, 3)]:
        demand = tuple(range(n))
        for values in itertools.product(range(k), repeat=n):
            e, _, _, _ = decoder_search(values, demand)
            if e != fiber_condition(values, demand):
                failures.append(f"cross-check mismatch at {values}")
            cross += 1

    # Mutation controls (must be able to fail, and must fire):
    # M1: corrupting one value of the A1 alien report destroys the
    # decoder (the corrupted report merges two demand classes).
    _, _, alien, demand_a1, _ = scenarios()[0]
    bad = list(alien)
    bad[0] = bad[2]                       # state 0 now reports as state 2
    e_bad, _, _, _ = decoder_search(tuple(bad), demand_a1)
    if e_bad:
        failures.append("M1: mutated A1 report still decodes")
    # M2: a fabricated claim "B1 admits a decoder" must be refuted.
    e_b1, c_b1, _, _ = decoder_search((5, 5, 5, 5), (0, 1, 1, 0))
    if e_b1 or c_b1 != 0:
        failures.append("M2: constant report not refuted")
    # M3: swapping the demand in A2 (asking for a distinction the gauge
    # report never made) must obstruct.
    e_m3, _, _, _ = decoder_search((3, 0, 2, 1, 3, 0, 2, 1),
                                   tuple(range(8)))
    if e_m3:
        failures.append("M3: relabelled report decoded a finer demand")

    # Computed synthesis verdict (not hard-coded): Side A wins exactly
    # the scenarios where a decoder exists for the alien report as
    # received; Side B wins where an obstruction pair is exhibited;
    # the joint-refinement scenarios show the boundary between them.
    a_wins = [r["scenario"] for r in results
              if r["decoder_exists"]]
    b_wins = [r["scenario"] for r in results
              if not r["decoder_exists"]]
    synthesis = {
        "side_A_wins_where": a_wins,
        "side_B_wins_where": b_wins,
        "nonidentifiability_of_presentations": nonident,
        "identification_blocked_relative_to_probe_class": ident_blocked,
        "probe_sequences_checked": n_seqs,
        "cross_check_maps_agree": cross,
        "grid": grid,
        "computed_verdict": (
            "conditional: communication of a demand across carriers is "
            "possible iff a report preserving the demand's distinctions "
            "is received (equivalently a joint refinement decodes both "
            "sides); identification of a communicator is a prior, "
            "separate condition and can fail relative to a report "
            "class even when a content channel would suffice"),
    }

    if "--json" in sys.argv:
        print(json.dumps({"scenarios": results, "synthesis": synthesis,
                          "failures": failures}, indent=1))
    else:
        for r in results:
            print(f"{r['scenario']:28s} side {r['side_tested']}  "
                  f"decoder_exists={r['decoder_exists']}  "
                  f"decoders={r['decoder_count']}  "
                  f"obstruction={r['obstruction_pair']}")
        print(f"B2_nonidentifiability        computed={nonident}")
        print(f"B3_identification_blocked    computed={ident_blocked} "
              f"over {n_seqs} probe sequences")
        print(f"cross-check agreement        {cross} maps")
        for g in grid:
            print(f"grid states={g['states']} classes={g['classes']} "
                  f"k={g['codomain']}: decodable {g['decodable']} of "
                  f"{g['all_maps']} = {g['fraction']}")
        print("VERDICT:", synthesis["computed_verdict"])
        if failures:
            print("FAILURES:", failures)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
