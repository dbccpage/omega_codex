#!/usr/bin/env python3
"""Exhaustive truth-table check for the WorkflowOutcome composition
semantics in `lean/WorkflowSkeleton.lean` (PR #2020 repair).

AuthorityEffect: None.

Outcomes are encoded with two refusal representatives so that
first-refusal-wins is checked, not assumed away:
  A = certifiedAbsence, W = witnessed, U = unknown,
  R1 = refused(certificateRefused), R2 = refused(representationRefused)

Three operations are checked against their stated contracts:
  agg     evidence aggregation (refusal > witnessed > unknown > absence)
  obl     required-obligation composition (refusal > unknown > witnessed
          > absence); discharged(obl(a,b)) implies discharged(a) and
          discharged(b); certifiedAbsence is a two-sided unit
  seqExec sequential execution (refused/unknown on the left absorb;
          a discharged left step yields the right outcome)

Negative control: the ORIGINAL single `seq` operation from PR #2020
v1 (identical table to `agg`) is fed to the `obl` contract checks and
MUST fail them. If it ever passes, this checker is broken and exits 1.

Exit code 0 iff every contract check passes and the negative control
fails as expected. Pure stdlib, exact integer-free logic (no floats).
"""

import itertools
import sys

A, W, U, R1, R2 = "A", "W", "U", "R1", "R2"
OUTCOMES = [A, W, U, R1, R2]
REFUSALS = {R1, R2}


def _priority(table):
    def op(a, b):
        for kind in table:
            if a in kind:
                return a
            if b in kind:
                return b
        return A

    return op


agg = _priority([{R1, R2}, {W}, {U}])
obl = _priority([{R1, R2}, {U}, {W}])
old_seq = agg  # PR #2020 v1: the single operation, same table as agg


def seq_exec(a, b):
    if a in REFUSALS or a == U:
        return a
    return b


def discharged(o):
    return o in (W, A)


def check_contracts(name, op, *, unit_two_sided, never_promote):
    failures = []
    for a, b, c in itertools.product(OUTCOMES, repeat=3):
        if op(op(a, b), c) != op(a, op(b, c)):
            failures.append(f"assoc fails at {a},{b},{c}")
    for a in OUTCOMES:
        if op(R1, a) != R1:
            failures.append(f"refused_left fails at {a}")
        if op(A, a) != a:
            failures.append(f"unit_left fails at {a}")
        if unit_two_sided and op(a, A) != a:
            failures.append(f"unit_right fails at {a}")
        if never_promote:
            if discharged(op(a, U)) and not (discharged(a) and discharged(U)):
                failures.append(f"promotes unknown on right at {a}")
            if discharged(op(U, a)) and not (discharged(U) and discharged(a)):
                failures.append(f"promotes unknown on left at {a}")
            if op(a, U) == A or op(U, a) == A:
                failures.append(f"unknown promoted to absence at {a}")
    print(f"{name}: {len(failures)} contract failures")
    for f in failures[:5]:
        print(f"  {f}")
    return failures


def main():
    ok = True
    # agg: aggregation contract only (no unit_right in presence of a
    # witness is expected: agg(A, W) = W; no never-promote claim).
    if check_contracts("agg", agg, unit_two_sided=False, never_promote=False):
        ok = False
    # obl: full obligation contract.
    if check_contracts("obl", obl, unit_two_sided=True, never_promote=True):
        ok = False
    # seqExec: associativity + left absorption checks.
    failures = []
    for a, b, c in itertools.product(OUTCOMES, repeat=3):
        if seq_exec(seq_exec(a, b), c) != seq_exec(a, seq_exec(b, c)):
            failures.append(f"assoc fails at {a},{b},{c}")
    for a in OUTCOMES:
        if seq_exec(R1, a) != R1 or seq_exec(U, a) != U:
            failures.append(f"left absorption fails at {a}")
        if discharged(a) and seq_exec(a, W) != W:
            failures.append(f"discharged-left fails at {a}")
    print(f"seqExec: {len(failures)} contract failures")
    if failures:
        ok = False
    # The headline counterexample, checked explicitly.
    assert agg(W, U) == W and obl(W, U) == U and seq_exec(W, U) == U
    print("counterexample witnessed+unknown: agg=W (lossy), obl=U, seqExec=U")
    # Negative control: the v1 operation MUST fail the obl contract.
    control = check_contracts(
        "old_seq-as-obl (negative control)", old_seq,
        unit_two_sided=True, never_promote=True)
    if not control:
        print("NEGATIVE CONTROL FAILED: v1 seq passed the obl contract; "
              "this checker cannot be trusted")
        ok = False
    else:
        print(f"negative control: v1 seq correctly fails the obl contract "
              f"({len(control)} failures)")
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
