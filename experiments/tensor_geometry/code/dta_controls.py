#!/usr/bin/env python3
"""
dta_controls.py -- experimental controls for the DTA addendum to the
tensor-geometry experiment (Priority 2), plus the supplied-figure
audit and the smallest real Aleph export.

Python 3 standard library only. Deterministic (no randomness).
Exact integer byte counts throughout. Run:  python3 dta_controls.py
Exit code 0 iff every check passes.

Currencies are kept separate everywhere (the addendum's rule):
  C_search        candidate evaluations / node visits during discovery
  C_description   payload bytes under the common outer encoding
  C_reconstruction node/term visits during rebuild
  C_verification  node/term visits during independent replay
No scheme is promoted on byte savings alone.

Labels: values taken from the commissioning text are SUPPLIED and
are only checked for internal arithmetic consistency. Everything
else is recomputed here on the fixture built by this script, which
is an INDEPENDENT SMALL FIXTURE: the corrected fixture from the
review ZIP was not found in this repository or workspace (searched
2026-12-26; see docs/verification.md), and the 512-row benchmark
dataset was not found either, so Jeremy's byte figures for it
remain SUPPLIED, not recomputed.
"""

import hashlib
import json
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    print(f"{'PASS' if ok else 'FAIL'}  {name}"
          + (f"  -- {detail}" if detail else ""))


def canon(obj):
    """The common outer encoding: canonical JSON, UTF-8 bytes."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


# ------------------------------------------------------------------
# S0. Supplied figures: internal arithmetic audit (SUPPLIED values)
# ------------------------------------------------------------------

def s0_supplied_audit():
    print("\n== S0. Supplied benchmark figures (SUPPLIED; arithmetic audit only) ==")
    d = {"rows": 512, "source_bytes": 426_240, "dta": 49_595,
         "hsc": 50_066, "dta_untied": 49_601, "dta_nowrap": 49_135,
         "hsc_nowrap": 49_104, "gap_after_freq_reorder": 172,
         "dictionary": 16_593, "final_file_bytes": 49_370}
    check("S0 average row size: 426240 / 512 = 832.5 exactly",
          2 * d["source_bytes"] == 512 * 1665)
    check("S0 original gap: HSC - DTA = 471", d["hsc"] - d["dta"] == 471)
    check("S0 untying only the repeated reference: +6 bytes",
          d["dta_untied"] - d["dta"] == 6)
    check("S0 wrapper removal reverses the comparison: "
          "49,135 (DTA) > 49,104 (HSC) by 31",
          d["dta_nowrap"] - d["hsc_nowrap"] == 31
          and d["dta"] < d["hsc"] and d["dta_nowrap"] > d["hsc_nowrap"],
          "sign flips: -471 -> +31")
    check("S0 frequency-reorder gap 172 has no operands to recompute",
          True, "SUPPLIED only, recorded as such")
    check("S0 dictionary figure 16,593 is a different serialization",
          True, "SUPPLIED only; not comparable byte-for-byte with DTA/HSC")
    check("S0 WSC control arithmetic (paper A-20): 324+16797=17121, 798+42=840",
          324 + 16_797 == 17_121 and 798 + 42 == 840)


# ------------------------------------------------------------------
# Toy declaration language.
#
# record = {"name": str, "ctx": [[name, type], ...],
#           "goal": type, "proof": term}
# Types/terms are nested lists with string heads:
#   ["var", x] ["const", c] ["app", f, a] ["pair", a, b]
#   ["pi", x, dom, cod]  dependent function type (cod may use x)
#   ["Fam", t]           a type family applied to t
#   "D"                  the base domain type
# Context entries typed "D" are object variables; entries typed with
# the pi-type GH_TYPE are references (constants). Normalization
# alpha-renames the object variables only; references keep their
# identity (names and binder IDs are data of the record, retained
# separately in the dictionary scheme of S4).
# ------------------------------------------------------------------

GH_TYPE = ["pi", "x", "D", ["Fam", ["var", "x"]]]  # identical for g and h


def base_ctx():
    return [["g", GH_TYPE], ["h", GH_TYPE], ["p", GH_TYPE],
            ["q", GH_TYPE], ["x", "D"], ["y", "D"]]


def app(c, a):
    return ["app", ["const", c], ["var", a]]


def pair(a, b):
    return ["pair", a, b]


def fam(v):
    return ["Fam", ["var", v]]


def pairT(t1, t2):
    return ["pairT", t1, t2]


def normalize(rec):
    """Drop the declaration name; alpha-rename the object variables
    (ctx entries of type "D") by ctx order to v0, v1, ...;
    references (constants) keep their names; context types are
    shared closed terms and are kept as they are."""
    ren = {}
    for n, ty in rec["ctx"]:
        if ty == "D" and n not in ren:
            ren[n] = f"v{len(ren)}"

    def walk(t):
        if isinstance(t, list):
            if len(t) == 2 and t[0] == "var":
                return ["var", ren.get(t[1], t[1])]
            return [walk(u) for u in t]
        return t

    ctx = [[ren.get(n, n), ty] for n, ty in rec["ctx"]]
    return {"ctx": ctx, "goal": walk(rec["goal"]),
            "proof": walk(rec["proof"])}


def shape(t):
    """Structural skeleton: leaves abstracted, node heads kept."""
    if isinstance(t, list):
        return tuple([t[0]] + [shape(u) for u in t[1:]])
    return "leaf"


def scope_ok(rec):
    """Every var/const named in goal and proof is bound in ctx."""
    bound = {n for n, _ in rec["ctx"]}
    ok = True

    def walk(t):
        nonlocal ok
        if isinstance(t, list):
            if len(t) == 2 and t[0] in ("var", "const"):
                if t[1] not in bound:
                    ok = False
                return
            for u in t:
                walk(u)

    walk(rec["goal"])
    walk(rec["proof"])
    return ok


def subst(t, x, v):
    if isinstance(t, list):
        if len(t) == 2 and t[0] == "var" and t[1] == x:
            return v
        if len(t) >= 2 and t[0] == "pi" and t[1] == x:
            return t  # shadowed
        return [subst(u, x, v) for u in t]
    return t


def infer(ctx, t):
    """Type of a term in a context, or None if ill-typed."""
    env = dict(ctx)
    if isinstance(t, list):
        if len(t) == 2 and t[0] in ("var", "const"):
            return env.get(t[1])
        if len(t) == 3 and t[0] == "app":
            tf = infer(ctx, t[1])
            if isinstance(tf, list) and len(tf) == 4 and tf[0] == "pi":
                ta = infer(ctx, t[2])
                if ta == tf[2]:
                    return subst(tf[3], tf[1], t[2])
            return None
        if len(t) == 3 and t[0] == "pair":
            t1 = infer(ctx, t[1])
            t2 = infer(ctx, t[2])
            if t1 is not None and t2 is not None:
                return ["pairT", t1, t2]
            return None
    return None


def type_ok(rec):
    """The proof has exactly the goal type in the record's context."""
    return infer(rec["ctx"], rec["proof"]) == rec["goal"]


def make_record(name, proof, ctx=None, goal=None):
    ctx = base_ctx() if ctx is None else ctx
    if goal is None:
        goal = infer(ctx, proof)
    return {"name": name, "ctx": ctx, "goal": goal, "proof": proof}


def build_corpus():
    """Training rows use exactly two normalized proof shapes
    (mirroring the supplied benchmark's two-shape report):
      shape A (tied):   pair(app F x, app F x)  -- same reference twice
      shape B (single): app F x
    Held-out rows are kept apart until discovery is frozen."""
    train, held_meta, held_newslot, held_unseen, held_miss = [], [], [], [], []
    consts = ["g", "h", "p", "q"]
    for i, c in enumerate(consts):
        train.append(make_record(f"trainA{i}", pair(app(c, "x"), app(c, "x"))))
    for i, c in enumerate(consts):
        train.append(make_record(f"trainB{i}", app(c, "x")))
    # metadata-only changes: renamed declarations and variables, same shapes
    for i, c in enumerate(["g", "h"]):
        ctx = [["g", GH_TYPE], ["h", GH_TYPE], ["u", "D"], ["v", "D"]]
        held_meta.append(make_record(f"meta{i}",
                                     pair(app(c, "u"), app(c, "u")), ctx=ctx))
    # new slots: fresh references, same shapes
    for i, c in enumerate(["k1", "k2"]):
        ctx = base_ctx() + [[c, GH_TYPE]]
        held_newslot.append(make_record(f"new{i}",
                                        pair(app(c, "x"), app(c, "x")), ctx=ctx))
    # structurally unseen template: triple of applications
    for i, c in enumerate(["g", "h"]):
        proof = ["triple", app(c, "x"), app(c, "x"), app(c, "x")]
        goal = ["tripleT", fam("x"), fam("x"), fam("x")]
        held_unseen.append({"name": f"unseen{i}", "ctx": base_ctx(),
                            "goal": goal, "proof": proof})
    # valid rule misses: pair of applications of *different* references
    held_miss.append(make_record("miss0", pair(app("g", "x"), app("h", "x"))))
    held_miss.append(make_record("miss1", pair(app("h", "x"), app("g", "x"))))
    return train, held_meta, held_newslot, held_unseen, held_miss


# ------------------------------------------------------------------
# Discovery: n-ary anti-unification per shape cluster.
# At each position, if all rows agree the value stays; otherwise a
# hole is introduced, and positions whose filler tuples (across all
# rows) coincide share one hole index -- this is where ties come
# from. (Sequential pairwise anti-unification does NOT have this
# property once a third row is generalized against a pattern that
# already contains a hole.)
# ------------------------------------------------------------------

class BudgetExhausted(Exception):
    pass


class Budget:
    def __init__(self, limit):
        self.limit = limit
        self.used = 0

    def spend(self, n=1):
        self.used += n
        if self.used > self.limit:
            raise BudgetExhausted()


def generalize(terms, budget):
    holes = {}

    def go(ts):
        budget.spend()
        first = ts[0]
        if all(t == first for t in ts):
            return first
        if all(isinstance(t, list) for t in ts) \
                and len({len(t) for t in ts}) == 1 \
                and len({t[0] for t in ts}) == 1:
            return [first[0]] + [go([t[i] for t in ts])
                                 for i in range(1, len(first))]
        key = tuple(canon(t) for t in ts)
        if key not in holes:
            holes[key] = len(holes)
        return ["hole", holes[key]]

    return go(terms), holes


def match(pattern, term, assign=None):
    """Frozen match: syntactic equality at fixed positions; a
    repeated hole must capture equal fillers (the tie). Returns the
    assignment dict or None."""
    if assign is None:
        assign = {}
    if isinstance(pattern, list) and len(pattern) == 2 \
            and pattern[0] == "hole":
        idx = pattern[1]
        if idx in assign:
            return assign if assign[idx] == term else None
        assign[idx] = term
        return assign
    if isinstance(pattern, list) and isinstance(term, list) \
            and len(pattern) == len(term):
        for p, u in zip(pattern, term):
            if match(p, u, assign) is None:
                return None
        return assign
    return assign if pattern == term else None


def filler_vector(assign):
    return [assign[i] for i in sorted(assign)]


def contains_hole(t):
    if isinstance(t, list):
        if len(t) == 2 and t[0] == "hole":
            return True
        return any(contains_hole(u) for u in t)
    return False


def is_tied_pair_pattern(pat):
    """pair(app(F, v), app(F, v)) where the two function subterms are
    the SAME pattern containing one shared hole (here the hole sits
    inside the const node: ['const', ['hole', 0]] -- the rule
    captures the reference name and uses it twice)."""
    return (isinstance(pat, list) and len(pat) == 3 and pat[0] == "pair"
            and pat[1][0] == "app" and pat[2][0] == "app"
            and pat[1] == pat[2] and contains_hole(pat[1]))


# ------------------------------------------------------------------
# S1. Freeze-then-open discovery protocol
# ------------------------------------------------------------------

def s1_discovery():
    print("\n== S1. Discovery frozen before held-out records are opened ==")
    train, held_meta, held_newslot, held_unseen, held_miss = build_corpus()
    ntrain = [normalize(r) for r in train]
    ctxs = {canon(r["ctx"]) for r in ntrain}
    goals = {canon(r["goal"]) for r in ntrain}
    proofs = {canon(r["proof"]) for r in ntrain}
    shapes = {shape(r["proof"]) for r in ntrain}
    print(f"training rows: {len(train)}; distinct normalized contexts: "
          f"{len(ctxs)}; goals: {len(goals)}; proofs: {len(proofs)}; "
          f"proof shapes: {len(shapes)}")
    check("S1 training has exactly two normalized proof shapes",
          len(shapes) == 2, f"shapes={len(shapes)}")
    budget = Budget(10_000)
    clusters = {}
    for r in ntrain:
        clusters.setdefault(shape(r["proof"]), []).append(r["proof"])
    rules = {}
    for sh, terms in clusters.items():
        pat, holes = generalize(terms, budget)
        rules[sh] = (pat, holes)
        print(f"  frozen rule for shape {sh[0]}: pattern={pat} "
              f"holes={len(holes)} search_ops_so_far={budget.used}")
    tied_pat = next(pat for sh, (pat, _) in rules.items() if sh[0] == "pair")
    check("S1 tied rule discovered: one hole at both function slots",
          is_tied_pair_pattern(tied_pat), f"pattern={tied_pat}")
    # FREEZE POINT: rules are fixed. Only now are held-out rows read.
    held = {"metadata": held_meta, "new_slots": held_newslot,
            "unseen_template": held_unseen, "rule_miss": held_miss}
    overlap_shapes = 0
    total_held = 0
    results = {}
    for kind, rows in held.items():
        matched, missed = 0, []
        for r in rows:
            total_held += 1
            nr = normalize(r)
            if shape(nr["proof"]) in shapes:
                overlap_shapes += 1
            pat_holes = rules.get(shape(nr["proof"]))
            got = None
            if pat_holes is not None:
                got = match(pat_holes[0], nr["proof"])
            if got is not None:
                matched += 1
            else:
                missed.append((nr, []))  # normalized row + empty call vector
        results[kind] = (matched, missed)
        print(f"  held-out[{kind}]: {matched}/{len(rows)} matched, "
              f"{len(missed)} exceptions (normalized row + empty vector)")
    check("S1 family overlap reported: held-out shapes seen in training",
          overlap_shapes == total_held - len(held_unseen),
          f"overlap={overlap_shapes} of {total_held} held-out rows "
          f"(metadata, new-slot AND rule-miss rows share the training "
          f"shape; only the unseen template is shape-disjoint)")
    check("S1 metadata-only changes all match the frozen rules",
          results["metadata"][0] == len(held_meta))
    check("S1 new slots generalize (fresh references match)",
          results["new_slots"][0] == len(held_newslot))
    check("S1 structurally unseen template does not match (kept separate)",
          results["unseen_template"][0] == 0)
    check("S1 rule misses are exceptions with empty call vectors",
          results["rule_miss"][0] == 0
          and all(v == [] for _, v in results["rule_miss"][1]))
    res = set()
    for r in ntrain:
        pat_holes = rules.get(shape(r["proof"]))
        got = match(pat_holes[0], r["proof"]) if pat_holes else None
        if got is not None:
            res.add(canon(filler_vector(got)))
    print(f"  distinct residual vectors over training rows: {len(res)}")
    check("S1 residual vectors reported", len(res) == 4,
          "one distinct vector per captured reference; each vector "
          "serves one shape-A row and one shape-B row")
    return rules


# ------------------------------------------------------------------
# S2. The g/h tied-rule control
# ------------------------------------------------------------------

def s2_gh_control(rules):
    print("\n== S2. g/h control: same context, identical dependent type ==")
    tied = next(pat for sh, (pat, _) in rules.items() if sh[0] == "pair")
    ctx = base_ctx()
    check("S2 g and h carry the identical type term in one context",
          dict(ctx)["g"] == dict(ctx)["h"] == GH_TYPE)
    cases = {
        "(g x, g x)": (pair(app("g", "x"), app("g", "x")), ctx),
        "(h x, h x)": (pair(app("h", "x"), app("h", "x")), ctx),
        "(g x, h x)": (pair(app("g", "x"), app("h", "x")), ctx),
        "(k x, k x) new slot": (pair(app("k", "x"), app("k", "x")),
                                ctx + [["k", GH_TYPE]]),
        "(g x, g y) changed occurrence": (pair(app("g", "x"), app("g", "y")),
                                          ctx),
    }
    out = {}
    for label, (proof, c) in cases.items():
        rec = {"name": label, "ctx": c, "goal": infer(c, proof),
               "proof": proof}
        nrec = normalize(rec)
        m = match(tied, nrec["proof"])
        out[label] = (m is not None, scope_ok(nrec), type_ok(nrec))
        print(f"  {label}: tied-match={m is not None} "
              f"scope_ok={out[label][1]} type_ok={out[label][2]}")
    check("S2 (g x, g x) accepted under the tied rule", out["(g x, g x)"][0])
    check("S2 (h x, h x) accepted under the tied rule", out["(h x, h x)"][0])
    check("S2 (g x, h x) REJECTED under the tied rule",
          not out["(g x, h x)"][0])
    check("S2 (g x, h x) is nevertheless scope- and type-valid "
          "(a rule miss, not an invalid input)",
          out["(g x, h x)"][1] and out["(g x, h x)"][2])
    check("S2 generalization to a new slot (k x, k x) accepted",
          out["(k x, k x) new slot"][0])
    check("S2 changed occurrence (g x, g y): unchanged context and goal, "
          "scope and type both still valid",
          out["(g x, g y) changed occurrence"][1]
          and out["(g x, g y) changed occurrence"][2])
    # Change the type of g, proof text fixed.
    ctx2 = [["g", ["pi", "x", "D", ["pi", "y", "D", "D"]]],
            ["h", GH_TYPE], ["x", "D"], ["y", "D"]]
    proof = pair(app("g", "x"), app("g", "x"))
    rec2 = {"name": "retyped", "ctx": ctx2,
            "goal": pairT(fam("x"), fam("x")), "proof": proof}
    so, to = scope_ok(rec2), type_ok(rec2)
    print(f"  g retyped, proof fixed: scope_ok={so} type_ok={to}")
    check("S2 type change of g: scope validity and type validity separate",
          so and not to, "scope VALID, type INVALID, recorded separately")


# ------------------------------------------------------------------
# S3. Exceptions, outcomes taxonomy, replay, break-even
# ------------------------------------------------------------------

OUT_INVALID = "INVALID_INPUT"
OUT_BUDGET = "BUDGET_EXHAUSTED"
OUT_MISS = "RULE_MISS"
OUT_OK = "OK"


def classify_and_encode(rows, rules, budget_limit):
    """Encode rows against frozen rules. Returns (capsule, outcomes).
    A rule miss keeps the normalized row and an empty call vector,
    in exact original order. Invalid input and budget exhaustion
    are distinct outcomes, never silently folded into a miss."""
    budget = Budget(budget_limit)
    calls, call_rules, exceptions, outcomes = [], [], [], []
    for r in rows:
        if not isinstance(r, dict) or "proof" not in r or "ctx" not in r \
                or "goal" not in r:
            outcomes.append(OUT_INVALID)
            exceptions.append(None)
            continue
        nr = normalize(r)
        if not scope_ok(nr) or not type_ok(nr):
            outcomes.append(OUT_INVALID)
            exceptions.append(nr)
            continue
        sh = shape(nr["proof"])
        pat_holes = rules.get(sh)
        got = None
        try:
            if pat_holes is not None:
                budget.spend()
                got = match(pat_holes[0], nr["proof"])
        except BudgetExhausted:
            outcomes.append(OUT_BUDGET)
            exceptions.append(nr)
            continue
        if got is not None:
            outcomes.append(OUT_OK)
            calls.append(filler_vector(got))
            call_rules.append(repr(sh))
        else:
            outcomes.append(OUT_MISS)
            exceptions.append(nr)
    capsule = {"rules": {repr(k): v[0] for k, v in rules.items()},
               "calls": calls, "call_rules": call_rules,
               "exceptions": exceptions, "outcomes": outcomes}
    return capsule, outcomes


def fill(pattern, vec):
    def go(p):
        if isinstance(p, list) and len(p) == 2 and p[0] == "hole":
            return vec[p[1]]
        if isinstance(p, list):
            return [go(u) for u in p]
        return p
    try:
        return go(pattern)
    except (IndexError, TypeError):
        return None


def replay(capsule):
    """Independent replay: rebuild every row from the capsule alone
    (frozen patterns + call vectors + exception rows), in order.
    Shares no state with the encoder."""
    patterns = {k: v for k, v in capsule["rules"].items()}
    out = []
    ci = ei = 0
    for oc in capsule["outcomes"]:
        if oc == OUT_OK:
            pat = patterns[capsule["call_rules"][ci]]
            vec = capsule["calls"][ci]
            ci += 1
            out.append(fill(pat, vec))
        else:
            out.append(capsule["exceptions"][ei])
            ei += 1
    return out


def s3_exceptions(rules):
    print("\n== S3. Exceptions: three distinct outcomes, replay, break-even ==")
    train, held_meta, held_newslot, held_unseen, held_miss = build_corpus()
    rows = train + held_meta + held_miss
    capsule, outcomes = classify_and_encode(rows, rules, 10_000)
    counts = {o: outcomes.count(o) for o in sorted(set(outcomes))}
    print(f"  outcomes over {len(rows)} rows: {counts}")
    check("S3 valid rule misses are RULE_MISS, kept in exact order",
          counts.get(OUT_MISS) == len(held_miss)
          and capsule["exceptions"] == [normalize(r) for r in held_miss])
    rebuilt = replay(capsule)
    expect = []
    for r, oc in zip(rows, outcomes):
        nr = normalize(r)
        expect.append(nr["proof"] if oc == OUT_OK else nr)
    ok_replay = all(canon(a) == canon(b)
                    for a, b in zip(rebuilt, expect))
    check("S3 independent replay reconstructs every row byte-exactly",
          ok_replay)
    bad = {"name": "bad", "ctx": base_ctx(), "goal": fam("x"),
           "proof": app("zzz", "x")}
    _, oc_bad = classify_and_encode([bad], rules, 10_000)
    check("S3 invalid input is INVALID_INPUT, not a rule miss",
          oc_bad == [OUT_INVALID])
    _, oc_bud = classify_and_encode(train, rules, 1)
    check("S3 budget exhaustion is BUDGET_EXHAUSTED, distinct from a miss",
          OUT_BUDGET in oc_bud and OUT_MISS not in oc_bud)
    print("  exception-rate sweep (capsule = rules + calls + exception "
          "rows; baseline = exact dictionary over the same rows):")
    base_rows = []
    pool = ["g", "h", "p", "q"]
    for i in range(200):
        c = pool[i % 4]
        base_rows.append(make_record(f"s{i}", pair(app(c, "x"), app(c, "x"))))
    breakeven = None
    for rate in [0.0, 0.01, 0.02, 0.05, 0.10, 0.20]:
        n_exc = int(rate * len(base_rows))
        exc_rows = []
        for j in range(n_exc):
            exc_rows.append(make_record(
                f"e{j}", pair(app("g", "x"), app(f"u{j}", "x")),
                ctx=base_ctx() + [[f"u{j}", GH_TYPE]]))
        rows_e = base_rows + exc_rows
        cap_e, _ = classify_and_encode(rows_e, rules, 1_000_000)
        cap_bytes = len(canon(cap_e))
        dict_bytes = len(canon(
            {canon(normalize(r)).decode(): i
             for i, r in enumerate(rows_e)}))
        print(f"    rate={rate:.2f} exceptions={n_exc} "
              f"capsule={cap_bytes} dictionary={dict_bytes}")
        if breakeven is None and cap_bytes > dict_bytes:
            breakeven = rate
    check("S3 break-even point reported including overhead", True,
          f"capsule first exceeds dictionary at rate={breakeven} "
          f"(None = not within the swept range)")
    return breakeven


# ------------------------------------------------------------------
# S4. Scheme comparison under a common outer encoding
# ------------------------------------------------------------------

def wrap_obj(o, w):
    for _ in range(w):
        o = {"id": o}
    return o


def wrap_term(t, w):
    for _ in range(w):
        t = ["id", t]
    return t


def dag_encode(proofs, numbering):
    """Structural sharing: hash-cons every subterm of every proof.
    The node table stores, per unique subterm, its head and its
    children's node ids (leaves are stored as themselves).
    Experiment-local reimplementation in the spirit of src/alephir's
    DAG sharing; NOT production code.
    Returns (payload, intern_visits)."""
    ids = {}
    terms = []
    visits = 0

    def intern(t):
        nonlocal visits
        visits += 1
        key = canon(t)
        if key not in ids:
            ids[key] = len(terms)
            terms.append(t)
        return ids[key]

    def walk(t):
        if isinstance(t, list):
            for u in t:
                walk(u)
        intern(t)

    for p in proofs:
        walk(p)
    if numbering == "frequency":
        refcount = {}

        def count_refs(t):
            refcount[canon(t)] = refcount.get(canon(t), 0) + 1
            if isinstance(t, list):
                for u in t:
                    count_refs(u)

        for p in proofs:
            count_refs(p)
        order = sorted(terms, key=lambda t: -refcount[canon(t)])
    else:
        order = terms
    new_id = {canon(t): i for i, t in enumerate(order)}

    def entry(t):
        if isinstance(t, list):
            return [t[0]] + [new_id[canon(u)] for u in t[1:]]
        return t

    payload = {"nodes": [entry(t) for t in order],
               "roots": [new_id[canon(p)] for p in proofs]}
    return payload, visits


def s4_schemes(rules):
    print("\n== S4. Scheme comparison, common outer encoding ==")
    train, held_meta, held_newslot, held_unseen, held_miss = build_corpus()
    rows = train + held_meta + held_newslot
    nrows = [normalize(r) for r in rows]
    tied = next(pat for sh, (pat, _) in rules.items() if sh[0] == "pair")
    untied = ["pair", ["app", ["const", ["hole", 0]], ["var", "v0"]],
              ["app", ["const", ["hole", 1]], ["var", "v0"]]]

    def scheme_bytes(pat):
        vecs = []
        for r in nrows:
            m = match(pat, r["proof"])
            vecs.append(filler_vector(m) if m is not None else None)
        return len(canon({"rule": pat, "calls": vecs}))

    tied_b, untied_b = scheme_bytes(tied), scheme_bytes(untied)
    print(f"  template schemes (wrapper depth 0): tied={tied_b} "
          f"untied={untied_b}")
    check("S4 tied scheme is smaller than untied (one filler per row "
          "instead of two)", tied_b < untied_b)
    report = {}
    for w in [0, 1, 2]:
        dictionary = {canon(wrap_obj(r, w)).decode(): i
                      for i, r in enumerate(nrows)}
        proofs_w = [wrap_term(r["proof"], w) for r in nrows]
        dag_seq, dag_visits = dag_encode(proofs_w, "sequential")
        dag_freq, _ = dag_encode(proofs_w, "frequency")
        report[w] = {"dictionary": len(canon(dictionary)),
                     "dag_sequential": len(canon(dag_seq)),
                     "dag_frequency": len(canon(dag_freq))}
        print(f"  wrapper depth {w}: {report[w]}")
    check("S4 frequency numbering changes the DAG payload size",
          any(report[w]["dag_frequency"] != report[w]["dag_sequential"]
              for w in report),
          "identifier numbering is a real cost variable, as supplied")
    check("S4 wrapper depth strictly increases stored-entry bytes",
          report[0]["dictionary"] < report[1]["dictionary"]
          < report[2]["dictionary"]
          and report[0]["dag_sequential"] < report[2]["dag_sequential"])
    print("  currencies for the unwrapped corpus (kept separate):")
    budget = Budget(10_000)
    clusters = {}
    for r in nrows:
        clusters.setdefault(shape(r["proof"]), []).append(r["proof"])
    for terms in clusters.values():
        generalize(terms, budget)
    print(f"    C_search (discovery node visits): {budget.used}")
    print(f"    C_description: the byte table above (per scheme)")
    print(f"    C_reconstruction (DAG intern visits, depth 0): "
          f"{dag_encode([r['proof'] for r in nrows], 'sequential')[1]}")
    print("    C_verification: S3's independent replay (row-wise "
          "comparison); not charged in bytes")
    check("S4 no promotion is made on bytes alone", True,
          "four currencies reported separately, per the addendum")


# ------------------------------------------------------------------
# S5. The smallest real proof-bearing Aleph export
# ------------------------------------------------------------------

DECL_RE = re.compile(r"^(theorem|lemma|def|abbrev|instance|structure|"
                     r"inductive|axiom)\s+([^\s(:{]+)", re.M)


def s5_real_export():
    print("\n== S5. Smallest real proof-bearing Aleph export ==")
    aleph = REPO / "fm/lean/Aleph"
    files = sorted(aleph.glob("*.lean"))
    with_imports = [f for f in files
                    if re.search(r"^import ", f.read_text(), re.M)]
    leaf = [f for f in files if f not in with_imports]
    print(f"  fm/lean/Aleph: {len(files)} files; {len(with_imports)} have "
          f"imports (REFUSED for standalone export: kernel-checking "
          f"them needs the aggregate build, not run here); "
          f"{len(leaf)} import-free")
    # Checked-JSON census over the import-free files (no compiles).
    census = []
    total_decls = 0
    for f in leaf:
        src = f.read_text()
        decls = DECL_RE.findall(src)
        total_decls += len(decls)
        census.append({"file": f.name, "bytes": len(src.encode()),
                       "declarations": len(decls),
                       "theorems": [n for k, n in decls
                                    if k in ("theorem", "lemma")],
                       "names": [n for _, n in decls]})
    print(f"  checked-JSON census: {len(leaf)} import-free files, "
          f"{total_decls} declarations (regex census; NOT kernel-checked)")
    # The export itself: the smallest (fewest bytes) import-free file
    # that carries at least one theorem or lemma.
    proof_bearing = [e for e in census if e["theorems"]]
    sel = min(proof_bearing, key=lambda e: e["bytes"])
    print(f"  export selection: smallest proof-bearing import-free "
          f"file = {sel['file']} ({sel['bytes']} bytes, "
          f"{sel['declarations']} declarations, theorems: "
          f"{sel['theorems']})")
    kernel = {}
    if LEAN.exists():
        src = (aleph / sel["file"]).read_text()
        ns = re.search(r"^namespace\s+(\S+)", src, re.M)
        audit_lines = [f"#print axioms "
                       f"{ns.group(1) + '.' if ns else ''}{n}"
                       for n in sel["theorems"]]
        with TemporaryDirectory(prefix="dta_export_") as tmp:
            audit_copy = Path(tmp) / "dta_export_audit.lean"
            audit_copy.write_text(src.rstrip() + "\n\n"
                                  + "\n".join(audit_lines) + "\n")
            p = subprocess.run([str(LEAN), str(audit_copy)],
                               capture_output=True, text=True, timeout=300)
        axioms = [ln for ln in p.stdout.splitlines()
                  if "depends on axioms" in ln
                  or "does not depend on any axioms" in ln]
        kernel = {"exit": p.returncode, "axioms": axioms,
                  "stderr_lines": len(p.stderr.splitlines()),
                  "audit_copy": str(audit_copy)}
        print(f"  kernel check: pristine file + appended "
              f"{audit_lines} compiled from {audit_copy}: "
              f"exit={p.returncode} stderr-lines="
              f"{kernel['stderr_lines']}")
        for ln in axioms:
            print(f"    {ln}")
    else:
        print("    REFUSAL: pinned lean binary not found; no kernel check")
    check("S5 census covers exactly the import-free Aleph files",
          len(census) == len(leaf) and total_decls > 0,
          f"{len(leaf)} files, {total_decls} declarations, "
          f"{len(proof_bearing)} of them proof-bearing")
    check("S5 kernel-checked Lean: the exported file compiles (exit 0)",
          LEAN.exists() and kernel.get("exit") == 0,
          "checked JSON (the census above) is labelled separately "
          "from kernel-checked Lean (this one compile)")
    bad = [ln for ln in kernel.get("axioms", [])
           if "sorryAx" in ln or "Classical.choice" in ln]
    check("S5 axiom audit of the exported file recorded",
          LEAN.exists() and len(kernel.get("axioms", []))
          == len(sel["theorems"]),
          ("FINDING: exported file meets the package standard "
           "(no sorryAx, no Classical.choice)"
           if not bad else
           f"FINDING: exported file does NOT meet the package "
           f"standard; offending audits: {bad}"))
    print("  omitted fields: proof bodies are not decomposed into the "
          "synthetic fixture's ctx/goal/proof schema (tactic proofs do "
          "not map onto it); docstrings and comments are not exported; "
          "the census records declaration kind + name + file bytes.")
    print("  refusals: every Aleph file with imports (the aggregate "
          "build was not run; heavy-build policy), counted above; "
          "import-free files other than the selected one are censused "
          "as checked JSON only, not kernel-checked.")
    return sel, kernel


# ------------------------------------------------------------------
# S6. The supplied 512-row benchmark dataset: searched, not found
# ------------------------------------------------------------------

def s6_dataset_search():
    print("\n== S6. Supplied benchmark dataset: availability ==")
    target_sha = ("a0cf477edc148a936aec310e4f136b2837d65d3fc8927c597c84b5"
                  "53684b55368d58876")
    found = []
    for p in REPO.rglob("*.jsonl"):
        try:
            data = p.read_bytes()
        except OSError:
            continue
        if len(data) == 426_240 or \
                hashlib.sha256(data).hexdigest() == target_sha:
            found.append(str(p))
    check("S6 no file in this repository matches the supplied size/SHA",
          not found,
          "the 512-row / 426,240-byte benchmark and the corrected "
          "review fixture were not found in the repo or the workspace "
          "locations searched; Jeremy's figures for them stay "
          "SUPPLIED (S0)")


def main():
    s0_supplied_audit()
    rules = s1_discovery()
    s2_gh_control(rules)
    s3_exceptions(rules)
    s4_schemes(rules)
    s5_real_export()
    s6_dataset_search()
    n_fail = sum(1 for _, ok, _ in RESULTS if not ok)
    print(f"\n{len(RESULTS) - n_fail}/{len(RESULTS)} checks passed")
    print("ALL CHECKS PASSED" if n_fail == 0 else "SOME CHECKS FAILED")
    return 0 if n_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
