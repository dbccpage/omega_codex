#!/usr/bin/env python3
"""Exact finite checks for M1 logic. Sets/integers only, no floats.
Scope: the stated instances. This checks the antijoin/composite rule
and the counterexamples; it does not execute the PostgreSQL DDL or
certify any real registration.

Evidence classes, kept separate:
  * pure-Python finite models of the repaired rules (below);
  * an in-memory SQLite mirror of the relational subset (composite
    FK, CHECK vocabularies, policy-table predicate, composite
    antijoin, recursive-CTE retraction closure) -- SQLite execution
    is NOT PostgreSQL execution;
  * source-text drift guards tying the Python policy rows / trigger
    declarations to ../sql/*.sql -- text checks, not execution.
PostgreSQL-specific behavior (deferred constraint triggers firing at
commit, plpgsql) is modelled in Python at transaction granularity
and remains unexecuted against a PostgreSQL server."""
import re
import sqlite3
from itertools import product
from pathlib import Path

fails = []
def check(name, cond):
    print(("PASS " if cond else "FAIL ") + name)
    if not cond: fails.append(name)

# --- Q03 composite antijoin model -------------------------------------
# unit -> list of accepted alternatives; alternative = frozenset of
# (claim, rev) jointly required. release = set of (claim, rev).
def missing(units, alternatives, release):
    out = []
    for u in units:  # antijoin on unit key: one witness per unit
        registered = any(
            len(alt) > 0 and alt <= release
            for alt in alternatives.get(u, []))
        if not registered:
            out.append(u)
    return out

T1, T2, T1s = ("T1", "r1"), ("T2", "r1"), ("T1", "r0")  # T1s = stale rev
rel = {T1}
check("three unmapped -> three witnesses",
      missing(["u1", "u2", "u3"], {}, rel) == ["u1", "u2", "u3"])
check("two-clause paragraph, one mapped -> one missing",
      missing(["u1", "u2"], {"u1": [frozenset({T1})]}, rel) == ["u2"])
check("joint alternative {T1,T2}, release {T1} -> missing",
      missing(["u"], {"u": [frozenset({T1, T2})]}, rel) == ["u"])
check("alternatives {T1}|{T2}, release {T1} -> registered",
      missing(["u"], {"u": [frozenset({T1}), frozenset({T2})]}, rel) == [])
check("stale revision target -> missing",
      missing(["u"], {"u": [frozenset({T1s})]}, rel) == ["u"])
check("empty alternative never registers",
      missing(["u"], {"u": [frozenset()]}, rel) == ["u"])
check("weak candidate only (no accepted alternative) -> missing",
      missing(["u"], {}, rel) == ["u"])
check("duplicate alternatives do not duplicate witness",
      missing(["u"], {"u": [frozenset({T2}), frozenset({T2})]}, rel) == ["u"])
check("complete joint alternative in release -> registered",
      missing(["u"], {"u": [frozenset({T1, T2})]}, {T1, T2}) == [])

# --- AND/OR flat-edge collapse (Q06/Q10) -------------------------------
# Same flat edges {A->C, B->C}; retract B.
def survives(routes, retracted):  # route = frozenset of premises (AND)
    return any(not (r & retracted) for r in routes)
check("({A,B}=>C) retract B -> C unsupported",
      not survives([frozenset({"A", "B"})], {"B"}))
check("({A,B}=>C or {D}=>C) retract B -> C survives via D",
      survives([frozenset({"A", "B"}), frozenset({"D"})], {"B"}))
check("(A=>C or B=>C) retract B -> C survives (flat edges cannot tell)",
      survives([frozenset({"A"}), frozenset({"B"})], {"B"}))

# --- Binder identity vs text (Q07) --------------------------------------
binders = {"h1": "x > 0", "h2": "x > 0"}  # identical text, distinct ids
external = set(binders) - {"h1"}           # discharge h1 only
check("discharge one identical-text binder leaves the other external",
      external == {"h2"})

# --- Evidence non-combination (Q08/Q10) ---------------------------------
# route = (scope, constructive). Pooling maxes would fabricate B.
routes = [("universal", False), ("finite", True)]
pooled = ("universal" if any(s == "universal" for s, _ in routes) else "finite",
          any(c for _, c in routes))
check("no single route is universal+constructive",
      ("universal", True) not in routes)
check("attribute pooling would fabricate universal+constructive",
      pooled == ("universal", True))

# --- AIR-C01: flattening destroys parent --------------------------------
p1, p2 = ("A", "B.C"), ("A", "B", "C")
flat = lambda p: ".".join(p)
parent = lambda p: p[:-1]
check("AIR-C01 q(p1)=q(p2) under flattening", flat(p1) == flat(p2))
check("AIR-C01 parent(p1)!=parent(p2): ker(q) not subset ker(parent)",
      parent(p1) != parent(p2))

# --- AIR-C02: future-obs agreement, no executable update ----------------
X = ("a", "b", "c")
q = {"a": 0, "b": 0, "c": 1}
g = {"a": "a", "b": "c", "c": "c"}
obs = lambda x: 0  # constant observations
# exhaustive: all continuations g^k, k<=3, observed outcomes agree on q-equal pairs
agree = all(obs(g[x]) == obs(g[y]) for x, y in product(X, repeat=2) if q[x] == q[y])
check("AIR-C02 constant observations: observed futures agree", agree)
check("AIR-C02 q(a)=q(b) but q(g(a))!=q(g(b)): no induced update",
      q["a"] == q["b"] and q[g["a"]] != q[g["b"]])
# no function gbar on im(q) satisfies gbar(q(x)) = q(g(x)) for all x
vals = sorted(set(q.values()))
exists = any(all(gbar[q[x]] == q[g[x]] for x in X)
             for gbar in (dict(zip(vals, img)) for img in product(vals, repeat=len(vals))))
check("AIR-C02 exhaustive: no induced update on im(q) exists", not exists)

# =====================================================================
# Repair (PR1590 P0/P1) finite mirrors
# =====================================================================

# --- (3) fidelity admissibility policy --------------------------------
# Admissible (fidelity, direction, required_scope) triples; absence =
# inadmissible. Must equal the seeded rows in 001 (drift guard below).
POLICY = {
    ("exact", "equivalent", s) for s in
    ("exact", "specialization", "finite_instance",
     "integer_reformulation", "implementation_check")
} | {
    ("stronger", "target_implies_unit", s) for s in
    ("exact", "specialization", "finite_instance",
     "integer_reformulation", "implementation_check")
} | {
    ("specialization", "unit_implies_target", "specialization"),
    ("finite_instance", "unit_implies_target", "finite_instance"),
    ("integer_reformulation", "equivalent", "integer_reformulation"),
    ("implementation_check", "unit_implies_target", "implementation_check"),
}
def fidelity_admissible(fidelity, direction, required_scope):
    return (fidelity, direction, required_scope) in POLICY

for fid, dirn, scope, want in [
    ("exact", "equivalent", "exact", True),
    ("stronger", "target_implies_unit", "exact", True),
    ("specialization", "unit_implies_target", "exact", False),
    ("specialization", "unit_implies_target", "specialization", True),
    ("finite_instance", "unit_implies_target", "exact", False),
    ("finite_instance", "unit_implies_target", "finite_instance", True),
    ("finite_instance", "unit_implies_target", "specialization", False),
    ("exact", "unit_implies_target", "exact", False),       # direction mismatch
    ("stronger", "unit_implies_target", "exact", False),    # direction mismatch
    ("specialization", "target_implies_unit", "specialization", False),
    ("integer_reformulation", "equivalent", "exact", False),
    ("integer_reformulation", "equivalent", "integer_reformulation", True),
    ("implementation_check", "unit_implies_target", "exact", False),
    ("implementation_check", "unit_implies_target", "implementation_check", True),
    ("countermodel", "target_refutes_unit", "exact", False),
    ("countermodel", "target_refutes_unit", "finite_instance", False),
    ("unresolved_candidate", "unresolved", "exact", False),
    ("bogus", "equivalent", "exact", False),                # fail closed
    ("exact", "equivalent", "bogus", False),
    (None, "equivalent", "exact", False),
]:
    check(f"fidelity_admissible({fid},{dirn},{scope}) is {want}",
          fidelity_admissible(fid, dirn, scope) is want)

# Composite antijoin with fidelity: target = (claim, rev, fid, dir).
def missing_v2(units, alternatives, release):
    # units: unit -> required_scope; alternatives: unit -> [ [target] ]
    out = []
    for u, scope in units.items():
        registered = any(
            len(alt) > 0 and all(
                (c, r) in release and fidelity_admissible(f, d, scope)
                for (c, r, f, d) in alt)
            for alt in alternatives.get(u, []))
        if not registered:
            out.append(u)
    return out

spec = ("T1", "r1", "specialization", "unit_implies_target")
fin = ("T1", "r1", "finite_instance", "unit_implies_target")
exact_t = ("T1", "r1", "exact", "equivalent")
strong_t = ("T2", "r1", "stronger", "target_implies_unit")
rel2 = {("T1", "r1"), ("T2", "r1")}
check("specialization target in release, exact-scope unit -> missing",
      missing_v2({"u": "exact"}, {"u": [[spec]]}, rel2) == ["u"])
check("finite_instance target in release, exact-scope unit -> missing",
      missing_v2({"u": "exact"}, {"u": [[fin]]}, rel2) == ["u"])
check("stronger target in release, exact-scope unit -> registered",
      missing_v2({"u": "exact"}, {"u": [[strong_t]]}, rel2) == [])
check("finite_instance target, finite_instance-scope unit -> registered",
      missing_v2({"u": "finite_instance"}, {"u": [[fin]]}, rel2) == [])
check("joint {exact, specialization}, exact scope -> missing",
      missing_v2({"u": "exact"}, {"u": [[exact_t, spec]]}, rel2) == ["u"])
check("alternatives {specialization}|{stronger}, exact scope -> registered",
      missing_v2({"u": "exact"}, {"u": [[spec], [strong_t]]}, rel2) == [])

# --- (1) nonempty accepted alternative, deferred to commit ------------
# State: alternative_id -> [review_status, set(target_ids)].
# Operations mutate the in-transaction state; commit_ok is the only
# point the deferred trigger judges (mirrors DEFERRABLE INITIALLY
# DEFERRED on both tables, INSERT/UPDATE/DELETE).
def commit_ok(state):
    return all(status != "accepted" or len(targets) > 0
               for status, targets in state.values())
def fresh():
    return {"a1": ["accepted", {"t1"}], "a2": ["pending", set()]}

st = fresh(); st["a1"][1].discard("t1")          # DELETE last target
check("delete last target of accepted alternative -> commit fails",
      not commit_ok(st))
st = fresh(); st["a1"][1].discard("t1"); st["a1"][1].add("t2")
check("delete + replace target in one transaction -> commit passes",
      commit_ok(st))
st = fresh(); st["a2"][1].add("t9"); st["a1"][1].discard("t1")
check("moving last target away (UPDATE alternative_id) -> commit fails",
      not commit_ok(st))
st = fresh(); st["a2"][0] = "accepted"           # accept empty alternative
check("accepting an empty alternative -> commit fails", not commit_ok(st))
st = fresh(); del st["a1"]                       # DELETE the alternative
check("deleting the accepted alternative itself -> commit passes",
      commit_ok(st))
st = fresh(); st["a3"] = ["accepted", set()]     # INSERT accepted, no target
check("inserting accepted alternative with no target -> commit fails",
      not commit_ok(st))
st = fresh(); st["a3"] = ["accepted", set()]; st["a3"][1].add("t3")
check("insert accepted alternative + target in one txn -> commit passes",
      commit_ok(st))

# --- (2) alternative_target ownership (composite FK model) ------------
alt_owner = {"a1": "u1", "a2": "u2"}  # alternative_id -> unit_id
def target_insertable(alternative_id, unit_id):
    return alt_owner.get(alternative_id) == unit_id
check("target naming the alternative's own unit -> insertable",
      target_insertable("a1", "u1"))
check("target naming another unit for the alternative -> rejected",
      not target_insertable("a1", "u2"))
check("target for unknown alternative -> rejected",
      not target_insertable("aX", "u1"))

# --- (4) transitive retraction closure --------------------------------
# routes: route_id -> (target_rev, direct_deps) where direct_deps are
# the route's OWN premise/obligation revs (candidate routes stay
# distinct). edges: rev -> dependency revs below the candidate
# (inference premises of that rev + obligations of its accepted
# routes), the conservative union documented in 002_queries.sql.
def reached_deps(direct_deps, edges):
    seen, frontier = set(direct_deps), list(direct_deps)
    while frontier:  # dedup via seen: cycle-safe
        cur = frontier.pop()
        for nxt in edges.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt); frontier.append(nxt)
    return seen
def surviving(routes, edges, retracted):
    return sorted(r for r, (target, direct) in routes.items()
                  if target != retracted
                  and retracted not in reached_deps(direct, edges))
def surviving_direct_only(routes, retracted):  # the pre-repair predicate
    return sorted(r for r, (target, direct) in routes.items()
                  if retracted not in direct)

# A <- B <- retracted (X); clean sibling route A <- D.
routes = {"r_tainted": ("A", {"B"}), "r_clean": ("A", {"D"})}
edges = {"B": {"X"}, "D": set()}
check("transitive A<-B<-retracted: tainted route does not survive",
      surviving(routes, edges, "X") == ["r_clean"])
check("direct-only predicate false-survives the tainted route",
      surviving_direct_only(routes, "X") == ["r_clean", "r_tainted"])
# Obligation at level 2: A <- B, B's accepted route obligates X.
check("obligation at second level kills the route",
      surviving({"r": ("A", {"B"})}, {"B": {"X"}}, "X") == [])
# Deeper chain and cycles.
check("three-level chain A<-B<-C<-retracted does not survive",
      surviving({"r": ("A", {"B"})}, {"B": {"C"}, "C": {"X"}}, "X") == [])
check("cycle B<->C with C<-retracted: killed, terminates",
      surviving({"r": ("A", {"B"})},
                {"B": {"C"}, "C": {"B", "X"}}, "X") == [])
check("cycle B<->C without retracted: survives, terminates",
      surviving({"r": ("A", {"B"})},
                {"B": {"C"}, "C": {"B"}}, "X") == ["r"])
check("self-loop premise without retracted: survives",
      surviving({"r": ("A", {"B"})}, {"B": {"B"}}, "X") == ["r"])
check("target itself retracted: no route survives",
      surviving({"r": ("X", {"D"})}, {"D": set()}, "X") == [])
check("evidence route, no deps, target not retracted: survives",
      surviving({"r": ("A", set())}, {}, "X") == ["r"])

# --- source-text drift guards (text checks, not execution) ------------
sql_dir = Path(__file__).resolve().parent.parent / "sql"
ddl = (sql_dir / "001_candidate_additive.sql").read_text()
queries = (sql_dir / "002_queries.sql").read_text()
seed_block = ddl.split(
    "INSERT INTO fidelity_admissibility_policy", 1)[1].split(";\n", 1)[0]
seeded = set(re.findall(
    r"\('([a-z_]+)','([a-z_]+)','([a-z_]+)',", seed_block))
check("001 policy seed rows == Python POLICY (no drift)", seeded == POLICY)
check("001 has deferred trigger on registration_alternative I/U/D",
      "alternative_nonempty_on_alternative" in ddl
      and "AFTER INSERT OR UPDATE OR DELETE ON registration_alternative" in ddl)
check("001 has deferred trigger on alternative_target I/U/D",
      "alternative_nonempty_on_target" in ddl
      and "AFTER INSERT OR UPDATE OR DELETE ON alternative_target" in ddl)
check("001 composite FK (alternative_id, unit_id) on alternative_target",
      "FOREIGN KEY (alternative_id, unit_id)" in ddl
      and "REFERENCES registration_alternative (alternative_id, unit_id)" in ddl)
check("002 composite antijoin uses fidelity_admissible",
      "fidelity_admissible(t.fidelity, t.direction," in queries)
check("002 retraction closure is WITH RECURSIVE over dependency edges",
      "WITH RECURSIVE" in queries and "claim_dependency_edge" in queries)

# --- SQLite mirror of the relational subset ---------------------------
# Adapted syntax only where SQLite differs (placeholders, no schema
# qualifier, policy EXISTS inlined for fidelity_admissible). Deferred
# constraint triggers have no SQLite analogue and are NOT mirrored.
def build_db():
    db = sqlite3.connect(":memory:")
    db.execute("PRAGMA foreign_keys = ON")
    db.executescript("""
    CREATE TABLE occurrence (occurrence_id TEXT PRIMARY KEY,
                             paper_rev_id TEXT NOT NULL);
    CREATE TABLE asserted_unit (
      unit_id TEXT PRIMARY KEY,
      occurrence_id TEXT NOT NULL REFERENCES occurrence,
      clause_ordinal INTEGER NOT NULL,
      required INTEGER NOT NULL DEFAULT 1,
      required_scope TEXT NOT NULL DEFAULT 'exact' CHECK (required_scope IN
        ('exact','specialization','finite_instance',
         'integer_reformulation','implementation_check')));
    CREATE TABLE claim_revision (claim_id TEXT NOT NULL,
      claim_rev_id TEXT NOT NULL, PRIMARY KEY (claim_id, claim_rev_id));
    CREATE TABLE registration_alternative (
      alternative_id TEXT PRIMARY KEY,
      unit_id TEXT NOT NULL REFERENCES asserted_unit,
      review_status TEXT NOT NULL CHECK (review_status IN
        ('accepted','rejected','pending','disputed')),
      UNIQUE (alternative_id, unit_id));
    CREATE TABLE alternative_target (
      alternative_id TEXT NOT NULL, unit_id TEXT NOT NULL,
      ordinal INTEGER NOT NULL,
      claim_id TEXT NOT NULL, claim_rev_id TEXT NOT NULL,
      fidelity TEXT NOT NULL CHECK (fidelity IN
        ('exact','stronger','specialization','finite_instance',
         'integer_reformulation','implementation_check',
         'countermodel','unresolved_candidate')),
      direction TEXT NOT NULL CHECK (direction IN
        ('equivalent','target_implies_unit','unit_implies_target',
         'target_refutes_unit','unresolved')),
      PRIMARY KEY (alternative_id, ordinal),
      FOREIGN KEY (alternative_id, unit_id)
        REFERENCES registration_alternative (alternative_id, unit_id),
      FOREIGN KEY (claim_id, claim_rev_id)
        REFERENCES claim_revision (claim_id, claim_rev_id));
    CREATE TABLE fidelity_admissibility_policy (
      fidelity TEXT NOT NULL, direction TEXT NOT NULL,
      required_scope TEXT NOT NULL,
      PRIMARY KEY (fidelity, direction, required_scope));
    CREATE TABLE release_claim (release_id TEXT NOT NULL,
      claim_id TEXT NOT NULL, claim_rev_id TEXT NOT NULL,
      PRIMARY KEY (release_id, claim_id));
    CREATE TABLE inference (inference_rev_id TEXT PRIMARY KEY,
      conclusion_rev_id TEXT NOT NULL);
    CREATE TABLE premise_use (inference_rev_id TEXT NOT NULL
        REFERENCES inference,
      slot INTEGER NOT NULL, premise_rev_id TEXT NOT NULL,
      PRIMARY KEY (inference_rev_id, slot));
    CREATE TABLE support_route (route_id TEXT PRIMARY KEY,
      claim_rev_id TEXT NOT NULL, release_id TEXT NOT NULL,
      status TEXT NOT NULL, inference_rev_id TEXT REFERENCES inference);
    CREATE TABLE route_obligation (route_id TEXT NOT NULL
        REFERENCES support_route,
      ordinal INTEGER NOT NULL, claim_rev_id TEXT,
      PRIMARY KEY (route_id, ordinal));
    CREATE VIEW claim_dependency_edge AS
      SELECT i.conclusion_rev_id AS from_rev_id,
             p.premise_rev_id AS to_rev_id,
             NULL AS release_id, 'premise' AS edge_kind
      FROM inference i
      JOIN premise_use p ON p.inference_rev_id = i.inference_rev_id
      UNION ALL
      SELECT r.claim_rev_id, ob.claim_rev_id, r.release_id, 'obligation'
      FROM support_route r
      JOIN route_obligation ob ON ob.route_id = r.route_id
      WHERE r.status = 'accepted' AND ob.claim_rev_id IS NOT NULL
      UNION ALL
      SELECT r.claim_rev_id, p.premise_rev_id, r.release_id, 'route_premise'
      FROM support_route r
      JOIN premise_use p ON p.inference_rev_id = r.inference_rev_id
      WHERE r.status = 'accepted';
    """)
    db.executemany(
        "INSERT INTO fidelity_admissibility_policy VALUES (?,?,?)",
        sorted(POLICY))
    return db

def integrity_error(fn):
    try:
        fn()
    except sqlite3.IntegrityError:
        return True
    return False

db = build_db()
db.executescript("""
INSERT INTO occurrence VALUES ('o1','p1');
INSERT INTO asserted_unit VALUES ('u_exact','o1',1,1,'exact');
INSERT INTO asserted_unit VALUES ('u_fin','o1',2,1,'finite_instance');
INSERT INTO asserted_unit VALUES ('u_joint','o1',3,1,'exact');
INSERT INTO claim_revision VALUES ('T1','r1'),('T2','r1');
INSERT INTO release_claim VALUES ('s1','T1','r1'),('s1','T2','r1');
INSERT INTO registration_alternative VALUES ('a_spec','u_exact','accepted');
INSERT INTO registration_alternative VALUES ('a_fin','u_fin','accepted');
INSERT INTO registration_alternative VALUES ('a_joint','u_joint','accepted');
INSERT INTO alternative_target VALUES
  ('a_spec','u_exact',1,'T1','r1','specialization','unit_implies_target');
INSERT INTO alternative_target VALUES
  ('a_fin','u_fin',1,'T1','r1','finite_instance','unit_implies_target');
INSERT INTO alternative_target VALUES
  ('a_joint','u_joint',1,'T1','r1','exact','equivalent');
INSERT INTO alternative_target VALUES
  ('a_joint','u_joint',2,'T2','r1','specialization','unit_implies_target');
""")
check("sqlite: target with mismatched unit_id rejected by composite FK",
      integrity_error(lambda: db.execute(
          "INSERT INTO alternative_target VALUES "
          "('a_spec','u_fin',9,'T1','r1','exact','equivalent')")))
db.rollback()
check("sqlite: bogus fidelity rejected by CHECK",
      integrity_error(lambda: db.execute(
          "INSERT INTO alternative_target VALUES "
          "('a_spec','u_exact',9,'T1','r1','bogus','equivalent')")))
db.rollback()
check("sqlite: bogus direction rejected by CHECK",
      integrity_error(lambda: db.execute(
          "INSERT INTO alternative_target VALUES "
          "('a_spec','u_exact',9,'T1','r1','exact','sideways')")))
db.rollback()
check("sqlite: bogus required_scope rejected by CHECK",
      integrity_error(lambda: db.execute(
          "INSERT INTO asserted_unit VALUES ('u_x','o1',9,1,'bogus')")))
db.rollback()

def admissible_sql(fid, dirn, scope):
    return db.execute(
        "SELECT EXISTS (SELECT 1 FROM fidelity_admissibility_policy p "
        "WHERE p.fidelity=? AND p.direction=? AND p.required_scope=?)",
        (fid, dirn, scope)).fetchone()[0] == 1
check("sqlite policy: stronger admissible for exact scope",
      admissible_sql("stronger", "target_implies_unit", "exact"))
check("sqlite policy: specialization inadmissible for exact scope",
      not admissible_sql("specialization", "unit_implies_target", "exact"))
check("sqlite policy: finite_instance admissible for matching scope",
      admissible_sql("finite_instance", "unit_implies_target",
                     "finite_instance"))

MISSING_SQL = """
SELECT u.unit_id FROM asserted_unit u
JOIN occurrence o ON o.occurrence_id = u.occurrence_id
WHERE o.paper_rev_id = ? AND u.required
  AND NOT EXISTS (
    SELECT 1 FROM registration_alternative a
    WHERE a.unit_id = u.unit_id AND a.review_status = 'accepted'
      AND EXISTS (SELECT 1 FROM alternative_target t
                  WHERE t.alternative_id = a.alternative_id
                    AND t.unit_id = a.unit_id)
      AND NOT EXISTS (
        SELECT 1 FROM alternative_target t
        WHERE t.alternative_id = a.alternative_id
          AND t.unit_id = a.unit_id
          AND (NOT EXISTS (SELECT 1 FROM fidelity_admissibility_policy p
                           WHERE p.fidelity = t.fidelity
                             AND p.direction = t.direction
                             AND p.required_scope = u.required_scope)
               OR NOT EXISTS (
                 SELECT 1 FROM release_claim m
                 WHERE m.release_id = ?
                   AND m.claim_id = t.claim_id
                   AND m.claim_rev_id = t.claim_rev_id))))
ORDER BY u.unit_id"""
missing_sql = [r[0] for r in db.execute(MISSING_SQL, ("p1", "s1"))]
check("sqlite composite: spec-only exact unit + joint-with-spec missing, "
      "finite-scope unit registered",
      missing_sql == ["u_exact", "u_joint"])
db.execute("INSERT INTO registration_alternative VALUES "
           "('a_strong','u_exact','accepted')")
db.execute("INSERT INTO alternative_target VALUES "
           "('a_strong','u_exact',1,'T2','r1','stronger',"
           "'target_implies_unit')")
missing_sql = [r[0] for r in db.execute(MISSING_SQL, ("p1", "s1"))]
check("sqlite composite: adding stronger alternative registers u_exact",
      missing_sql == ["u_joint"])

# Retraction closure in SQLite: A <- B <- X (tainted), A <- D (clean),
# A <- B2 with B2's route obligated on X, A <- E <-> F cycle (clean).
db.executescript("""
INSERT INTO inference VALUES
  ('i_tainted','a1'),('i_b','b1'),('i_clean','a1'),
  ('i_obl','a1'),('i_b2','b2'),('i_cycle','a1'),
  ('i_e','e1'),('i_f','f1');
INSERT INTO premise_use VALUES
  ('i_tainted',1,'b1'),('i_b',1,'x1'),
  ('i_clean',1,'d1'),
  ('i_obl',1,'b2'),('i_b2',1,'c1'),
  ('i_cycle',1,'e1'),('i_e',1,'f1'),('i_f',1,'e1');
INSERT INTO support_route VALUES
  ('r_tainted','a1','s1','accepted','i_tainted'),
  ('r_clean','a1','s1','accepted','i_clean'),
  ('r_obl','a1','s1','accepted','i_obl'),
  ('r_cycle','a1','s1','accepted','i_cycle'),
  ('r_b2','b2','s1','accepted','i_b2');
INSERT INTO route_obligation VALUES ('r_b2',1,'x1');
""")
SURVIVING_SQL = """
WITH RECURSIVE candidate AS (
  SELECT r.* FROM support_route r
  WHERE r.claim_rev_id = ? AND r.release_id = ?
    AND r.status = 'accepted' AND r.claim_rev_id <> ?
),
reached(route_id, claim_rev_id) AS (
  SELECT seed.route_id, seed.claim_rev_id FROM (
    SELECT c.route_id, p.premise_rev_id AS claim_rev_id
    FROM candidate c
    JOIN premise_use p ON p.inference_rev_id = c.inference_rev_id
    UNION
    SELECT c.route_id, ob.claim_rev_id
    FROM candidate c
    JOIN route_obligation ob ON ob.route_id = c.route_id
    WHERE ob.claim_rev_id IS NOT NULL
  ) seed
  UNION
  SELECT r.route_id, e.to_rev_id
  FROM reached r
  JOIN claim_dependency_edge e ON e.from_rev_id = r.claim_rev_id
  WHERE e.release_id IS NULL OR e.release_id = ?
)
SELECT c.route_id FROM candidate c
WHERE NOT EXISTS (SELECT 1 FROM reached r
                  WHERE r.route_id = c.route_id
                    AND r.claim_rev_id = ?)
ORDER BY c.route_id"""
surviving_sql = [r[0] for r in db.execute(
    SURVIVING_SQL, ("a1", "s1", "x1", "s1", "x1"))]
check("sqlite closure: transitive + level-2 obligation killed, "
      "clean sibling + cycle survive",
      surviving_sql == ["r_clean", "r_cycle"])
direct_sql = [r[0] for r in db.execute("""
  SELECT r.route_id FROM support_route r
  WHERE r.claim_rev_id='a1' AND r.release_id='s1' AND r.status='accepted'
    AND NOT EXISTS (SELECT 1 FROM route_obligation ob
                    WHERE ob.route_id=r.route_id AND ob.claim_rev_id='x1')
    AND NOT EXISTS (SELECT 1 FROM premise_use p
                    WHERE p.inference_rev_id=r.inference_rev_id
                      AND p.premise_rev_id='x1')
  ORDER BY r.route_id""")]
check("sqlite direct-only (pre-repair) false-survives tainted routes",
      direct_sql == ["r_clean", "r_cycle", "r_obl", "r_tainted"])
check("sqlite closure: target itself retracted -> none survive",
      [r[0] for r in db.execute(
          SURVIVING_SQL, ("x1", "s1", "x1", "s1", "x1"))] == [])
db.execute("INSERT INTO premise_use VALUES ('i_f',2,'x1')")
surviving_sql = [r[0] for r in db.execute(
    SURVIVING_SQL, ("a1", "s1", "x1", "s1", "x1"))]
check("sqlite closure: cycle reaching retracted killed, terminates",
      surviving_sql == ["r_clean"])

print(f"\n{len(fails)} failure(s)" + (f": {fails}" if fails else ""))
raise SystemExit(1 if fails else 0)
