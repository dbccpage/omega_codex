"""Persistent SQLite index: module_build, declaration, expr_node,
law_candidate, checked_edge, counterexample, inventory.

Invariants: WAL + transactions (crash = rollback, no partial evidence);
versioned evidence (evidence_version, superseded_by); dedup by unique keys;
multiple owners per class preserved (no unique constraint on class keys);
bounded queries only (LIMIT + keyset pagination on id).

Identity (schema v2, MUSE-IR-002 slice A):
- expr_node identity is the recursive content key (tag + scalar payload +
  child content keys), never interner-local ids.  Nodes are immutable:
  persist is INSERT OR IGNORE plus full structural comparison on a key
  match; a mismatch raises NodeKeyCollision and nothing is overwritten.
- module_build identity includes package and import-closure digest;
  declaration identity is qualified by module_build_id; law_candidate
  identity is per-instance (canonical detail); checked_edge identity
  includes theorem name and verification environment; counterexample
  identity includes canonical witness and enumeration scope.
- Invalidation marks declarations stale and propagates stale to derived
  evidence (law candidates, checked edges, counterexamples).  Declaration
  uniqueness holds over active rows only, so re-ingesting an identical
  declaration after invalidation (same evidence_version) inserts an active
  replacement while the stale row is retained as evidence.
"""
from __future__ import annotations
import argparse, json, sqlite3, sys
from .ir import (DeclRecord, Interner, exact_key, type_key, skeleton_key,
                 head_constant, node_content_key, read_jsonl)

# Schema v1 -> v2 (MUSE-IR-002 slice A): identity columns/constraints above
# plus expr_node.child_keys_json/child_pos_json and stale flags on derived
# evidence.  No production DB exists, so there is no in-place migration:
# init_db refuses a pre-v2 database instead of silently keeping v1 identity
# semantics; recreate the DB and re-ingest.
SCHEMA_VERSION = 2

SCHEMA = """
CREATE TABLE IF NOT EXISTS inventory(
  id INTEGER PRIMARY KEY, path TEXT, sha256 TEXT, git_blob TEXT,
  repo_revision TEXT, package TEXT, module TEXT,
  pinned_toolchain TEXT, checked_toolchain TEXT,
  classification TEXT, record_json TEXT,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(path, sha256, evidence_version));
CREATE TABLE IF NOT EXISTS module_build(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, package TEXT NOT NULL DEFAULT '',
  source_sha256 TEXT NOT NULL DEFAULT '',
  import_closure_digest TEXT NOT NULL DEFAULT '',
  pinned_toolchain TEXT, checked_toolchain TEXT NOT NULL DEFAULT '',
  compile_status TEXT, extraction_status TEXT,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(module, package, source_sha256, import_closure_digest,
         checked_toolchain, evidence_version));
CREATE TABLE IF NOT EXISTS expr_node(
  id INTEGER PRIMARY KEY, node_key TEXT NOT NULL UNIQUE,
  tag TEXT, scalars_json TEXT, child_ids_json TEXT,
  child_keys_json TEXT, child_pos_json TEXT);
CREATE TABLE IF NOT EXISTS declaration(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, name TEXT NOT NULL,
  kind TEXT, owner TEXT NOT NULL DEFAULT '',
  universe_count INTEGER, level_params_json TEXT,
  exact_key TEXT, type_key TEXT, skeleton_key TEXT, head_constant TEXT,
  type_root INTEGER REFERENCES expr_node(id),
  body_root INTEGER REFERENCES expr_node(id),
  record_json TEXT, module_build_id INTEGER REFERENCES module_build(id),
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0);
-- Identity qualified by build; COALESCE keeps NULL build (no build) in the
-- identity instead of SQLite's NULLs-are-distinct escape.  Partial over
-- active rows: a stale row does not block an active replacement.
CREATE UNIQUE INDEX IF NOT EXISTS decl_identity_active ON declaration(
  module, name, owner, exact_key, COALESCE(module_build_id, 0),
  evidence_version) WHERE stale=0 AND superseded_by IS NULL;
CREATE INDEX IF NOT EXISTS decl_type_key ON declaration(type_key, id);
CREATE INDEX IF NOT EXISTS decl_skel ON declaration(skeleton_key, id);
CREATE INDEX IF NOT EXISTS decl_module ON declaration(module, id);
CREATE TABLE IF NOT EXISTS law_candidate(
  id INTEGER PRIMARY KEY, decl_id INTEGER REFERENCES declaration(id),
  law_kind TEXT, detail_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(decl_id, law_kind, detail_json, owner, evidence_version));
CREATE TABLE IF NOT EXISTS checked_edge(
  id INTEGER PRIMARY KEY, src_decl INTEGER, dst_decl INTEGER,
  relation TEXT, theorem_name TEXT NOT NULL DEFAULT '',
  environment TEXT NOT NULL DEFAULT '',
  axiom_audit_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(src_decl, dst_decl, relation, theorem_name, environment, owner,
         evidence_version));
CREATE TABLE IF NOT EXISTS counterexample(
  id INTEGER PRIMARY KEY, src_decl INTEGER, dst_decl INTEGER,
  witness_json TEXT, scope TEXT NOT NULL DEFAULT '',
  owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(src_decl, dst_decl, witness_json, scope, owner, evidence_version));
"""

class NodeKeyCollision(RuntimeError):
    """A stored expr_node row matches a content key but not the structure.

    Raised instead of overwriting: hashes index, they never prove
    equivalence, so a key match with different structure is corruption or
    a hash collision and must surface, not alias silently.
    """

def _canon_json(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)

def connect(path: str) -> sqlite3.Connection:
    conn = sqlite3.connect(path)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA foreign_keys=ON")
    return conn

def init_db(conn) -> None:
    existing = {r[0] for r in conn.execute(
        "SELECT name FROM sqlite_master WHERE type='table'")}
    version = conn.execute("PRAGMA user_version").fetchone()[0]
    if existing & {"expr_node", "declaration", "module_build"} \
            and version != SCHEMA_VERSION:
        raise RuntimeError(
            f"index DB schema version {version} != {SCHEMA_VERSION}: "
            "pre-v2 identity semantics are not migrated in place; "
            "recreate the database and re-ingest")
    conn.executescript(SCHEMA)
    conn.execute(f"PRAGMA user_version={SCHEMA_VERSION}")
    conn.commit()

# --- expression DAG persistence -------------------------------------------
def _intern_into(conn, interner: Interner, tree):
    """Persist every node of `tree` immutably; return root row id.

    Children precede parents in interner order, so each row is inserted
    once with its final child row ids.  Existing rows are never UPDATEd:
    on a node_key match the full structure (tag, scalars, child positions,
    child content keys, child row ids) must agree, else NodeKeyCollision.
    """
    if tree is None:
        return None
    root_local = interner.intern(tree)
    row_of = {}
    for nid, (tag, scalars, children, child_pos) in enumerate(interner.nodes):
        key = interner.node_key(nid)
        child_keys = interner.child_keys(nid)
        child_ids = [row_of[c] for c in children]
        conn.execute(
            "INSERT OR IGNORE INTO expr_node(node_key,tag,scalars_json,"
            "child_ids_json,child_keys_json,child_pos_json)"
            " VALUES(?,?,?,?,?,?)",
            (key, tag, _canon_json(list(scalars)), _canon_json(child_ids),
             _canon_json(child_keys), _canon_json(list(child_pos))))
        row = conn.execute(
            "SELECT id,tag,scalars_json,child_ids_json,child_keys_json,"
            "child_pos_json FROM expr_node WHERE node_key=?",
            (key,)).fetchone()
        stored = (row[1], json.loads(row[2]), json.loads(row[5]),
                  json.loads(row[4]), json.loads(row[3]))
        expected = (tag, list(scalars), list(child_pos), child_keys, child_ids)
        if stored != expected:
            raise NodeKeyCollision(
                f"expr_node key {key}: stored structure {stored!r} != "
                f"persisted structure {expected!r}; refusing to overwrite")
        row_of[nid] = row[0]
    return row_of[root_local]

def persist_expr(conn, tree):
    """Persist one expression tree (fresh interner); return root row id.

    Invariant: resolve_expr(conn, persist_expr(conn, e)) == e for every
    tree e, regardless of what was persisted before, in any order.
    """
    with conn:
        return _intern_into(conn, Interner(), tree)

def resolve_expr(conn, root_id):
    """Reconstruct the tree stored at expr_node row `root_id`.

    Each node's stored key is re-derived from its stored structure
    (tag, scalars, child positions, child content keys) and checked, so
    a corrupted or aliased row raises NodeKeyCollision instead of
    silently resolving to a different expression.
    """
    if root_id is None:
        return None
    memo = {}

    def resolve(nid):
        if nid in memo:
            return memo[nid]
        row = conn.execute(
            "SELECT node_key,tag,scalars_json,child_ids_json,"
            "child_keys_json,child_pos_json FROM expr_node WHERE id=?",
            (nid,)).fetchone()
        if row is None:
            raise KeyError(f"expr_node id {nid} not found")
        key, tag = row[0], row[1]
        scalars = json.loads(row[2])
        child_ids = json.loads(row[3])
        child_keys = json.loads(row[4])
        child_pos = json.loads(row[5])
        if node_content_key(tag, scalars, child_pos, child_keys) != key:
            raise NodeKeyCollision(
                f"expr_node id {nid}: stored key {key} does not match "
                "its stored structure")
        children = [resolve(c) for c in child_ids]
        if tag == "invalid" and not scalars and not children:
            tree = ["invalid"]
        else:
            n = 1 + len(scalars) + len(children)
            tree = [None] * n
            tree[0] = tag
            si, ci = iter(scalars), iter(children)
            for i in range(1, n):
                tree[i] = next(ci) if i in child_pos else json.loads(next(si))
        memo[nid] = tree
        return tree

    return resolve(root_id)

# --- module builds and declarations ---------------------------------------
def upsert_module_build(conn, module, source_sha256="", package="",
                        import_closure_digest="", pinned_toolchain="",
                        checked_toolchain="", compile_status="not_attempted",
                        extraction_status="not_attempted", evidence_version=1) -> int:
    # Identity fields are NOT NULL in schema; normalize None to "" so the
    # unique key cannot be escaped by NULLs-are-distinct.
    package = package or ""
    source_sha256 = source_sha256 or ""
    import_closure_digest = import_closure_digest or ""
    checked_toolchain = checked_toolchain or ""
    with conn:
        conn.execute(
            "INSERT OR IGNORE INTO module_build(module,package,source_sha256,"
            "import_closure_digest,pinned_toolchain,checked_toolchain,"
            "compile_status,extraction_status,evidence_version)"
            " VALUES(?,?,?,?,?,?,?,?,?)",
            (module, package, source_sha256, import_closure_digest,
             pinned_toolchain, checked_toolchain, compile_status,
             extraction_status, evidence_version))
        return conn.execute(
            "SELECT id FROM module_build WHERE module=? AND package=? "
            "AND source_sha256=? AND import_closure_digest=? "
            "AND checked_toolchain=? AND evidence_version=?",
            (module, package, source_sha256, import_closure_digest,
             checked_toolchain, evidence_version)).fetchone()[0]

def ingest_records(conn, records, owner="", module_build_id=None,
                   evidence_version=1) -> dict:
    """One transaction per call: crash mid-ingest rolls back whole batch."""
    stats = dict(seen=0, inserted=0, deduped=0)
    with conn:
        for r in records:
            stats["seen"] += 1
            type_root = _intern_into(conn, Interner(), r.type_tree)
            body_root = _intern_into(conn, Interner(), r.body_tree)
            cur = conn.execute(
                "INSERT OR IGNORE INTO declaration(module,name,kind,owner,"
                "universe_count,level_params_json,exact_key,type_key,"
                "skeleton_key,head_constant,type_root,body_root,record_json,"
                "module_build_id,evidence_version)"
                " VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (r.module, r.name, r.kind, owner, r.universe_count,
                 _canon_json(r.level_params), exact_key(r), type_key(r),
                 skeleton_key(r), head_constant(r.type_tree), type_root,
                 body_root, _canon_json(r.to_json()), module_build_id,
                 evidence_version))
            if cur.rowcount:
                stats["inserted"] += 1
            else:
                stats["deduped"] += 1
    return stats

def _propagate_stale(conn, decl_where: str, args) -> None:
    """Mark derived evidence stale for declarations matching decl_where.

    Caller must already have marked those declarations stale (or do so in
    the same transaction); decl_where selects declaration ids.
    """
    ids = f"(SELECT id FROM declaration WHERE {decl_where})"
    conn.execute(
        f"UPDATE law_candidate SET stale=1 WHERE stale=0 AND decl_id IN {ids}",
        args)
    conn.execute(
        f"UPDATE checked_edge SET stale=1 WHERE stale=0 "
        f"AND (src_decl IN {ids} OR dst_decl IN {ids})", args + args)
    conn.execute(
        f"UPDATE counterexample SET stale=1 WHERE stale=0 "
        f"AND (src_decl IN {ids} OR dst_decl IN {ids})", args + args)

def invalidate_module(conn, module: str, new_evidence_version=None) -> int:
    """Mark a module's declarations stale (changed digest / rebuild) and
    propagate stale to derived evidence.  Declarations qualified by one
    of the module's builds are stale too, whatever module they claim.
    Rows are retained as versioned evidence, never deleted."""
    where = ("module=? OR module_build_id IN "
             "(SELECT id FROM module_build WHERE module=?)")
    with conn:
        cur = conn.execute(
            f"UPDATE declaration SET stale=1 WHERE stale=0 AND ({where})",
            (module, module))
        _propagate_stale(conn, where, (module, module))
        conn.execute(
            "UPDATE module_build SET superseded_by=? WHERE module=? "
            "AND superseded_by IS NULL",
            (new_evidence_version, module))
    return cur.rowcount

def invalidate_build(conn, module_build_id: int, superseded_by=None) -> int:
    """Mark every declaration qualified by this build stale, propagate
    stale to derived evidence, and supersede the build row."""
    with conn:
        cur = conn.execute(
            "UPDATE declaration SET stale=1 WHERE stale=0 "
            "AND module_build_id=?", (module_build_id,))
        _propagate_stale(conn, "module_build_id=?", (module_build_id,))
        conn.execute(
            "UPDATE module_build SET superseded_by=? WHERE id=? "
            "AND superseded_by IS NULL", (superseded_by, module_build_id))
    return cur.rowcount

def query_declarations(conn, *, type_key_=None, skeleton_key_=None, module=None,
                       limit=100, after_id=0, include_stale=False) -> list:
    """Bounded keyset-paginated query."""
    if limit <= 0 or limit > 10000:
        raise ValueError("limit must be in 1..10000")
    where, args = ["id > ?"], [after_id]
    if type_key_: where.append("type_key=?"); args.append(type_key_)
    if skeleton_key_: where.append("skeleton_key=?"); args.append(skeleton_key_)
    if module: where.append("module=?"); args.append(module)
    if not include_stale: where.append("stale=0")
    cols = ["id", "module", "name", "kind", "owner", "exact_key", "type_key",
            "skeleton_key", "head_constant", "module_build_id",
            "evidence_version", "stale"]
    sql = ("SELECT " + ",".join(cols) + " FROM declaration WHERE "
           + " AND ".join(where) + " ORDER BY id LIMIT ?")
    return [dict(zip(cols, row)) for row in conn.execute(sql, (*args, limit))]

# --- derived evidence -------------------------------------------------------
def _row_id(conn, table: str, where: str, args) -> int:
    return conn.execute(
        f"SELECT id FROM {table} WHERE {where}", args).fetchone()[0]

def add_law_candidate(conn, decl_id, law_kind, detail=None, owner="",
                      evidence_version=1) -> int:
    """Per-instance identity: canonical detail is part of the key, so two
    distinct instances for one declaration/kind/owner coexist; the same
    instance (any dict key order) dedups.  Returns the row id."""
    detail_json = _canon_json(detail or {})
    with conn:
        conn.execute(
            "INSERT OR IGNORE INTO law_candidate(decl_id,law_kind,detail_json,"
            "owner,evidence_version) VALUES(?,?,?,?,?)",
            (decl_id, law_kind, detail_json, owner, evidence_version))
        return _row_id(conn, "law_candidate",
                       "decl_id IS ? AND law_kind IS ? AND detail_json=? "
                       "AND owner=? AND evidence_version=?",
                       (decl_id, law_kind, detail_json, owner, evidence_version))

def add_checked_edge(conn, src, dst, relation, theorem_name="", environment="",
                     axiom_audit=None, owner="", evidence_version=1) -> int:
    """Identity includes theorem identity and verification environment:
    the same pair/relation checked by another theorem or in another
    environment is a distinct row.  Returns the row id."""
    theorem_name = theorem_name or ""
    environment = environment or ""
    with conn:
        conn.execute(
            "INSERT OR IGNORE INTO checked_edge(src_decl,dst_decl,relation,"
            "theorem_name,environment,axiom_audit_json,owner,evidence_version)"
            " VALUES(?,?,?,?,?,?,?,?)",
            (src, dst, relation, theorem_name, environment,
             _canon_json(axiom_audit or []), owner, evidence_version))
        return _row_id(conn, "checked_edge",
                       "src_decl IS ? AND dst_decl IS ? AND relation IS ? "
                       "AND theorem_name=? AND environment=? AND owner=? "
                       "AND evidence_version=?",
                       (src, dst, relation, theorem_name, environment, owner,
                        evidence_version))

def add_counterexample(conn, src, dst, witness=None, scope="", owner="",
                       evidence_version=1) -> int:
    """Identity includes canonical witness and enumeration scope: distinct
    witnesses, or one witness under distinct scopes, coexist.  Returns
    the row id."""
    witness_json = _canon_json(witness or {})
    scope = scope or ""
    with conn:
        conn.execute(
            "INSERT OR IGNORE INTO counterexample(src_decl,dst_decl,"
            "witness_json,scope,owner,evidence_version) VALUES(?,?,?,?,?,?)",
            (src, dst, witness_json, scope, owner, evidence_version))
        return _row_id(conn, "counterexample",
                       "src_decl IS ? AND dst_decl IS ? AND witness_json=? "
                       "AND scope=? AND owner=? AND evidence_version=?",
                       (src, dst, witness_json, scope, owner, evidence_version))

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="aleph_ir.index")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("init"); p.add_argument("--db", required=True)
    p = sub.add_parser("ingest"); p.add_argument("--db", required=True)
    p.add_argument("jsonl"); p.add_argument("--owner", default="")
    p = sub.add_parser("query"); p.add_argument("--db", required=True)
    p.add_argument("--type-key", default=None); p.add_argument("--module", default=None)
    p.add_argument("--limit", type=int, default=100); p.add_argument("--after-id", type=int, default=0)
    a = ap.parse_args(argv)
    conn = connect(a.db); init_db(conn)
    if a.cmd == "init":
        print(json.dumps({"ok": True, "schema_version": SCHEMA_VERSION}))
    elif a.cmd == "ingest":
        with open(a.jsonl) as fh:
            print(json.dumps(ingest_records(conn, read_jsonl(fh), owner=a.owner)))
    elif a.cmd == "query":
        print(json.dumps(query_declarations(
            conn, type_key_=a.type_key, module=a.module,
            limit=a.limit, after_id=a.after_id)))
    conn.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
