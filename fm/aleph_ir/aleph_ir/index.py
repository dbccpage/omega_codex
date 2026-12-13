"""Persistent SQLite index: module_build, declaration, expr_node,
law_candidate, checked_edge, counterexample, inventory.

Invariants: WAL + transactions (crash = rollback, no partial evidence);
versioned evidence (evidence_version, superseded_by); dedup by unique keys;
multiple owners per class preserved (no unique constraint on class keys);
bounded queries only (LIMIT + keyset pagination on id).
"""
from __future__ import annotations
import argparse, hashlib, json, sqlite3, sys
from .ir import DeclRecord, Interner, exact_key, type_key, skeleton_key, head_constant, read_jsonl

SCHEMA = """
CREATE TABLE IF NOT EXISTS inventory(
  id INTEGER PRIMARY KEY, path TEXT, sha256 TEXT, git_blob TEXT,
  repo_revision TEXT, package TEXT, module TEXT,
  pinned_toolchain TEXT, checked_toolchain TEXT,
  classification TEXT, record_json TEXT,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(path, sha256, evidence_version));
CREATE TABLE IF NOT EXISTS module_build(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, package TEXT,
  source_sha256 TEXT, import_closure_digest TEXT,
  pinned_toolchain TEXT, checked_toolchain TEXT,
  compile_status TEXT, extraction_status TEXT,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(module, source_sha256, checked_toolchain, evidence_version));
CREATE TABLE IF NOT EXISTS expr_node(
  id INTEGER PRIMARY KEY, node_key TEXT NOT NULL UNIQUE,
  tag TEXT, scalars_json TEXT, child_ids_json TEXT);
CREATE TABLE IF NOT EXISTS declaration(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, name TEXT NOT NULL,
  kind TEXT, owner TEXT NOT NULL DEFAULT '',
  universe_count INTEGER, level_params_json TEXT,
  exact_key TEXT, type_key TEXT, skeleton_key TEXT, head_constant TEXT,
  type_root INTEGER REFERENCES expr_node(id),
  body_root INTEGER REFERENCES expr_node(id),
  record_json TEXT, module_build_id INTEGER REFERENCES module_build(id),
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(module, name, owner, exact_key, evidence_version));
CREATE INDEX IF NOT EXISTS decl_type_key ON declaration(type_key, id);
CREATE INDEX IF NOT EXISTS decl_skel ON declaration(skeleton_key, id);
CREATE INDEX IF NOT EXISTS decl_module ON declaration(module, id);
CREATE TABLE IF NOT EXISTS law_candidate(
  id INTEGER PRIMARY KEY, decl_id INTEGER REFERENCES declaration(id),
  law_kind TEXT, detail_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(decl_id, law_kind, owner, evidence_version));
CREATE TABLE IF NOT EXISTS checked_edge(
  id INTEGER PRIMARY KEY, src_decl INTEGER, dst_decl INTEGER,
  relation TEXT, theorem_name TEXT, environment TEXT,
  axiom_audit_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(src_decl, dst_decl, relation, owner, evidence_version));
CREATE TABLE IF NOT EXISTS counterexample(
  id INTEGER PRIMARY KEY, src_decl INTEGER, dst_decl INTEGER,
  witness_json TEXT, scope TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(src_decl, dst_decl, owner, evidence_version));
"""

def connect(path: str) -> sqlite3.Connection:
    conn = sqlite3.connect(path)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA foreign_keys=ON")
    return conn

def init_db(conn) -> None:
    conn.executescript(SCHEMA)
    conn.commit()

def _intern_into(conn, interner: Interner, tree) -> int:
    if tree is None:
        return None
    root_local = interner.intern(tree)
    # Persist all nodes not yet stored; local id -> row id via node_key.
    row_of = {}
    for nid, (tag, scalars, children, _pos) in enumerate(interner.nodes):
        key = interner.node_key(nid)
        conn.execute(
            "INSERT OR IGNORE INTO expr_node(node_key,tag,scalars_json,child_ids_json)"
            " VALUES(?,?,?,?)",
            (key, tag, json.dumps(scalars), json.dumps(list(children))))
        row_of[nid] = conn.execute(
            "SELECT id FROM expr_node WHERE node_key=?", (key,)).fetchone()[0]
    # Rewrite child ids to row ids (idempotent; children interned first so
    # their row ids are already known when parents were created locally,
    # but a fresh Interner per record keeps this simple and correct).
    for nid, (tag, scalars, children, _pos) in enumerate(interner.nodes):
        conn.execute("UPDATE expr_node SET child_ids_json=? WHERE id=?",
                     (json.dumps([row_of[c] for c in children]), row_of[nid]))
    return row_of[root_local]

def upsert_module_build(conn, module, source_sha256="", package="",
                        import_closure_digest="", pinned_toolchain="",
                        checked_toolchain="", compile_status="not_attempted",
                        extraction_status="not_attempted", evidence_version=1) -> int:
    conn.execute(
        "INSERT OR IGNORE INTO module_build(module,package,source_sha256,"
        "import_closure_digest,pinned_toolchain,checked_toolchain,compile_status,"
        "extraction_status,evidence_version) VALUES(?,?,?,?,?,?,?,?,?)",
        (module, package, source_sha256, import_closure_digest, pinned_toolchain,
         checked_toolchain, compile_status, extraction_status, evidence_version))
    return conn.execute(
        "SELECT id FROM module_build WHERE module=? AND source_sha256=? "
        "AND checked_toolchain=? AND evidence_version=?",
        (module, source_sha256, checked_toolchain, evidence_version)).fetchone()[0]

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
                "universe_count,level_params_json,exact_key,type_key,skeleton_key,"
                "head_constant,type_root,body_root,record_json,module_build_id,"
                "evidence_version) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (r.module, r.name, r.kind, owner, r.universe_count,
                 json.dumps(r.level_params), exact_key(r), type_key(r),
                 skeleton_key(r), head_constant(r.type_tree), type_root, body_root,
                 json.dumps(r.to_json()), module_build_id, evidence_version))
            if cur.rowcount:
                stats["inserted"] += 1
            else:
                stats["deduped"] += 1
    return stats

def invalidate_module(conn, module: str, new_evidence_version=None) -> int:
    """Mark a module's declarations stale (changed digest / rebuild).
    Rows are retained as versioned evidence, never deleted."""
    with conn:
        cur = conn.execute(
            "UPDATE declaration SET stale=1 WHERE module=? AND stale=0", (module,))
        conn.execute(
            "UPDATE module_build SET superseded_by=? WHERE module=? AND superseded_by IS NULL",
            (new_evidence_version, module))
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
    sql = ("SELECT id,module,name,kind,owner,exact_key,type_key,skeleton_key,"
           "head_constant,evidence_version,stale FROM declaration WHERE "
           + " AND ".join(where) + " ORDER BY id LIMIT ?")
    cols = ["id","module","name","kind","owner","exact_key","type_key",
            "skeleton_key","head_constant","evidence_version","stale"]
    return [dict(zip(cols, row)) for row in conn.execute(sql, (*args, limit))]

def add_law_candidate(conn, decl_id, law_kind, detail=None, owner="", evidence_version=1):
    with conn:
        conn.execute("INSERT OR IGNORE INTO law_candidate(decl_id,law_kind,detail_json,"
                     "owner,evidence_version) VALUES(?,?,?,?,?)",
                     (decl_id, law_kind, json.dumps(detail or {}), owner, evidence_version))

def add_checked_edge(conn, src, dst, relation, theorem_name="", environment="",
                     axiom_audit=None, owner="", evidence_version=1):
    with conn:
        conn.execute("INSERT OR IGNORE INTO checked_edge(src_decl,dst_decl,relation,"
                     "theorem_name,environment,axiom_audit_json,owner,evidence_version)"
                     " VALUES(?,?,?,?,?,?,?,?)",
                     (src, dst, relation, theorem_name, environment,
                      json.dumps(axiom_audit or []), owner, evidence_version))

def add_counterexample(conn, src, dst, witness=None, scope="", owner="", evidence_version=1):
    with conn:
        conn.execute("INSERT OR IGNORE INTO counterexample(src_decl,dst_decl,witness_json,"
                     "scope,owner,evidence_version) VALUES(?,?,?,?,?,?)",
                     (src, dst, json.dumps(witness or {}), scope, owner, evidence_version))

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
        print(json.dumps({"ok": True}))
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
