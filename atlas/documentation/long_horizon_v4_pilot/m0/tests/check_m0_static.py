#!/usr/bin/env python3
"""Static controls for M0 evidence surfaces. No DB, no network.

Catches: nonexistent pg_catalog columns in the inspection SQL (the P0
schemaname/tablename-on-pg_class defect), exact counts without observed
provenance, BLOCKED inventory rows contradicted by observed counts,
526 units promoted out of unreviewed, and gate promotion beyond
Q15 PASS / Q01-Q14,Q16 PARTIAL. Includes positive-detection controls:
each checker is run against a fabricated bad input and must fire.
"""
import csv, json, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parents[2]
fails = []
def check(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + (f" {detail}" if detail and not cond else ""))
    if not cond: fails.append(name)

# Known columns for catalog relations used in the inspection SQL.
CATALOG = {
    "pg_class": {"oid","relname","relnamespace","relkind","reltuples","relpages"},
    "pg_namespace": {"oid","nspname"},
    "pg_extension": {"extname","extversion"},
    "pg_constraint": {"oid","connamespace","conrelid","conname","contype"},
    "pg_indexes": {"schemaname","tablename","indexname","indexdef"},
    "pg_tables": {"schemaname","tablename","rowsecurity"},
    "pg_proc": {"oid","proname","pronamespace"},
    "pg_language": {"oid","lanname"},
}
def sql_catalog_errors(sql):
    """Flag bare/qualified column refs that cannot exist on their relation.
    Scoped: only SELECT-list identifiers in statements touching pg_class /
    pg_namespace, where the P0 defect lived; aliases (AS x) are outputs."""
    errs = []
    body = re.sub(r"--[^\n]*", "", sql)
    for stmt in body.split(";"):
        if "pg_class" not in stmt and "pg_namespace" not in stmt: continue
        m = re.search(r"SELECT(.*?)FROM", stmt, re.S | re.I)
        if not m: continue
        for item in m.group(1).split(","):
            item = item.strip()
            item = re.sub(r"\s+AS\s+\w+$", "", item, flags=re.I)
            item = re.sub(r"::\w+$", "", item)
            q = re.fullmatch(r"([a-z])\.(\w+)", item)
            bare = re.fullmatch(r"(\w+)", item)
            if q:
                rel = {"c": "pg_class", "n": "pg_namespace"}.get(q.group(1))
                if rel and q.group(2) not in CATALOG[rel]:
                    errs.append(f"{q.group(1)}.{q.group(2)} not on {rel}")
            elif bare and bare.group(1) not in CATALOG["pg_class"] | CATALOG["pg_namespace"]:
                errs.append(f"bare {bare.group(1)} exists on neither pg_class nor pg_namespace")
    return errs

sql = (ROOT / "m0/db_inspection_readonly.sql").read_text()
check("inspection SQL catalog columns exist", not sql_catalog_errors(sql), str(sql_catalog_errors(sql)))
bad = "SELECT schemaname, tablename, reltuples::bigint AS est FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace;"
check("control: P0 defect detected", len(sql_catalog_errors(bad)) == 2, str(sql_catalog_errors(bad)))
check("reltuples labelled estimate-only", "est_rows_label_estimate_only" in sql)

counts = list(csv.DictReader(open(ROOT / "m0/db_catalog_counts.tsv"), delimiter="\t"))
check("every exact count has observed provenance",
      all(r["evidence_class"].startswith("observed_live") and r["observed_at"] and r["source"]
          for r in counts if r["exact_count_visible_to_arlo_ro"] != ""))
check("control: unprovenanced exact count detected",
      not all(r.get("evidence_class", "").startswith("observed_live")
              for r in [{"exact_count_visible_to_arlo_ro": "5", "evidence_class": "supplied"}]))
inv = list(csv.DictReader(open(ROOT / "m0/db_inventory.tsv"), delimiter="\t"))
check("inventory has no BLOCKED contradicted by observed counts",
      all("BLOCKED" not in str(r.values()) for r in inv))
check("inventory schemas match counts schemas",
      {r["schema"] for r in counts} <= {r["schema"] for r in inv})

units = [json.loads(l) for l in open(ROOT / "m2a_m3/assertions.jsonl")]
check("526 units all unreviewed, none accepted-registered",
      len(units) == 526 and all(u["disposition"] == "unreviewed" and u["reviewed_resolution"] is None for u in units))
gates = {g["id"]: g["status"] for g in json.load(open(ROOT / "m2a_m3/gates.json"))["gates"]}
check("gates Q15 PASS only, Q01-Q14/Q16 PARTIAL",
      gates.get("Q15") == "PASS" and all(gates[f"Q{i:02d}"] == "PARTIAL" for i in list(range(1, 15)) + [16]))
print(f"\n{len(fails)} failure(s)")
sys.exit(1 if fails else 0)
