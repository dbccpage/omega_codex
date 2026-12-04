"""Locate the exact historical per-declaration axiom archive for selected companion results."""
import json
import re
from corpus import OUT,ROOT,write,digest
from editions import edition_path
from provenance import declaration

def main():
    claims=json.loads((OUT/"audit/applications/claims.json").read_text("utf-8"))
    rows={}
    for c in claims:
        for d in c["lean_declarations"]:
            key=d["path"]+"#"+d["name"]
            if key in rows:continue
            source=ROOT/edition_path(d["path"])
            name=d["name"]
            row=declaration(d); row["historical_reports"]=[]
            if "atlas/" in d["path"]:
                package=ROOT/edition_path("/".join(d["path"].split("/")[:4]))
                for p in sorted([*package.glob("lean4/axiom_report.txt"),*package.glob("receipts/*axioms.txt")]):
                    for i,line in enumerate(p.read_text("utf-8-sig",errors="replace").splitlines(),1):
                        if not re.search(r"(?<![\w.'])'?"+re.escape(name)+r"'?(?![\w.])",line):continue
                        if "axiom" not in line:continue
                        row["historical_reports"].append(dict(path=p.relative_to(ROOT).as_posix(),line=i,sha256=digest(p),text=line))
            else:
                candidates=list((ROOT/"dag/derivations/cw_migration").glob("*verification.json"))
                candidates+=list((ROOT/"dag/derivations/09_information").rglob("*side_record*json"))
                candidates+=list((ROOT/"dag/derivations/cw_migration/evidence/lean_receipts").glob("*observer*json"))
                for p in candidates:
                    j=json.loads(p.read_text("utf-8-sig"))
                    if not isinstance(j,dict) or j.get("source")!=d["path"]:continue
                    match=j.get("dependencies",{})
                    if isinstance(match,dict):
                        entry=next((k for k in (name,name.split('.')[-1]) if k in match),None)
                        if entry is not None:row["historical_reports"].append(dict(path=p.relative_to(ROOT).as_posix(),sha256=digest(p),axioms=match[entry],registered_source_sha256=j.get("source_sha256"),source_hash_matches=j.get("source_sha256")==digest(source)))
                audited=json.loads((OUT/'receipts/formal_canonical.json').read_text('utf-8'))
                if name in audited['declarations']:
                    row['formal_receipt']='receipts/formal_canonical.json';row['transitive_axioms']=audited['declarations'][name]['axioms']
            # Canonical CENSUS data is indexed separately when available.
            rows[key]=row
    write(OUT/"receipts/application_sources.json",dict(scope="Source, type, literal proof spans, imports and available exact historical axiom entries for the selected companion manuscripts. A missing entry remains unknown here. Historical edition records do not constitute fresh compilation.",
          records=list(rows.values())))
if __name__=="__main__": main()
