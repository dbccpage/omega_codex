"""Bind claim passages, declarations and scope directories to named Git/source editions."""
import hashlib
import json
import re
from pathlib import Path

from corpus import ROOT, OUT, digest, write
from editions import edition_path, recorded_lggr_packages, BASE, NAMED, INPUTS, git

def rel(p):return p.relative_to(ROOT).as_posix()
def load(p):return json.loads(p.read_text("utf-8-sig"))
def source_read(path):
    # Paths in the investigation are repository relative. External deposit members are inventoried in their source receipt.
    p=ROOT/edition_path(path)
    if not p.is_file():raise FileNotFoundError(path)
    return p.read_text("utf-8-sig").splitlines()

def declaration(d):
    p=ROOT/edition_path(d["path"]);lines=source_read(d["path"]);name=d["name"];suffix=name.split(".")[-1]
    pattern=r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|axiom|example)\s+(?:[\w'.]+\.)?"+re.escape(suffix)+r"(?=[\s:{(\[]|$)"
    hits=[i for i,s in enumerate(lines,1) if re.search(pattern,s)]
    if not hits:raise ValueError(("declaration absent",d))
    if d.get("line") in hits:i=d["line"]
    elif len(hits)==1:i=hits[0]
    else: raise ValueError(("ambiguous declaration",d,hits))
    j=i
    stop=r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem |lemma |def |abbrev |structure |class |inductive |namespace |end\b|#print|/[-!])"
    while j<len(lines) and not re.match(stop,lines[j]):j+=1
    fragment="\n".join(lines[i-1:j]).rstrip()
    lexical=re.sub(r"--[^\n]*|/\-.*?\-/","",fragment,flags=re.S)
    namespaces=[s.split()[1] for s in lines[:i] if s.startswith("namespace ") and len(s.split())>1]
    row=dict(name=name,path=d["path"],line=i,last_line=j,source_sha256=digest(p),
        declaration_sha256_lf=hashlib.sha256(fragment.encode()).hexdigest(),
        imports=[l.lstrip()[7:].split("--")[0].strip() for l in lines if l.lstrip().startswith("import ")],
        direct_placeholders=re.findall(r"\b(?:sorry|admit|sorryAx)\b",lexical),
        direct_choice="Classical.choice" in lexical or "Classical.choose" in lexical,
        type_excerpt=fragment.split(":= by",1)[0][:1500],namespace_evidence=namespaces)
    return row

def make(g):
    scopes=[("canonical DAG","dag"),("derivation manuscripts and receipts","dag/derivations"),("pinned formal root","lean4"),
            ("Rust kernels","code/rust/src"),("cognitive-warfare Rust crate","code/cognitive_warfare/src"),
            ("institutional experiment and edition history","experiments/institutional_dark_age"),
            ("cognitive warfare, communication, RSI and Bell archives","atlas/archive/100_cognitive_warfare")]
    scopes.extend(("explicitly supplied LGGR paper", path) for path in recorded_lggr_packages())
    dirs=[]
    for purpose,p in scopes:
        tree=git("rev-parse",BASE+":"+p).decode().strip()
        filepaths=git("ls-tree","-r","--name-only","-z",BASE,"--",p).split(b"\0")
        dirs.append(dict(path=p,purpose=purpose,git_tree=tree,tracked_file_count=sum(bool(x) for x in filepaths),coverage="Directory inventory. Individual claim records specify which contents were semantically audited."))
    decls={};paths=set()
    for c in g["claims"]:
        for loc in c["source_locations"]:paths.add(loc["path"])
        for d in c["lean_declarations"]:
            k=d["path"]+"#"+d["name"]
            if k not in decls:decls[k]=declaration(d)
            paths.add(d["path"])
    for r in g["receipts"]:paths.update(r["files"])
    lggr=(OUT/"audit/lggr");apps=load(OUT/"audit/applications/inventory.json")
    for entry in apps:paths.add(entry["main"]);paths.update(entry["ledger"])
    # Implementation probes and proof/term definitions central to the actual routes.
    for p in ["AGENTS.md","CONTRIBUTING.md","lean-toolchain","lakefile.toml","dag/derivation_dag.json","code/rust/Cargo.toml","code/cognitive_warfare/Cargo.toml",
              "code/cognitive_warfare/src/institution.rs","code/cognitive_warfare/src/institutional_correction.rs","code/cognitive_warfare/src/situated_inquiry.rs",
              "code/cognitive_warfare/src/report_fibers.rs","code/cognitive_warfare/src/minimum_rsi.rs","code/rust/src/lib.rs",
              "fm/lean/RetentionAndRefusal.lean","fm/lean/Math/WitnessedDifference/SequentialRetention.lean"]:paths.add(p)
    for p in list(lggr.glob("*.json"))+list((OUT/"audit/formal").glob("*.md"))+list((OUT/"audit/encounters").glob("*.md")):
        paths.add(rel(p))
    for p in (OUT/"receipts").glob("formal*.json"):paths.add(rel(p))
    for x in g["nodes"]:
        if x.get("source",{}).get("path"):paths.add(x["source"]["path"])
    hashes=[dict(path=k,sha256=digest(ROOT/edition_path(k)),bytes=(ROOT/edition_path(k)).stat().st_size) for k in sorted(paths)]
    return dict(working_revision=BASE,named_source_revision=NAMED,initial_worktree=load(OUT/"receipts/editions.json")["state_before_work"],
                task_documents=INPUTS,working_toolchain=(ROOT/"lean-toolchain").read_text().strip(),dag_format="JSON schema_version 1.0.0, nodes, edges (from,to,kind), terms_catalog and buckets",
                corpus_directories=dirs,cognitive_warfare_companions=apps,lggr_edition_index="audit/lggr/sources.json",lggr_ledger_index="audit/lggr/source_rows.json",
                selected_declarations=list(decls.values()),file_hashes=hashes,
                selection="All eight named LGGR packages, with every historical source row indexed. Fifteen cognitive-warfare manuscripts (000–014), the institutional-darkening paper and its ledger, and relevant primitive, reasoning, Bell, side-record and institutional owners. Physical extensions, legacy build trees and other unrelated archive series lie outside the stated question.",
                technology="Local source inspections and newly executed checks are distinguished in the claim and receipt records. Git tree IDs cover the inventory; a directory hash is not a proof.",
                external_background=[dict(title="Functional Compression Through Graph Coloring",url="https://devavrat.mit.edu/wp-content/uploads/2017/10/Functional-compression-through-graph-coloring.pdf",role="Primary-source precedent for the characteristic graph; no rate result imported."),dict(title="The Extended Mind",url="https://www.jstor.org/stable/3328150",role="Primary philosophical orientation for the notebook comparison; no behavioral evidence imported.")])
if __name__=="__main__":write(OUT/"source_manifest.json",make(load(OUT/"knowledge_graph.json")))
