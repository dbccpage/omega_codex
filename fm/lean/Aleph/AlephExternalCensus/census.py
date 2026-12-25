#!/usr/bin/env python3
"""AlephExternal census: mechanical import/line/decl counts + classification.
Usage: census.py <tree_root> <aleph_top_index.json> <out.json>
tree_root contains fm/lean/Aleph/AlephExternal/** fetched at a pinned SHA.
Classification (transitive within fetched AlephExternal closure only):
  zero_mathlib_closure / tactic_only / finite_algebra / continuum / unresolved
Aleph-proper imports are recorded as external_aleph (not fetched here);
Mathlib reachability through them is NOT established by this census.
"""
import os, re, json, sys, collections
ROOT, TOPIDX, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
EXT = os.path.join(ROOT, "fm/lean/Aleph/AlephExternal")
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_«».\-]+)\s*$', re.M)
DECL = re.compile(r'^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+|local\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom)\s+([^\s({:\[]+)', re.M)
CONT = ("Mathlib.Analysis","Mathlib.Topology","Mathlib.MeasureTheory","Mathlib.Geometry",
        "Mathlib.NumberTheory.Real","Real","Complex")
def module_of(rel):  # path under fm/lean -> dotted module guess
    return rel[:-5].replace("/",".") if rel.endswith(".lean") else rel
files=[]
for dp,_,fns in os.walk(EXT):
    for fn in sorted(fns):
        p=os.path.join(dp,fn); rel=os.path.relpath(p,ROOT)
        txt=open(p,encoding="utf-8",errors="replace").read()
        files.append({"path":rel,"lines":txt.count("\n")+(0 if txt.endswith("\n") or not txt else 1),
          "bytes":len(txt.encode()),"imports":IMP.findall(txt),
          "decls":[[k,n] for k,n in DECL.findall(txt)],
          "sorry":len(re.findall(r'\bsorry\b',txt)),"admit":len(re.findall(r'\badmit\b',txt)),
          "axiom_decl":len(re.findall(r'^\s*axiom\s',txt,re.M))})
lean=[f for f in files if f["path"].endswith(".lean")]
# internal module map: Aleph.AlephExternal.<...> from path under fm/lean
mod2path={}
for f in lean:
    rel=f["path"][len("fm/lean/Aleph/"):]  # AlephExternal/... module root
    mod2path[module_of(rel)]=f["path"]
    mod2path.setdefault(os.path.basename(rel)[:-5],f["path"])
top=json.load(open(TOPIDX))
aleph_names={x["name"][:-5] for x in top if x["type"]=="file" and x["name"].endswith(".lean")}
def direct_class(f):
    imps=[i.replace("«","").replace("»","") for i in f["imports"]]
    f["imports"]=imps
    math=[i for i in imps if i=="Mathlib" or i.startswith("Mathlib.")]
    internal=[i for i in imps if i in mod2path]
    aleph=[i for i in imps if (i.startswith("Aleph.") or i=="Aleph") and i not in mod2path]
    core=[i for i in imps if i.split(".")[0] in ("Init","Lean","Std","Batteries","Qq","Aesop","ProofWidgets","Cli","ImportGraph","Lake")]
    other=[i for i in imps if i not in math+internal+aleph+core]
    return math,internal,aleph,core,other
info={}
for f in lean:
    math,internal,aleph,core,other=direct_class(f)
    info[f["path"]]={**f,"mathlib_direct":math,"internal":[mod2path[i] for i in internal],
      "aleph_proper":aleph,"core":core,"other":other}
# transitive mathlib within fetched closure (fixpoint)
reach={p:set(v["mathlib_direct"]) for p,v in info.items()}
changed=True
while changed:
    changed=False
    for p,v in info.items():
        s=set(v["mathlib_direct"])
        for q in v["internal"]: s|=reach[q]
        if s!=reach[p]: reach[p]=s; changed=True
other_reach={p:set(v["other"]) for p,v in info.items()}
aleph_reach={p:set(v["aleph_proper"]) for p,v in info.items()}
changed=True
while changed:
    changed=False
    for p,v in info.items():
        o=set(v["other"]); a=set(v["aleph_proper"])
        for q in v["internal"]: o|=other_reach[q]; a|=aleph_reach[q]
        if o!=other_reach[p] or a!=aleph_reach[p]: other_reach[p]=o; aleph_reach[p]=a; changed=True
def classify(p):
    v=info[p]; m=reach[p]
    if other_reach[p]: return "unresolved"
    if not m: return "zero_mathlib_closure"
    if all(x=="Mathlib.Tactic" or x.startswith("Mathlib.Tactic.") for x in m): return "tactic_only"
    if any(x.startswith(CONT) or ".Real" in x or "Complex" in x for x in m): return "continuum"
    return "finite_algebra"
for p,v in info.items():
    v["mathlib_reachable"]=sorted(reach[p]); v["other_reachable"]=sorted(other_reach[p]); v["aleph_reachable"]=sorted(aleph_reach[p]); v["class"]=classify(p)
    v["decl_count"]=len(v["decls"]); v["theorem_count"]=sum(1 for k,_ in v["decls"] if k in ("theorem","lemma"))
summary={"files_total":len(files),"lean_files":len(lean),"md_files":len(files)-len(lean),
 "lean_lines":sum(f["lines"] for f in lean),"lean_bytes":sum(f["bytes"] for f in lean),
 "decls":sum(v["decl_count"] for v in info.values()),
 "theorems_lemmas":sum(v["theorem_count"] for v in info.values()),
 "sorry_tokens":sum(f["sorry"] for f in lean),"admit_tokens":sum(f["admit"] for f in lean),
 "axiom_decls":sum(f["axiom_decl"] for f in lean),
 "by_class":dict(collections.Counter(v["class"] for v in info.values())),
 "by_class_lines":{c:sum(v["lines"] for v in info.values() if v["class"]==c) for c in set(v["class"] for v in info.values())},
 "no_imports":sum(1 for v in info.values() if not v["imports"]),
 "aleph_proper_importing":sum(1 for v in info.values() if v["aleph_proper"]),
 "other_imports":dict(collections.Counter(i for v in info.values() for i in v["other"])),
 "mathlib_direct_modules":dict(collections.Counter(i for v in info.values() for i in v["mathlib_direct"]).most_common(40))}
json.dump({"summary":summary,"files":[info[p] for p in sorted(info)]},open(OUT,"w"),indent=1)
print(json.dumps(summary,indent=1))
