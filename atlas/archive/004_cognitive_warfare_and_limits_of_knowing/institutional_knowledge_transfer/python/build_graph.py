"""Assemble the audited graph. Do not infer a proof dependency from a citation."""
import csv
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

from corpus import ROOT, OUT, digest, write
from editions import edition_path, BASE, NAMED, git, git_file, INPUTS

AREAS = ("protocol/claims", "protocol/theses", "applications/claims", "formal/claims", "lggr/claims", "encounters/claims")
DERIVATION = {"uses-definition","assumes","proved-from","specializes"}
STATUS = {"PROVED","CHECKED","ASSUMED","CONJECTURE","REFUTED","UNRESOLVED","INACCESSIBLE","REPORTED"}
KINDS = {"primitive","definition","assumption","theorem","finite check","empirical claim","interpretation","obligation"}
EDGES = DERIVATION | {"checked-by","interpreted-as","cited-by","contradicts","proposed-bridge"}
BANDS = ["Institutional coordination","Receiver competence","Transmission and fidelity","Records and readouts","Primitive distinctions and supplied objects"]

def read(p): return json.loads(p.read_text("utf-8-sig"))
def ident(prefix,value): return "IK-"+prefix+"-"+hashlib.sha256(value.encode()).hexdigest()[:14].upper()
def nid(claim): return claim.replace("-CLM-","-NODE-")
def relpath(p): return p.relative_to(ROOT).as_posix()
def title(s,n=80):
    s=re.sub(r"`|\*","",s).strip().rstrip(".")
    if len(s)<=n: return s
    return s[:n+1].rsplit(" ",1)[0]+"…"

# These obligations each name a falsifiable completion criterion.
GAPS=[
("ALIGN","Grounding a common reference","undefined terms",["0001","0201","0408","0409","0011"],"A shared codebook is chosen. Matching glyphs do not establish that two parties already align their occurrences.","Supply a calibration interaction and an anchor available on both sheets. Verify every mapped referent on held-out recodings.","Reverse one label while preserving every transmitted word; the protocol must detect or repair it."),
("FOUND","From witnessed relation to communicating roles","missing construction",["0203","0001","0201","0013"],"A carrier, two distinguished endpoints and an irreflexive relation supply a witnessed difference. They do not select participants, timing, questions, a readout or a channel.","Construct those maps on explicit terms and verify their interfaces, or supply a separation result for the proposed passage.","Compare two models with the same witnessed relation and respectively constant and separating ports."),
("HUMAN","Transfer to human reflective activity","missing evidence",["0012","0405","0406","0411","0416"],"The receiver in the finite teaching test follows a specified update rule. Human comprehension, language dependence and lived activity have separate evidential requirements.","Predeclare a task and scoring rule, compare matched learners, remove the source, vary an external support, and test novel applications plus onward teaching.","Blind-score counterbalanced recodings and retain abstentions. A copying-only condition controls for memorization."),
("LIVE","From an oracle protocol to institutional correction","scope mismatch",["0014","0412","0413","0415","0416"],"A legal simulation or a jointly available tuple gives no operational record that an actual institution could retrieve, align, verify and act on it.","Name the receiving office and mandate; observe delivery, independently replay a warrant, and demonstrate a permitted revision on held-out cases.","Remove read access, decoder alignment and write authority separately and record each terminal action."),
("BENCH","From higher benchmark scores to external warrant","scope mismatch",["0214","0215","0216","0223","0413"],"Passing the displayed benchmark or generating proposals faster leaves the separating power of the external task open.","For all admissible reports prove benchmark pair coverage and anchor warrant, or for an empirical target run a predeclared comparison with held-out measurements.","Two same-score cases with opposing external labels test whether the qualification survives the headline."),
("FUTURE","Exhaustion of future questions","undefined terms",["0204","0207","0209","0006","0417"],"A declared finite family can be complete for its scope. Exhaustion of unformulated future questions requires a separate domain.","Specify a larger admissible family and prove closure under its transformations, or exhibit a new question splitting an old fibre.","Add one independent coordinate to a previously complete finite table."),
("BELL","From a communication collision to a Bell claim","scope mismatch",["0217","0218","0226","0404"],"A split report fibre alone supplies no measurement cover, compatible marginals or positive-extension problem.","Give the actual cover and positive normalized behavior, then prove extension or an obstruction on those terms.","A constant report and a hidden classical bit are a collision on a single globally assignable table."),
("SPEED","From fast proposals to affordable verification","missing evidence",["0216","0413","0401"],"The charged communication resources and verifier can stay fixed despite more proposal attempts.","At matched oracle/receiver resources demonstrate an increase in correctly checked novel answers, or prove a bound for the changed resource.","Duplicate each proposal while fixing every accessible transcript and checking slot."),
]

SHORT={
"0001":"Least supplementary message","0002":"Three symbols force two bits","0003":"Recovering within a tolerance","0004":"Two cases, one silent port","0005":"What an interface can attribute","0006":"Incomparable report partitions",
"0010":"Every competent actor must receive a message","0011":"Copying suffices for novel application","0012":"Activity beyond the performance test","0013":"Evidence for attribution","0014":"Two participants, one joint action",
"0201":"From coloring to an actual decoder","0202":"Lookup on a listed carrier","0203":"Witnessed irreflexive difference","0204":"Exact report descent","0206":"Tight full-record side bound","0227":"Conflict coloring of retained records","0214":"When a benchmark warrants transfer",
"0305":"Four labels teach an affine rule onward","0312":"What every member can answer","0501":"Optimal scores for ten members","0502":"Charging each participant separately","0503":"What one teacher can deliver","0504":"Which lessons transfer onward","0505":"What paid feedback saves",
"0405":"Experience and accessible reports","0416":"The proposed council advantage","0126":"An arbitrary pair gives the full fibre width","0132":"A global collision alone forces a negative defect"}

def band(c):
    n=int(c["claim_id"][-4:])
    if 501<=n<=503:return 0
    if n==504:return 1
    if n==505:return 2
    if n==203: return 4
    if n in (14,210,211,214,215,217,218,223,225,412,413,415,416):return 0
    if n in (10,11,12,13,216,405,406,409,411):return 1
    if 300<=n<400:
        words=(c.get("paper","")+" "+c.get("formal_statement","")).lower()
        if any(w in words for w in ("member","council","institution","authority","topolog","newcomer")):return 0
        if any(w in words for w in ("teaching","learner","reflect","competence")):return 1
        return 2
    if 100<=n<200:return 3 if n<123 else 2
    return 2 if n in (1,2,3,4,201,206,207,221,403,410) else 3

def scc(ids, edges):
    # Kosaraju on the full raw graph. Iterative DFS keeps large components safe.
    adj={i:[] for i in ids};back={i:[] for i in ids}
    for a,b in edges: adj[a].append(b);back[b].append(a)
    seen=set();order=[]
    for start in sorted(adj):
        if start in seen:continue
        seen.add(start); stack=[(start,iter(adj[start]))]
        while stack:
            v,remaining=stack[-1]
            nxt=next(remaining,None)
            if nxt is None:order.append(v);stack.pop()
            elif nxt not in seen:seen.add(nxt);stack.append((nxt,iter(adj[nxt])))
    seen.clear();blocks=[]
    for start in reversed(order):
        if start in seen:continue
        seen.add(start);stack=[start];block=[]
        while stack:
            v=stack.pop();block.append(v)
            for nxt in back[v]:
                if nxt not in seen:seen.add(nxt);stack.append(nxt)
        blocks.append(sorted(block))
    return blocks

def make():
    sources={}; claims=[]
    for area in (*AREAS, 'adversary/claims'):
        file=OUT/"audit"/(area+".json")
        if area=='adversary/claims' and not file.is_file():continue
        for c in read(file):
            c=dict(c); c["audit_record"]=relpath(file); c["new_graph_node_id"]=nid(c["claim_id"])
            c.setdefault("dependency_edge_ids",[]);c.setdefault("gap_ids",[]);c.setdefault("counterexample_ids",[])
            c.setdefault("receipt_ids",[]);c.setdefault("participant_counts",[])
            c.setdefault("proof_method",c["evidence_kind"]);c.setdefault("gap_notes",[])
            c["mapping_note"]=c.get("mapping_note") or c.get("mapping_rationale") or ("See the identified edition and source entry. An empty ID list means no exact registration was established for this proposition.")
            c["unmapped_claim_id"]=None if not c["existing_claim_ids"] else False
            c["unmapped_dag_id"]=None if not c["existing_dag_ids"] else False
            claims.append(c)
    claims.sort(key=lambda c:c["claim_id"]); lookup={c["claim_id"]:c for c in claims}
    canonical=read(ROOT/"dag/derivation_dag.json");old={n["id"]:n for n in canonical["nodes"]}
    nodes={};edges={};terms={};obligations={};receipts={}
    def node(id,kind,label,band,status,**data):
        if id not in nodes:nodes[id]=dict(id=id,kind=kind,title=label,band=band,status=status,**data)
        return id
    def edge(a,b,kind,reason,supported=None):
        if a not in nodes or b not in nodes or kind not in EDGES:raise ValueError((a,b,kind))
        e=ident("EDGE",a+"|"+kind+"|"+b)
        edges.setdefault(e,dict(id=e,**{"from":a,"to":b},kind=kind,explanation=reason,
                                proof_path=(kind in DERIVATION if supported is None else supported)))
        return e
    def witness(key,files,summary):
        paths=[relpath(p) for p in files if p.is_file()]
        if not paths: raise ValueError("Missing evidence for "+key)
        receipts[key]=dict(id=key,files=paths,scope=summary)
        return node(key,"finite check",summary,4,"RECORD",files=paths)
    witness("IK-RCT-READ",[OUT/"audit/applications/claims.json",OUT/"audit/applications/inventory.json",OUT/"receipts/application_sources.json"],"Manuscript passages, proof spans and historical declaration receipts")
    witness("IK-RCT-WRITTEN",[OUT/"audit/protocol/Bound.md",OUT/"audit/protocol/Attribution.md"],"Written constructions and qualification of the five theses")
    witness("IK-RCT-BOUND",[OUT/"receipts/bound.json"],"Independent Rust search on 256 finite relations")
    witness("IK-RCT-GROUP",[OUT/"receipts/encounters.json"],"Deterministic encounter transcripts and matched networks")
    witness("IK-RCT-CONTACTS",[OUT/"receipts/collective.json"],"Two contacts on all four inputs")
    if (OUT/'receipts/adversary.json').is_file():witness('IK-RCT-ADVERSARY',[OUT/'receipts/adversary.json'],'Independent network caps, coding, teaching and witness checks')
    witness("IK-RCT-LGGR",[OUT/"audit/lggr/finite_receipt.json",OUT/"audit/lggr/source_rows.json"],"LGGR source index and finite checks")
    for i,files in enumerate(sorted((OUT/"receipts").glob("formal*.json")),1):
        data=read(files);key=data.get("receipt_id") or data.get("id") or f"IK-RCT-FORMAL-{i:02d}"
        description=data.get('scope') or data.get('state') or 'Formal verification and source custody'
        witness(key,[files],description if isinstance(description,str) else 'Source-bound historical theorem and edition comparison')
    # A receipt ID from the encounter/corpus worker can point to a specific section of a file.
    for c in claims:
        n=int(c["claim_id"][-4:]); b=band(c); id=c["new_graph_node_id"]
        if n<100:extra=["IK-RCT-WRITTEN"]+(["IK-RCT-BOUND"] if n in [1,2,3,4] else ["IK-RCT-GROUP"] if n in [10,11,12,13] else ["IK-RCT-CONTACTS"] if n==14 else [])
        elif n<200:extra=["IK-RCT-LGGR"]
        elif n<300:extra=[]
        elif n<400:extra=["IK-RCT-GROUP"]
        elif n<500:extra=["IK-RCT-READ"]
        else:extra=['IK-RCT-ADVERSARY']
        c["receipt_ids"]=list(dict.fromkeys(c["receipt_ids"]+extra))
        for key in c["receipt_ids"]:
            if key not in receipts:
                if 100<=n<200:p=OUT/"audit/lggr/finite_receipt.json"
                elif 300<=n<400:p=OUT/"receipts/encounters.json"
                elif 500<=n<600:p=OUT/'receipts/adversary.json'
                else:raise ValueError(("unrecognized receipt",key,c["claim_id"]))
                witness(key,[p],key+" in "+p.name)
        st=c["status"];kind=(("empirical claim" if (st=="CONJECTURE" or n in (413,416)) else "interpretation") if st in ("UNRESOLVED","CONJECTURE","INACCESSIBLE","ASSUMED","REPORTED") else "finite check" if st in ("CHECKED","REFUTED") else "theorem")
        if st=='ASSUMED':kind='assumption'
        node(id,kind,SHORT.get(c["claim_id"][-4:],title(c.get("short_title") or c.get("title") or c["formal_statement"])),b,st,claim_id=c["claim_id"])
    for c in claims:
        id=c["new_graph_node_id"];b=band(c);n=int(c["claim_id"][-4:]); c["term_ids"]=[]
        def link(a,kind,why,supported=None):
            e=edge(a,id,kind,why,supported);c["dependency_edge_ids"].append(e)
        for t in c["required_terms"]:
            label=t if isinstance(t,str) else t.get("text") or t.get("label") or str(t)
            t_id=ident("TERM",label); state="owed" if re.search(r'\bowed\b',label,re.I) else "chosen"
            terms.setdefault(t_id,dict(term_id=t_id,term=label,standing=state,holds_on=[]))["holds_on"].append(c["claim_id"])
            node(t_id,"assumption",label,4,"OWED" if state=="owed" else "CHOSEN")
            c["term_ids"].append(t_id);link(t_id,"assumes","The stated result is conditional on this supplied term.",state!="owed")
        for k in c["proof_dependencies"]:
            target=nid(k);link(target,"proved-from","The supplied proof uses this scoped result.")
        for m in c["lean_declarations"]:
            path=m["path"];name=m["name"];fid=ident("DECL",path+"#"+name)
            node(fid,"theorem",name,3,"DECLARATION",source=dict(path=path,line=m.get("line")),declaration=name)
            typ=c.get("declaration_relation","proved-from")
            if typ not in EDGES:typ="cited-by"
            if c["status"]!="PROVED":typ="cited-by"
            link(fid,typ,"Declaration in the named edition; see the audited proposition, proof method and scope.",typ=="proved-from")
        for x in c["existing_dag_ids"]+list(c.get("canonical_package_custody",[]) if isinstance(c.get("canonical_package_custody"),list) else ([c["canonical_package_custody"]] if c.get("canonical_package_custody") else [])):
            if x not in old:
                # Historical per-paper IDs live in a different graph and are never canonical Omega nodes.
                if x.startswith(("DER-","OWE-")):raise ValueError(("unknown canonical ID",x))
                continue
            ref=old[x];eid="IK-DAG-"+x;node(eid,"definition",ref["title"],3,"REGISTRY",existing_dag_id=x,source={"path":"dag/derivation_dag.json"})
            link(eid,"cited-by","Registry or package custody. The proof is identified separately.",False)
        for x in c["existing_claim_ids"]:
            package=c.get("paper",""); eid=ident("LEDGER",package+"|"+x)
            node(eid,"definition",x,3,"SOURCE ID",source=c["source_locations"][0],existing_claim_id=x)
            link(eid,"cited-by","Edition-specific ledger cross-reference; an identifier carries no proof.",False)
        for r in c["receipt_ids"]:link(r,"checked-by",receipts[r]["scope"],False)
        for loc in c["source_locations"]:
            p=loc["path"];sources[p]=None
    for code,name,typ,related,missing,discharge,wit in GAPS:
        ids=["IK-CLM-"+v for v in related if "IK-CLM-"+v in lookup]
        oid="IK-OBL-"+code
        node(oid,"obligation",name,0,"OPEN");obligations[oid]=dict(id=oid,category=typ,missing=missing,dependent_claim_ids=ids,completion_criterion=discharge,proposed_test=wit)
        for k in ids:
            c=lookup[k];c["gap_ids"].append(oid)
            c["dependency_edge_ids"].append(edge(oid,nid(k),"proposed-bridge","Boundary of an extension; the conditional local result keeps its stated standing.",False))
    for c in claims:
        if c["status"] in ("CONJECTURE","UNRESOLVED","INACCESSIBLE","REPORTED","REFUTED") and not c["gap_ids"]:
            oid="IK-OBL-"+c["claim_id"][-4:]; notes=c.get("gap_notes") or c["scope_limits"]
            miss=" ".join(v if isinstance(v,str) else str(v) for v in notes)
            typ={"REFUTED":"false claim","INACCESSIBLE":"inaccessible evidence","REPORTED":"missing evidence"}.get(c["status"],"scope mismatch")
            criterion=("Restrict the statement to exclude the exhibited counterexample and prove that amended version." if c["status"]=="REFUTED" else "Provide source-bound evidence for the exact proposition, including the terms named in this record.")
            ob=dict(id=oid,category=typ,missing=miss,dependent_claim_ids=[c["claim_id"]],completion_criterion=criterion,proposed_test=c["formal_statement"]+" Test the boundary named in the source and the cited investigation record.")
            obligations[oid]=ob;node(oid,"obligation",title(miss or c["formal_statement"]),band(c),"OPEN")
            c["gap_ids"].append(oid);c["dependency_edge_ids"].append(edge(oid,c["new_graph_node_id"],"proposed-bridge",criterion,False))
    # Explicit objects referred to in actual proof bodies. A witnessed relation is a separate start.
    objects=[
      ("CASES","Listed local cases and equality","definition","fm/lean/RetentionAndRefusal.lean","IK-CLM-0202"),
      ("DIFFERENCE","A relation with two witnessed endpoints","primitive","fm/lean/PrimitiveDifference.lean","IK-CLM-0203"),
      ("CONFLICT","Conflict between retained symbols","definition","fm/lean/Math/WitnessedDifference/SequentialRetention.lean","IK-CLM-0227"),
      ("PROFILE","Specified family of readouts","definition","fm/lean/Math/InformationTheory/SideRecordMinimum.lean","IK-CLM-0207"),
    ]
    for key,lab,kind,p,cl in objects:
        a=node("IK-OBJ-"+key,kind,lab,4,"SUPPLIED",source={"path":p})
        c=lookup[cl];c["dependency_edge_ids"].append(edge(a,nid(cl),"uses-definition","Definition occurs in the named proof or its stated interface."))
    # Terms forced by proved counting arguments are conclusions with their sources visible.
    term="IK-TERM-REQUIRED-COLORS";terms[term]=dict(term_id=term,term="Every confusable pair with different profiles receives different message labels.",standing="forced",holds_on=["IK-CLM-0002"],forced_by="IK-CLM-0201")
    node(term,"definition",terms[term]["term"],2,"FORCED")
    edge(nid("IK-CLM-0201"),term,"proved-from","The decoder implies proper coloring.")
    c=lookup["IK-CLM-0002"];c["term_ids"].append(term);c["dependency_edge_ids"].append(edge(term,c["new_graph_node_id"],"uses-definition","Apply the required separations to all three edges."))
    for key,targets in [("SILENT",["0010"]),("COPY",["0011"]),("TRIANGLE",["0002"]),("LOOP",["0004"]),("PAIR",["0126"]),("LOCAL-PASSES",["0132"])]:
        for k in targets:
            c=lookup.get("IK-CLM-"+k)
            if not c:continue
            cid="IK-CEX-"+key; node(cid,"finite check",key.lower().replace("-"," ")+" witness",band(c),"WITNESS",receipt_ids=c["receipt_ids"])
            if cid not in c["counterexample_ids"]:c["counterexample_ids"].append(cid)
            c["dependency_edge_ids"].append(edge(cid,c["new_graph_node_id"],"contradicts" if c["status"]=="REFUTED" else "checked-by","Counterexample to the source wording or attaining example for the stated bound.",False))
    # Keep the induced raw registry edges, including mutual references. Do not infer proof from them.
    for c in claims:
        locations = c['source_locations']
        for x in c['existing_dag_ids']:
            if x not in old: continue
            registry='IK-DAG-'+x
            artifact=old[x].get('artifacts',{})
            artifact_text=json.dumps(artifact,ensure_ascii=False)
            for d in c['lean_declarations']:
                if d['path'] in artifact_text and d['name'].rsplit('.',1)[-1] in artifact_text:
                    edge(ident('DECL',d['path']+'#'+d['name']),registry,'cited-by','Exact theorem name and source path listed in this registry entry.',False)
            for old_claim in c['existing_claim_ids']:
                entry=ident('LEDGER',c['paper']+'|'+old_claim)
                edge(entry,registry,'cited-by','Scoped audit crosswalk in '+c['claim_id']+'. Source and registry may have different editions or proof representations.',False)
    # The kernel environment, not the import list, supplies these direct proof-body uses.
    canonical_receipt=read(OUT/'receipts/formal_canonical.json')['declarations']
    declaration_nodes={(n.get('source',{}).get('path'),n.get('declaration')):n for n in list(nodes.values()) if n.get('declaration')}
    for (path,name),owner in declaration_nodes.items():
        if not path.startswith('lean4/') or name not in canonical_receipt:continue
        record=canonical_receipt[name]; owner['axioms']=record['axioms'];owner['direct_body_constants']=record['direct_body_constants'];owner['direct_type_constants']=record['direct_type_constants']
        lines=(ROOT/edition_path(path)).read_text('utf-8-sig').splitlines();ns=name.rsplit('.',1)[0]
        for used in sorted(set(record['direct_body_constants'] + record['direct_type_constants'])):
            if used==name:continue
            earlier=declaration_nodes.get((path,used))
            if earlier:
                edge(earlier['id'],owner['id'],'proved-from' if used in record['direct_body_constants'] else 'uses-definition','Named constant in the kernel proof-body or type dependency record.');continue
            if used.rsplit('.',1)[0]!=ns:continue
            pattern=r'^\s*(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|structure|inductive|theorem|lemma)\s+'+re.escape(used.split('.')[-1])+r'\b'
            hits=[(i,m.group(1)) for i,t in enumerate(lines,1) if (m:=re.search(pattern,t))]
            if len(hits)==1:
                line,declkind=hits[0];shape='theorem' if declkind in ('lemma','theorem') else 'definition'
                obj=node(ident('OBJ',path+'#'+used),shape,used,4,'SOURCE',source={'path':path,'line':line},declaration=used)
                edge(obj,owner['id'],'proved-from' if shape=='theorem' and used in record['direct_body_constants'] else 'uses-definition','Declared constant in the kernel type or proof body; the complete constant lists are in the formal receipt.')
    for q in ['0301','0303','0306','0309','0315','0316']:
        if 'IK-CLM-'+q in lookup:
            c=lookup['IK-CLM-'+q];c['dependency_edge_ids'].append(edge(nid('IK-CLM-0202'),c['new_graph_node_id'],'specializes','The executable groups rows by the complete accessible report and checks constancy of the declared target. The encounter table supplies the other terms.'))
    c=lookup['IK-CLM-0014'];c['dependency_edge_ids'].append(edge(nid('IK-CLM-0005'),c['new_graph_node_id'],'specializes','For each private contact input 1, two compatible cases require opposite institutional decisions. The contact circuit supplies the joint output.'))
    if 'IK-CLM-0501' in lookup:
        c=lookup['IK-CLM-0501'];c['dependency_edge_ids'].append(edge(nid('IK-CLM-0202'),c['new_graph_node_id'],'specializes','The ten-member upper bound scores exactly the tasks constant on each retained-state cell, then applies the stated delivery and memory constraints.'))
    # Separate the temporal reuse of a computed value from a logical dependency.
    for k,word in [('0305','Newcomer receives novel labels computed by the first learner'),('0307','Later comparison reads the earlier written alternative')]:
        c=lookup.get('IK-CLM-'+k)
        if c:
            event=node('IK-EVENT-'+k,'definition',word,1,'LOCAL STEP',source=c['source_locations'][0]);edge(c['new_graph_node_id'],event,'interpreted-as','A later local protocol step reuses an earlier output. This arrow confers no foundational support.',False)
    for e in canonical["edges"]:
        a="IK-DAG-"+e["from"];b="IK-DAG-"+e["to"]
        if a in nodes and b in nodes:edge(a,b,"cited-by","Registry relation "+e["kind"]+". "+e.get("note",""),False)
    for c in claims:c["dependency_edge_ids"]=sorted(set(c["dependency_edge_ids"]))
    components=scc(nodes,[(v["from"],v["to"]) for v in edges.values()])
    raw_cycles=[dict(members=g,internal_edges=[e["id"] for e in edges.values() if e["from"] in g and e["to"] in g]) for g in components if len(g)>1 or any(e["from"]==e["to"]==g[0] for e in edges.values())]
    return dict(schema_version="1.0",source_revision=BASE,secondary_revision=NAMED,bands=BANDS,
                nodes=list(nodes.values()),edges=list(edges.values()),claims=claims,terms=list(terms.values()),
                obligations=list(obligations.values()),receipts=list(receipts.values()),raw_cycles=raw_cycles,
                historical_registry="audit/lggr/raw_dependencies.json",
                archive_inventory=read(OUT/'audit/lggr/source_rows.json'))

def export(g):
    write(OUT/"knowledge_graph.json",g);write(OUT/"claims.yaml",g["claims"]);write(OUT/"obligations.yaml",g["obligations"]);write(OUT/"terms_ledger.yaml",g["terms"])
    fields=("claim_id","paper","source_statement","formal_statement","existing_claim_ids","existing_dag_ids","canonical_package_custody","new_graph_node_id","lean_declarations","status","claimed_source_status","evidence_kind","verification_state","receipt_ids","gap_ids")
    with (OUT/"claim_map.csv").open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
        for c in g["claims"]:
            row={k:c.get(k) for k in fields}
            for k,val in list(row.items()):
                if isinstance(val,(list,dict)):row[k]=json.dumps(val,ensure_ascii=False)
            w.writerow(row)
if __name__=="__main__":export(make())
