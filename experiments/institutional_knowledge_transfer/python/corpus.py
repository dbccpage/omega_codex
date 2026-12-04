"""Select audit passages by literal text and bind them to their actual editions."""
from pathlib import Path
import hashlib
import json
import re

OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[1]
ARCHIVE = ROOT / "atlas/archive/004_cognitive_warfare_and_limits_of_knowing"
APP = OUT / "audit/applications"
BOUND = OUT / "audit/protocol/Bound.md"

def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def path(p):
    return p.relative_to(ROOT).as_posix()

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def primary(i):
    folder = next(ARCHIVE.glob(f"{i*10:03d}_*"))
    choices = [*folder.glob("*monograph.md"), *folder.glob("036*.md"), *(p for p in folder.iterdir() if p.name.casefold()=='readme.md')]
    return next(p for p in choices if p.is_file())

def passage(file, words):
    lines=file.read_text("utf-8-sig").splitlines()
    hits=[i for i,t in enumerate(lines,1) if words in t]
    if len(hits)!=1: raise ValueError((file,words,hits))
    return dict(path=path(file),line=hits[0])

def decl(file, name):
    full = file.read_text("utf-8-sig").splitlines()
    found=[i for i,s in enumerate(full,1) if re.search(r'^\s*(?:noncomputable )?(?:theorem|lemma|def|structure|inductive)\s+'+re.escape(name.split('.')[-1])+r'\b',s)]
    if len(found)!=1: raise ValueError((file,name,found))
    return dict(name=name,path=path(file),line=found[0])

def new(num, paper, file, words, proposition, ids, dag, terms, standing, evidence, limits, ds=(), deps=(), gaps=(), **kw):
    # Unnumbered source excerpts and newly derived statements have no inherited ledger ID.
    item=dict(claim_id=f"IK-CLM-{num:04d}",paper=paper,source_locations=[passage(file,words)],
              source_statement=words,formal_statement=proposition,existing_claim_ids=ids.split(),
              existing_dag_ids=dag.split(),formal_objects=terms.split("|"),lean_declarations=list(ds),
              required_terms=terms.split("|"),status=standing,claimed_source_status=evidence,
              audited_standing=standing.lower()+" under the stated scope",evidence_kind=evidence,
              verification_state="source and proof inspected" if ds else "source inspected",
              scope_limits=[limits],gap_notes=list(gaps),proof_dependencies=list(deps))
    # Retain complete multi-line source passages where the manuscript wraps a sentence.
    if num in (406, 407, 411, 412):
        lines=file.read_text('utf-8-sig').splitlines()
        at=item['source_locations'][0]['line']-1
        if num==406: item['source_statement']='\n'.join(lines[at:at+3])
        elif num==407:
            item['source_statement']='Exactly when two fine states with the same\n   coarse presentation have different coarse futures.'
            item['source_locations'][0]['line']=at
        elif num==411: item['source_statement']=lines[at].split('** ')[-1]
        else: item['source_statement']=lines[at]
    if num==1:
        item['existing_dag_ids']=['DER-11010','DER-11']
        item['mapping_note']='Existing ingredients in the working edition. The explicit prior-first protocol and comparison are unregistered. DER-16107 is a separate later-edition reference in receipts/editions.json.'
    item.update(kw)
    return item

def main():
    a=[]
    def app(i,words,p,ids,dag,t,st,ev,lim,decls=(),file=None,gaps=(),**kw):
        f=primary(i); a.append(new(400+i,f"CW {i-1:03d}",file or f,words,p,ids,dag,t,st,ev,lim,decls,gaps=gaps,**kw))
    m=lambda i, rel, name: decl(primary(i).parent/rel,name)
    c=lambda mod,name: decl(ROOT/f"lean4/CognitiveWarfare/{mod}.lean",f"{mod}.{name}")
    app(1,"N reports allow at most N−1 report-grounded strict transitions.","For N ≥ 1 attained report states, a transitive irreflexive dominance invariant under identical reports admits at most N−1 consecutive strict transitions.","","","Finite report image|Report-grounded dominance in both arguments|Strict trajectory","PROVED","archived Lean proof","A faster proposal clock, better search on fixed evidence, or an expanding repertoire is outside the fixed-image bound.",[m(1,"lean4/RelationalRsiNoGo.lean","OmegaRelationalRsi.rsi_impossible")])
    app(2,"Every fixed identifying panel needs all three queries.","For the displayed four cases and three binary probes an adaptive tree identifies in worst-case depth two; any sufficient fixed panel contains all three.","","DER-152 DER-10608","Four-case test table|All three probes permitted|Path versus fixed-union cost","PROVED","manuscript and canonical fixture","Depth counts observations. Timely physical correction requires a duration and availability model.",[decl(ROOT/"fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean","CognitiveWarfare.ObserverCompletion.four_world_tree_cost_two"),decl(ROOT/"fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean","CognitiveWarfare.ObserverCompletion.four_world_panel_requires_all_three")])
    app(3,"For sufficiency, enumerate the profiles separately within each fiber and encode their indices.","For a nonempty finite domain, unrestricted sender, fixed receiver summary and shared per-fibre table, the minimum alphabet is the maximum number of distinct target profiles in any occupied summary fibre.","IK-04 IK-05","DER-209","Full-data encoder|Fixed width|Shared per-fibre codebook","PROVED","written counting proof and later canonical Lean theorem","The archived edition says prose proof for IK-05. A sender denied the receiver's context faces a different problem.",[decl(ROOT/"fm/lean/Math/InformationTheory/SideRecordMinimum.lean","SideRecordMinimum.side_bits_iff")])
    app(4,"Positive local extension iff finite stochastic locality or a probability-integral local model","For finite settings and outcomes and the manuscript's setting-independent positive model, stochastic locality is equivalent to a joint positive extension. The graph uses its finite direction pair.","BELL-01","","Finite settings and outcomes|Positive normalized responses|Setting-independent mixing law","PROVED","archived Lean proof","The included declaration is the finite equivalence. Ordinary message collisions supply no Bell scenario, measures, or marginal constraints.",[m(4,"lean4/Bell/Extension.lean","Bell.positive_extension_iff_local")],file=primary(4).parent/"claim_ledger.json")
    app(5,"Consciousness puzzles may partly concern presentation and reconstruction limits","The manuscript proposes that some puzzles about experience arise from limits on accessible representations. No operational criterion connecting the representation to experience is supplied.","GIK-07","","Specified attribution interface|Independent link to experience owed","CONJECTURE","source working hypothesis","Two indistinguishable reports can carry different meanings. A theorem about reports does not decide who experiences.",gaps=["A criterion relating the specified reports to the experiential property is missing."])
    app(6,"The proposed tools should help an actor or institution preserve correct, usable","For specified users and tasks, the proposed support would improve preservation and later use of corrective evidence relative to a matched baseline.","","","Predeclared task|Matched receiver and access budgets|Held-out correction attempts","CONJECTURE","engineering proposal","The lexical catalogue audit establishes inventory facts. It does not measure performance.",gaps=["Matched recipient outcomes on held-out cases are missing."])
    app(7,"That collision is a","For the stated coarse dynamics, two fine states with equal coarse presentation and different coarse futures rule out any deterministic coarse update commuting on both. The rule-30 pair is an instance.","ACT-03","DER-10522","Fine transition and coarse readout|Single coarse update","PROVED","elementary descent proof and finite examples","The canonical rule-30 declaration supplies the finite instance; generality follows by substituting into the hypothesized commuting equation.",[c("Papers004to008","rule30_futures")],declaration_relation="specializes")
    app(8,"Exactly when ker(Q_A) ⊆ ker(Q_B).","A decoder translating A reports to B reports on attained cases exists precisely under kernel inclusion. Total extension and construction have extra terms.","","", "Aligned cases|Two supplied presentations|Inhabited output for classical total decoder","PROVED","archived Lean proof","Kernel inclusion uses occurrence alignment. An individual sheet need not reveal the other carrier.",[m(8,"lean/ObserverBridge.lean","ObserverBridge.kerLE_of_translates"),m(8,"lean/ObserverBridge.lean","ObserverBridge.translates_of_kerLE_classical")])
    app(9,"two admissible carriers (`KFalse`, `KTrue`) interpret the same inscription differently.","On the unit inscription type with the two specified Boolean carriers no total carrier-independent interpretation agrees with both.","","DER-10524","Two Boolean reading conventions|Shared raw inscription","PROVED","archived Lean proof","A conventional decoder repairs interpretive fidelity. The toy contradiction does not prove a universal first-contact sequence.",[m(9,"lean/WTFATA.lean","WTFATA.no_carrier_independent_interpretation"),c("Papers004to008","no_shared_reading")])
    app(10,"no post-processing of $r$ alone can establish $q$.","A split pair for a deterministic report remains split after every deterministic post-composition. An adequate decoder cannot factor through that composite.","","DER-10525","Equal total inputs|Conflicting task answers|Postprocessing uses only the report","PROVED","canonical Lean proof","A new probe or accessible prior changes the total input; additional computation can make implicit content usable.",[c("Papers009to014","postprocess_cannot_create_decoder")])
    app(11,"Answer-locked rehearsal achieves","For the listed two examples, repeating the rehearsed output misses the switched target. A learner must be tested on a distinct task to support the defined transfer claim.","","DER-10527","Specified rehearsed and transfer cases|Fixed scoring rule","PROVED","archived Lean fixture","The represented answers and task keys are fixed cases. General human pedagogical benefit requires a study.",[m(11,"lean/SituatedInquiry.lean","SituatedInquiry.rehearsal_succeeds_locally_fails_transfer"),c("Papers009to014","rehearsal_misses_transfer")])
    app(12,"Zero-disagreement false consensus","Three copies of one readout retain its equality kernel. The archive's specified committee fixture permits unanimous error; an independent separating probe can reveal it.","","DER-10528","Copied report|Declared external target|Legal access to an independent probe","PROVED","canonical Lean fixture and source example","The constructions provide possible mechanisms. An effect across actual institutions would require matched observations.",[c("Papers009to014","three_copies_agree_and_miss"),c("Papers009to014","shared_ancestry_same_kernel")])
    app(13,"The draft records no such benchmark result.","A claim of faster justified correction on unobserved families requires a defined workload, a competing method and measured time, budget and held-out success. The draft proposes this comparison.","","","Goal and admissible actions|Matched budget|Held-out trials","UNRESOLVED","explicit manuscript obligation","Nonempty intersection of permissible actions can settle an action in the finite model. Its existence supplies no runtime advantage.",gaps=["No controlled comparison establishes the proposed performance advantage."])
    app(14,"Case B is recovered when the claim string is unchanged, salience is unchanged, and the mask changes.","For the two specified assertion packets, a fixed string can accompany distinct admissible masks; in the complementary comparison only salience changes.","","DER-10529","Specified packets and context masks|Public rule interpreting observations","PROVED","archive theorem and canonical fixture","Mask equality refers to a declared cover. Identical words alone carry no context-equality guarantee.",[c("Papers009to014","masks_differ_only_at_world_one")])
    app(15,"A finding also needs a governing standard and admissible evidence.","In the supplied packet model, one can construct a report which fails the finding gate and a finding without authorization; authorization requires a scoped mandate.","SRC-e2197507111a929d","DER-10530","Typed packet|Applicable standard and evidence|Scoped mandate","PROVED","canonical Lean fixture","Codeline gates model an institutional policy. A report of hostility warrants attribution of that report on its terms.",[c("Papers009to014","reported_does_not_entail_finding"),c("Papers009to014","finding_does_not_entail_authorization")])
    # Additional source ceilings carry their original identifiers.
    ik=primary(3).parent/"institutions_that_can_know_claim_ledger.md"
    a.append(new(416,"CW 002",ik,"Proposed council protocol improves recovery and coordination","An actual four-role council improves held-out recovery and appropriately authorized coordination over matched alternatives.","IK-13","","Four roles|Matched budgets|Held-out outcomes","CONJECTURE","source empirical hypothesis","The example packet provides a proposed procedure.",gaps=["Human or live-institution transfer remains unmeasured."]))
    a.append(new(417,"CW 002",ik,"Question-profile preservation (section 3.2.1)","For supplied maps and an indexed family, decoding the complete profile on the image is equivalent to fibre constancy of every component.","IK-02 IK-03","DER-10601","Supplied questions and reports|Attained inputs|Fixed answer meanings","PROVED","archived Lean proof","Existence of the classical image decoder does not imply a participant can compute or interpret it.",[m(3,"lean4/Core.lean","InstitutionalReasoning.profile_recoverable_iff")]))
    write(APP/"claims.json",a)
    inventory=[]
    for i in range(1,16):
        p=primary(i); dr=p.parent
        ledger=list(dr.glob("*claim_ledger.md"))+list(dr.glob("claim_ledger.json"))
        if not ledger: ledger=sorted(q for q in dr.iterdir() if q.is_file() and q.name.casefold() in ('readme.md','contextual_prediction_math_spine.json'))
        inventory.append(dict(paper=f"CW {i-1:03d}",main=path(p),sha256=digest(p),edition=next((s for s in p.read_text("utf-8-sig").splitlines()[:12] if "version" in s.lower() or "draft" in s.lower()),"see source header"),ledger=[path(f) for f in ledger],notes="Current package path. Pre-integration and source-input copies are historical. Selected communication passages have individual ledger entries."))
    for p in sorted((ROOT/"experiments/institutional_dark_age").glob("paper*.md")):
        inventory.append(dict(paper="Institutional Darkening",main=path(p),sha256=digest(p),edition="source edition at pinned revision",ledger=["experiments/institutional_dark_age/paper_claim_ledger.md"]))
    write(APP/"inventory.json",inventory)
    b=[]
    for num,words,what,terms,ds,deps,st,ev in [
        (1,"The optimum supplementary alphabet is the chromatic number", "For a finite nonempty encounter domain with deterministic fixed-width encoders of s, an exact decoder from (r,message) exists iff the conflict graph is loop-free and colorable with the available alphabet. Least bits b satisfy 2^b ≥ χ.","Permitted sender observation|Complete prior at receiver|Fixed-width one-way channel|Shared codebook",[],["IK-CLM-0201"],"PROVED","finite mathematical proof"),
        (2,"Three symbols are therefore the smallest possible strict gap of this form.","Three sender observations suffice for a loop-free conflict triangle with two profiles per receiver fibre; two cannot exhibit a chromatic number exceeding two.","Three sender symbols|Three two-answer receiver contexts|Fixed common codebook",[],["IK-CLM-0001"],"PROVED","finite constructive proof and Rust check"),
        (3,"With targets represented as acceptability sets","For finite outputs and deterministic communication at tolerance ε, decoding is possible precisely when all permissible output sets in each occupied final cell have nonempty joint intersection. Binary Hamming triples at radius one need two centres.","Specified loss and tolerance|Worst-case success on every row|Finite allowed outputs",[],[],"PROVED","finite mathematical proof and Rust fixture"),
        (4,"One newly accessible discriminating bit repairs that witness.","Two cases with the same sender observation and receiver prior but opposite answers cannot be distinguished at any message width. A single distinguishing bit from a permitted full-answer oracle suffices.","Two opposing profiles|Identical prior|Permitted observation",[],["IK-CLM-0001"],"PROVED","explicit counterexample"),
        (5,"An interface can ground a universally correct attribution only if","For an attribution target on the named cases, equality of total interface evidence must preserve that target if every attribution is to be correct.","Complete accessible report|Declared attribution target",[],[],"PROVED","elementary necessity by substitution"),
        (6,"Partitions ordered by refinement describe retained distinctions","On a fixed carrier, quotienting reports by equal kernels orders partitions by inclusion. Independent coordinate projections on two Boolean coordinates are incomparable.","Fixed finite comparison carrier|Declared questions",[],[],"PROVED","four-case construction"),
    ]:
        b.append(new(num,"Communication bound",BOUND,words,what,"","",terms,st,ev,"Finite task-relative interface; realization, access and interpretation have their own terms.",ds,deps))
    write(OUT/"audit/protocol/claims.json",b)

if __name__=="__main__":
    main()
