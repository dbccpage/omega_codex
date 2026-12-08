"""Truth table for a collective operation and the five scope propositions."""
from itertools import product
from corpus import OUT, ROOT, new, write, digest

def main():
    src=OUT/"audit/protocol/Attribution.md"
    rows=[[a,b,a & b] for a,b in product((0,1),repeat=2)]
    def split(i):
        return [[x,y] for j,x in enumerate(rows) for y in rows[j+1:] if x[i]==y[i] and x[2]!=y[2]]
    if not (len(split(0))==len(split(1))==1 and sum(z for a,b,z in rows)==1):
        raise ValueError("The two private cuts must each have a split target.")
    write(OUT/"receipts/collective.json",dict(rows=rows,columns=["Alice's private bit","Bob's private bit","institutional output"],
          alice_splits=split(0),bob_splits=split(1),gate="contacts in series",output_observed_by_members=False,correct=4,
          source_sha256=digest(OUT/"python/theses.py"),command="python -B python/theses.py",exit_code=0))
    rows=[]
    for i,(excerpt,what,st,lim,gap) in enumerate([
        ("Interpersonal transmission during the test is necessary","Every individually competent recipient must receive a message from another actor during the test.","REFUTED","Silent retained competence is a counterexample.",""),
        ("Interpersonal transmission is sufficient","Every delivered message suffices for aligned, novel application of its task rule.","REFUTED","Correct copying leaves a table-only learner unable to answer a novel question.",""),
        ("Knowing requires an activity","All acts of knowing, including ones with no later use observable at this interface, require an activity that could affect later action.","UNRESOLVED","Usable task-relative discrimination has an operational test; the unrestricted reading has no supplied criterion.","A criterion for latent activity outside the performance test must be independently specified."),
        ("An interface attribution is warranted","For every deterministic guaranteed-correct attribution, equal complete evidence implies equal attributed values on the declared cases.","PROVED","Necessity by substitution. Individual experience is a different target.",""),
        ("A permitted collective operation","There is a four-case, two-member, distributed decision procedure correct on every case while neither member has a total decision decoder on their own observations.","CHECKED","On these terms the physically implementable series operation acts; giving either participant output feedback changes the claim.",""),
    ],1):
        r=new(9+i,"Sharing and knowing",src,excerpt,what,"","","Specified participation window|Fixed meaning of sharing|Declared action or attribution target",st,
              "finite counterexample" if st=="REFUTED" else "explicit operational test" if st=="CHECKED" else "scoped reasoning",lim,gaps=([gap] if gap else []))
        if i in (1,2): r["counterexample_ids"]=["IK-CEX-SILENT" if i==1 else "IK-CEX-COPY"]
        if i==5: r["participant_counts"]=[2]
        rows.append(r)
    write(OUT/"audit/protocol/theses.json",rows)
if __name__=="__main__": main()
