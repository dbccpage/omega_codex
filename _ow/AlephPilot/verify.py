from pathlib import Path
import csv,json,collections
def read(p):return list(csv.DictReader(open(p),delimiter='\t'))
def check(ok,msg):
    if not ok: raise ValueError(msg)
pairs=read('results.tsv')
laws=read('laws.tsv')
rows=[json.loads(s) for s in open('decl.jsonl')]
check(len(rows)==2415 and len({r[0] for r in rows})==39,'sample changed')
eq=[p for p in pairs if p['check']=='RFL']
check((len(pairs),len(eq),sum(p['same_body']=='True' for p in eq))==(29,12,5),'pair count')
check(len(laws)==42,'roles')
labels={x['theorem'].split('.')[-1]:x['role'] for x in laws}
for n,role in [('canonicalLabels_eq_iff','classifier'),('llr_classifies_pointwise','classifier'),
               ('normalizedRows_idempotent','readout_invariance'),('llr_idempotent','readout_invariance'),
               ('canonicalLabels_idempotent','readout_invariance'),('members_members','idempotence'),
               ('combine_normalizeColumn','binary_transport')]:
    check(labels.get(n)==role,n)
check(Path('checked.log').read_text().count('does not depend on any axioms')==12,'pair audits')
bridge=Path('bridge.log').read_text()
check('sorryAx' not in bridge and all("'Probe."+n+"'" in bridge for n in
      ['gap','transport','separated','sameTest','quotientIff','transportCriterion','appendContrast']),'bridge')
for f in ['adjudicated.tsv','results.tsv','laws.tsv','Checked.lean','bridge.log','checked.log']:
    dest=Path(__file__).resolve().parent/'evidence'/f
    check(dest.read_bytes()==Path(f).read_bytes(),'receipt mismatch '+f)
print('Sample and checked results reproduced.')
