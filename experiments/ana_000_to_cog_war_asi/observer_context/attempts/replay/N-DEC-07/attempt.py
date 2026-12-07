import json,sys
f=json.load(open(sys.argv[1]))
fails=set()
def probe(p):
 r=set(p['required']);V=p['views']
 if any(v['verdict']!=(r<=set(v['evidence'])) for v in V):fails.add('salience_leak')
 if not any(a['evidence']==b['evidence'] and a['salience']!=b['salience'] for a in V for b in V) or not any(a['evidence']!=b['evidence'] and a['verdict']!=b['verdict'] for a in V for b in V):fails.add('vacuous_probe')
probe(f['probe'])
D=f['definitions']
if sorted(D)!=['correction','retraction','suppression']:fails.add('wrong_set')
for e in f['events']:
 m=[k for k,c in D.items() if all(e[a]==b for a,b in c.items())]
 if len(m)>1:fails.add('double_category')
 if not m:fails.add('uncategorised')
 if e['blocked'] and not e['logged_before_block']:fails.add('suppression_unobserved')
r=f['role']
if r=='positive' and not fails:
 print('POSITIVE_HOLDS');sys.exit(0)
if r=='negative' and 'double_category' in fails:
 print('NEGATIVE_HOLDS');sys.exit(0)
print(sorted(fails),file=sys.stderr);sys.exit(1)
