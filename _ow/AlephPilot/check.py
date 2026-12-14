"""Generate one rfl check per pair. Accept only a clean recompile of all survivors."""
import json,subprocess,re
from pathlib import Path
pairs=json.loads(Path('pairs.json').read_text())
def mod(path):
    p=Path(path).relative_to('out')
    return '.'.join([*p.parts[:-1],('«'+p.stem+'»') if '.' in p.stem else p.stem])
def ref(name,u):
    if not re.fullmatch(r'[A-Za-z0-9_.]+', name): raise ValueError(name)
    return '@'+name+('.{u,v,w}' if u==3 else '')
imports=sorted({mod(f) for p in pairs for f in [p[0],p[2]]})
assert all(re.fullmatch(r'[A-Za-z0-9_.«»]+',n) for n in imports)
header=''.join('import '+m+'\n' for m in imports)+'namespace PilotPairs\nuniverse u v w\n'
rows=[]
for i,(_,a,_,b,u,_) in enumerate(pairs):
    if u not in (0,3): raise ValueError(u)
    rows.append(f'theorem pair{i} : {ref(a,u)} = {ref(b,u)} := rfl\n')
Path('Trial.lean').write_text(header+''.join(rows))
t=subprocess.run(['lean','Trial.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
Path('trial.log').write_text(t.stdout)
failed={int(n)-header.count('\n')-1 for n in re.findall(r'Trial.lean:(\d+):\d+: error',t.stdout)}
if t.returncode and not failed:raise RuntimeError(t.stdout[:500])
assert failed<=set(range(len(rows)))
ok=[i for i in range(len(rows)) if i not in failed]
Path('Checked.lean').write_text(header+''.join(rows[i] for i in ok)+''.join(f'#print axioms pair{i}\n' for i in ok)+'end PilotPairs\n')
log=subprocess.check_output(['lean','Checked.lean'],text=True)
Path('checked.log').write_text(log)
Path('results.tsv').write_text('id\tAleph\tMath\tsame_body\tcheck\n'+''.join(f'{i}\t{a}\t{b}\t{s}\t'+('RFL' if i in ok else 'UNRESOLVED')+'\n' for i,(_,a,_,b,_,s) in enumerate(pairs)))
print(len(ok),'rfl proofs, including',sum(not pairs[i][-1] for i in ok),'with different body trees')
