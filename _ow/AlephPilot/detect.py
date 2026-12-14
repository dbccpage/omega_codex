"""Pilot for this sample. Feed Export.lean JSONL on stdin from out/. No network."""
import json,sys,re,itertools as it,collections as co
from pathlib import Path
def peel(e,tag):
    while e[0]==tag:e=e[-1]
    return e
def app(e):
    args=[]
    while e[0]=='@':
        args.append(e[2]);e=e[1]
    return e,args[::-1]
def name(n):
    parts=[]
    while n:
        parts.append(str(n[1]));n=n[0]
    return '.'.join(reversed(parts))
def head(e):
    h,_=app(e)
    return name(h[1]) if h[0]=='c' else ''
def args(e,c):
    h,a=app(e)
    return a if h[0]=='c' and h[1]==[None,c] else []
def unary(e):
    return e[0]=='@' and head(e) and e[2][0]=='v'
def roles(t):
    # Syntactic hypotheses only. Full telescopes remain in the stored IR.
    e=peel(t,'pi')
    sides=args(e,'Iff')
    for eq in sides or [e]:
        vs=args(eq,'Eq')
        if len(vs)!=3:continue
        _,l,r=vs
        for a,b in ((l,r),(r,l)):
            if not unary(b) or a[0]!='@' or a[1]!=b[1]:continue
            if sides and unary(a) and a[2]!=b[2]:
                yield 'classifier',head(b)
                break
            if not sides and unary(a[2]) and a[2][2]==b[2]:
                yield ('idempotence' if a[2][1]==b[1] else 'readout_invariance'),head(b)
                break
        if not sides:
            for a,b in ((l,r),(r,l)):
                if b[0]=='v' and a[0]=='@' and head(a) and unary(a[2]) and a[2][2]==b:
                    yield 'round_trip',head(a[2])
                _,xs=app(a);_,ys=app(b)
                if head(a) and head(b) and len(xs)>=2 and ys and unary(xs[-1]) and unary(xs[-2]) and xs[-1][1]==xs[-2][1]==b[1] and app(ys[-1])[1][-2:]==[xs[-2][2],xs[-1][2]]:
                    yield 'binary_transport',head(b)
def run(stream):
    groups=co.defaultdict(lambda:[[],[]])
    counts=co.Counter()
    laws=[]
    seen=set()
    for line in stream:
        f,n,k,u,t,b=json.loads(line)
        if (f,n) in seen or '["invalid"]' in line:raise ValueError((f,n))
        seen.add((f,n))
        ismath=not f.startswith('out/Aleph/')
        counts[('Math' if ismath else 'Aleph')+' '+k]+=1
        if k=='theorem':
            for role,op in roles(t): laws.append((role,op,n))
        elif not re.search(r'(^|\.)match_\d+($|\.)',n):
            groups[json.dumps([u,t],separators=(',',':'))][ismath].append((f,n,u,b))
    pairs=[]
    for left,right in groups.values():
        for (a,x,u,s),(b,y,_,v) in it.product(left,right):
            pairs.append((a,x,b,y,u,s==v))
    pairs.sort()
    print(dict(counts),'cross pairs',len(pairs),'body matches',sum(p[-1] for p in pairs))
    print('roles',dict(co.Counter(l[0] for l in laws)))
    Path('laws.tsv').write_text('role\toperation\ttheorem\n'+''.join('\t'.join(x)+'\n' for x in sorted(laws)))
    Path('pairs.json').write_text(json.dumps(pairs,indent=2)+'\n')
if __name__=='__main__':run(sys.stdin)
