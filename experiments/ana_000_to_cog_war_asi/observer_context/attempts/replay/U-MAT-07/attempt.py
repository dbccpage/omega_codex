import json,sys,itertools
from fractions import Fraction as F
def leak(f):
    a,b=f['before'],f['after']
    return sorted(a['evidence'])!=sorted(b['evidence']) or a['authority']!=b['authority']
def moved(f):
    a,b=f['before'],f['after']
    return f['change']=='salience_only' and (a['salience']!=b['salience'] or a['confidence']!=b['confidence'])
def run(check):
    try:
        f=json.load(open(sys.argv[1]))
        lk=leak(f);m=moved(f)
        if f['role']=='positive' and m and not lk and check(f['data']):
            print('POSITIVE_HOLDS');return 0
        if f['role']=='negative' and m and lk:
            print('NEGATIVE_HOLDS');return 0
    except Exception:
        pass
    return 1
def rank(M):
    M=[[F(x) for x in r] for r in M]
    r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None:
            continue
        M[r],M[p]=M[p],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                k=M[i][c]/M[r][c]
                M[i]=[a-k*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def mm(A,B):
    return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def bd(d):
    E=d['edges'];T=d['triangles']
    d1=[[(1 if v==e[1] else 0)-(1 if v==e[0] else 0) for e in E] for v in d['nodes']]
    ei={tuple(e):i for i,e in enumerate(E)}
    d2=[[0]*len(T) for _ in E]
    for j,(a,b,c) in enumerate(T):
        d2[ei[(b,c)]][j]+=1
        d2[ei[(a,c)]][j]-=1
        d2[ei[(a,b)]][j]+=1
    return d1,d2
def check(d):
    d1,d2=bd(d)
    if any(any(r) for r in mm(d1,d2)):
        return False
    res=rank(d1)-rank(mm(d['Q'],d1))
    h1=len(d['edges'])-rank(d1)-rank(d2)
    return res>0 and h1==0
sys.exit(run(check))
