"""Finite controls for the two conjectures in the guide. No external dependencies."""
from itertools import product

def check_ports(n,p,q,shared):
    # Tokens (x,kind) with kind 0=obs, 1=dem. Encode port by (x,kind,role).
    ports=list(product(range(n),range(2),range(2)))
    loc={v:v for v in ports}
    def glue(a,b):
        u,v=loc[a],loc[b]
        for z in ports:
            if loc[z]==u: loc[z]=v
    for i in range(n):
        glue((i,0,0),(i,1,0))
        for j in range(n):
            if p[i]==p[j]: glue((i,0,1),(j,0,1))
            if shared: glue((i,1,1),(j,1,1))
    edges={}
    for i,k in product(range(n),range(2)):
        edges.setdefault((loc[i,k,0],loc[i,k,1]),set()).add(bool(k and q[i]))
    def read(a,r): return edges.get((a,r),set())
    reps={loc[i,0,1] for i in range(n)}
    loci=set(loc.values())
    return any(read(a,t)=={True} and read(b,t)=={False} and
               all(read(a,r)==read(b,r) for r in reps)
               for a,b,t in product(loci,repeat=3))

def labels(values):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in values)

def minimize(obs, actions):
    # Finite deterministic total actions. Label states by first occurrence here.
    c=labels(obs)
    while True:
        d=labels((v,tuple(c[f[x]] for f in actions)) for x,v in enumerate(c))
        if d==c:return c
        c=d

def main():
    count=splits=0
    for n in range(1,5):
        for p in product(range(2),repeat=n):
            for q in product(range(2),repeat=n):
                split=any(p[i]==p[j] and q[i]!=q[j] for i,j in product(range(n),repeat=2))
                assert not check_ports(n,p,q,False)
                assert check_ports(n,p,q,True)==split
                count+=1
                splits+=split
    print(count,'Boolean tables checked,',splits,'with a split. Original shared-query witnesses 0. Modified construction matches every split.')
    obs=(0,0,1,1)
    actions=[(0,2,0,2)]
    c=minimize(obs,actions)
    assert c==(0,1,2,3)
    # Check the greatest stable equivalence by enumerating every labeling.
    for r in product(range(4),repeat=4):
        pairs=[(i,j) for i,j in product(range(4),repeat=2) if r[i]==r[j]]
        if all(obs[i]==obs[j] and all(r[f[i]]==r[f[j]] for f in actions) for i,j in pairs):
            assert all(c[i]==c[j] for i,j in pairs)
    print('Four states, two present readings, four contextual classes. All 256 labelings checked.')
if __name__=='__main__':main()
