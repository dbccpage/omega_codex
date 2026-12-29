"""Independent review checks. Python 3 standard library. No model code is executed."""
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction as F

def require(test):
    if not test: raise AssertionError("failed check")

def recover(rows):
    seen={}
    for r,v in rows:
        if seen.setdefault(r,v)!=v:return False
    return True

x=(0,0,1)
y=(0,1,1)
f=(0,1,0)
def rows(b):
    return [((x[i],y[b[i]]),f[i]) for i in range(3)]
bridges=list(permutations(range(3)))
good=[b for b in bridges if recover(rows(b))]
require(len(good)==4)
print("CM1 per bridge",[(b,b in good) for b in bridges])
require(not recover([r for b in good for r in rows(b)]))
require(recover([((b.index(0),p),v) for b in good for p,v in rows(b)]))
print("All four good bridges together: no blind decoder. One binary tag suffices.")
lookup=list(product(range(2),repeat=4))
for b in bridges:
    require((b in good)==any(all(fn[2*a+c]==v for (a,c),v in rows(b)) for fn in lookup))
sets=[{0,1},{1,2},{0,2}]
require(all(a&b for a,b in combinations(sets,2)) and not set.intersection(*sets))
def words(n):
    return [''.join(w) for k in range(n+1) for w in product('01',repeat=k)]
def occ(p,w):
    return sum(w.startswith(p,i) for i in range(len(w)))
def weighted(p,w):
    # Literal definition, using each proper prefix as a starting history.
    m=len(p)
    def row(s):
        t=p[:s]+w
        return max(k for k in range(m) if t.endswith(p[:k])),occ(p,t)
    return tuple(map(row,range(m)))
def norm(t):return tuple((k,n-t[0][1]) for k,n in t)
def summary(p,w,k,j):
    return w[:k],w[-j:] if j else '',occ(p,w)
def seam(p,a,b,k):
    l=a[-k:] if k else ''
    t=l+b[:k]
    return occ(p,a)+occ(p,b)+sum(t.startswith(p,i) and i+len(p)>len(l) for i in range(len(l)))
def compose(t,u):
    return tuple((u[j][0],n+u[j][1]) for j,n in t)
W=words(8)
shape=Counter()
for p in words(4)[1:]:
    k=len(p)-1
    ts={w:weighted(p,w) for w in W}
    shape[len(p),len({norm(t) for t in ts.values()}),len({summary(p,w,k,k)[:2] for w in W})]+=1
    for a,b in product(words(4),repeat=2):
        require(compose(ts[a],ts[b])==ts[a+b])
        for width in (k,k+1):
            require(seam(p,a,b,width)==ts[a+b][0][1])
    # On this pool test both directions against literal counts under all prefix/completion contexts.
    ctx=[(p[:i],p[j:]) for i in range(k+1) for j in range(1,k+2)]
    table=[(ts[w],tuple(occ(p,l+w+r) for l,r in ctx)) for w in W]
    require(recover(table) and recover([(s,t) for t,s in table]))
print("patterns by (length, normalized map shapes, border shapes)",sorted(shape.items()))
require(weighted('010','0')==weighted('010','0000'))
require(weighted('101','1001')==weighted('101','10001'))
require(weighted('001','001')!=weighted('001','101'))
for p,a,b,l,r in [('010','01','011','','0'),('0001','000','001000','0',''),('1001','00','000','1','1'),('0101','10','1010','','1')]:
    print(p,a,b,'context',l,r,'counts',occ(p,l+a+r),occ(p,l+b+r))
    require(occ(p,l+a+r)!=occ(p,l+b+r))
for n in (5,6):
    require(recover([(summary('0001',w,2,3),weighted('0001',w)) for w in words(n)])==(n==5))
require(seam('01','0','10',2)==seam('01','0','01',2)==1)
# Raw E order 00 01 10 11. Normalized nonsignaling table, unbiased marginals.
E=(1,1,-1,1)
for e in E:
    probs={(a,b):F(1+a*b*e,4) for a,b in product((-1,1),repeat=2)}
    require(sum(probs.values())==1 and min(probs.values())>=0)
    for i in [0,1]:require(sum(p for pair,p in probs.items() if pair[i]==1)==F(1,2))
def alt(e):return e[0]+e[1]-e[2]+e[3]
require(E[0]+E[1]+E[2]-E[3]==0 and alt(E)==4)
require(max(abs(alt((a*c,a*d,b*c,b*d))) for a,b,c,d in product((-1,1),repeat=4))==2)
print('CHSH single orientation 0, alternate 4, local bound 2')
print("PASS")

# Close under appending either letter, with a shortest witness for each
# reachable state. Subtracting a common count commutes with extension
# followed by renormalization, so no longer histories add new shapes.
def reachable(start, step):
    seen = {start: ''}
    queue = [start]
    for state in queue:
        for c in '01':
            nxt = step(state, c)
            if nxt not in seen:
                seen[nxt] = seen[state] + c
                queue.append(nxt)
    return seen

def closure(p):
    k = len(p)-1
    def extend(pair, c):
        left, right = pair
        return (left+c)[:k], (right+c)[-k:] if k else ''
    borders = reachable(('', ''), extend)
    states = reachable(norm(weighted(p,'')), lambda t,c:norm(compose(t,weighted(p,c))))
    for t, w in states.items():
        require(norm(weighted(p,w)) == t)
    for t, w in borders.items():
        require(summary(p,w,k,k)[:2] == t)
    return len(p),len(states),len(borders)

require(Counter(closure(p) for p in words(4)[1:]) == shape)
print('Normalized shapes and borders closed under both letters. 0101:', closure('0101'))
for n in range(1,51):
    require(occ('101','1010'*n)==2*n-1)
for b in good:
    tag = b.index(0)
    for (u,v),a in rows(b):
        require((0 if u else (1-tag if v else tag)) == a)


# Anchor access means querying the second report at a named first-side
# role using the SAME fixed bridge. No target value is read.
def anchor(b,j):
    return y[b[j]]
for b in good:
    require(anchor(b,0)==b.index(0))
def audit(b):
    return b.index(0) if b in good else 'local_collision'
for j in range(3):
    require(not recover([(anchor(b,j),audit(b)) for b in bridges]))
for b in bridges:
    receipt = {(0,1):0,(1,0):1,(1,1):'local_collision'}
    require(receipt[anchor(b,0),anchor(b,1)]==audit(b))
require(anchor((0,1,2),0)==0 and rows((1,0,2))[1]==((0,0),1))
print('Same-bridge anchors: one query with the good-bridge promise, two worst-case for a reusable three-way audit.')
print('PASS')
