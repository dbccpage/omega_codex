"""Exact specializations for generic circle-pair nonextension of the fixed quartet."""
import hashlib,itertools,json,sys
from pathlib import Path
import numpy as np

P=241
zeta=next(i for i in range(2,P) if pow(i,24,P)==1 and pow(i,12,P)!=1 and pow(i,8,P)!=1)
two=pow(2,-1,P)
def zz(k):return pow(zeta,k%24,P)

def circle(label,phase,sg):
    m,l,s=label
    f=zz(sg*6*m);u=zz(sg*phase);w=-(zz(sg*16) if l==0 else 1)*f*f
    h=np.array([f,u,w*zz(-sg*phase)],dtype=np.int64)%P
    i=zz(sg*6);inv=(zz(3)+zz(-3))*two%P
    a=h*np.array([0,s*i*inv,s*i*inv])
    b=h*np.array([1,i*inv,-i*inv])*zz(-sg*6*l)
    c=h*np.array([1,-i*inv,i*inv])*zz(sg*6*l)
    return np.column_stack((a,c)).ravel()%P,np.column_stack((b,-a)).ravel()%P

def measurement(sg):
    a=list(np.eye(6,dtype=np.int64));b=list(np.zeros((6,6),dtype=np.int64))
    for t,c,e in itertools.product(range(3),range(3),[1,-1]):
        h=np.array([zz(sg*8*(t*r*r+c*r)) for r in range(3)])
        a.append(np.column_stack((h,e*[1,zz(6*sg),0][t]*h)).ravel())
        b.append(np.column_stack((np.zeros(3,dtype=np.int64),e*int(t==2)*h)).ravel())
    return np.array(a)%P,np.array(b)%P

def conjugate_frame(fun):
    a,b=fun(1);ac,bc=fun(-1)
    return np.stack([np.concatenate((ac,b),axis=-1),np.concatenate((-bc,a),axis=-1)],axis=-2)%P

def reduce_matrix(M):
    m=M.copy()%P
    pivots=[];sel=list(range(len(m)));r=0
    for j in range(m.shape[1]):
        ix=np.flatnonzero(m[r:,j])
        if not len(ix):continue
        k=r+int(ix[0]);sel[r],sel[k]=sel[k],sel[r]
        m[[r,k]]=m[[k,r]]
        m[r]=(m[r]*pow(int(m[r,j]),-1,P))%P
        vals=m[:,j].copy();vals[r]=0
        m=(m-vals[:,None]*m[r])%P
        pivots.append(j);r+=1
        if r==len(m):break
    return m,sel[:len(pivots)],pivots

def nullspace(M):
    m,rows,pivots=reduce_matrix(M)
    free=[j for j in range(m.shape[1]) if j not in pivots]
    W=np.zeros((m.shape[1],len(free)),dtype=np.int64)
    W[free,:]=np.eye(len(free),dtype=np.int64)
    W[pivots,:]=-m[:len(pivots),free]
    assert not np.any(M@W%P)
    return W%P,rows,pivots

pairs=list(itertools.combinations(range(8),2))
eqs=list(itertools.combinations(range(8),4))
measure=conjugate_frame(measurement)

def verify(labels,u,v):
    xx,yy=[conjugate_frame(lambda sg:circle(l,k,sg)) for l,k in zip(labels,(u,v))]
    W,_,p0=nullspace(np.concatenate((xx,yy)))
    assert W.shape==(12,8)
    cols=measure@W%P
    row=np.stack([cols[:,0,i]*cols[:,1,j]-cols[:,0,j]*cols[:,1,i] for i,j in pairs],axis=1)%P
    trace=row[:6].sum(axis=0)%P
    H=(np.vstack((6*row[:6],row[6:]))-trace).reshape(4,6,28)[:,:5].reshape(20,28)%P
    V,row1,p1=nullspace(H)
    n=V.shape[1]
    mon=list(itertools.combinations_with_replacement(range(n),2))
    idx={k:i for i,k in enumerate(pairs)};Q=[]
    for a,b,c,d in eqs:
        outer=lambda ab,cd:np.outer(V[idx[ab]],V[idx[cd]])
        pol=outer((a,b),(c,d))-outer((a,c),(b,d))+outer((a,d),(b,c))
        Q.append([pol[i,j]+(pol[j,i] if i!=j else 0) for i,j in mon])
    Q=np.array(Q)%P
    rref2,row2,p2=reduce_matrix(Q)
    tr=trace@V%P
    tr2=np.array([tr[i]*tr[j]*(2 if i!=j else 1) for i,j in mon])%P
    trace2=not np.any((tr2-tr2[p2]@rref2[:len(p2)])%P)
    cubic=None
    if len(p2)<len(mon):
        mon3=list(itertools.combinations_with_replacement(range(n),3))
        lookup={m:i for i,m in enumerate(mon3)}
        macaulay=np.zeros((len(row2)*n,len(mon3)),dtype=np.int64)
        for i in range(n):
            slots=[lookup[tuple(sorted((i,j,k)))] for j,k in mon]
            macaulay[i*len(row2):(i+1)*len(row2),slots]=Q[row2]
        rr3,r3,p3=reduce_matrix(macaulay)
        tr3=np.array([tr[i]*tr[j]*tr[k]*[0,1,3,6][len({i,j,k})] for i,j,k in mon3])%P
        trace3=not np.any((tr3-tr3[p3]@rr3[:len(p3)])%P)
        cubic=dict(rank=len(p3),needed=len(mon3),rows=r3,trace_power_in_span_mod_prime=trace3)
    return dict(labels=labels,phase_exponents=[u,v],linear_rank=len(p1),variables=n,quadratic_rank=len(p2),needed=len(mon),
                first_pivots=p0,linear_rows=row1,linear_pivots=p1,quadratic_rows=row2,cubic=cubic,trace_squared_in_span_mod_prime=trace2)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    values=[(0,0),(0,6),(0,1),(1,4)]
    if len(sys.argv)>1 and sys.argv[1]=='grid':values=list(itertools.product(range(24),repeat=2))
    results=[]
    for l,s,t in itertools.product(range(2),(1,-1),(1,-1)):
        for u,v in values:results.append(verify([(0,l,s),(1,l,t)],u,v))
    generic=[o for o in results if o['phase_exponents']==[0,0]]
    assert len(generic)==8 and all(r['linear_rank']==20 and r['quadratic_rank']==r['needed']==36 for r in generic)
    out=dict(status='PASS',prime=P,zeta24=zeta,grid_points=len(results),certified_points=sum(r['quadratic_rank']==r['needed'] or r['cubic']['rank']==r['cubic']['needed'] for r in results),cases=results,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(out,separators=(',',':')))
