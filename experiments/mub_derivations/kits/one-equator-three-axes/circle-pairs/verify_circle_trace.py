"""Bound the physical trace cubed for a third ray at exceptional circle phases."""
from pathlib import Path
import sys,itertools,json,hashlib,math
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'strongest'))
import verify_trace_cubic as cube
from verify_trace_cubic import linear,pp,np,matrix,trace_covector,residual_cube,S
sys.path.insert(0,str(here.parents[3]/'2026-11-28/pap/work/jpa-triple-pair'))
import certify_pair_no_third as ints
B=ints.box;D=ints.S
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def cm(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def neg(z):return -z[0],-z[1]
def bar(z):return z[0],-z[1]
def re(x):return (x,B(0))
def roots():
    q=ints.Box(D//4,D//4);a=B(6).sqrt();b=B(2).sqrt()
    t=((a+b)*q,(a-b)*q);r=[re(B(1))]
    for _ in range(23):r.append(cm(r[-1],t))
    return r
root=roots()
def bra(m,l,s,k):
    f,u=root[6*m],root[k%24]
    w=neg(cm(cm(f,f),root[16 if l==0 else 0]))
    h=[f,u,cm(w,bar(u))]
    one,zero,i=root[0],re(B(0)),root[6];n=re(B(2).sqrt()*ints.Box(D//2,D//2))
    d=cm(i,n);a=[zero,d,d] if s==1 else [zero,neg(d),neg(d)]
    b=[one,d,neg(d)];c=[one,neg(d),d]
    qa=[];qb=[]
    for j in range(3):
        aa=cm(h[j],a[j])
        qa.extend([aa,cm(cm(h[j],root[(6*l)%24]),c[j])])
        qb.extend([cm(cm(h[j],root[(-6*l)%24]),b[j]),neg(aa)])
    return [[*map(bar,qa),*qb],[*map(lambda z:neg(bar(z)),qb),*qa]]
def exact_bras(l,s,k):
    mat=bra(0,l,s,k)+bra(1,l,s,k+6)
    def rnd(v):
        b=(v.lo+v.hi)*S//(2*D)
        assert max(abs(b*D-v.lo*S),abs(b*D-v.hi*S))<2*D
        return b
    return tuple(np.array([[rnd(z[d]) for z in row] for row in mat],dtype=object) for d in [0,1])
def test(A,meas):
    # Each of 96 real entries is enclosed within 2/S, so the matrix Frobenius error is <20/S.
    up=linear.up
    W,ew,nw=linear.exact_kernel(A,20)
    H=linear.form(W,meas);dh=45*up(ew,2*nw+ew)+200000
    rows=pp.select(linear.floating(H),16)
    V,ev,nv=linear.exact_kernel(tuple(h[rows] for h in H),dh)
    assert ew<S//10 and ev<S//10
    T=trace_covector(W,V);tf=linear.floating(T).ravel()
    dt=3*(up(up(ew,2*nw+ew),nv+ev)+up(up(nw,nw),ev))+100
    assert 2*dt<S//2
    Q=linear.quadratic(V)
    k=V[0].shape[1];l,r=np.triu_indices(k)
    Q=tuple(Z*np.where(l==r,1,2) for Z in Q)
    qe=2*(3*up(ev,2*nv+ev)+2*max(Q[0].shape))
    mac=matrix(linear.floating(Q),k,3)
    pc=np.array([math.prod(tf[list(d)])*(6//math.prod(math.factorial(d.count(t)) for t in set(d))) for d in itertools.combinations_with_replacement(range(k),3)])
    coeff=np.linalg.lstsq(mac.T,pc,rcond=1e-9)[0].reshape(k,Q[0].shape[0])
    L=linear.quant(coeff);size=linear.nf(L);rem=residual_cube(T,L,Q,k)
    bound=8*(rem+up(size,qe))
    assert bound<S//8,(bound/S,qe/S,size/S)
    return dict(rows=rows,k=k,ew=ew,ev=ev,trace_error=dt,quad_error=qe,cube_upper=bound,residual=rem)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    M=linear.exact_measurements();cases=[]
    phases=range(24) if '--all24' in sys.argv else [0]
    for l,s,k in itertools.product(range(2),(1,-1),phases):
        cases.append(dict(l=l,s=s,phase=k,**test(exact_bras(l,s,k),M)))
    print(json.dumps(dict(status='PASS',scale=S,physical_cube_lower=S//8,max_implied_cube_upper=max(x['cube_upper'] for x in cases),cases=cases,
              input_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),Path(linear.__file__),Path(cube.__file__),Path(ints.__file__)]}),separators=(',',':')))
