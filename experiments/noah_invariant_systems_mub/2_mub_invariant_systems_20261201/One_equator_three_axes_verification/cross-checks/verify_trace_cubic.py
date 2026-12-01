"""Certify that no normalized quaternionic projector extends any selected isolated pair."""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from pluecker_diag import HERE, pp, np, matrix
import verify_pluecker as linear
S=linear.S


def trace_covector(W,V):
    p,q=pp.I,pp.J
    a,b=W
    x,y=linear.cp(a[:6,p],b[:6,p],a[6:,q],b[6:,q])
    z,w=linear.cp(a[:6,q],b[:6,q],a[6:,p],b[6:,p])
    T=tuple(t.sum(axis=0).reshape(1,-1)//S for t in (x-z,y-w))
    return linear.mul(T,V)


def residual_cube(T,L,Q,k):
    # Exact numerator of trace^3 minus sum_{l,r} L[l,r] z_l Q[r](z),
    # relative to the common denominator S^3.
    a,b=T[0][0],T[1][0]
    coeff=(L[0]@Q[0]-L[1]@Q[1],L[0]@Q[1]+L[1]@Q[0])
    lookup={d:i for i,d in enumerate(itertools.combinations_with_replacement(range(k),2))}
    n2=0
    for d in itertools.combinations_with_replacement(range(k),3):
        i,j,l=d;v,w=linear.cp(a[i],b[i],a[j],b[j]);v,w=linear.cp(v,w,a[l],b[l])
        multi=6//math.prod(math.factorial(d.count(t)) for t in set(d))
        v,w=v*multi,w*multi
        for t in set(d):
            rem=list(d);rem.remove(t);idx=lookup[tuple(rem)]
            v-=S*coeff[0][t,idx];w-=S*coeff[1][t,idx]
        n2+=int(v*v+w*w)
    # Outward coefficient Euclidean error in 1/S units.
    return (math.isqrt(n2)+1+S*S-1)//(S*S)


def one(A,meas):
    up=linear.up
    W,ew,nw=linear.exact_kernel(A,S//10**9)
    H=linear.form(W,meas)
    dh=45*up(ew,2*nw+ew)+200000
    sel=pp.select(linear.floating(H),17)
    V,ev,nv=linear.exact_kernel(tuple(h[sel] for h in H),dh)
    assert ew<S//10 and ev<S//10
    # From each proposal Gram defect <1/100, sigma_min of W',V' >.89;
    # hence ||z|| < .89^-3 < 2 for a normalized true Pluecker ray.
    T=trace_covector(W,V);tf=linear.floating(T).ravel()
    dt=3*(up(up(ew,2*nw+ew),nv+ev)+up(up(nw,nw),ev))+100
    assert 2*dt<S//2   # the true physical trace is exactly one
    Q=linear.quadratic(V)
    k=V[0].shape[1];l,r=np.triu_indices(k)
    Q=tuple(A*np.where(l==r,1,2) for A in Q)
    quad_err=2*(3*up(ev,2*nv+ev)+2*max(Q[0].shape))
    mac=matrix(linear.floating(Q),k,3)
    pc=np.array([math.prod(tf[list(d)])*(6//math.prod(math.factorial(d.count(t)) for t in set(d)))
                for d in itertools.combinations_with_replacement(range(k),3)])
    coeff=np.linalg.lstsq(mac.T,pc,rcond=1e-9)[0].reshape(k,Q[0].shape[0]);L=linear.quant(coeff)
    norm=linear.nf(L);rem=residual_cube(T,L,Q,k)
    # For true Pluecker coordinates exact quadrics vanish and ||z||<2.
    # The vector of degree-d unweighted monomials has norm <= ||z||^d.
    bound=8*(rem+up(norm,quad_err))
    assert bound<S//8,(float(bound/S),float(quad_err/S),float(norm/S))
    return dict(rows=sel,k=k,clock_basis_error=ew,restriction_basis_error=ev,trace_covector_error=dt,
                quadric_error=quad_err,multiplier_norm=norm,polynomial_coefficient_residual=rem,cube_upper_scaled=bound)


def main(limit):
    from fractions import Fraction as F
    datafile=pp.OLD/'expanded-centers.json';priorfile=pp.OLD/'expanded-graph-receipt.json'
    data=json.loads(datafile.read_bytes());prior=json.loads(priorfile.read_bytes())
    assert data['denominator']==S and F(prior['maximum_image_radius_rounded_up'])<F(1,10**10)
    assert prior['exact_isolated_roots_in_disjoint_boxes']==384
    edges=linear.known_edges(data)
    profile=pp.HERE/'pluecker-probes.json';allrows=json.loads(profile.read_bytes())
    assert len(edges)==816 and {(i,j) for i,j,*_ in allrows}==edges
    target=[(i,j) for i,j,n,*_ in allrows if n==11];assert len(target)==len(set(target))==192
    # Build paired measurement bra coordinates directly from the integer root boxes.
    nodes=np.array(data['centers'],dtype=np.int64).reshape(-1,5,4)
    raw=np.zeros((len(nodes),6,4),dtype=np.int64);raw[:,0,0]=S;raw[:,1:,:]=nodes
    a,b,c,d=(raw[:,:,i] for i in range(4))
    real=np.stack([np.concatenate((a,c),axis=-1),np.concatenate((-c,a),axis=-1)],axis=1).astype(object)
    imag=np.stack([np.concatenate((-b,d),axis=-1),np.concatenate((d,b),axis=-1)],axis=1).astype(object)
    meas=linear.exact_measurements();out=[]
    for i,j in target[:limit]:
        z=one((real[[i,j]].reshape(4,12),imag[[i,j]].reshape(4,12)),meas)
        out.append(dict(pair=[i,j],**z))
        if len(out)%32==0: print('verified',len(out),'of',len(target),flush=True)
    fields=[Path(__file__),HERE/'pluecker_diag.py',Path(linear.__file__),Path(pp.__file__),datafile,priorfile,profile,pp.OLD/'certify_graph.py']
    rec=dict(status='PASS',scale=S,pair_count=len(out),number_of_11_dimensional_cases=len(target),
             strict_physical_cube_lower_scaled=S//8, max_cube_upper_scaled=max(x['cube_upper_scaled'] for x in out),
             results=out,inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in fields})
    dest=HERE/('trace-cubic-receipt.json' if limit is None else 'trace-cubic-sample.json')
    dest.write_text(json.dumps(rec,indent=1))
    print('PASS',len(out),'physical lower',1/8,'implied upper',rec['max_cube_upper_scaled']/S,flush=True)


if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int);main(ap.parse_args().limit)
