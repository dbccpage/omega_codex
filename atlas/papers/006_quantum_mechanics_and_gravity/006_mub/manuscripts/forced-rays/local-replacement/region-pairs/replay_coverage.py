"""Replay continuous 5D ray coverage on the two pinned Fourier--Dita collars."""
import argparse
from fractions import Fraction as F
from functools import cache
import hashlib
import json
from math import isqrt
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PIN = "68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f"
SOURCES = {
    "fm/lean/Math/MUB/ReflectedSlices.lean": "e68407230b1514e2751aa7d92bcd7fc9d1ef5b72dca48abeee365e0469d32e76",
    "fm/lean/Math/MUB/dita_torus_lean_slice.json": "83f64f57ee0efd4088e00d29e1b5637630997937516da3c102cfbeb1459edccf",
    "code/rust/math/mub/dita_fourier_tile.json": "4c8d47b37b6ad0d7d7008753889aa461268e52bc783cc721d275f0d9288d8074",
}
H = 1 << 20
EPS = F(3, 2000)
FOURIER_RADIUS = F(1, 200)
ORIGIN = ((F(0), F(0)), (F(0), F(0)))
TILES = {
    "reflected": ((F(-7,128),F(-5,96)), (F(11,96),F(15,128))),
    "near": ((F(-1,4096),F(0)), (F(0),F(1,4096))),
}


def repo_file(repo, relative):
    path = repo / relative
    if path.name == "dita_fourier_tile.json" and not path.exists():
        return repo / "code/rust/math/mub_n6_cover/tests/fixtures/dita_fourier_tile.json"
    return path


def inputs(folder, repo):
    if not folder and not repo:
        repo = next((p for p in HERE.parents if all(repo_file(p, q).is_file() for q in SOURCES)), None)
        if repo is None:
            raise ValueError("use --inputs DIR or --repo ROOT to locate the three public files")
    result = {}
    for q, digest in SOURCES.items():
        file = folder/Path(q).name if folder is not None else repo_file(repo, q)
        raw = file.read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError("wrong pinned input " + str(file))
        result[Path(q).name] = raw
    return result


def ceil_sqrt(n):
    r = isqrt(n)
    return r + (r*r != n)


def neg(x):
    return -x[1], -x[0]


def plus(x,y):
    return x[0]+y[0], x[1]+y[1]


def product(x,y):
    v = [a*b for a in x for b in y]
    return min(v), max(v)


def complex_product(z,w):
    a,b=z
    c,d=w
    return plus(product(a,c),neg(product(b,d))), plus(product(a,d),product(b,c))


@cache
def cosine(k,n,p):
    """Integer endpoints for p cos(2 pi k/n), with a power-of-two n and p."""
    if k<0 or k>=n:
        return cosine(k%n,n,p)
    if k==0:
        return p,p
    if 2*k==n:
        return -p,-p
    if k*2>n:
        return cosine(n-k,n,p)
    if 4*k==n:
        return 0,0
    if 4*k>n:
        return neg(cosine(n//2-k,n,p))
    if k%2==0:
        return cosine(k//2,n//2,p)
    lo,hi = cosine(k,n//2,p)
    return isqrt(p*(p+lo)//2), ceil_sqrt((p*(p+hi)+1)//2)


def phase(lo,hi,n,p):
    """Integer rectangles for p exp(2 pi i t) on a closed [lo/n,hi/n] in [0,1]."""
    if not 0<=lo<=hi<=n or n%4:
        raise ValueError("invalid closed dyadic arc")
    c = cosine(lo,n,p),cosine(hi,n,p)
    s = cosine(n//4-lo,n,p),cosine(n//4-hi,n,p)
    return ((-p if lo<=n//2<=hi else min(v[0] for v in c),
             p if lo==0 or hi==n else max(v[1] for v in c)),
            (-p if lo<=3*n//4<=hi else min(v[0] for v in s),
             p if lo<=n//4<=hi else max(v[1] for v in s)))


def cube_roots(p):
    w=(isqrt(3*p*p)//2,(ceil_sqrt(3*p*p)+1)//2)
    return [((p,p),(0,0)),((-p//2,-p//2),w),((-p//2,-p//2),neg(w))]


def padded(box, radius=EPS):
    return (H*(box[0]-radius)).__floor__(), (H*(box[1]+radius)).__ceil__()


def fourier_centered_references():
    """The full entrywise Fourier box at radius 1/200, in the deposited gauge."""
    p = 1 << 80
    roots = cube_roots(p)
    columns = []
    for c in range(6):
        column = []
        for r in range(6):
            re, im = roots[r*c % 3]
            if c >= 3 and r >= 3:
                re, im = neg(re), neg(im)
            coords = [tuple(F(x, p) for x in component) for component in (re, neg(im))]
            column.append(padded(coords[0], FOURIER_RADIUS) + padded(coords[1], FOURIER_RADIUS))
        columns.append(column)
    return columns


def near_references(bits):
    """Conjugate collar boxes in column,row order, C_{cr} containing conjugate(H_rc)."""
    p=1<<bits
    cs,ss=phase(0,1,4096,p)
    omega=cube_roots(p)
    cols=[]
    for c in range(6):
        col=[]
        for r in range(6):
            j,k=r%3,c%3
            z=omega[j*k%3]
            den=p
            if c>=3 and j:
                # The row class j=1 uses a in [-1/4096,0], j=2 uses b in [0,1/4096].
                z=complex_product((cs,neg(ss) if j==1 else ss),z)
                den=p*p
            re,im=[tuple(F(t,den) for t in pair) for pair in z]
            if c>=3 and r>=3:
                re,im=neg(re),neg(im)
            col.append(padded(re)+padded(neg(im)))
        cols.append(col)
    return cols


def reflected_references(source):
    block=source.decode().split("def sliceHconj :",1)[1].split("/--",1)[0]
    rows=re.findall(r"\| (\d), (\d) => ⟨⟨(-?\d+), (-?\d+)⟩, ⟨(-?\d+), (-?\d+)⟩⟩",block)
    if [(int(c),int(r)) for c,r,*_ in rows]!=[(c,r) for c in range(6) for r in range(6)]:
        raise ValueError("incorrect column-major reflected collar")
    return [[tuple(map(int,z[2:])) for z in rows[6*c:6*c+6]] for c in range(6)]


def exact_collar_slack(tile, refs, parameters=None, radius=EPS):
    """Independently enclose the actual phases before the rectangular perturbation."""
    parameters = TILES[tile] if parameters is None else parameters
    p,n=1<<80,4096
    omega=cube_roots(p)
    def point(t):
        # Write k/(3n) = u/n + v/3 mod 1 by the Chinese remainder theorem.
        k=t*(3*n)
        if k.denominator!=1:
            raise ValueError("unexpected non-grid endpoint")
        k=k.numerator
        v=(k*pow(n,-1,3))%3
        u=((k-n*v)//3)%n
        z=(cosine(u,n,p),cosine(n//4-u,n,p))
        return [tuple(F(x,p*p) for x in a) for a in complex_product(z,omega[v])]
    def arc(a,b):
        left,right=point(a),point(b)
        def has(f):
            return (a-f).__ceil__()<=(b-f).__floor__()
        out=[]
        for i,(minimum,maximum) in enumerate(((F(1,2),F(0)),(F(3,4),F(1,4)))):
            lo=F(-1) if has(minimum) else min(left[i][0],right[i][0])
            hi=F(1) if has(maximum) else max(left[i][1],right[i][1])
            out.append((lo,hi))
        return out
    slacks=[]
    for c in range(6):
        for r in range(6):
            j,k=r%3,c%3
            offset=F(j*k,3)+(F(1,2) if c>=3 and r>=3 else F(0))
            a,b=parameters[j-1] if c>=3 and j else (F(0),F(0))
            # Conjugation negates and reverses the full phase interval.
            z=arc(-offset-b,-offset-a)
            for i,box in enumerate(z):
                lo,hi=padded(box, radius)
                ref=refs[c][r]
                slacks.extend([lo-ref[2*i],ref[2*i+1]-hi])
    if len(slacks)!=144 or min(slacks)<0:
        raise ValueError("collar boxes fail independent endpoint/extremum calculation")
    return [min(slacks),max(slacks)]


def rectangle(node):
    return F(node["lo_num"]+"/"+node["lo_den"]), F(node["hi_num"]+"/"+node["hi_den"])


def load_labels(tile, source):
    tree=json.loads(source)["tree"]
    leaf=(tree if tile=="near" else tree["Split"]["left"])["Leaf"]
    if tuple(map(rectangle,leaf["box_bounds"]))!=TILES[tile]:
        raise ValueError("incorrect parameter tile")
    w=leaf["witness"]
    labels=[[rectangle(z) for z in lab["bounds"]] for lab in w["labels"]]
    if w["label_count"]!=len(labels) or len(labels)!=(51 if tile=="reflected" else 68):
        raise ValueError("incorrect label count")
    for label in labels:
        if len(label)!=5:
            raise ValueError("incorrect label dimension")
        for lo,hi in label:
            if not 0<=lo<hi<=1 or hi-lo>F(1,8):
                raise ValueError("a label fails self-exclusion")
    return labels


def write_input(target, labels, refs, depth=12):
    grid=1<<depth
    with target.open("w",encoding="ascii") as out:
        print(depth,20,len(labels),file=out)
        for col in refs:
            for rect in col:
                print(*rect,file=out)
        for lab in labels:
            vals=[x*grid for interval in lab for x in interval]
            if any(v.denominator!=1 for v in vals):
                raise ValueError("grid does not represent the label bounds")
            print(*(int(v) for v in vals),file=out)
        for i in range(1,2*grid):
            lev=i.bit_length()-1
            a=(i-(1<<lev))<<(depth-lev)
            re,im=phase(a,a+(1<<(depth-lev)),grid,H)
            print(*re,*im,file=out)


def check_one(exe,work,name,tile,refs,labels,parameters=None,radius=EPS):
    slack=exact_collar_slack(tile,refs,parameters,radius)
    target=work/(name+".txt")
    write_input(target,labels,refs)
    run=subprocess.run([str(exe),str(target)],check=True,text=True,capture_output=True)
    ans=json.loads(run.stdout)
    if any(t<=0 for t in ans["hits_by_label"]) or len(ans["hits_by_label"])!=len(labels):
        raise ValueError("a deposited label received no terminal")
    ans["collar_endpoint_slack_range"]=slack
    ans["largest_label_width"]=str(max(hi-lo for lab in labels for lo,hi in lab))
    return ans


def negative_controls(exe,work,labels,refs):
    # At total depth 45 the reflected proof still has an unresolved leaf.
    path=work/"shallow.txt"
    write_input(path,labels,refs,depth=9)
    run=subprocess.run([str(exe),str(path)],text=True,capture_output=True)
    if run.returncode==0 or "unresolved closed cell at depth 45" not in run.stderr:
        raise ValueError("shallower depth guard failed")
    # A filter that silently drops a possible label would invalidate coverage.
    path=work/"missing.txt"
    write_input(path,labels[:1]+labels[2:],refs)
    run=subprocess.run([str(exe),str(path)],text=True,capture_output=True)
    if run.returncode==0 or "unresolved closed cell" not in run.stderr:
        raise ValueError("removed-label control failed")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--inputs",type=Path,help="directory containing the three canonical source basenames")
    group.add_argument("--repo",type=Path,help="checkout with the three pinned source paths")
    parser.add_argument("--output",type=Path,help="write the verified report to this path")
    args=parser.parse_args()
    sources=inputs(args.inputs,args.repo)
    ref=reflected_references(sources["ReflectedSlices.lean"])
    reflected=load_labels("reflected",sources["dita_torus_lean_slice.json"])
    near=load_labels("near",sources["dita_fourier_tile.json"])
    # For both turn parameters in [-1/2048,1/2048], |exp(2πit)-1| ≤ 2π|t|.
    if EPS + 2*F(22,7)/2048 >= FOURIER_RADIUS:
        raise ValueError("symmetric parameter square exceeds the Fourier-centered collar")
    with TemporaryDirectory() as d:
        work=Path(d)
        exe=work/"coverage"
        subprocess.run([os.getenv("CXX","c++"),"-O3","-std=c++17",str(HERE/"coverage.cpp"),"-o",str(exe)],check=True)
        reports = {
            "reflected":check_one(exe,work,"reflected","reflected",ref,reflected),
            "near":check_one(exe,work,"near","near",near_references(80),near),
            "near_20_bit_collar":check_one(exe,work,"near_20_bit_collar","near",near_references(20),near),
            "fourier_centered":check_one(exe,work,"fourier_centered","near",fourier_centered_references(),
                                        near,ORIGIN,FOURIER_RADIUS),
        }
        negative_controls(exe,work,reflected,ref)
    for key,data in reports.items():
        print(f"{key}: {data['excluded']:,} excluded, {data['contained']:,} contained, "
              f"maximum total depth {data['max_total_depth']}, closed volume 1")
    report={"source_commit":PIN,"reports":reports}
    expected=json.loads((HERE/"coverage-results.json").read_text())
    if report!=expected:
        raise ValueError("full replay differs from the stored per-label and per-depth results")
    if args.output:
        args.output.write_text(json.dumps(report,indent=2)+"\n")
    print("PASS")


if __name__=="__main__":
    main()
