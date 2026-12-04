"""Verify the forced-ray certificates using Python integers and rational arithmetic."""
import argparse
import gzip
import hashlib
import json
import struct
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**8
DEN = 192
CENTER = (128, 14, 0, 126, 114)
HALF = (15, 16, 29, 13, 11)
PI_UP = Fraction(355, 113)

def require(condition, message):
    if not condition:
        raise ValueError(message)

def ceil_sqrt(n):
    return 0 if n == 0 else 1 + isqrt(n - 1)

def cap_floor():
    lower = 6 - 2 * Fraction(22, 7)**2 * sum(Fraction(2*h, DEN)**2 for h in HALF)
    require(lower > 0 and lower**2 > 6, "unsafe cap")
    return lower**2 / 36

def wrapped(x):
    return (x + DEN//2) % DEN - DEN//2

def inside(bin_):
    return all(abs(wrapped(x-c)) + 1 <= h for x, c, h in zip(bin_, CENTER, HALF))

def qdistance(u, v):
    delta = [wrapped(a-b) for a,b in zip(u,v)]
    return 6*sum(d*d for d in delta) - sum(delta)**2

def arctan_bounds(inv):
    terms = [Fraction((-1)**j, (2*j+1)*inv**(2*j+1)) for j in range(15)]
    return sum(terms[:-1]), sum(terms)

def cosine_lower_bounds():
    a,b = arctan_bounds(5)
    c,d = arctan_bounds(239)
    # Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    require(16*b-4*c < PI_UP < Fraction(22,7), "pi upper bound")
    require(2*PI_UP*95/DEN < 16*a-4*d, "Taylor argument crosses pi")
    lo = []
    for k in range(DEN):
        j = min(k, DEN-k)
        if j == DEN//2:
            lo.append(-SCALE)
            continue
        t = 2*PI_UP*j/DEN
        # Truncation at degree 22 ends on a negative term.
        p = sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(12))
        lo.append((SCALE*p)//1)
    return lo

LOW = cosine_lower_bounds()
PAIRS = tuple(combinations(range(6),2))

@dataclass(frozen=True)
class Label:
    center: tuple
    radius: int  # upper bound for SCALE * (sqrt(q_max)+sqrt(29))
    color: int

def nonorthogonal(a, b):
    """First-order separation, with rounding in the conservative direction."""
    theta = (0,) + tuple(x-y for x,y in zip(a.center,b.center))
    lower = 6*SCALE + 2*sum(LOW[(theta[i]-theta[j])%DEN] for i,j in PAIRS)
    # sqrt(6) cancels between the norm radii and the Lipschitz bound.
    num = 2*PI_UP.numerator*(a.radius+b.radius)
    denom = PI_UP.denominator*DEN*SCALE
    return lower*denom**2 > SCALE*num**2

def read_labels(bins, owners, colors):
    require(len(bins)%5 == 0 and bins and all(k<DEN and k%2 for k in bins),"invalid bin midpoints")
    points = list(struct.iter_unpack("5B",bins))
    require(len(set(points))==len(points), "repeated bin")
    require(len(owners)%2==0 and 0<len(colors)<=65535 and all(c<5 for c in colors),"malformed label data")
    outside = [p for p in points if not inside(p)]
    require(len(outside)*2 == len(owners),"incomplete exterior cover")
    centers = [None]*len(colors)
    maxima = [0]*len(colors)
    for point,(j,) in zip(outside,struct.iter_unpack("<H",owners)):
        require(j<len(colors),"out-of-range label")
        if centers[j] is None:
            centers[j] = point
        maxima[j] = max(maxima[j],qdistance(point,centers[j]))
    require(all(c is not None for c in centers),"unused label")
    ball = ceil_sqrt(29*SCALE**2)
    labels = [Label(c,ceil_sqrt(m*SCALE**2)+ball,k) for c,m,k in zip(centers,maxima,colors)]
    return labels,len(points)-len(outside)

def audit(bins, owners, colors):
    labels,inside_count = read_labels(bins, owners, colors)
    pairs = 0
    for i,a in enumerate(labels):
        for j in range(i+1):  # Includes self-label pairs.
            b = labels[j]
            if a.color == b.color:
                require(nonorthogonal(a,b),f"uncertified same-color pair {j},{i}")
                pairs += 1
    return {"bins":len(bins)//5,"inside":inside_count,"labels":len(labels),
            "color_sizes":[colors.count(i) for i in range(5)],
            "monochromatic_pairs":pairs}

def read_seed_inputs(directory, seed, row):
    blobs = []
    for key,suffix in [("bins","bins.gz"),("owners","owners.gz"),("colors","colors")]:
        data=(directory/f"{seed}.{suffix}").read_bytes()
        raw = gzip.decompress(data) if suffix.endswith(".gz") else data
        require(hashlib.sha256(raw).hexdigest()==row["sha256"][key],f"{seed} {key} digest")
        blobs.append(raw)
    return tuple(blobs)

def read_seed(directory, seed):
    manifest = json.loads((directory/"results.json").read_text())
    row = manifest["seeds"][str(seed)]
    result=audit(*read_seed_inputs(directory,seed,row))
    require(result==row["checked"],f"{seed} result differs")
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds",nargs="*",type=int)
    args=parser.parse_args()
    directory=HERE/"data"
    manifest=json.loads((directory/"results.json").read_text())
    require(str(cap_floor())==manifest["squared_overlap_floor"],"overlap floor")
    for seed in args.seeds or sorted(map(int,manifest["seeds"])):
        print(seed,json.dumps(read_seed(directory,seed),sort_keys=True))

if __name__=="__main__":
    main()
