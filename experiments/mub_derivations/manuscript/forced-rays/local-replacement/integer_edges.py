"""Integer edge bounds from Jeremy H. Carroll’s five-seed replay."""
import math
from fractions import Fraction as F
import numpy as np
from verify import require

DEN = 192
Q = 16384
RUNIT = 1000000

def ceildiv(a,b):
    return (a+b-1)//b

def sqrtup(x):
    return math.isqrt(x) + int(math.isqrt(x)**2 != x)

def phase_table():
    # Each integer entry differs from Q times the exact sin/cos by <= 1.
    # On [0, pi/2], combine a rational interval for pi with a Taylor bound.
    # For the tighter error below use Machin's identity with alternating series.
    def atan_bounds(k):
        terms = [F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(10)]
        return sum(terms), sum(terms[:-1])
    lo5,hi5=atan_bounds(5)
    lo239,hi239=atan_bounds(239)
    pi_lo,pi_hi=16*lo5-4*hi239,16*hi5-4*lo239
    require(pi_hi < F(355,113), "pi enclosure")
    quarter=[]
    for i in range(48):
        x=2*pi_lo*i/DEN
        err=2*(pi_hi-pi_lo)*i/DEN + x**17/math.factorial(17)
        c=sum((-1)**j*x**(2*j)/math.factorial(2*j) for j in range(9))
        s=sum((-1)**j*x**(2*j+1)/math.factorial(2*j+1) for j in range(8))
        a,b=round(c*Q),round(s*Q)
        require(abs(a-c*Q)+err*Q<=1 and abs(b-s*Q)+err*Q<=1,"phase interval")
        quarter.append((a,b))
    return np.array(quarter+[(-b,a) for a,b in quarter]+[(-a,-b) for a,b in quarter]+[(b,-a) for a,b in quarter],dtype=np.int64)

def make_clusters(bins):
    remaining=bins
    centers=[]; radii=[]
    # Centers use five phases; prepend zero and subtract the mean for the Euclidean norm.
    # The squared centered bin displacement is at most 29/(6*192**2).
    denominator=6*DEN**2
    bin_upper=sqrtup(ceildiv(29*RUNIT**2,denominator))
    while len(remaining):
        c=remaining[0]
        delta=(remaining-c+DEN//2)%DEN-DEN//2
        norm_num=6*np.sum(delta*delta,axis=1)-np.sum(delta,axis=1)**2
        take=2500*norm_num<=denominator
        centers.append(c)
        radii.append(bin_upper+sqrtup(ceildiv(int(norm_num[take].max())*RUNIT**2,denominator)))
        remaining=remaining[~take]
    return np.array(centers),np.array(radii,dtype=np.int64)

def possible_orthogonality(centers,radii,table):
    n=len(centers)
    c=np.column_stack([np.zeros(n,dtype=np.int64),centers])
    rows=[]
    for i in range(n):
        v=table[(c[i]-c)%DEN]
        x,y=v[:,:,0],v[:,:,1]
        sx,sy=x.sum(1),y.sum(1)
        # The proposal may use floating point; only its checked integer length enters the tests.
        length=np.maximum(np.hypot(sx,sy),1)
        wx=np.rint(1000*sx/length).astype(np.int64)
        wy=np.rint(1000*sy/length).astype(np.int64)
        W=1002
        require(np.all(wx*wx+wy*wy<=W*W),"direction out of range")
        error=np.abs(wx)+np.abs(wy)
        dot=wx*sx+wy*sy-6*error
        gradient=np.abs(-wx[:,None]*y+wy[:,None]*x)+error[:,None]
        g2=np.sum(gradient*gradient,axis=1)
        g=np.sqrt(g2).astype(np.int64)+1
        require(np.all(g*g>=g2),"gradient upper bound")
        R=radii[i]+radii
        # Taylor: |exp(it)-1-it| <= t**2/2. Direct: |exp(it)-1| <= |t|.
        linear=ceildiv(710*R*g,113*RUNIT)
        quadratic=ceildiv(20*R*R*W*Q,RUNIT**2)
        direct=ceildiv(710*R*245*W*Q,113*100*RUNIT)
        possible=dot<=np.minimum(linear+quadratic,direct)
        require(not possible[i],"same region could contain orthogonal rays")
        rows.append(int.from_bytes(np.packbits(possible,bitorder="little").tobytes(),"little"))
    return rows
