#!/usr/bin/env python3
"""Exact controls for CoveringDescent (060). Int/Fraction only.
Classes: E exhaustive, W witness, S sanity."""
from fractions import Fraction
from itertools import product
if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

C={'E':0,'W':0,'S':0}
def chk(cls,cond):
    C[cls]+=1; assert cond
def K(rba,rcb,rca): return rba*rcb-rca
R=range(-2,3)
# Thm3.2 + Cor3.3 exhaustive triples/sections
for rba,rcb,rca in product(R,repeat=3):
    flat=K(rba,rcb,rca)==0
    allzero=True
    for sa,sb,sc in product(R,repeat=3):
        v=rba*(rcb*sc-sb)-(rca*sc-sa)+(rba*sb-sa)
        chk('E',v==K(rba,rcb,rca)*sc)
        allzero &= (v==0)
    chk('E',flat==allzero)
# flat coboundary iff: brute section search vs d1=0 (flat only)
for rba,rcb in product(R,repeat=2):
    rca=rba*rcb
    for gbc,gac,gab in product(range(-3,4),repeat=3):
        inimage=any(gbc==rcb*sc-sb and gac==rca*sc-sa and gab==rba*sb-sa
                    for sa,sb,sc in product(range(-6,7),repeat=3))
        chk('E',inimage==(rba*gbc-gac+gab==0))
# delta2 K=0, delta2 delta1 formula, d2 boundary exhaustive small
def d1(rba,rcb,tcb,tca,tba): return rba*tcb-tca+tba*rcb
def d2(rba,rdc,a,b,c,d): return rba*a-b+c-d*rdc
for rba,rcb,rca,rdc,rdb,rda in product(range(-1,2),repeat=6):
    chk('E',d2(rba,rdc,K(rcb,rdc,rdb),K(rca,rdc,rda),K(rba,rdb,rda),K(rba,rcb,rca))==0)
    for tdc,tcb,tba in product(R,repeat=3):
        v=d2(rba,rdc,d1(rcb,rdc,tdc,0,tcb),d1(rca,rdc,tdc,0,0),
             d1(rba,rdb,0,0,tba),d1(rba,rcb,tcb,0,tba))
        chk('E',v==K(rba,rcb,rca)*tdc-tba*K(rcb,rdc,rdb))
    for sc,sd in product(R,repeat=2):
        v=(rba*(K(rcb,rdc,rdb)*sd)-K(rca,rdc,rda)*sd
           +K(rba,rdb,rda)*sd-K(rba,rcb,rca)*sc)
        chk('E',v==K(rba,rcb,rca)*(rdc*sd)-K(rba,rcb,rca)*sc)
# normal form + gauge exhaustive
for hba,hcb,aba,acb,aca in product(R,repeat=5):
    hca=hba*hcb
    chk('E',K(hba+aba,hcb+acb,hca+aca)==hba*acb+aba*hcb+aba*acb-aca)
    chk('E',K(hba,hcb,hca+aca)==-aca)
for ga,rba,rcb,rca,hc in product(range(-2,3),repeat=5):
    for gb,hb in [(1,1),(-1,-1)]:
        chk('E',K(ga*rba*hb,gb*rcb*hc,ga*rca*hc)==ga*K(rba,rcb,rca)*hc)
# cokernel [2]: int image parity exhaustive, rat solution
for x in range(-50,51): chk('E',2*x!=1)
chk('W',2*Fraction(1,2)==1)
chk('W',Fraction(1,4)!=Fraction(1,6))
# weighted max: Fraction grid residuals sum1, bound holds; attainment; LS
for xn in range(-4,9):
  for yn in range(-4,9):
    x,y=Fraction(xn,4),Fraction(yn,4); z=1-x-y
    M=max(abs(x),2*abs(y),2*abs(z)); chk('E',M>=Fraction(1,2))
chk('W',max(Fraction(1,2),2*Fraction(1,4),2*Fraction(1,4))==Fraction(1,2))
chk('W',max(Fraction(2,3),2*Fraction(1,6),2*Fraction(1,6))==Fraction(2,3))
for xn in range(-6,13):
  for yn in range(-6,13):
    x,y=Fraction(xn,2),Fraction(yn,2); z=6-x-y
    chk('E',x*x+4*y*y+4*z*z>=24)
chk('W',16+4+4==24)
# residual-6 positive detection + flat clean
chk('W',d2(2,0,d1(3,0,1,0,0),d1(0,0,1,0,0),d1(2,0,0,0,0),d1(2,3,0,0,0))==6)
chk('S',K(2,3,6)==0 and K(2,3,0)==6)
print(C,'TOTAL',sum(C.values()),'all passed')
