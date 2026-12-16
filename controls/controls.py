#!/usr/bin/env python3
"""Exact-rational controls for the 4 core-only Relativity ports.
Evidence class: arithmetic sanity check / executable construction witness
(Fraction-exact, independent reimplementation of the ported definitions).
NOT a kernel check; the Lean build + axiom audit carry that class.
Mutant mode (--mutant) perturbs one expected value and must FAIL."""
import sys
from fractions import Fraction as F
from math import comb

MUT = "--mutant" in sys.argv
checks = []
def chk(name, cond):
    checks.append((name, bool(cond)))

# CosmologicalCouplingReplay
eff = lambda lam, kap: 2 * lam * kap
act = lambda lam, kap, K, V: K / (2 * kap) - lam * V
chk("cosmo.eff", eff(F(1,10), F(1,2)) == F(1,10))
chk("cosmo.act", act(F(1,10), F(1,2), 10, 20) == (9 if MUT else 8))
chk("cosmo.zero_iff_witness", act(F(3,7), F(2,5), eff(F(3,7),F(2,5))*11, 11) == 0)
chk("cosmo.mean", (3+4+5+6)/F(4) == F(9,2))
chk("cosmo.spread", [F(9,2)/v for v in (1, F(9,2), 9, 45)] == [F(9,2),1,F(1,2),F(1,10)])
chk("cosmo.aniso_mean", ((F(5)+2)+(F(5)-2)+5+5-4*5)/4 == 0)
chk("cosmo.aniso_sq", 2**2+(-2)**2 == 2*2**2 and 2*2**2 > 0)
chk("cosmo.sym10", 4*5//2 == 10 and 4*5//2-1 == 9)

# FieldEquationConstraintReplay
kin = lambda v, s2, s1: (1/v) * (s2 - F(1,2)*s1**2)
p = F(3,4)
chk("field.kin_null", kin(F(7,3), p*p+p*p, p+p) == 0)
chk("field.kin_neg", kin(F(7,3), 3*p*p, 3*p) == -F(3,2)*p*p/F(7,3) < 0)
chk("field.share", 4*(F(1,4)*F(9,5)) == F(9,5))
chk("field.twohinge", F(2,3)*F(5,7) + F(-2,3)*F(5,7) == 0 and 2*F(2,3)**2 > 0)
lam = (F(11,2)-F(3,2))/(2*F(4,3))
chk("field.lambda_underdet", F(3,2)-F(11,2)+2*lam*F(4,3) == 0)

# LossLedgerAssociativity (chooseCore = Pascal recurrence vs math.comb)
def choose_core(n,k):
    if k==0: return 1
    if n==0: return 0
    return choose_core(n-1,k-1)+choose_core(n-1,k)
chk("loss.choose_vs_comb", all(choose_core(n,k)==comb(n,k) for n in range(14) for k in range(n+2)))
chk("loss.simplex11", [comb(12,k+1) for k in (0,1,2,3,4,9)] == [12,66,220,495,792,66])
chk("loss.total_faces", 2**12-1 == 4095)
chk("loss.euler11", sum((-1)**k*comb(12,k+1) for k in range(11)) == 2)
ulp = lambda eps,a,b: a if (a>=1 and 0<b<eps) else a+b
chk("loss.dyadic", ulp(F(1,16),ulp(F(1,16),F(1,2),F(1,4)),F(1,8)) == F(7,8)
    and ulp(F(1,16),F(1,2),ulp(F(1,16),F(1,4),F(1,8))) == F(7,8))
chk("loss.nonassoc", ulp(F(1,8),ulp(F(1,8),1,F(1,16)),F(1,16)) == 1
    and ulp(F(1,8),1,ulp(F(1,8),F(1,16),F(1,16))) == F(9,8))
chk("loss.no_half_nat", all(n+n != 1 for n in range(1000)))
chk("loss.frame", (1*1-0*0, 0*0-(-1)*1, 1+1, 0+0) == (1,1,2,0))

# GravityProxyVsReggeSum
cm = lambda a,b,c: F(2*(a*b+a*c+b*c)-(a*a+b*b+c*c),16)
chk("grav.cm_right", cm(1,1,2) == F(1,4))
chk("grav.cm_equil", cm(2,2,2) == F(3,4))
chk("grav.proxy_sum", 6*cm(1,1,2)+4*cm(2,2,2) == F(9,2))
chk("grav.subcutoff", cm(1,1,2)*F(1,10**9) == F(1,4*10**9) != 0
    and abs(cm(1,1,2)*F(1,10**9)) < F(1,10**6))
chk("grav.defect_pos", (F(1,3)-F(1,4))**2 <= (2*F(1,16))**2)
chk("grav.defect_neg", not ((1-0)**2 <= (1*F(1,4))**2) and not (0 <= -1))
chk("grav.fan", 2-F(6,3) == 0 and 2-F(3,3) == 1 and (2-F(3,3))+3*(2-F(2,3)) == 5)
chk("grav.quat", F(3,5)**2+F(4,5)**2 == 1
    and F(-7,25)**2-F(24,25)**2 == F(-527,625) != 1)
chk("grav.simplex", [comb(3,k+1) for k in (0,1,2)] == [3,3,1]
    and [comb(5,k+1) for k in range(5)] == [5,10,10,5,1])
chk("grav.euler", 3-3+1 == 1 and 5-10+10-5+1 == 1)
chk("grav.gr2x", 4*F(7,3)/(F(3)**2*F(2)) == 2*(2*F(7,3)/(F(3)**2*F(2))))

failed = [n for n,ok in checks if not ok]
print(f"{len(checks)-len(failed)}/{len(checks)} exact controls pass; failed={failed}")
sys.exit(1 if failed else 0)
