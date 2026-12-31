#!/usr/bin/env python3
"""ANA000000001 — exact Benincasa-Dowker / Myrheim-Meyer moment check.

Accompanies ANA000000001-REPAIR-NOTE-2026-12-27.md. All moment arithmetic
uses fractions.Fraction (exact); floats appear only in the Gamma-function
table and the log-bias line. Run: python3 ANA000000001-PYTHON-MomentCheck.py
"""
from fractions import Fraction
import math

# 1. Verify 2D Benincasa-Dowker moments
a2_true = [-2, 4, -2]
m0_2_true = sum(a2_true)
m1_2_true = sum(a * (k + 1) for k, a in enumerate(a2_true))
print("2D true moments (m0, m1):", m0_2_true, m1_2_true)

a2_doc = [-2, 1]
print("2D doc layer moments (m0, m1):", sum(a2_doc), sum(a * (k+1) for k, a in enumerate(a2_doc)))
a2_doc_all = [2, -2, 1]
print("2D doc all-3 moments (m0, m1):", sum(a2_doc_all), sum(a * (k+1) for k, a in enumerate(a2_doc_all)))

# 2. Verify 4D Benincasa-Dowker moments
def poch_over_fact(alpha, k):
    res = Fraction(1, 1)
    for j in range(k):
        res *= (alpha + j)
    return res / math.factorial(k)

w_half = [poch_over_fact(Fraction(1,2), k) for k in range(4)]
w_one  = [poch_over_fact(Fraction(1,1), k) for k in range(4)]
w_3half = [poch_over_fact(Fraction(3,2), k) for k in range(4)]
print("w_half * 16:", [int(w*16) for w in w_half])
print("w_one:", [int(w) for w in w_one])
print("w_3half * 16:", [int(w*16) for w in w_3half])

a4_true = [-1, 9, -16, 8]
print("4D true moments (1/2, 1, 3/2):",
      sum(a*w for a, w in zip(a4_true, w_half)),
      sum(a*w for a, w in zip(a4_true, w_one)),
      sum(a*w for a, w in zip(a4_true, w_3half)))

a4_doc = [Fraction(-8), Fraction(16), Fraction(-64,3), Fraction(32,3)]
print("4D doc layer moments (1/2, 1, 3/2):",
      sum(a*w for a, w in zip(a4_doc, w_half)),
      sum(a*w for a, w in zip(a4_doc, w_one)),
      sum(a*w for a, w in zip(a4_doc, w_3half)))

# 3. Myrheim-Meyer ordering fraction
for d in [1, 2, 3, 4]:
    f_true = math.gamma(d+1) * math.gamma(d/2) / (2 * math.gamma(3*d/2))
    f_doc  = math.gamma(d+1) * math.gamma(d/2) / (4 * math.gamma(3*d/2))
    print(f"d={d}: true={f_true:.6f}, doc={f_doc:.6f}")

# 4. Brightwell-Gregory chain-volume bias at n=40, d=2 (c_2 = 2)
n = 40
d_est_naive = math.log(n) / math.log(2 * math.sqrt(n))
print(f"Naive log(40)/log(2*sqrt(40)) = {d_est_naive:.4f}")
