# SPDX-License-Identifier: Apache-2.0
"""Replay the pure T0 wall, its mixed-state countermodel and the external PSD certificate."""
from contextlib import redirect_stdout
from fractions import Fraction
from itertools import product
import os
from pathlib import Path

import isolated_locus
import product_ceilings
import published_ratios as published


def reduce120(coeffs):
    # Phi_120(x) = x^32 + x^28 - x^20 - x^16 - x^12 + x^4 + 1.
    for k in range(len(coeffs)-1, 31, -1):
        if coeffs[k]:
            for power, sign in ((28,-1),(20,1),(16,1),(12,1),(4,-1),(0,-1)):
                coeffs[k-32+power] += sign*coeffs[k]
    return tuple(coeffs[:32])


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def mul(a, b):
    coefficients = [0]*63
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    coefficients[i+j] += x*y
    return reduce120(coefficients)


def lift(cyc, conjugate=False):
    # zeta_24 maps to the fifth power of zeta_120.
    coefficients = [0]*120
    for j,c in enumerate(cyc.a):
        coefficients[(-5*j if conjugate else 5*j) % 120] += c
    return reduce120(coefficients)


def attainment():
    att = isolated_locus.load_attainment()
    triple = att.build_triple()
    eig = (att.W0, att.W1, att.W2)
    norms = (att.N0, att.N1, att.N2)
    coeff = att.coefficient_gram()
    sixth = att.Cyc.rat(Fraction(1, 6))

    def inner(u, v):
        return sum((a.conj()*b for a, b in zip(u, v)), att.Cyc())

    for i, group in enumerate(triple):
        for a, u in enumerate(group):
            for b, v in enumerate(group):
                if inner(u, v) != att.Cyc.rat(int(a == b)):
                    raise ValueError("a T0 basis is not orthonormal")
            for other in triple[:i]:
                for v in other:
                    z = inner(u, v)
                    if z*z.conj() != sixth:
                        raise ValueError("a T0 cross-basis overlap differs")
    for i, j in product(range(3), repeat=2):
        if inner(eig[i], eig[j]) != (norms[i] if i == j else att.Cyc()):
            raise ValueError("eigenbasis Gram entries differ")
    masses = (att.N_B, att.N_C, att.N_A)
    if (sum(masses, att.L1.rat(0)) != att.L1.rat(1) or
            any(coeff[i][i]*att.L1(n) != mass for i, (n, mass) in enumerate(zip(norms, masses)))):
        raise ValueError("coefficient Gram has incorrect weighted trace")
    roots = (att.SQRT_NA_NB, att.SQRT_NA_NC, att.SQRT_NB_NC)
    pairs = (att.N_A*att.N_B, att.N_A*att.N_C, att.N_B*att.N_C)
    if any(r*r != m for r, m in zip(roots, pairs)) or roots[0]*roots[1]*roots[2] != att.N_A*att.N_B*att.N_C:
        raise ValueError("population radical identities failed")
    sqrt5 = [0]*120
    sqrt5[0], sqrt5[24], sqrt5[96] = 1, 2, 2
    sqrt5 = reduce120(sqrt5)
    lam = [[add(lift(z.p),mul(sqrt5,lift(z.q))) for z in row] for row in coeff]
    # Hermitian pivot factorization is rank one. Its weighted trace is one,
    # and all weights are squared norms of nonzero eigenvectors, hence it is PSD.
    if not any(lam[1][1]) or any(n.is_zero() for n in norms):
        raise ValueError("zero pivot or eigenvector norm")
    for i,j in product(range(3),repeat=2):
        if (lam[i][j] != add(lift(coeff[j][i].p,True),mul(sqrt5,lift(coeff[j][i].q,True))) or
                mul(lam[i][j],lam[1][1]) != mul(lam[i][1],lam[1][j])):
            raise ValueError("coefficient Gram identity in Q(zeta_120)")
    profile = [att.A_VAL,att.B_VAL,att.C_VAL]
    a, b, c = profile
    symmetric = (a+b+c, a*b+a*c+b*c, a*b*c)
    if symmetric != (att.Cyc.rat(Fraction(1,2)), (att.Cyc.rat(36)+att.SQRT6)*att.Cyc.rat(Fraction(1,480)),
                     (att.Cyc.rat(444)+att.Cyc.rat(59)*att.SQRT6)*att.Cyc.rat(Fraction(1,144000))):
        raise ValueError("symmetric profile coefficients differ")
    expected_slots = ((2,1,1,2,0,0),(2,1,1,2,0,0),(2,0,0,2,1,1))
    counts = []
    total = att.Cyc()
    for b, group in enumerate(triple):
        tally = [0,0,0]
        for j,col in enumerate(group):
            v = [sum((x.conj()*y for x,y in zip(col,w)),att.Cyc()) for w in eig]
            dot = (0,)*32
            for k,l in product(range(3), repeat=2):
                dot = add(dot,mul(lam[k][l],mul(lift(v[k],True),lift(v[l]))))
            slot = expected_slots[b][j]
            if dot != lift(profile[slot]):
                raise ValueError("characteristic-zero overlap differs in the 120th cyclotomic field")
            total = total + profile[slot]*profile[slot]
            tally[slot] += 1
        counts.append(tally)
    c = total*att.Cyc.rat(Fraction(1,3))
    wall = (att.Cyc.rat(8)-att.Cyc.rat(18)*c)*att.Cyc.rat(Fraction(1,5))
    if c != (att.Cyc.rat(24)-att.SQRT6)*att.Cyc.rat(Fraction(1,120)) or wall != att.W_EXACT:
        raise ValueError("pure wall or agreement conversion differs")
    # Each normalized eigenvector gives score 4/5 using the same triple.
    for w,n in zip(eig,(att.N0,att.N1,att.N2)):
        residual = att.Cyc()
        for group in triple:
            for col in group:
                ip = sum((x.conj()*y for x,y in zip(col,w)),att.Cyc())
                delta = ip*ip.conj()*n.inv()-att.Cyc.rat(Fraction(1,6))
                residual = residual+delta*delta
        if att.Cyc.rat(1)-att.Cyc.rat(Fraction(6,5))*residual != att.Cyc.rat(Fraction(4,5)):
            raise ValueError("eigenvector feasibility differs")
    return dict(authority_effect="None", accepted=True, conversion_identity_exact=True, cyc120_cross_check_ok=True,
                democratic_counts=counts, denestings_ok=True, eigenbasis_gram_ok=True, eigenvector_feasibility_four_fifths=True,
                lambda_rank_one_positive=True, match_floor_exact=True, overlaps_checked=sum(map(sum,counts)),
                symmetric_functions_exact=True, triple_is_mub=True, wall_score_exact=True)


def mixed():
    basis, tensor, probability = product_ceilings.basis, product_ceilings.tensor, product_ceilings.probability
    factors = [tensor(u,basis(3,2)[0]) for u in basis(2,None)]
    gram = [[probability(u,v) for v in factors] for u in factors]
    if gram != [[1,0],[0,1]] or sum(x for row in gram for x in row)/4 != Fraction(1,2):
        raise ValueError("mixed-state trace or purity differs")
    for slope in (None,0,1):
        for u,v in product(basis(2,slope),basis(3,slope)):
            if sum(probability(z,tensor(u,v)) for z in factors)/2 != Fraction(1,6):
                raise ValueError("mixed-state overlap differs")
    # 1/6 < (24 - sqrt(6))/120 iff 4 > sqrt(6).
    return dict(authority_effect="None", accepted=True, agreement_one_sixth=True, hermitian=True,
                psd_outer_product_exact=True, strictly_below_pure_floor=4**2>6, trace_one=True,
                trace_rho_sq_half=True, uniform_t0_overlaps_one_sixth=True)


def psd(directory):
    if not __debug__:
        raise ValueError("the June certificate requires assertions")
    with published.evidence(Path(directory),False) as folder, open(os.devnull,"w") as quiet, redirect_stdout(quiet):
        c = published.load_checker()
        q = c.load_q_artifact(str(folder/published.Q))
        witness = c.load_psd_witness(str(folder/published.PSD))
        triple = c.build_triple()
        c.check_triple_is_mub(triple)
        lhs, rhs = c.build_lhs_form(q), c.build_rhs_form(triple)
        c.check_identity(lhs, rhs, q["den"])
        # Rust drops zero RHS coefficients before counting the union of keys.
        monomials = len(lhs.keys() | {key for key, (re, im) in rhs.items() if any(re) or any(im)})
        del lhs, rhs
        width = q["max_comp_bits"]+2*max(witness["w_bits"],witness["k_bits"])+26
        packed = c.build_packed_q(q,width)
        c.check_kernel(packed,witness["K"],width)
        _,_,worst = c.compute_s_and_gershgorin(packed,witness["W"],width)["worst"]
        prime = next((p for p in c.embedding_primes(8) if c.det_nonzero_mod_p(witness["W"],witness["K"],witness["dens"],p)),None)
        if prime is None:
            raise ValueError("kernel and complement did not span the lift space")
    return dict(authority_effect="None", accepted=True, q_entries=q["nnz_upper"], identity_monomials=monomials,
                kernel_columns=len(witness["K"][0]), positive_complement_rows=len(witness["W"][0]),
                weakest_margin_row=worst, determinant_prime=prime)


def report(arguments):
    if arguments and (len(arguments) != 2 or arguments[0] != "--psd-dir"):
        raise ValueError("expected --psd-dir EVIDENCE_DIR")
    return dict(authority_effect="None", accepted=True, attainment=attainment(), mixed_state_countermodel=mixed(),
                psd_certificate=psd(arguments[1]) if arguments else None,
                external_psd_expected_sha256=dict(q_exact_gz=published.DIGESTS[published.Q+".gz"],
                    q_exact_json=published.DIGESTS[published.Q], psd_witness=published.DIGESTS[published.PSD]))
