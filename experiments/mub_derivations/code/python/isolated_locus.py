# SPDX-License-Identifier: Apache-2.0
"""Exact characteristic-zero orbit and optional independent ranks for the isolated triple."""
import gzip
import hashlib
import importlib.util
from itertools import product
import json
from pathlib import Path
from zipfile import ZipFile

from macaulay import rank_certificate
import published_ratios as published

COLLECTION = Path(__file__).resolve().parents[2]
KIT = COLLECTION/"kits/one-equator-three-axes/kits/isolated-equality.zip"
KIT_SHA = "5376c8dbcbe4a5b63d32628d8a97bd47b37b4b604eda179173fe81cb329e71f4"
WITNESS = COLLECTION/"kits/isolated-wall/python/mub6_d6_wall_attainment_exact.py"
WITNESS_SHA = "8b07d79b692bcdb2c662458042e47017baa6f5995c7a39718e0120543ceb404f"
D = range(6)


def load_attainment():
    if hashlib.sha256(WITNESS.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != WITNESS_SHA:
        raise ValueError("attainment witness digest differs")
    spec = importlib.util.spec_from_file_location("mub_attainment", WITNESS)
    att = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(att)
    return att


def witness():
    att = load_attainment()
    w = (att.W0, att.W1, att.W2)
    lam = att.coefficient_gram()
    zero, one = att.L1.rat(0), att.L1.rat(1)
    rho = [[sum((lam[l][k]*att.L1(w[k][i]*w[l][j].conj()) for k,l in product(range(3), repeat=2)), zero)
            for j in D] for i in D]
    if (sum((rho[i][i] for i in D), zero) != one
            or any(rho[i][j] != rho[j][i].conj() or
                   sum((rho[i][k]*rho[k][j] for k in D), zero) != rho[i][j] for i,j in product(D, repeat=2))):
        raise ValueError("isolated witness is not a rank-one Hermitian projector")
    return att, rho


def orbit(archived):
    att, rho = witness()
    rotations = {}
    for i, j, e in product(D, D, range(0, 24, 4)):
        phase = att.Cyc.zeta(e)
        rotations[i,j,e] = tuple((rho[i][j].p*phase).a) + tuple((rho[i][j].q*phase).a)
    keys = set()
    for a, b, c, d, sign in product(range(2),range(2),range(3),range(3),(-1, 1)):
        dest = [3*((i//3+a)%2)+(sign*(i%3)+c)%3 for i in D]
        phase = [12*b*(i//3)+8*d*(i%3) for i in D]
        image = [None]*36
        for i,j in product(D, repeat=2):
            image[6*dest[i]+dest[j]] = rotations[i,j,(phase[i]-phase[j]) % 24]
        keys.add(tuple(image))
    if len(keys) != 72:
        raise ValueError("characteristic-zero orbit size differs")
    for pos, entries in enumerate(zip(*keys)):
        total = tuple(map(sum, zip(*entries)))
        if total != ((12 if pos % 7 == 0 else 0),)+(0,)*15:
            raise ValueError("orbit sum differs from 12I")
    primes = []
    for entry in archived:
        p = entry["prime"]
        t = next(x for x in range(p) if (x**8-x**4+1) % p == 0)
        s = next(x for x in range(p) if x*x % p == 5)
        weights = [factor*pow(t,k,p) for factor in (1,s) for k in range(8)]
        values = {v:sum(c.numerator*pow(c.denominator,-1,p)*w for c,w in zip(v,weights)) % p
                  for v in rotations.values()}
        residues = {tuple(values[v] for v in image) for image in keys}
        for mat in residues:
            if (sum(mat[7*i] for i in D) % p != 1 or
                    any(sum(mat[6*i+k]*mat[6*k+j] for k in D) % p != mat[6*i+j] for i,j in product(D,repeat=2))):
                raise ValueError("modular projector check failed")
        digest = hashlib.sha256(json.dumps(sorted(residues),separators=(",",":")).encode()).hexdigest()
        if (len(residues) != 72 or digest != entry["orbit"]["sorted_images_sha256"] or
                any(sum(col) % p != (12 if pos % 7 == 0 else 0) for pos,col in enumerate(zip(*residues)))):
            raise ValueError("split-prime orbit differs")
        primes.append(dict(authority_effect="None", prime=p, zeta24_residue=t, sqrt5_residue=s, omega_residue=pow(t,8,p),
                           trace_is_one=True, idempotent=True, distinct_projectors=len(residues),
                           uniform_sum_12_identity=True, sorted_images_sha256=digest, matches_archived_digest=True))
    return dict(authority_effect="None", char_zero_projector_valid=True, char_zero_distinct_projectors=len(keys),
                char_zero_uniform_sum_12_identity=True, prime_replays=primes, accepted=True)


def load_q(path):
    name = published.Q + (".gz" if path.suffix == ".gz" else "")
    with path.open("rb") as file:
        published.verify_stream(file, name)
        file.seek(0)
        if name.endswith(".gz"):
            with gzip.open(file, "rb") as reader:
                published.verify_stream(reader, published.Q)
            file.seek(0)
            with gzip.open(file, "rt") as reader:
                return json.load(reader)
        return json.load(file)


def report(arguments):
    args = list(arguments)
    kit, source, mode = None, None, None
    while args:
        part = args.pop(0)
        if part in ("--q-file", "--v13-zip") and source is None and args and not args[0].startswith("--"):
            mode, source = part, Path(args.pop(0))
        elif part.startswith("--") or kit is not None:
            raise ValueError("expected one kit and an optional --q-file or --v13-zip path")
        else:
            kit = Path(part)
    kit = KIT if kit is None else kit
    with kit.open("rb") as source_file:
        if hashlib.sha256(source_file.read()).hexdigest() != KIT_SHA:
            raise ValueError("isolated-equality kit hash differs")
        source_file.seek(0)
        with ZipFile(source_file) as archive:
            receipt = json.loads(archive.read("receipt.json"))
            audit = json.loads(archive.read("audit-receipt.json"))
    rows = audit["mac_rows"]
    entries = receipt["prime_replays"]
    if (audit["status"] != "PASS" or receipt["status"] != "PASS" or [r["prime"] for r in entries] != [241,1201]
            or [(r["rank"],r["columns"]) for r in rows] != [(1104,1176),(734,735),(1470,1470)]
            or any(r["equation_rank"] != 370 or r["dimensions"] != [72,1,0] for r in entries)):
        raise ValueError("archived rank receipts differ")
    stored = dict(bidegree_22_rank=entries[0]["equation_rank"])
    for key, row in zip(("bidegree_32","bidegree_32_x0_zero","bidegree_42_x0_zero"), rows):
        stored[key] = dict(rank=row["rank"],columns=row["columns"],corank=row["columns"]-row["rank"])
    result = orbit(entries)
    certs = []
    status = "not_run_external_q_artifact_not_supplied"
    if source is not None:
        if mode == "--v13-zip":
            with published.evidence(source, True) as folder:
                doc = load_q(folder/published.Q)
        else:
            doc = load_q(source)
        certs = [rank_certificate(doc,p,largest) for p,largest in ((241,False),(241,True),(1201,False))]
        status = "verified_live_from_q_artifact"
    return dict(authority_effect="None", orbit_accepted=True, independent_ranks_verified=bool(certs),
                independent_macaulay_rank_engine=dict(expected_q_exact_gz_sha256=published.DIGESTS[published.Q+".gz"],
                    expected_v13_zip_sha256=published.DIGESTS["v13.zip"], prime_certificates=certs, status=status,
                    source_path=str(source) if source is not None else None, recomputed_from_scratch=bool(certs)),
                orbit_and_kit_archive=dict(kit_path=str(kit), kit_sha256=KIT_SHA, stored_kit_ranks_verified=True,
                    stored_kit_ranks=stored, orbit_report=result, recomputes_macaulay_ranks_from_q=False,
                    verification_mode="live_72_ray_orbit_recomputation_and_stored_kit_rank_comparison"))
