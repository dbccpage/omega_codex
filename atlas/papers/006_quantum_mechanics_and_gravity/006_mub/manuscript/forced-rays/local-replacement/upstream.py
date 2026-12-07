"""Bind the standalone certificate to CWT's direct seed-ball enclosure."""
import argparse
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

from verify import HERE, read_seed, require

REV = "ab10f340db18562797139a8e8cd2abc72aaf9fb4"
ATLAS = "proof/seed_atlas/results/seed_atlas_certificate.json.gz"
ATLAS_SHA = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"

def check_sources(root):
    head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()
    require(head==REV, "unexpected CWT revision")
    # Compare source bytes against Git even in a sparse checkout.
    for sub in ["proof/seed_atlas/cert","proof/atlas","TripleClassification/certifier"]:
        names=subprocess.check_output(["git","ls-tree","-r","-z",REV,"--",sub],cwd=root)
        for entry in names.split(b"\0"):
            if not entry: continue
            meta,name=entry.split(b"\t",1)
            p=root/os.fsdecode(name)
            if not p.is_file() or (p.suffix!=".py" and p.name!="wholeball_basis.json"): continue
            raw=p.read_bytes()
            actual=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
            require(actual==meta.split()[2].decode(),f"modified upstream source {name!r}")
    for leaf in ["proof/atlas/stagec.py","proof/seed_atlas/cert/seedcert.py","proof/seed_atlas/cert/tmarb.py","proof/seed_atlas/cert/wholeball.py","proof/seed_atlas/cert/wholeball_basis.json"]:
        require((root/leaf).is_file(),f"missing {leaf}")
    raw=(root/ATLAS).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==ATLAS_SHA,"wrong atlas")
    return json.loads(gzip.decompress(raw))["seeds"]

def guard(sc,args):
    import numpy as np
    from flint import arb
    T,P=args["T"],args["P"]
    require(T.shape==(36,4) and P.shape==(6,6),"input dimensions")
    require(np.isfinite(T).all() and np.isfinite(P).all() and np.max(abs(T))<=1,"frame guard")
    require(all(math.isfinite(args[k]) and 0<=args[k]<1 for k in ("rH","rcol","nN","rF","radius")),"scalar guard")
    require(sc.DEN==192 and sc.MARGIN==1e-7 and arb(sc.opnorm_bound(P))<arb(101)/100,"Stage C constants or operator norm")
    require(arb(29).sqrt()/arb(6).sqrt()/24<1 and arb(5)/24<1,"coarse grid guard")

def run(root,ids,baseline):
    for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
        os.environ[k]="1"
    import numpy as np
    from flint import ctx
    records=check_sources(root)
    for sub in ["proof/atlas","proof/seed_atlas/cert"]:
        sys.path.insert(0,str(root/sub))
    import seedcert,stagec
    if baseline:
        name="proof/seed_atlas/results/arb_receipt.json"
        raw=(root/name).read_bytes()
        expected=subprocess.check_output(["git","rev-parse",f"{REV}:{name}"],cwd=root,text=True).strip()
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==expected,"changed baseline receipt")
        upstream={r["index"]:r for r in json.loads(raw)["results"] if r.get("item")=="seed"}
    for sid in ids:
        ctx.prec=seedcert.PREC
        ball=seedcert.Ball(records[sid])
        c1=seedcert.certify_c1(ball)
        require(c1["ok"] and c1["n_cert"]<=ball.n,"C1 enclosure")
        args=seedcert.stage_c_args(ball)
        ctx.prec=120
        guard(stagec,args)
        t=time.perf_counter()
        tang=args["T"],args["rH"],args["nN"]
        rF=min(args["rF"],math.sqrt(6)*args["rcol"])
        U,m=stagec.bins(args["P"],args["rcol"],tang=tang,rF=rF)
        elapsed_bins=time.perf_counter()-t
        require(U is not None and m==96,"incomplete upstream grid")
        grid=stagec._toint(U)%192
        raw=grid.astype(np.uint8).tobytes()
        require(raw==gzip.decompress((HERE/"data"/f"{sid}.bins.gz").read_bytes()),"surviving bins differ")
        t=time.perf_counter()
        result=read_seed(HERE/"data",sid)
        elapsed_tail=time.perf_counter()-t
        print(sid,"replacement",json.dumps(result),"seconds",round(elapsed_bins+elapsed_tail,3),
              "(bins",round(elapsed_bins,3),"verification",round(elapsed_tail,3),")",flush=True)
        if baseline:
            t=time.perf_counter()
            direct=stagec.stage_c(args["P"],args["rcol"],tang=tang,radius=args["radius"],rF=args["rF"])
            elapsed=time.perf_counter()-t
            reference=upstream[sid]
            require(direct["ok"] and reference["ok"] and reference["stagec_ok"],"upstream baseline failed")
            fields=("bins","labels","steps")
            require(all(direct[k]==reference[k] for k in fields),"upstream baseline counts differ")
            print(sid,"upstream",json.dumps({k:direct[k] for k in fields}),"seconds",round(elapsed,3),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cwt",type=Path)
    parser.add_argument("seeds",nargs="*",type=int)
    parser.add_argument("--baseline",action="store_true")
    args=parser.parse_args()
    if not __debug__:parser.error("the upstream code uses Python assertions")
    manifest=json.loads((HERE/"data/results.json").read_text())
    run(args.cwt.resolve(),args.seeds or sorted(map(int,manifest["seeds"])),args.baseline)
