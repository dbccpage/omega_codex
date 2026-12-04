"""Close the three published family-tip generators on ray and basis labels."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

def check(path):
    with ZipFile(path) as pack:
        names=[n for n in pack.namelist() if n.endswith("/tip-equality/symmetry-receipt.json")]
        if len(names)!=1:
            raise ValueError("missing unique tip symmetry receipt")
        raw=pack.read(names[0])
    if hashlib.sha256(raw).hexdigest()!="9894b939a749f02173654a6dfed0c2b258739129204158bb3a91053b2f276dee":
        raise ValueError("unknown published generators")
    gens=[]
    for rec in json.loads(raw)["generators"]:
        g=rec["generator"]
        if sorted(g["rays"])!=list(range(24)) or sorted(g["bases"])!=list(range(18)):
            raise ValueError("invalid permutation")
        gens.append(tuple(g["rays"]+[i+24 for i in g["bases"]]))
    identity=tuple(range(42));seen={identity};todo=[identity]
    while todo:
        a=todo.pop()
        for g in gens:
            h=tuple(g[i] for i in a)
            if h not in seen:
                seen.add(h);todo.append(h)
    orbit={g[0] for g in seen}
    stabilizer=sum(g[0]==0 for g in seen)
    if len(orbit)!=24 or len(seen)!=24*stabilizer: raise ValueError("tip orbit differs")
    return {"group_order_on_named_labels":len(seen),"orbit":len(orbit),"point_stabilizer":stabilizer}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    print(check(parser.parse_args().archive))
