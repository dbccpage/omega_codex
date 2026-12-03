"""Independently join the two extension obstructions to the original interval-box graph."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent.parent / "2026-11-28/pap/work/general-triples-graph"


def read(path):
    return json.loads(path.read_bytes())


def overlap(v,w):
    total=[0]*4
    for (a,b,c,d),(e,f,g,h) in zip(v,w):
        terms=(a*e+b*f+c*g+d*h, a*f-b*e-c*h+d*g,
               a*g+b*h-c*e-d*f, a*h-b*g+c*f-d*e)
        total=[x+y for x,y in zip(total,terms)]
    return max(map(abs,total))


def main():
    files=[OLD/"expanded-centers.json", OLD/"expanded-graph-receipt.json",
           ROOT/"quaternionic/pluecker-certified.json", ROOT/"strongest/trace-cubic-receipt.json",
           ROOT/"quaternionic/sign-flip-receipt.json"]
    centers,graph,quadratic,cubic,sign=map(read,files)
    scale=centers["denominator"]
    vectors=[[(scale,0,0,0)]+[row[i:i+4] for i in range(0,20,4)]
             for row in centers["centers"]]
    assert graph["center_to_root_overlap_error_less_than"]=="1/100000000"
    possible={(i,j) for i,j in combinations(range(len(vectors)),2)
              if overlap(vectors[i],vectors[j])*10**8 <= 6*scale*scale}
    first={(r["i"],r["j"]) for r in quadratic["results"]}
    second={tuple(r["pair"]) for r in cubic["results"]}
    flip={tuple(r["pair"]) for r in sign["results"] if r["case"]!="unresolved"}
    assert not (first & second)
    assert first | second == possible
    assert flip <= first
    assert len(first)==624 and len(second)==192 and len(flip)==192
    assert len(possible)==graph["possible_edges"]==816
    return dict(status="PASS",boxes=len(vectors),tested_unordered_pairs=len(vectors)*(len(vectors)-1)//2,
                candidate_edges=len(possible),quadratic=len(first),physical_trace_cubed=len(second),
                sign_flip_subset_of_quadratic=len(flip),uncovered_candidate_edges=0,
                sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=="__main__":
    if not __debug__: raise SystemExit("Enable assertions")
    print(json.dumps(main(),indent=2))
