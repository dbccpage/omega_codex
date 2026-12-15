# Exhaustive: all carrier/readout function pairs Bool->Bool (4x4=16),
# keep bijective pairs preserving xor-diff and zero (r==False) iff.
from itertools import product
funcs=[(a,b) for a in (0,1) for b in (0,1)]  # images of 0,1
def bij(f): return f[0]!=f[1]
sol=[]
for car in funcs:
 for res in funcs:
  if not (bij(car) and bij(res)): continue
  if all(res[x^y]==(car[x]^car[y]) for x in (0,1) for y in (0,1)) and \
     all((r==0)==(res[r]==0) for r in (0,1)):
    sol.append((car,res))
print("pairs_checked=16 automorphisms=",len(sol),sol)
assert sol==[((0,1),(0,1)),((1,0),(0,1))]
print("PASS exactly identity and flip; readout fixed in both")
