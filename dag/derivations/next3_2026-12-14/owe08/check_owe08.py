#!/usr/bin/env python3
"""OWE-08 finite exhaustive census. Exact integers/booleans only.
AuthorityEffect: None. Owners: DER-16040/DER-56/DER-25 + follow-up;
this census is a control, not a replacement for the Lean theorems."""
from itertools import product

states = list(product([False, True], repeat=2))
def sheet(s): return (not s[0], (not s[1]) if s[0] else s[1])
def triv(s): return (not s[0], s[1])
def it(f, n, s):
    for _ in range(n): s = f(s)
    return s

# 1. All 16 base-intertwining lifts: f(b,s)=(!b, g(b,s)), g: 4 bits.
lifts = []
for bits in product([False, True], repeat=4):
    g = dict(zip(states, bits))
    lifts.append(lambda s, g=g: (not s[0], g[s]))
assert len(lifts) == 16
# visible traces identical for ALL 16, all states, horizons 0..16 (finite control;
# all-horizon statement is Lean trace_sheet_eq_triv / DER-56 base_projection_*)
for f in lifts:
    for s in states:
        for n in range(17):
            assert it(f, n, s)[0] == it(triv, n, s)[0]
irrefl = [f for f in lifts if all(it(f, 2, s) != s for s in states)]
period4 = [f for f in lifts if all(it(f, 4, s) == s and it(f, 2, s) != s for s in states)]
print(f"lifts=16 trace_agree_horizons_0..16=all irrefl2={len(irrefl)} period4={len(period4)}")
assert len(irrefl) == 2 and len(period4) == 2
assert irrefl == period4  # same lifts, not merely the same count
assert all(it(sheet, 2, s) != s for s in states)
assert all(it(triv, 2, s) == s for s in states)

# C4 handoff in setting coordinates selects exactly 1 of 16
def to_settings(s): return (s[1], s[0] ^ s[1])
def cover(p): return (p[1], not p[0])
c4 = [f for f in lifts if all(to_settings(f(s)) == cover(to_settings(s)) for s in states)]
print(f"c4_following_lifts={len(c4)}")
assert len(c4) == 1 and all(c4[0](s) == sheet(s) for s in states)

# 2. Slots
slot6 = [0,1,2,1,2,3,2,3,4,5]
slot10 = list(range(10))
def local(slot):
    addr = lambda p, t: slot[3*p+t]
    return (all(len({addr(p,t) for t in range(3)}) == 3 for p in range(3))
            and len({addr(p,0) for p in range(3)}) == 3
            and all(addr(p,t) != slot[9] for p in range(3) for t in range(3)))
assert local(slot6) and local(slot10)
assert max(slot6) < 6 and len(set(slot6)) == 6 and len(set(slot10)) == 10
# writable labellings: board existence by brute force over boards
def writable_count(slot, nslots):
    cnt = 0
    for w in product([False, True], repeat=10):
        if any(all(board[slot[i]] == w[i] for i in range(10))
               for board in product([False, True], repeat=nslots)):
            cnt += 1
    return cnt
w6, w10 = writable_count(slot6, 6), writable_count(slot10, 10)
print(f"writable_labellings slot6={w6}/1024 slot10={w10}/1024")
assert (w6, w10) == (64, 1024)  # 2^6 image-determined vs 2^10
# smallest failed labelling on slot6: true only at address 3 (shares slot 1 with addr 1)
assert slot6[1] == slot6[3] == 1

# 3. Corner square + all 16 predicates on corners: forcing+nonvacuous = exactly 1
corners = [(True, True), (True, False), (False, True), (False, False)]  # (irrefl, injective)
forcing_nonvacuous = []
for mask in range(16):
    E = [bool(mask >> i & 1) for i in range(4)]
    if E[0] and all((not E[i]) or corners[i] == (True, True) for i in range(4)):
        forcing_nonvacuous.append(mask)
print(f"corner_predicates=16 forcing_and_nonvacuous={forcing_nonvacuous}")
assert forcing_nonvacuous == [0b0001]

# 4. Joint endpoint specimen on consecutive windows (follow-up owner;
#    finite control): starts 0<=a<b<c, anchor distinct, board size <= 12.
#    Specimen (1,0,0) in every window => 9 window slots distinct.
checked = joint_ok = 0
for a, b, c in product(range(10), repeat=3):
    if not (a < b < c): continue
    slots = [a, a+1, a+2, b, b+1, b+2, c, c+1, c+2]
    if max(slots) >= 12: continue
    checked += 1
    # specimen satisfiable iff no slot required both 1 (offset0) and 0 (offset1/2)
    req = {}
    ok = True
    for p, st in enumerate([a, b, c]):
        for t, v in enumerate([1, 0, 0]):
            if req.setdefault(st+t, v) != v: ok = False
    if ok:
        joint_ok += 1
        assert len(set(slots)) == 9, (a, b, c)
assert (checked, joint_ok) == (120, 20)
print(f"consecutive_window_layouts_checked={checked} joint_specimen_ok={joint_ok} "
      f"(all have 9 distinct window slots; +anchor => >=10)")
print("ALL CHECKS PASS")
