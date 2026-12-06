# G20 opposition — Reader 1

AuthorityEffect: None. This is an attempt to extract a cost floor of 2 from a finite separation of two points. The attempt fails.

## The promotion

An irreflexive cut of two points costs at least 2. Support that floor by the class count `29771`, by one Gate E matrix point, or by a declaration named `WD2-T1` that is not in the file.

## What the separation actually binds

`fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 283–310, which this reader opened, defines `SeedCut` with five fields: `rel`, `left`, `right`, `witnessed`, and `irreflexive`. There is no cost field. `carrier_cut_challenge_floor_iff` says an irreflexive cut whose related pairs are separated by some observer exists if and only if some observer separates two points. The right-hand side is `∃ i x y, obs i x ≠ obs i y`. No sum, no energy, and no numeral `2` appears.

Lines 325–333 give a concrete pair of separations on `Fin 3`: the mark `d = 1` distinguishes `0` from `1` and `1` from `2`, while `0` and `2` carry the same mark and remain distinct indices. That is a cut of two points witnessed by a `Bool`. The profile is a comparison of marks. It does not assign a cost.

The registered statement at `dag/v2/nodes/a4/tfq-0566.json`, line 115, says the cost floor of 2 is not established. The active card `dag/derivations/06_wdp/tfq_0566_wdp_bridge_o01_carrier_cut_genesis.md` still says, at lines 44–45, that an irreflexive cut requires admission cost at least 2. Line 55 of the same card corrects that sentence: an earlier version claimed the floor, no recorded theorem has a cost in it, and the floor is not established. The historical word "admission" on that card is not renamed here. The live Term is the separation biconditional.

A nearby function must not be recruited. Lines 429–448 define `asymmetricStepCost` with directed values `1` and `2`, and prove that no symmetric pair-defect map equals that function on both directions. Those are two directed step labels on `Fin 2`. They are not a lower bound for every irreflexive cut. One directed label being `2` does not put a cost field onto `SeedCut`. The Pass 5–7 inventory at `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 64 and 95, already refuses to spend this theorem as a cost floor, and refuses to merge item cost 2 with other tallies.

## Where the three substitutes fail

A cost floor of 2 would need a task, a comparison class, and a cost measure. The opened cut supplies a task only in the weak sense of separation of two points, and it supplies no cost measure at all.

`29771` is a count of horizon-two classes, not a cost of the pair `(0, 1)`. The Gate E point `706440 = 4*21*841*10`, with `88305*8 = 706440`, is one matrix denominator pair at `L = 4`, `M = 1`, `r = 1/10`. It is not a cost of this cut. `fm/lean/FiniteDistinction.lean` has `related_refl`, `related_symm`, `related_trans`, `related_mono`, and `related_stable`, and no declaration named `WD2-T1`. A missing name cannot be the floor.

The kill stands. A finite separation of two points does not establish a cost floor of 2. The Python check asked for by the brief is a cut of two points with no cost field; the Lean structure opened here already has no such field. This opposition does not write that program.
