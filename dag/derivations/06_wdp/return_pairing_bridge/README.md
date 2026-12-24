# DER-9153 · Ordered return, shared staging and exact norm descent

The sources at Omega Codex revision `cf94669f1d6ac019bd984e549561d08acdf923de`
are [DER-9144, paired repair minima](../paired_cycle_repair/README.md),
[DER-9145, four-return Parseval](../four_return_repair/README.md),
[DER-9147, exact four-step orbit](../return_orbit/README.md),
[DER-9203, resolved repair capacity](../resolved_repair_capacity/README.md)
and [DER-263, Gaussian-integer norm descent](../../../../fm/lean/Math/WitnessedDifference/ShadowPhaseBlindDescent.lean).
The constructed order uses the attained case from this campaign's
[DER-9151](../paired_partner_return/README.md). The inherited results supply
the minimum-repair comparison and the Gaussian-integer descent criterion.

## Staging and order

Fix a shared-root family of finite weighted directed cycles with signed
charges $c_i$. Multiplying the claims in sector $i$ by $u_i$ changes its
charge to $u_i c_i$. Thus charge equality of two stages is equivalent to
agreement where $c_i\ne0$, and the kernel consists of the stages supported
on the zero-charge sectors. The self-matched repair minimum of DER-9144
and the separately squared minima of DER-9203 give the same capacity on
these same integer stages. Polarizing either capacity gives
$4\sum_i (u_i c_i)(v_i c_i)$.

Use the two involutions and exact four-step seed on eight positions
supplied by DER-9151. For any staged readout $s$ on those positions, list
the sample positions as $x,T^3x,T^2x,Tx$. This ordering makes the new row at
anchor $Tx$ equal to DER-9145's turn $(d,a,b,c)$ of the row $(a,b,c,d)$ at
$x$. The constructed orbit gives four distinct positions. The supplied
readout may give equal values at several of those positions. On the
actual row the attained paired minima satisfy the four-return Parseval
identity, and the Gaussian odd charge rotates by multiplication by $i$.

Advancing both anchors once multiplies both odd charge vectors by $i$.
Their conjugate dot product, as read by the paired minima, is invariant.
The one-sector counterexample starts from charge 1 and two identical
rows $(1,0,0,0)$. The pairing is $4$ at the common anchor and $4i$ when
only the second anchor is shifted. A common sector family and the staging
readout are supplied throughout. Choosing them and selecting an initial
relative anchor remain separate obligations.

## Gaussian-rational row sparsity

Fix finite input and output index types of sizes $n$ and $m$. An array
is represented by Gaussian-integer numerators and a common positive
integer denominator. The finite-cover theorem starts with separately
recorded `GaussRat` entries and constructs a common denominator by
multiplying through their denominators. It establishes entrywise exact
rational equality on the covered indices. The matrix-vector action uses
the DER-263 integer numerator product and multiplies the denominators.

The observation compares each coordinate's unnormalized squared norm
by cross multiplication. Equal input reports imply equal output reports
exactly when each matrix row has at most one nonzero entry. For necessity,
denominator-one inputs reduce to DER-263 after cancelling the common
positive matrix denominator squared. For sufficiency, each sparse output
row has the DER-263 sum-of-products formula for its numerator squared
norm. Distributing the opposite squared vector denominator over that
sum uses the supplied equality of each input norm. This extends that
finite coordinate report. It leaves normalized rays and general scalar
or carrier selection open.

## Checks

The [Lean module](../../../../fm/lean/Math/WitnessedDifference/ReturnPairingBridge.lean)
checks eleven public theorems. `returnRow_advances_by_turn` is axiom-free.
The three charge results, the common staging theorem, the constructed
return theorem, the three anchor results, and the two Gaussian-rational
results each use `propext` and `Quot.sound`.

The [Rust target](../../../../code/rust/checks/checks_g09/tests/test_return_pairing_bridge.rs)
checks 27 stage pairs in a three-sector fixture that includes a zero
charge. For each stage it computes exact cycle repair minima by
enumerating budget-bounded residuals with the required circulation.
One test computes the ordered return from the attaining involutions
and checks Parseval and both anchor behaviors. A separate test checks
49 Gaussian-rational rows with sign and $i$-twisted equal-norm inputs
and agrees with numerator clearing. Exactly 25 rows have two nonzero
entries, and each of these rejects descent in at least one of the two
tests. All three tests pass.

```powershell
lake env lean fm/lean/Math/WitnessedDifference/ReturnPairingBridge.lean
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_return_pairing_bridge
```

[Atlas](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9153) · [DAG](../../../derivation_dag.json) · [Lean](../../../../fm/lean/Math/WitnessedDifference/ReturnPairingBridge.lean) · [Lean receipt](evidence/lean.json) · [Rust](../../../../code/rust/checks/checks_g09/tests/test_return_pairing_bridge.rs).

## Model review

The briefs ask for proofs and countermodels under stated assumptions. The formal statements and exact checks above adjudicate the candidate claims.

| Review | Brief | Visible answer | Usage and custody |
| --- | --- | --- | --- |
| Sol design | [Brief](evidence/model_reviews/route-wave4-sol-design.prompt.md) | [Answer](evidence/model_reviews/route-wave4-sol-design.answer.md) | [Receipt](evidence/model_reviews/route-wave4-sol-design.json) |
| Sol adversary | [Brief](evidence/model_reviews/route-wave4-sol-adversary.prompt.md) | [Answer](evidence/model_reviews/route-wave4-sol-adversary.answer.md) | [Receipt](evidence/model_reviews/route-wave4-sol-adversary.json) |
