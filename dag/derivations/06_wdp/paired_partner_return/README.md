# DER-9151 · Exact four-step return from two supplied partners

The source is [DER-9147](../return_orbit/README.md) and its
[`ReturnOrbit` module](../../../../fm/lean/Math/WitnessedDifference/ReturnOrbit.lean)
at Omega Codex revision `cf94669f1d6ac019bd984e549561d08acdf923de`. DER-9147
establishes the exact four-step criterion for one supplied injective step.
This slice specifies the step as the composition of two supplied partners.
The finite size comparison reuses
[`ObserverResolution.not_injective_fin_of_lt`](../../../../fm/lean/Math/WitnessedDifference/ObserverResolution.lean).

## Task and assumptions

Supply maps $A,B$ on a single carrier $X$ with $A^2=B^2=\operatorname{id}_X$ and
with no fixed point for either map. One step is $T=B\circ A$. The task is to
realize a seed $x$ with $T^4x=x$ and $T^2x\ne x$. The comparison is among
`Fin n` carriers with such maps and a seed, and the cost is $n$, the number
of carrier positions.

## Derivation

The two involution laws make $T$ injective. Pointwise identity of $T$ holds
exactly when $A=B$ pointwise. The law $T^2=\operatorname{id}_X$ holds exactly
when $A$ and $B$ commute, since swapping their order gives the inverse of $T$.
Only $B^2=\operatorname{id}_X$ is needed for the first identity criterion.
The closed orbit also intertwines the cyclic product of DER-9146 with repeated
application of the composite.

DER-9147 gives four distinct values $x,Tx,T^2x,T^3x$. Applying $A$ preserves
their distinctness. The law $T(A(Ty))=Ay$ implies that a common value of the
two rows would give $Ax=T^k x$ for some $k\in\{0,1,2,3\}$. At $k=0$, $A$
fixes $x$. At $k=2$, $A$ fixes $Tx$. At $k=1$, $B$ fixes $Tx$. At $k=3$,
$B$ fixes $x$. Thus the two rows give an injection `Fin 8 → X`.

On `Fin 8`, encode $(i,b)\in\mathrm{Fin}(4)\times\mathrm{Bool}$ as
$i+4b$. The maps $A(i,b)=(-i,1-b)$ and $B(i,b)=(1-i,1-b)$ use residues
modulo four in the first coordinate. Their composite is $(i+1,b)$.
With the lower bound this attains size eight. The corresponding six-position
construction uses residues modulo three. Its double arrival survives and its
fourth arrival differs from the seed. A separate four-position construction
allows $B$ to have a fixed point and still realizes an exact four-step return.

`two_even_arrivals_embed_eight` applies the bound when the fourth-step
closure is supplied through DER-9147's two-even-arrival criterion and a
surviving double arrival. The maps, seed, and return hypotheses are supplied.
The result leaves open any rule for supplying or choosing them from the
inscription or a prior receipt.

## Checks

The [Lean file](../../../../fm/lean/Math/WitnessedDifference/PairedPartnerReturn.lean)
checks ten public statements. `combined_injective`, `combined_identity_iff`,
and `combined_square_identity_iff` use no axioms.
`exact_four_embeds_eight`, `minimum_eight`, and
`two_even_arrivals_embed_eight` use `propext` and `Quot.sound`.
`double_arrival_can_survive_without_fourth_closure` and
`dropping_freeness_allows_four_positions` use `propext`.

The independent [Rust test](../../../../code/rust/checks/checks_g09/tests/test_paired_partner_return.rs)
enumerates the 11,261 ordered pairs of perfect matchings on labeled carriers
of sizes zero through eight, including the empty pair of maps. It checks
identity and commutation by direct evaluation and uses visited positions to
compute each ordinary and even orbit. Exactly 5,040 ordered pairs have
exact-four seeds, all at size eight, for 40,320 such seed cases. The negative
controls also check the four-position failure of the bound when one partner
has a fixed point or is no longer an involution. Both Rust tests passed
through the Cargo target and in a standalone binary compiled with
`rustc --edition 2021 --test`.

```powershell
lake env lean fm/lean/Math/WitnessedDifference/PairedPartnerReturn.lean
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_paired_partner_return
```

[Atlas](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9151) · [DAG](../../../derivation_dag.json) · [Lean](../../../../fm/lean/Math/WitnessedDifference/PairedPartnerReturn.lean) · [Lean receipt](evidence/lean.json) · [Rust](../../../../code/rust/checks/checks_g09/tests/test_paired_partner_return.rs).

## Model review

The briefs ask for proofs and countermodels under stated assumptions. The formal statements and exact checks above adjudicate the candidate claims.

| Review | Brief | Visible answer | Usage and custody |
| --- | --- | --- | --- |
| Sol design | [Brief](evidence/model_reviews/route-wave2-sol-design.prompt.md) | [Answer](evidence/model_reviews/route-wave2-sol-design.answer.md) | [Receipt](evidence/model_reviews/route-wave2-sol-design.json) |
| Sol adversary | [Brief](evidence/model_reviews/route-wave2-sol-adversary.prompt.md) | [Answer](evidence/model_reviews/route-wave2-sol-adversary.answer.md) | [Receipt](evidence/model_reviews/route-wave2-sol-adversary.json) |
