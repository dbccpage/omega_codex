# Muse prompt for CODA-A absorption

Implement the additive core of ANA-101-CODA-A in Aleph and integrate the results into ANA-000. **Append the implementation and verification commits to the existing PR on `codex/coda-a-absorption` in `dbccpage/omega_codex`.** Start from its latest remote head. Preserve this prompt and any intervening work. Leave [#1787](https://github.com/dbccpage/omega_codex/pull/1787) as the plan review. Do not open another PR, force-push or merge.

## Establish the source and terms

Read [AGENTS.md](../../AGENTS.md) and the [reviewed plan at its exact revision](https://github.com/dbccpage/omega_codex/blob/68db4a5d84e3f734cc4228f4ad011419ff4d10ad/atlas/ANA-101-CODA-A/ABSORPTION_PLAN.md). The plan is on a separate branch. The source baseline is `4ff48fcc3c063f9f2823e31dca3b6192528e0748`. Compare the current source and dependencies with that baseline. Record actual revisions, reconcile relevant changes and check for any intervening owner before adding declarations.

Start each derivation slice with the local [atlas packet](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md) for its claims. Read the terms, warnings, exclusions and counterexamples. For example, from the repository root run

```sh
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py build-packet "ANA-101-CODA-A A-T6 A-T7" --token-budget 3000
```

Follow shared terms one or two edges and inspect the exact source spans. If the packet is unavailable or misses the IDs, record the limitation and check the pinned sources directly. Do not infer absence from an empty search or repair unrelated atlas infrastructure.

Read [paper §§1–5.1](paper.md), [ledger](paper_claim_ledger.md), [claim map](docs/lean_claim_map.md), [A.lean](lean4/A.lean) and the [ANA-109 copy](../ANA-109-CODA-GTLA/lean4/A.lean). Check [Aleph’s conventions](../../fm/lean/Aleph/README.md) and [ANA-000’s consolidation map](../ANA-000-ALEPH/README.md). Preserve `AuthorityEffect: None` and `certified_implies_authorized: false`.

## Build one reusable Lean development

Use a free numbered flat module in `fm/lean/Aleph/` with a distinct projection-residual namespace. Import dependencies directly and register the module in `fm/lean/Aleph.lean`. Change Lake configuration only if required for a real target. Use the pinned `fm/lean` toolchain (4.35.0 at review). Avoid Mathlib, Std, new external dependencies, shims, copied group libraries and imports from the companions.

* [Homology](../../fm/lean/Aleph/0.4.4.0.62.Homology.lean) provides `PreMssn.Homology.AddHom` over `Lean.Grind.AddCommGroup`, including `map_sub`, `ImageRel`, `imageSetoid`, `ImageQuotient`, `quotientProjection` and `quotient_class_eq_iff`. Use these owners. The source `Coda.A.LinearMap` is additive and has no scalar action.
* [FreeAbelian](../../fm/lean/Aleph/0.4.4.0.54.FreeAbelian.lean) supplies `quotientDescend` for three groups in one universe. It fits A-T6.
* [ZeroEquivalence](../../fm/lean/Aleph/0.0.2.1.1.ZeroEquivalence.lean) supplies `OmegaCodex.ZeroEquivalence.unaryFactor`, `unaryFactor_mk` and `unaryFactor_unique` for arbitrary setoids and independent output universes. Apply these to `imageSetoid` for A-T7. Preserve the general owners and their original statements.

Prove the following with the source quantifiers. Here C acts on V, D on W, and π denotes the indicated quotient projection.

1. **A-D1, A-D2, A-T1.** Define r(x) = x − Cx, prove x = Cx + r(x) and r(x) = 0 iff Cx = x. Treat projection as the explicit term ∀ y, C(Cy) = Cy. The first two identities require no idempotence.
2. **A-T2, A-T3, A-T4a, A-T4b.** Under idempotence prove C(r(x)) = 0, r(r(x)) = r(x) and x ∈ im C iff Cx = x. Supply existence of the image/kernel decomposition and prove that every x = u + v with u ∈ im C and Cv = 0 has u = Cx and v = r(x).
3. **A-T5.** For additive T from V to W with TC = DT, derive T(r(x)) = Tx − D(Tx). Keep the universes independent. Do not assume idempotence.
4. **A-T6.** Under idempotence prove πx = πy iff x − y ∈ im C iff r(x) = r(y). Reconcile the witness orientation x = y + Cz with x − y = Cz. Bundle r as an additive map, show it kills im C and descend it to s on V/im C. Prove **all three** laws s(πx) = r(x), π(s(q)) = q and C(s(q)) = 0.
5. **A-T7.** Take any predicate R on V closed under zero, addition and negation. Use the subgroup subtype inclusion i with a local group instance if needed. Prove `ImageRel i x y ↔ R (x − y)` in both directions and relate it to equality of quotient classes. For `f : AddHom V W` with ∀ x, R x → f x = 0, derive congruence, construct a function g on V/R with g(πx) = f(x) and prove every function satisfying this equation equals g. Keep `V : Type u` and `W : Type v` independent. A factor restricted to additive competitors, one universe or just the image of a projector does not finish this row.

## Preserve the evidence boundaries

* Keep the scalar part of A-T7 at prose and rational matrix evidence. Keep A-T8 retired as **NOT A THEOREM**.
* Keep A-T9 at **PROSE PROOF / FINITE CHECKS**. State the finite rational coordinate ℓ¹ cost, the minimum over all rational repairs d₀f, C² = C and im C = im d₀. Record positivity iff r(x) ≠ 0 and invariance of both residual and distance under x ↦ x − d₀f. Separate the class, its chosen representative and the minimum. Cross-reference [ResidualDistance](../../fm/lean/Aleph/0.4.1.13.5.ResidualDistance.lean#L425-L501) with its list-length, fixed-set and negation terms. No rational optimization formalization is requested.
* Preserve A-S1 as an interpretive scope fence. A residual supplies neither a decision nor provenance. COMP-01 and COMP-02 remain Python-tested instances in ANA-101. No Rust port, GTLA expansion or canonical Projection Obstruction manuscript edit.
* Keep both standalone packages, their pinned 4.34.0-rc1 evidence, vendored copies, historical material, release manifests and exports unchanged. Compare the two A files and check their Algebra, Core, Census and Lake dependencies. Record both paths and the single new reusable owner in ANA-000. No physical deduplication or third copy of the companion.

## Integrate and verify

Write the translated mathematics and proof argument into the active [ANA-000 paper](../ANA-000-ALEPH/paper.md). For active claims use the five fields **Statement**, **Holds On (Terms)**, **Discharges / Extends**, **Counterexamples / Excluded Scope** and **Lean / Rust / Receipt Pointers**. Include the countermodel and the inference it blocks in the relevant section. Reconcile all 15 IDs in the claim ledger, map the formal results to their exact declarations and observed dependencies in `paper_lean_reference_map.yaml`, update the migration ledger and change log, and check affected dependency records. Preserve the distinction between a definition, a supplied hypothesis, a proved statement and a source-only reference. Preserve historical rows.

Check these controls explicitly and report which are Lean, prose or finite checks.

* On ℤ, C(x) = 2x at x = 1 gives C(r(1)) = −2 and r(r(1)) = 1 ≠ −1. This blocks dropping idempotence. For T = D = identity and C = 0, transport at 1 fails without intertwining.
* For R = ℤ and f = identity on ℤ, 0 and 1 have equal classes but distinct values. This blocks omitting the kernel term. Check that A-T7 elaborates with independent universes.
* For C = identity, d₀ = 0 and x = 1, the residual is zero and the distance is 1. For C(a,b) = (a + 2b,0), x = (0,1) and first-axis repairs, the residual norm is 3 and the minimum is 1. Preserve both regressions and the [retention tests](code/tests/test_a_t9_retention.py).

Before Lake, check active builds and matching receipts across worktrees. Reuse matching results and the incremental cache. Run one heavy build at a time. Build the actual new module and affected importing target under `fm/lean`. Check the exit status, import the built module from a consumer and run `#print axioms` for every new public result. Record each dependency set. Investigate anything beyond `propext` and `Quot.sound`. Allow no `sorry`, `admit`, custom axioms or silent weakening of terms.

Run `python3 fm/lean/Aleph/check_import_boundary.py` from the root. With the new file tracked, refresh the active inventories using `fm/lean/Aleph/build_aleph_tree.py` and `fm/lean/Aleph/Education/build_aleph_dag.py`. Review generated changes for unintended drift. Check the claim mappings, YAML, links, companion preservation and `git diff --check`. Follow the repository’s post-commit `sync-dag --revision HEAD` procedure. Report any unavailable check separately.

Push the finished changes to this same PR branch. Update its description with the claim-by-claim outcome, exact files and declarations, verification commands and exits, toolchains, axiom lists, counterexamples and any unresolved items. Leave any incomplete claim open and identify exactly what remains. Return the PR URL and final commit for review. Leave merging to Jeremy.
