# Corrected Synthesis — Superseding TR-025 (R07)

**AuthorityEffect:** None
**Status:** Corrected synthesis artifact (historical [TR-025](ledger_expedition/TR-025/response.md) is preserved unchanged)
**Source Ledger:** [ledger.jsonl](ledger.jsonl) (`sha256: 801525d732dac7d0340a783d4a5b0e38dedada89cc891adae4f672d465b216f9`)

## What Is Corrected

Historical `TR-025` correctly refused to claim an unqualified unification theorem across Omega Engine, Woland, and Symbol Game. However, its final statement resurrected an error already refuted in `TR-012`: it required retaining an obstruction pair `(x, y)` with `d(x) != d(y)` before promoting a result to *demonstrated absence* or *build structure*.

If no obstruction exists on `(X, p, d)`, no such pair exists.

## Corrected Evidence Type

For a fixed comparison domain `X`, report map `p`, and demand map `d`, define:

```text
O_{p,d} = {(x, y) in X^2 : p(x) = p(y) and d(x) != d(y)}

Evidence(p, d) =
  | Witness(x, y, h)          -- (x, y) in O_{p,d} with witness proof h
  | AbsenceCertificate(pi)    -- certificate pi that O_{p,d} = empty
  | Unknown                   -- neither certificate is available
```

`Witness` and `AbsenceCertificate` are **alternative constructors**, not conjunctive requirements. `Unknown` must never be promoted to `AbsenceCertificate`.

## Epistemic Action Selection (Preserving Two Primitive Actions)

```text
Action(s) =
  | RemoveObstruction   if Evidence(p, d) = Witness(x, y, h)
  | BuildStructure      if Evidence(p, d) = AbsenceCertificate(pi)
  | Investigate         if Evidence(p, d) = Unknown
```

`Investigate` is an epistemic step that selects between the two primitive transformations; it is not asserted as a third primitive transformation law.

## Incorporated Corrections from Earlier Rounds

1. **TR-011 (`Representable != Observable != Enforced`)**: Field count alone does not prove schema insufficiency. Before adding fields to a representation, distinguish whether information is unrepresentable, unobservable, ignored by verification, or unenforced by admission policy.
2. **TR-012 (Absence Without Obstruction Pair)**: Demonstrated absence requires an exhaustion certificate (finite `X`) or symbolic proof (arbitrary `X`), never a retained witness pair.
3. **TR-003 / TR-005 / TR-014 / TR-015 / TR-023**: Syntactic/interface compatibility (`WellTypedGraft`) does not imply demand-preserving composition (`DemandPreservingGraft`).
4. **TR-013 / TR-019 / TR-020**: Local budget admissibility does not globalize (`6 + 6 = 12 > 10`); compositional resource tracking requires an explicit additive/graded check (`(N_0, +, 0, <=)`), without prematurely requiring enriched-operad machinery.
5. **TR-021 / TR-022**: Declaring an associator operation does not establish coherence without defined semantics, typing, and demand-preserving parenthesization checks.

## Scope & Unresolved Obligations

- **What this supports:** A conditional typed-admission discipline and seven concrete design/verification distinctions grounded in the 25-call walk.
- **What this does not support:** A unification theorem across Omega Engine, Woland, and Symbol Game; general semantic composition theorems; or formal Lean 4 proofs of absence certificates or coherence.
- **Narrowest defensible claim:** On the recorded finite walk, syntactic compatibility, field count, zero residual, local budget checks, and associator declarations do not by themselves certify semantic validity, absence of obstruction, global budget safety, or coherence.
- **Next test needed:** Construct three composable finite operations and test both parenthesizations on identical records under the same demand `d` and acceptance terms.
