# PO-017 — Retraction Obstruction Calculus — Claim Ledger

**Paper Key:** `002_projection_obstruction/017_retraction_obstruction_calculus`  
**Paper Identity:** `PO-017` (`017_retraction_obstruction_calculus.md`, canonical version: `v1.0.0`)  
**Authority Effect:** `None`.  

This ledger provides a claim-by-claim inventory for `PO-017`. It explicitly categorizes definitions, declared theorems, machine-checked statements, imported results, open obligations, and refused upgrades.

---

## 1. Claim-by-Claim Matrix

| ID | Claim | Type | Hypotheses | Proof / Support | Mechanization | Open Obligation / Refusal |
|---|---|---|---|---|---|---|
| **C1** | Retraction hierarchy table (projection, section, idempotent, chain retraction, deformation retract, normalized contraction) strictly formalizes distinct map data. | CLASSIFICATION | Cochain complexes $C^\bullet, D^\bullet$ | §1 | Structural check | None |
| **C2** | Defect operator $\epsilon = 1_C - ir$ is a degree-0 cocycle in $\operatorname{End}(C^\bullet)$, and homotopy $h$ exists iff $[\epsilon] = 0 \in H^0(\operatorname{End}(C^\bullet))$. | CORE THEOREM | Chain maps $i, r$ with $r \circ i = 1_D$ | §2.1 | Matrix endomorphism complex test | None |
| **C3** | Quantitative retraction failure functional $\Phi_{\mathrm{ret}}(\epsilon) = \inf_h \|\epsilon - (dh+hd)\|$ minimizes defect in endomorphism complex. | CORE DEFINITION | Observer norm $\|\cdot\|$ on $\operatorname{End}(C^\bullet)$ | §2.2 | Numerical solver evaluation | None |
| **C4** | Idempotence $(ir)^2 = ir$ follows algebraically from $ri = 1_D$. | LEMMA | $r \circ i = 1_D$ | §3.1 | Algebraic substitution | None |
| **C5** | Normalized contraction requires side conditions $hi=0, rh=0, h^2=0$. | CONVENTION | Deformation retract $(i, r, h)$ | §3.2 | Compliance check | None |
| **C6** | AuthorityEffect status is `None`. All calculations and bounds are diagnostic. | POLICY RULE | None | Front matter & compliance box | Compliance check | None |

---

## 2. Evidence Ceiling and Scope Fences

1. **Evidence Ceiling:** All theorems are proved for finite-dimensional cochain complexes and matrix endomorphism algebras. `AuthorityEffect: None` holds unconditionally.
2. **Scope Fence:** Retraction failure analysis applies strictly to declared complexes and does not claim continuous field theory retracts without explicit cochain discretization.
