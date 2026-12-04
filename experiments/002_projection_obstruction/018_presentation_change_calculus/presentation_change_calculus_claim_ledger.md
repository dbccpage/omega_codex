# PO-018 — Presentation-Change Calculus — Claim Ledger

**Paper Key:** `002_projection_obstruction/018_presentation_change_calculus`  
**Paper Identity:** `PO-018` (`018_presentation_change_calculus.md`, canonical version: `v1.0.0`)  
**Authority Effect:** `None`.  

This ledger provides a claim-by-claim inventory for `PO-018`. It explicitly categorizes definitions, declared theorems, machine-checked statements, imported results, open obligations, and refused upgrades.

---

## 1. Claim-by-Claim Matrix

| ID | Claim | Type | Hypotheses | Proof / Support | Mechanization | Open Obligation / Refusal |
|---|---|---|---|---|---|---|
| **C1** | 5-axis presentation change classification (gauge shift, degree ascent, carrier change, coefficient change, norm change) prevents representation laundering. | CLASSIFICATION | Cochain transformations | §1 | Structural check | None |
| **C2** | Tensoring cochains with $\mathbb{Q}$ erases torsion (e.g. $\mathbb{Z}/2\mathbb{Z}$), refuting `BigRational` as a universal topology carrier. | CORE THEOREM | Ring change $\mathbb{Z} \to \mathbb{Q}$ | §1.4 | Torsion comparison script | Refuses `BigRational` as universal topological carrier |
| **C3** | Degreewise calculus $\Phi_k([\omega]) = \inf_\alpha \|\omega+d\alpha\| \cdot k$ and $\Gamma_{k+1}(\omega) = \|d\omega\|_{k+1}$ correctly isolate potential vs closure defect. | CORE DEFINITION | $k$-cochain $\omega \in C^k$ | §2 | Matrix cochain solver test | None |
| **C4** | Relational ratio $R_{\mathrm{cl}} = \frac{\Gamma_{k+1}}{\Phi_k}$ requires declared degreewise normalization or ordered pair status. | PROPOSITION | Multi-degree cochains | §2.1 | Unit compliance check | None |
| **C5** | AuthorityEffect status is `None`. All calculations and bounds are diagnostic. | POLICY RULE | None | Front matter & compliance box | Compliance check | None |

---

## 2. Evidence Ceiling and Scope Fences

1. **Evidence Ceiling:** Verified for finite cochain complexes over $\mathbb{Z}$ and $\mathbb{Q}$. `AuthorityEffect: None` holds unconditionally.
2. **Scope Fence:** Disambiguation applies to formal cochain complexes and does not claim continuous field theory equivalence without declared discretization maps.
