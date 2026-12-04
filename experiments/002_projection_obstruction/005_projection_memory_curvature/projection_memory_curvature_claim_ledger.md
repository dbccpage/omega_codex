Claim Ledger — PO-005: The Semigroup-Defect Coefficient of a Nonlinear Retraction
=================================================================================

**Paper Key:** `002_projection_obstruction/005_projection_memory_curvature`  
**Paper Identity:** `PO-005` (`005_projection_memory_curvature.md`, canonical version: `v1.0`)  
**Legacy Paper Identity:** `Paper 005` / `Paper 001M`  
**Authority:** None.

This ledger catalogs every claim in `PO-005` with its type, governing hypotheses, proof location, mechanization status, and open obligations.

---

1. Claim-by-Claim Matrix

---

| ID | Claim | Type | Hypotheses | Proof / support | Mechanization | Open obligation |
| --- | --- | --- | --- | --- | --- | --- |
| 001M-A1 | Local semigroup-defect coefficient for nonlinear retraction proved. | PROVEN, CONDITIONAL | Bounded linear generator, local $C^3$ retraction | §3.1, §4.1 | Prose-proved | PO-010 (History Cochain Adapter) |
| 001M-A2 | Banach structure, $A \in \mathcal{L}(X)$, $e^{tA}$, manifold $M$, local $C^k$ retraction are imports. | IMPORTED ORACLE BOUNDARY | Declared in §2, §9 | §2, §9 | Imported | None |
| 001M-A3 | Authority status is none. | POLICY RULE | Front matter | Front matter | None | None |
| 001M-A4 | "Projection-memory curvature" is interpretive; "semigroup-defect coefficient" $\mathcal{K}_{\Pi,A}$ is the proved object. | INTERPRETIVE / SCOPE FENCE | Front matter, §1, §6.1 | §6.1 | None | None |
| 001M-B1 | Retracted semigroup $S_t(x) = \Pi(e^{tA}x)$ and defect $\mathfrak{M}_{t,s}(m) = S_{t+s}(m) - S_t(S_s(m))$ defined. | DEFINITION | Local orbit points in domain $U$ | §2 | Defined | None |
| 001M-B2 | Differential $P_m = D\Pi_m$, tangent generator $m \mapsto D\Pi_m Am$, and normal rate $n_m = (I-P_m)Am$ defined. | DEFINITION | Differentiable retraction | §2.2 | Defined | Note: state-dependent vector field is $x \mapsto D\Pi_x Ax$; at basepoint $m$ its value is $P_m Am$. |
| 001M-B2a | Lemma 2.1: Tangency of $PAn_m$ ($P_m P A n_m = P A n_m$). | PROVEN, CONDITIONAL | Idempotent derivative $P^2=P$ | §2.3 | Prose-proved | None |
| 001M-B3 | Theorem 3.1: $C^3$ retraction gives $S_{t+s}(m) - S_t(S_s(m)) = ts \mathcal{K}_{\Pi,A}(m) + O(ts(t+s))$, where $\mathcal{K}_{\Pi,A}(m) = P A n + D^2\Pi_m(Am, n)$. | PROVEN, CONDITIONAL | Local $C^3$ retraction, bounded $A$ | §3.1 | Prose-proved | None |
| 001M-B3a | Corollary 3.2: Linear specialization ($\mathcal{K}_{\Pi,A}=0$ for linear projection). | PROVEN, CONDITIONAL | Linear retraction $\Pi$ ($D^2\Pi=0, (I-P)A P=0$) | §3.2 | Prose-proved | None |
| 001M-B4 | Theorem 4.1: $C^2$ retraction gives $S_{t+s}(m) - S_t(S_s(m)) = ts \mathcal{K}_{\Pi,A}(m) + o(ts)$. | PROVEN, CONDITIONAL | Local $C^2$ retraction, bounded $A$ | §4.1 | Prose-proved | None |
| 001M-B5 | Parabola/Rotation worked example reproduces $n=(0,-3)$ and $\mathcal{K}_{\Pi,A}=(-3,-6)$. | PROVEN COMPUTATION | Replay computation | §5.1 | Replay receipt | None |
| 001M-C1 | Refuses identification of $\mathcal{K}_{\Pi,A}$ with Mori-Zwanzig memory kernel, curvature tensor, cochain, cocycle, or cohomology class. | REFUSED / OUT OF SCOPE | Requires history carrier adapter | §6.1 | None | PO-010 |

<!-- claim-id-body-only-sync:begin -->

Body-only ID sync (packaging)
---

**AuthorityEffect:** None. Packaging hygiene; no OPEN→PROVED.

| ID | Claim | Type | Status |
|---|---|---|---|
| PO-005 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | packaging |

<!-- claim-id-body-only-sync:end -->