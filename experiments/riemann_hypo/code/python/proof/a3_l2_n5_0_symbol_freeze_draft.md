# A3-L2-N5-0 — symbol / specification freeze draft (NOT AUTHORIZED)

**AuthorityEffect:** None  
**Packet class:** integrity residual documentation under `OMEGA-RESEARCH-INTEGRITY-1`  
**Execution status:** **NOT AUTHORIZED** while `rh_stop` is present  
**spawn_next_packet:** false  
**Date:** 2026-08-08  

This note **names freezes** already latent in the package capital. It does **not**
prove inequality, coercivity, density, or RH. It does **not** authorize
`rh_execute.py` derivation packets. Agents must not treat this draft as a green
A3-L2 attack plan.

---

## 1. Carrier / function class at \(N=5\) (named, not merged)

From `proof/a_n_controlling_definition.md` (Cycle 040/040b):

| Symbol | Definition (freeze) | Role |
|--------|---------------------|------|
| \(\mathcal{A}_5^{\mathrm{slice}}\) | \(\{F\in\mathcal{A}:\operatorname{supp} F\subset[-\log 5,\log 5]\}\) | A3 / B1 support-slice class |
| \(\mathcal{A}_5^{\square}\) | \(\{g*g:g\in\mathcal{G}_5\}\), \(\operatorname{supp} g\subset[-\tfrac12\log 5,\tfrac12\log 5]\) | Gram / Recipe A subclass |
| Bridge | \(\mathcal{A}_5^{\square}\subset\mathcal{A}_5^{\mathrm{slice}}\subset\mathcal{A}\) | square→slice density **OPEN** |

**Freeze rule:** never write a single silent "controlling \(A_5\)" without which class.

---

## 2. Fourier convention (master equation)

From `rh_master_equation.md` (playpen/package convention):

\[
\varphi(t)=\widehat{F}\bigl(\tfrac12+it\bigr)=\int F(x)\,e^{itx}\,dx
\]

\[
W_\infty(F)=\frac{1}{2\pi}\int_{-\infty}^{\infty}\varphi(t)\,\Psi(t)\,dt
\]

with \(\Psi(t)=\operatorname{Re}\psi(\tfrac14+\tfrac{it}{2})-\log\pi\).

**Freeze:** this is the only Fourier convention for any future freeze-write of \(W_5\).

---

## 3. Normalization slots for future \(F_\star\) (names only)

| Slot | Meaning | Freeze |
|------|---------|--------|
| `carrier_id` | named class id (`A_N_SLICE` or `BDG_CLASS_SQUARE`) | required on any future SemanticContract |
| `support_transport_law` | `convolution_self` vs `autocorrelation_reflected` | must match construction of \(F\) |
| `normalization` | e.g. unit mass / unit \(L^2\) — **not preferred** here | leave **unset** until operator freezes |
| preferred \(F_\star\) | — | **not invented** in this draft |

---

## 4. Named candidate \(\Psi_+/\Psi_-\) split (definition only)

Let \(W_5(F)\) denote the finite Weil assembly at \(N=5\) under the freezes above
(archimedean + finite prime sum truncated per package experiments — **formula not re-proved here**).

**Named split (symbols only):**

\[
Q_5(F) \;:=\; \text{``positive-looking'' majorant terms in } W_5
\quad\text{(slots: zeros-side / archimedean contribution as labeled in cycle capital)},
\]

\[
U_5(F) \;:=\; \text{``subtractive'' / residual terms in } W_5
\quad\text{(slots: oscillatory / incomplete cancellation as labeled)},
\]

subject to the **only** identity authorized as freeze text:

\[
\boxed{W_5(F) = Q_5(F) - U_5(F)}
\quad\text{(algebraic rearrangement of a named split — not } W_5\ge 0\text{)}.
\]

**No** construction of \(\Psi_\pm\) beyond naming is authorized.  
**No** positivity of \(Q_5-U_5\) is claimed.

---

## 5. Desired future property (both NOT AUTHORIZED)

| Property | Statement | Authorization |
|----------|-----------|---------------|
| NONNEGATIVITY | \(Q_5-U_5 \ge 0\) on frozen class | **NOT AUTHORIZED** |
| COERCIVITY | \(Q_5-U_5 \ge c\|F\|^2\), \(c>0\) | **NOT AUTHORIZED** |

Operator must issue a later packet id (e.g. A3-L2-N5-1) after clearing STOP to
attack either.

---

## 6. Imported classical lemmas (names only; no new lemmas)

- Weil explicit formula / positive-type criterion (classical)
- Bochner-type positive-type reading of \(\varphi\ge 0\) (as used in package cycles)
- Digamma / archimedean \(\Psi\) identities already cited in Cycle 2 capital
- Support transport for \(F=g*g\) (integrity DEF-C001 class)

No new lemma is minted by this draft.

---

## 7. Plan text only (not experiments)

**Positive control strategy (plan):** construct even \(g\in C^2\) with
\(\operatorname{supp} g\subset[-\tfrac12\log 5,\tfrac12\log 5]\), set \(F=g*g\),
replay \(W_5\) under frozen Fourier convention; expect \(W_5=Q_5-U_5\) by split
definition; **do not** claim \(W_5\ge 0\).

**Counterexample strategy (plan):** target square→slice overclaim — exhibit
(or cite existing) failure modes where Gram positivity does not upgrade to
slice positivity without `A_N_SQUARE_TO_SLICE_BRIDGE`; refuse silent upgrade.

---

## 8. Terminals

| Terminal | When |
|----------|------|
| `SPECIFICATION_DRAFT_COMPLETE` | this document freezes names only (current) |
| `SPECIFICATION_COMPLETE` | human adopts freezes into `rh_next_packet` after STOP clear |
| `BLOCKED_ON_OPERATOR_RULING` | any attempt to execute inequality under STOP |

**Integrity classification:** freeze draft is **not** derivation capital.  
Gate: `action_kind=derivation` remains BLOCKED while `rh_stop` exists.
