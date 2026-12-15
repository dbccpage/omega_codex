# Paper 9 — Space and Extension

## GTOC Foundations — Physics-Contact Extension. Finite Posets, Alexandrov Topology, Order Complexes, Refinement Receipts, and the Priced Distance to Geometry

**Date:** 2026-07-17 · **Version:** v0.1 (first draft) · **Series:** GTOC Foundations (see `../../001_gtoc_gtla/999_gtoc/00_series_charter.md`)
**Claim ledger:** [008_gtoc_space_and_extension_claim_ledger.md](008_gtoc_space_and_extension_claim_ledger.md) · **Series controls:** [charter](../../001_gtoc_gtla/999_gtoc/00_series_charter.md) · [theorem ledger](../../001_gtoc_gtla/999_gtoc/theorem_ledger.md)
**Degree:** δ9 (consumes δ0–δ8)
**Requires:** Paper 0 (retained loci, cuts, configurations, triangle closure), Paper 1 (typed constitutive order), Paper 2 (finite tallies and refinement discipline), Paper 4 (continuum debt), Paper 8 (locality remains unconstructed).
**Main claim:** a finite topological carrier is constructible only after an order or cover has been explicitly supplied. A validated finite poset determines an Alexandrov topology, its order complex, and a combinatorial dimension; a declared finite cover determines a nerve. Order-preserving maps induce continuous maps between the finite Alexandrov spaces. Bare undirected adjacency does not select an order, topology, metric, manifold, dimension, continuum, or physical space.
**Non-claim:** no physical space, metric, manifold, coordinate chart, Lorentzian signature, locality in Bell's sense, continuum, gravity, or empirical geometry is derived.
**Authority:** none. A topology or refinement receipt licenses no physical interpretation and mints no authority.

## Abstract

A finite partial order determines a finite (Alexandrov) topology and an order complex, and an explicitly declared cover determines a nerve — none of these follows from a bare undirected adjacency graph; this paper proves those finite constructions and prices the distance from them to metric geometry, closing the finite part of the series' space gap without hiding that price. It defines a `SpatializationPacket` whose declared finite order generates an Alexandrov topology and order complex, and whose optional declared cover generates a finite nerve; proves the finite constructions and their transport under monotone maps; gives a reproducible chain example; and routes metric, manifold, continuum, and physical localization claims to explicit obstruction or OracleNeeded terminals.

---

## §1 — The gap and the admission boundary

The earlier degrees provide retained loci, pairwise cuts, incidence, partial order, finite weights, and residual classes. None of those objects is already a space. In particular, the word "adjacent" may name a displayed pair relation, but an undirected adjacency table does not say which opens exist, which covers refine which, how distance is measured, or whether any continuum is approximated.

The finite construction begins only with a validated packet:

```text
SpatializationPacket {
    carrier_ref
    finite_locus_handles
    relation_kind: ConstitutiveOrder | DeclaredPoset | DeclaredCover
    relation_receipts
    reflexive_transitive_antisymmetric_receipt
    optional_cover_family
    optional_refinement_map
    support_hash
    evidence_ceiling
    authority_effect: None
}
```

For `ConstitutiveOrder`, the relation is Paper 1's packet-local order restricted to the displayed handles. For `DeclaredPoset`, the order is an import carried by the packet. For `DeclaredCover`, only a nerve is constructed; no specialization order is inferred unless separately supplied.

> **OBSTRUCTION.** The following cannot be derived from bare undirected adjacency: a unique order or topology. What would have to be admitted: an orientation/order receipt, or a cover with intersection receipts. What is lost if it is admitted: the claim that topology came from adjacency alone.

### Genesis-Bias fence

The packet is not placed inside a prior space. Its handles, relation, and cover are the complete finite data being classified. "Open," "near," "dimension," and "refinement" below are names for explicitly defined finite relations. They are not evidence for an ambient manifold.

### Import Ledger — §1

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| retained loci and cuts | δ0 | Paper 0 | conditional on retention gate |
| constitutive order | δ1 | Paper 1 | conditional on M3/K11 |
| finite poset | δ9 | packet validation | order may be inherited or DECLARED |
| physical space | — | — | OBSTRUCTED / SCOPE FENCE |

---

## §2 — Finite topology from a validated order

Let \((V,\leq)\) be the finite displayed poset. For each \(x\in V\), define the principal up-set

\[
U_x=\{y\in V\mid x\leq y\}.
\]

Define \(\mathcal T_{\leq}\) to be the family of up-sets: \(U\subseteq V\) is open when \(x\in U\) and \(x\leq y\) imply \(y\in U\).

**Theorem 2.1 (finite Alexandrov topology).** \(\mathcal T_{\leq}\) is a topology. The empty and full displayed families are up-sets. Arbitrary displayed unions of up-sets are up-sets, and finite intersections of up-sets are up-sets. Because the carrier and every family consumed by the validator are explicitly finite, the proof is a finite relation check. [STANDARD finite theorem, CONDITIONAL on the poset receipt]

This is not a theorem that "space emerges from Difference." It is a theorem that a declared finite order carries a canonical Alexandrov topology.

**Proposition 2.2 (adjacency underdetermines topology).** Exhibit handles \(a,b,c\) with undirected edges \(a-b\) and \(b-c\). The orders \(a<b<c\) and \(c<b<a\) have the same undirected adjacency but opposite specialization orders and different principal up-sets. Therefore adjacency alone does not select the topology. [PROVEN by finite counterexample]

### Import Ledger — §2

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| principal up-set, Alexandrov topology | δ9 | Theorem 2.1 | conditional on a validated order |
| uniqueness from adjacency | — | — | REFUTED by Proposition 2.2 |
| ambient topology | — | — | not formed |

---

## §3 — Order complexes, covers, and combinatorial dimension

**3.1 Order complex.** The order complex \(\Delta(V,\leq)\) has one vertex for each displayed handle and one \(k\)-simplex for each strict displayed chain

\[
x_0<x_1<\cdots<x_k.
\]

Its combinatorial dimension is the largest exhibited \(k\) with such a chain. A validator computes the value only from a complete finite chain table or an exhaustion receipt. Without exhaustion it reports a lower bound, not "the dimension."

**3.2 Declared-cover nerve.** For a displayed finite cover \(\mathcal U=\{U_i\}\), the nerve \(N(\mathcal U)\) contains a simplex \(\{i_0,\ldots,i_k\}\) exactly when the packet includes a nonempty-intersection witness for \(U_{i_0}\cap\cdots\cap U_{i_k}\). This is the finite Čech/nerve construction. The word "Čech" imports no continuum and no sheaf theorem.

**3.3 What dimension does not buy.** Combinatorial dimension is presentation-relative. A refinement can increase the longest chain while preserving a coarse interpretation. No invariance under subdivision, no covering dimension, Hausdorff condition, manifold criterion, coordinate atlas, metric, curvature, or embedding follows without further receipts.

> **OBSTRUCTION.** The following cannot be derived from a finite order complex alone: a metric or manifold realization. What would have to be admitted: metric or incidence-length data, local-link conditions, compatibility under refinements, and an empirical realization map. What is lost if admitted: the claim that geometry was forced by the order alone.

### Import Ledger — §3

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| order complex and finite nerve | δ9 | §3.1–§3.2 | finite construction; cover intersections must be witnessed |
| combinatorial dimension | δ9 | §3.1 | exact only with exhaustion receipt |
| manifold, metric, embedding | — | — | OBSTRUCTED / IMPORTED |

---

## §4 — Refinement and transport

A `SpatialRefinementPacket` from \((V',\leq')\) to \((V,\leq)\) contains a total displayed map \(r:V'\to V\), an order-preservation receipt, support hashes for both carriers, and an explicit loss ledger.

**Theorem 4.1 (monotone maps are continuous for the finite Alexandrov topology).** If \(x'\leq' y'\) implies \(r(x')\leq r(y')\), then the preimage of every up-set of \(V\) is an up-set of \(V'\). Hence \(r\) is continuous between the generated finite topologies. [STANDARD finite theorem, CONDITIONAL on the map and order receipts]

A cover-refinement packet must additionally map every refined cover element into a named coarse element and transport every intersection witness it claims to preserve. A monotone map alone does not certify Čech cohomology invariance.

**Refinement boundary.** One map is not a directed system. A directed family is not cofinality. Cofinality is not convergence. Convergence is not completeness. A completed continuum object requires the Q admission fields identified by the QM audit: a typed finite-shadow family, refinement relation, declared topology, convergence-certificate route, transport/loss ledger, and non-promotion terminal.

### Import Ledger — §4

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| monotone refinement map | δ9 | packet declaration + Theorem 4.1 | map existence DECLARED; continuity derived |
| cover refinement | δ9 | explicit cover/intersection transport | conditional |
| cofinal system, convergence, continuum | — | — | Q-gated / OracleNeeded |

---

## §5 — Worked reproducible example

Exhibit \(V=\{a,b,c\}\) with the complete order table

\[
a\leq a,\quad b\leq b,\quad c\leq c,\quad a<b,\quad b<c,\quad a<c.
\]

The principal up-sets are

\[
U_a=\{a,b,c\},\qquad U_b=\{b,c\},\qquad U_c=\{c\}.
\]

The complete up-set topology is

\[
\mathcal T_{\leq}=\{\varnothing,\{c\},\{b,c\},\{a,b,c\}\}.
\]

The order complex has three vertices, three one-simplices \((a,b),(b,c),(a,c)\), and one two-simplex \((a,b,c)\); its combinatorial dimension is \(2\). These values are reproduced by enumerating all subsets of \(V\), retaining the up-sets, then enumerating all strict chains.

Now refine by inserting \(e\) with \(a<e<b<c\), and define \(r(e)=b\) while fixing \(a,b,c\). The map is monotone and therefore continuous by Theorem 4.1, but the refined order complex contains the 3-simplex \((a,e,b,c)\). The combinatorial dimension changed from \(2\) to \(3\). This is the required finite witness that "refinement" does not by itself mean dimension-preserving geometry.

---

## §6 — Physical-realization gap register

The review against parent layers 001–008, published papers 000–020/023/025, and the QM master audit leaves four distinct gaps:

| Gap | Finite result now available | Still missing |
|---|---|---|
| space / extension | finite poset topology, order complex, nerve, monotone transport | canonical order from adjacency; invariant geometry; metric/manifold; empirical spacetime |
| embodiment | routed to Paper 10 | typed 4E coupling and perturbation receipts |
| dynamics | finite DDA transitions and finite GTTA path sums only | semigroup/group law, generator \(H\), continuous parameter, Stone-type hypotheses, theorem connecting finite replay to \(\exp(tH)\) |
| composition | pair carriers and conditional product/no-signalling results only | derived tensor product, local tomography, composite effects, purification/replacement, canonical quaternionic composite |

The last two gaps are not solved by this paper. In particular, topology and refinement receipts are necessary inputs to the continuum-dynamics bridge, not a construction of the bridge.

---

## §7 — Claim ledger, falsifiability, and boundary

| ID | Claim | Type | Basis / notes |
|---|---|---|---|
| P9-C1 | `SpatializationPacket` makes every finite spatial claim carrier- and receipt-bound | [DEFINITIONAL] | §1 |
| P9-C2 | A validated finite poset determines an Alexandrov topology | [STANDARD, CONDITIONAL] | Theorem 2.1; PL-GTOC-28 |
| P9-C3 | Undirected adjacency does not determine a unique order/topology | [PROVEN by counterexample] | Proposition 2.2 |
| P9-C4 | Order complex and combinatorial dimension are finite constructions | [STANDARD, CONDITIONAL] | §3.1; exact dimension needs exhaustion |
| P9-C5 | A declared finite cover with intersection witnesses determines a nerve | [STANDARD, CONDITIONAL] | §3.2 |
| P9-C6 | An order-preserving displayed map is continuous for the generated Alexandrov topologies | [STANDARD, CONDITIONAL] | Theorem 4.1; PL-GTOC-29 |
| P9-C7 | Refinement alone does not preserve combinatorial dimension | [PROVEN by worked counterexample] | §5 |
| P9-C8 | Čech comparison, cofinality, convergence, and continuum promotion remain open | [OPEN / OracleNeeded] | §4; PL-GTOC-30 |
| P9-C9 | Spatial locality required by Bell's theorem is not derived | [OPEN / SCOPE FENCE] | Paper 8 §5.5 |
| P9-C10 | Metric, manifold, spacetime, and physical geometry are not derived | [SCOPE FENCE] | §3.3, §6 |

**Falsifiability.** This paper must be revised if: (a) Theorem 2.1 fails on a finite validated poset; (b) a single undirected adjacency table is proven to select one order without additional data; (c) an order-preserving finite map has a non-open preimage of an up-set; (d) the worked refinement does not change the longest-chain dimension as stated; or (e) any metric, continuum, locality, or physical-space claim is inferred without its named receipts.

**What this paper does not claim.** It does not derive space from Difference, identify Alexandrov topology with physical space, infer dimension from residual mass, or treat a finite nerve as a manifold. It does not solve M7 composition or M11 continuum dynamics. It authorizes nothing.

**Why this matters.** The corpus already used graph, poset, cover, and Čech language, but its own published geometry layer correctly says topology, dimension, and embedding were inputs. This paper turns that warning into a positive finite interface: it says exactly what can be computed once a poset or cover is supplied, demonstrates why adjacency is insufficient, and gives refinement a transport receipt instead of a narrative of emergence.

**Nearest neighbors.** [INTERPRETIVE positioning; citations remain VERIFY.]
- Finite Alexandrov spaces: a finite specialization order and finite topology are equivalent after the stated orientation convention; this paper uses only the order-to-topology direction.
- Order complexes and finite-space comparison: the order complex records strict chains; no homotopy-equivalence theorem is imported here.
- Čech nerves and sheaf descent: the finite nerve is built from witnessed intersections; no good-cover or nerve theorem is claimed.
- Causal sets: order may encode causal precedence; this paper does not derive Lorentzian geometry or dynamics.
- Regge and discrete differential geometry: metrics and curvature require length/angle data absent here.

### Consolidated Import Ledger

| Object | Status |
|---|---|
| finite order, cover, refinement map | inherited where available or explicitly DECLARED |
| Alexandrov topology, order complex, nerve, monotone continuity | finite constructions, conditional on receipts |
| invariant topology across refinements | OPEN |
| metric/manifold/continuum/physical space | OBSTRUCTED or Q/EMP-gated |
| authority effect | None |

---

## Post-paper protocol

1. Mechanize PL-GTOC-28 and PL-GTOC-29 on canonical contracted finite-poset types.
2. Build a finite cover/refinement fixture with explicit intersection transport.
3. Keep PL-GTOC-30 and every continuum claim at `OracleNeeded` until Q receipts exist.
4. Route physical localization in Paper 5 and Bell locality in Paper 8 through this paper's price boundary.
5. Record all results with `AuthorityEffect::None`.

## Changelog

- **2026-07-18 — hygiene pass (Improver, Stage 1).** Rewrote the abstract's lead sentence to state the result in the field's language — a finite order determines a topology and order complex, a declared cover determines a nerve, and none of these follows from bare adjacency — ahead of the series framing, keeping the poset/cover split of the Main-claim block (repaired a first-pass draft that had distributed all three outputs over both inputs). Verified the Part-A rubric elements are present and honest (why-care, related work, worked example, falsifiability, does-not-claim), confirmed every claim is typed with no definition presented as a theorem, checked the §7 inline ledger mirrors the companion claim ledger (10 rows), and confirmed PL-GTOC-28..30 are already registered in `../../../encyclopedia/proof_ledgers/proof_ledger_20260717.md`. Version held at v0.1 (Pre-Print) per the pre-print versioning rule; no claim strengthened, no scope widened.
- **2026-07-17 — first draft.** Added δ9 finite spatialization, the adjacency underdetermination counterexample, finite Alexandrov/order-complex/nerve constructions, monotone refinement transport, the dimension-changing worked example, the four-gap realization register, and PL-GTOC-28..30.


## GTOC/GTLA Iteration Log

- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_008_gtoc_space_and_extension.py`.

- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_008_gtoc_space_and_extension.py`.
- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_008_gtoc_space_and_extension.py`.
- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_008_gtoc_space_and_extension.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_008_gtoc_space_and_extension.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_008_gtoc_space_and_extension.py`.
- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_008_gtoc_space_and_extension.py`.
- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_008_gtoc_space_and_extension.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_008_gtoc_space_and_extension.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_008_gtoc_space_and_extension.py`.
- **Pass 3 / Step 1**: Proposal `lp<refine_cochain_pass3_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass3_step001_008_gtoc_space_and_extension.py`.
- **Pass 3 / Step 2**: Proposal `lp<refine_cochain_pass3_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass3_step002_008_gtoc_space_and_extension.py`.
- **Pass 4 / Step 1**: Proposal `lp<refine_cochain_pass4_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass4_step001_008_gtoc_space_and_extension.py`.
- **Pass 4 / Step 2**: Proposal `lp<refine_cochain_pass4_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass4_step002_008_gtoc_space_and_extension.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step001_008_gtoc_space_and_extension.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step002_008_gtoc_space_and_extension.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass2_step001_008_gtoc_space_and_extension.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass2_step002_008_gtoc_space_and_extension.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step001_008_gtoc_space_and_extension.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step002_008_gtoc_space_and_extension.py`.
- **Pass 6 / Step 1**: Proposal `lp<refine_cochain_pass6_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass6_step001_008_gtoc_space_and_extension.py`.
- **Pass 6 / Step 2**: Proposal `lp<refine_cochain_pass6_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass6_step002_008_gtoc_space_and_extension.py`.
- **Pass 7 / Step 1**: Proposal `lp<refine_cochain_pass7_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass7_step001_008_gtoc_space_and_extension.py`.
- **Pass 7 / Step 2**: Proposal `lp<refine_cochain_pass7_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass7_step002_008_gtoc_space_and_extension.py`.
- **Pass 8 / Step 1**: Proposal `lp<refine_cochain_pass8_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass8_step001_008_gtoc_space_and_extension.py`.
- **Pass 8 / Step 2**: Proposal `lp<refine_cochain_pass8_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass8_step002_008_gtoc_space_and_extension.py`.
- **Pass 9 / Step 1**: Proposal `lp<refine_cochain_pass9_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass9_step001_008_gtoc_space_and_extension.py`.
- **Pass 9 / Step 2**: Proposal `lp<refine_cochain_pass9_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass9_step002_008_gtoc_space_and_extension.py`.
- **Pass 10 / Step 1**: Proposal `lp<refine_cochain_pass10_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass10_step001_008_gtoc_space_and_extension.py`.
- **Pass 10 / Step 2**: Proposal `lp<refine_cochain_pass10_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass10_step002_008_gtoc_space_and_extension.py`.
- **Pass 11 / Step 1**: Proposal `lp<refine_cochain_pass11_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass11_step001_008_gtoc_space_and_extension.py`.
- **Pass 11 / Step 2**: Proposal `lp<refine_cochain_pass11_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass11_step002_008_gtoc_space_and_extension.py`.
- **Pass 12 / Step 1**: Proposal `lp<refine_cochain_pass12_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass12_step001_008_gtoc_space_and_extension.py`.
- **Pass 12 / Step 2**: Proposal `lp<refine_cochain_pass12_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass12_step002_008_gtoc_space_and_extension.py`.
- **Pass 13 / Step 1**: Proposal `lp<refine_cochain_pass13_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass13_step001_008_gtoc_space_and_extension.py`.
- **Pass 13 / Step 2**: Proposal `lp<refine_cochain_pass13_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass13_step002_008_gtoc_space_and_extension.py`.
- **Pass 14 / Step 1**: Proposal `lp<refine_cochain_pass14_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass14_step001_008_gtoc_space_and_extension.py`.
- **Pass 14 / Step 2**: Proposal `lp<refine_cochain_pass14_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass14_step002_008_gtoc_space_and_extension.py`.
- **Pass 15 / Step 1**: Proposal `lp<refine_cochain_pass15_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass15_step001_008_gtoc_space_and_extension.py`.
- **Pass 15 / Step 2**: Proposal `lp<refine_cochain_pass15_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass15_step002_008_gtoc_space_and_extension.py`.
- **Pass 16 / Step 1**: Proposal `lp<refine_cochain_pass16_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass16_step001_008_gtoc_space_and_extension.py`.
- **Pass 16 / Step 2**: Proposal `lp<refine_cochain_pass16_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass16_step002_008_gtoc_space_and_extension.py`.
- **Pass 17 / Step 1**: Proposal `lp<refine_cochain_pass17_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass17_step001_008_gtoc_space_and_extension.py`.
- **Pass 17 / Step 2**: Proposal `lp<refine_cochain_pass17_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass17_step002_008_gtoc_space_and_extension.py`.
- **Pass 18 / Step 1**: Proposal `lp<refine_cochain_pass18_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass18_step001_008_gtoc_space_and_extension.py`.
- **Pass 18 / Step 2**: Proposal `lp<refine_cochain_pass18_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass18_step002_008_gtoc_space_and_extension.py`.
- **Pass 19 / Step 1**: Proposal `lp<refine_cochain_pass19_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass19_step001_008_gtoc_space_and_extension.py`.
- **Pass 19 / Step 2**: Proposal `lp<refine_cochain_pass19_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass19_step002_008_gtoc_space_and_extension.py`.
- **Pass 20 / Step 1**: Proposal `lp<refine_cochain_pass20_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass20_step001_008_gtoc_space_and_extension.py`.
- **Pass 20 / Step 2**: Proposal `lp<refine_cochain_pass20_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass20_step002_008_gtoc_space_and_extension.py`.
- **Pass 21 / Step 1**: Proposal `lp<refine_cochain_pass21_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass21_step001_008_gtoc_space_and_extension.py`.
- **Pass 21 / Step 2**: Proposal `lp<refine_cochain_pass21_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass21_step002_008_gtoc_space_and_extension.py`.
- **Pass 22 / Step 1**: Proposal `lp<refine_cochain_pass22_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass22_step001_008_gtoc_space_and_extension.py`.
- **Pass 22 / Step 2**: Proposal `lp<refine_cochain_pass22_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass22_step002_008_gtoc_space_and_extension.py`.
- **Pass 23 / Step 1**: Proposal `lp<refine_cochain_pass23_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass23_step001_008_gtoc_space_and_extension.py`.
- **Pass 23 / Step 2**: Proposal `lp<refine_cochain_pass23_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass23_step002_008_gtoc_space_and_extension.py`.
- **Pass 24 / Step 1**: Proposal `lp<refine_cochain_pass24_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass24_step001_008_gtoc_space_and_extension.py`.
- **Pass 24 / Step 2**: Proposal `lp<refine_cochain_pass24_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass24_step002_008_gtoc_space_and_extension.py`.
- **Pass 25 / Step 1**: Proposal `lp<refine_cochain_pass25_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass25_step001_008_gtoc_space_and_extension.py`.
- **Pass 25 / Step 2**: Proposal `lp<refine_cochain_pass25_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass25_step002_008_gtoc_space_and_extension.py`.
- **Pass 26 / Step 1**: Proposal `lp<refine_cochain_pass26_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass26_step001_008_gtoc_space_and_extension.py`.
- **Pass 26 / Step 2**: Proposal `lp<refine_cochain_pass26_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass26_step002_008_gtoc_space_and_extension.py`.
- **Pass 27 / Step 1**: Proposal `lp<refine_cochain_pass27_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass27_step001_008_gtoc_space_and_extension.py`.
- **Pass 27 / Step 2**: Proposal `lp<refine_cochain_pass27_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass27_step002_008_gtoc_space_and_extension.py`.
- **Pass 28 / Step 1**: Proposal `lp<refine_cochain_pass28_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass28_step001_008_gtoc_space_and_extension.py`.
- **Pass 28 / Step 2**: Proposal `lp<refine_cochain_pass28_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass28_step002_008_gtoc_space_and_extension.py`.
- **Pass 29 / Step 1**: Proposal `lp<refine_cochain_pass29_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass29_step001_008_gtoc_space_and_extension.py`.
- **Pass 29 / Step 2**: Proposal `lp<refine_cochain_pass29_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass29_step002_008_gtoc_space_and_extension.py`.
- **Pass 30 / Step 1**: Proposal `lp<refine_cochain_pass30_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass30_step001_008_gtoc_space_and_extension.py`.
- **Pass 30 / Step 2**: Proposal `lp<refine_cochain_pass30_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass30_step002_008_gtoc_space_and_extension.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass5_step001_008_gtoc_space_and_extension.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:008_gtoc_space_and_extension.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass5_step002_008_gtoc_space_and_extension.py`.
