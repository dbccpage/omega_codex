# Paper 6 — Information

## GTOC Foundations — Physics-Contact Extension. Structural Information, Channels, the Combinatorial Capacity Bound, Finite Data-Processing, and the Priced Doors to Shannon and Quantum Information

**Date:** 2026-07-17 · **Version:** v0.1 (hygiene and routing repair) · **Series:** GTOC Foundations, Physics-Contact Extension (Papers 4–10; see `../../001_gtoc_gtla/999_gtoc/00_series_charter.md` and `../../001_gtoc_gtla/999_gtoc/theorem_ledger.md` §5)
**Claim ledger:** [007_gtoc_information_claim_ledger.md](007_gtoc_information_claim_ledger.md) · **Series controls:** [charter](../../001_gtoc_gtla/999_gtoc/00_series_charter.md) · [theorem ledger](../../001_gtoc_gtla/999_gtoc/theorem_ledger.md)
**Degree:** δ6 (consumes δ0–δ5; cites δ3)
**Requires:** Paper 0 (δ0: residual, witness, $Q^1$ relational, non-vacuity repairs), Paper 2 (δ2: matching with local incidence, tallies, additivity, block-construction cancellation, attainment §3.4), Paper 3 (δ3: observers as declarations; GTMUR row of the tower table), Paper 5 (δ5: stable residuals, class discipline).
**Main claim:** the external review's three-way division of information is executed exactly. **(1) Classification sensitivity** is derivable at δ6: the removal-sensitivity of a residual diagnosis — which exhibited classes change classification when a component is removed — is a per-exhibition tally. **(2) Channel and capacity** are derivable: a channel is a declared observation window (carrier fragment + declared comparisons + declared gauge — the charter's dissolved observer, nothing more); capacity is the largest exhibited tally of pairwise channel-distinguishable residual classes; the **exhibited-pattern bound** (capacity ≤ tally of exhibited outcome-patterns on the window) is a theorem, the brief's **witness bound** (capacity ≤ witness multiplicity) is its corollary under a disjoint-support discipline, and the **finite data-processing inequality** (a declared *non-refining, covering* transport never increases capacity — the load-bearing disciplines are difference-*reflection* and coverage, named and declared; difference-preservation alone is neither used nor sufficient) is a theorem — the derived finite form of GTMUR's monotone defect reduction, with **loss** the exhibited ledger of unmatched and merged classes. **(3) What is not derivable, each priced:** Shannon capacity and entropy (logarithm — not even R2a-cheap for general values; chance semantics — obstructed at Paper 2 §7.3; ergodic source — modality), mutual information's logarithmic form (its finite surrogate is the mechanized product-defect of QM_019), and quantum information (density operators, partial trace — Q-gated imports per QM_022/023).
**Non-claim:** no bits in the logarithmic sense, no entropy, no Shannon theorems, no Holevo-type results, no semantic information, no claim that information is physical or that physics is informational. Registered in §6.
**Authority:** none. A capacity is a tally under declarations; it licenses nothing.
**State note (binding).** Authored against the post-2026-07-14-verdict, post-2026-07-15-review state of Papers 0–5 (conditionalities K1-relativity, PL-GTOC-11/12/13 inherited row by row; the repaired cancellation lemma of Paper 2 §3.3 is consumed wherever products and slice-tallies appear).

**Retention inheritance note.** Information here is distinguishability among retained residual classes under declared windows. A flicker with no retained witness is not a noisy bit, a missing message, or a channel symbol; it is outside the capacity count. A retained but unclosed edge with no rule likewise supplies no information-theoretic object until a declared window and comparison family exist.

## Abstract

This paper constructs structural information as classification sensitivity over declared finite windows, proves an exhibited-pattern capacity bound and a finite data-processing theorem under explicit reflection and coverage hypotheses, and records a loss ledger for transport. Shannon entropy, asymptotic coding, semantic information, and quantum information remain outside the result because logarithmic, probabilistic, source, and Hilbert-space structure has not been derived.

---

## §1 — The problem, stated exactly, and the three-way split

The brief asks for channel capacity "from the series' own resources." The external review (2026-07-15) rules the target threefold, and the division is adopted as binding structure:

1. **Classification sensitivity** — how much a residual diagnosis changes when a component is removed. Attachable *after obstruction diagnostics*; derivable here (§2).
2. **Finite Shannon information** — conditional on finite normalized weights **and** logarithmic scalar structure, outcome partitions, joint carriers, marginal maps. Partially constructible (the carriers and marginals are δ2 objects), logarithmically obstructed (§6.1).
3. **Quantum information** — conditional on density operators, spectral calculus, tensor composition, partial trace. Q-gated imports; not touched (§6.3).

The series' prior resources fix what "information" can *mean* here: no chance (Paper 2 §7.3), no modality (Paper 0 §8.5), no logarithm (no transcendental scalars at any derived degree). What survives those refusals is exactly the combinatorial core: **distinguishability under declared comparisons, counted**. This paper derives that core and proves the two theorems it supports — the capacity bound and data-processing — then prices everything the word "information" usually smuggles.

### Import Ledger — §1

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| residual class, witness, stable residual | δ0/δ5 | Papers 0, 5 | class discipline conditional K2/K5 |
| tally, product, slice, attainment | δ2 | Paper 2 §3 (repaired) | ratios/scalars conditional on PL-GTOC-12 where used |
| information (any sense) | δ6 | §2–§5 below | not yet available in this section |
| chance, modality, logarithm | — | — | refused/obstructed upstream (P2 §7.3; P0 §8.5); §6 prices the log |

Connective audit: watchlist occurrences in §1 (*after*, *then*) are exposition-order presentation artifacts per the charter's standing clause, none load-bearing; the normative *must*-statements of the review's division are quoted rulings, not derived modality.

### Genesis-Bias Fence — No Prior Information Space

This paper does not begin with messages, sources, receivers, codes, sample spaces, semantic contents, random variables, probability measures, physical channels, or quantum states. It begins with exhibited residual diagnoses and declared comparison windows.

**Classification sensitivity** is not a substance, signal, message, meaning, or physical quantity. It is the removal-sensitivity of an exhibited residual diagnosis: which classifications change when an exhibited component is removed.

A **channel** is not a wire, medium, observer, or conduit. It is a declared observation window: an exhibited fragment, a declared comparison family, and, where needed, a declared gauge. Residual classes do not literally flow through it; their representative patterns restrict to the window and are confronted by the declared comparisons.

**Capacity** is not Shannon capacity. It is the largest exhibited tally of pairwise distinguishable residual classes under the declared window. A logarithmic unit, stochastic source, codebook, asymptotic rate, entropy, or chance interpretation is not present.

The $\mathbb{D}$-alphabet is a **bit-shadow**, conditional on K1. It is not a foundational bit, not "it from bit," and not a qubit.

A transport is not a physical transmission process. It is a declared matching with named transport disciplines. Data-processing here means non-refinement of exhibited distinctions under a covering transport; it is not a probabilistic theorem.

> **GENESIS-BIAS AUDIT.** Does this section explain information by presupposing a prior message space, sample space, source, receiver, semantic domain, communication medium, physical channel, stochastic process, codebook, Hilbert space, or observer outside the packet? If so, declare and price that antecedent, replace it with exhibited residual/window/transport data, or stop with an OBSTRUCTION.

---

## §2 — Classification sensitivity: removal-sensitivity of the diagnosis

**2.1 Removal and Quotient Transport.** For an exhibited carrier $K$ and an exhibited component $x$, an exhibited **removal** $K \setminus x$ is a re-cutting of $K$. Comparing a diagnosis on $K$ with one on $K \setminus x$ requires a common transport contract, since they have different carriers and repair spaces. We define the **QuotientTransportPacket**:
```text
QuotientTransportPacket {
    source carrier
    target carrier
    C⁰ transport
    C¹ transport
    d⁰ compatibility
    induced Q¹ transport
    support/loss ledger
}
```
Removal sensitivity is defined using changes under the induced quotient map $\overline r_x: Q^1_K \to Q^1_{K \setminus x}$. Without this explicit transport, comparing classes across carriers is ill-typed.

**2.2 Definition (classification sensitivity of a component).** The **removal-sensitivity** of $x$ for the diagnosis of $K$ is the exhibited family of residual classes whose classification differs between $K$ and $K \setminus x$ — classes removable in one and residual in the other, present in one and absent in the other (carried-pattern comparison as in Paper 5 §2.2(2)). Its tally,

$$\Delta(x) := \big|\,\{\text{exhibited classes whose classification flips under } K \setminus x\}\,\big|,$$

is the **diagnostic contribution of $x$**: $\Delta(x)$ tallies how much the exhibited diagnosis changes under the exhibited removal of $x$. $\Delta(x) = 0$ (zero as negative diagnostic, Paper 2 §3.1): no exhibited class's status depends on $x$ — $x$ is diagnostically idle *in this exhibition*. [PROVEN-grade construction: a per-exhibition comparison of two exhibited diagnoses; conditional on the class discipline]

**2.3 What this is and is not.** This is the review's "sensitivity of residual classification to removal," made a tally. It is exhibition-indexed (a richer exhibition can change $\Delta(x)$ — inherited relativity, Paper 5 §3.4); it is not counterfactual (the removal must be exhibited, not entertained); and it is not yet *transmitted* anything — transport is §3. Classification sensitivity is the static half of the concept; channels are the transported half.

### Import Ledger — §2

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| removal $K \setminus x$ (exhibited re-cutting) | δ6 | §2.1 | per-exhibition; unexhibited removals REFUSED (modality) |
| removal-sensitivity family; $\Delta(x)$ | δ6 | §2.2 | conditional on class discipline (K2/K5); untested where no removal exhibited — flagged |
| diagnostic idleness ($\Delta = 0$) | δ6 | §2.2 (negative diagnostic) | exhibition-indexed — flagged |
| counterfactual dependence | — | — | REFUSED (P0 §8.5); removal is exhibited or absent |

Connective audit: "depends on $x$ being there" is cashed as the exhibited two-diagnosis comparison; no modal residue.

---

## §3 — Channels

**3.1 Definition (channel = dissolved observer over a window).** A **channel** is a δ3 declaration with three components, none new: an exhibited **window** (a carrier fragment $F$ — loci and cuts of $K$, per-exhibition), a **declared comparison family** $J$ on the window (K6 — the charter's dissolved observer: a declared-comparison scope plus the Root Certifier, nothing else), and a **declared gauge** for any mass-readouts (δ3, per the A5/A6 pricing; not needed for tally-form results below). Residual classes are **read by** the channel via a `QuotientTransportPacket` projecting $Q^1_K \to Q^1_F$, ensuring proper quotient descent rather than relying on representative-level restrictions.

**3.2 Channel-distinguishability.** Exhibited residual classes $[h], [h']$ are **channel-distinguishable** when some declared comparison of $J$ separates their restricted patterns on $F$ — a per-exhibition, K6-disciplined fact (token-apartness never among the declared comparisons; K3 exclusion standing). Scope, stated exactly (2026-07-15 tightening): distinguishability is invariant under *common* gauge shifts of both representatives (Paper 5 §3.2(ii)-style parity argument on the window); under independently shifted representatives it is in general a relation on exhibited representatives, per-exhibition, and every §4 use reads it that way — of the exhibited representative patterns. [PROVEN, CONDITIONAL: K5/K6]

**3.3 Channel Morphisms (2026-07-15 second-pass form — the load-bearing disciplines named).** A **channel morphism** is a declared matching between input-side and output-side exhibited class families, equipped with selected transport disciplines. It is a declared matching (Paper 2 §2.1's local-incidence discipline) from an exhibited input-side family of residual classes to an output-side family, together with two **declared transport disciplines**, distinct and separately priced (the adversary pass showed the first draft used one while declaring the other):

- **(T-pres) difference-preservation** — declared input differences carry forward to the images (Paper 2 §2.1(iii)'s direction);
- **(T-refl) non-refinement / difference-reflection** — $J_{\mathrm{in}}$-indistinguishable inputs have $J_{\mathrm{out}}$-indistinguishable images: the transport *mints no new declared distinctions*. This is **not** a consequence of (T-pres) — the two are converses, neither implies the other — and it is (T-refl), not (T-pres), that the data-processing theorem consumes (§4.3);
- **(T-cov) coverage** — the transport's output-side family is the output window's *full* exhibited class family (no exhibited output class stands outside the transport). Without (T-cov), output classes with no preimage escape the pullback and capacity can exceed the input's trivially.

Each discipline is a declaration with K6's price; a declared transport may carry any subset of them, and every §4 claim names which it uses. This is the GTMUR object (tower view 995: "transport & loss ledgers" — Paper 3 §3) at its foundational degree; nothing about a transport is derived to *exist* — what is derived is what a transport carrying the named disciplines must obey.

### Import Ledger — §3

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| window $F$ | δ6 | §3.1 (exhibited fragment) | — |
| channel (window + $J$ + gauge) | δ3/δ6 | §3.1 | DECLARED — the dissolved observer; gauge needed only for mass-readouts |
| channel-distinguishability | δ6 | §3.2 | conditional K5/K6; class-level, flagged |
| channel morphism | δ3/δ6 | §3.3 (declared matching) | DECLARED existence; derived constraints §4.3 |

Connective audit: "pass through" is defined as restriction-plus-confrontation (§3.1); no flow.

---

## §4 — Capacity: the bound and the data-processing theorem

**4.1 Definition (one-shot distinction capacity).** The **one-shot distinction capacity** (or finite obstruction-profile capacity) of a channel measures the maximum size of a displayed family whose members remain pairwise distinguishable under the declared observation profile. 

Because computing a true maximum requires exhausting all possibilities, we distinguish two grades via a required exhaustion receipt:
```text
CapacityRegistry {
    admitted profiles
    candidate distinguishable families
    pairwise-distinction receipts
    tally witnesses
    exhaustion receipt
}
```
- **ObservedCapacity**: The largest displayed distinguishable family (a lower bound).
- **CertifiedCapacity**: The capacity proven by providing an explicit exhaustion receipt in the `CapacityRegistry`.

**4.2 Theorem (the exhibited-pattern bound), and the brief's bound as corollary.**

**(a) Pattern bound.** $\mathrm{cap}(F,J) \le$ the tally of exhibited $J$-outcome-patterns on $F$. *Proof.* Map each class of a distinguishable family $D$ to its exhibited outcome-pattern (the bundle of $J$-comparison outcomes of its restricted representative). By definition of distinguishability the map separates distinct members of $D$ — distinct classes exhibit distinct patterns — so $D$ matches a subfamily of the exhibited pattern family, and tallies compare (Paper 2 §3.1–3.2). $\blacksquare$ [PROVEN, per-exhibition]

The bound is *per-exhibition sharp in form*: it counts **exhibited** patterns, not the modal totality of all $\mathbb{D}$-patterns on $F$ (that totality — the $2^{|F|}$ of textbook coding — is exactly what §8.5 of Paper 0 refuses to quantify over; where an exhibition displays all patterns, the numbers coincide, and *displaying them is the exhibition's work, not logic's*).

**(b) Worked reproducible counterexample and conditional witness bound.** If the distinguishable family is **solely-witnessed** — each class of $D$ has an exhibited witness locus in $F$ at which it alone (among $D$) differs under $J$ (disjoint witness support, the $\ell^1$-flavored discipline of Paper 2 §5) — then $\mathrm{cap}$-restricted-to-such-families $\le |W_F|$, the witness multiplicity of the window: the class-to-sole-witness map separates $D$, and tallies compare. *The brief's "capacity ≤ witness multiplicity" holds under this hypothesis and is refuted without it*: two loci with all four $\mathbb{D}$-patterns exhibited distinguish four classes with two witnesses — the pattern bound (a) is the general truth, the witness bound (b) the disjoint-support case. [PROVEN, per-exhibition; the hypothesis is load-bearing and flagged]

**4.3 Theorem (finite data-processing — capacity never increases under transport).** Let $T$ be a declared non-refining, covering channel morphism (§3.3) from input side to output side. Then every output-side pairwise-distinguishable family pulls back along $T$ to an input-side pairwise-distinguishable family of the same tally; hence

$$\mathrm{cap}_{\mathrm{out}} \le \mathrm{cap}_{\mathrm{in}}.$$

**Hypotheses (named per §3.3): $T$ carries (T-refl) and (T-cov).** *Proof (2026-07-15 second-pass form — the first draft's proof used (T-pres)'s converse while citing (T-pres); withdrawn and replaced).* By (T-cov), every exhibited output-window class is $T$-matched, so every output-side pairwise-distinguishable family pulls back along the matching to an input-side family of equal tally. Pulled-back families are pairwise-distinguishable by **(T-refl)** read contrapositively: were two preimages $J_{\mathrm{in}}$-indistinguishable, non-refinement would make their images $J_{\mathrm{out}}$-indistinguishable, contradicting the output separation. The maximum over exhibited output families is therefore dominated by $\mathrm{cap}_{\mathrm{in}}$. $\blacksquare$ [PROVEN, CONDITIONAL on the declared (T-refl) + (T-cov) disciplines under K6 — *not* on (T-pres), which is neither used nor sufficient: a (T-pres)-only transport can mint new output distinctions and drive $\mathrm{cap}_{\mathrm{out}}$ above $\mathrm{cap}_{\mathrm{in}}$, the recorded failure scenario]

This is GTMUR's **monotone defect reduction** in its ground form: a non-refining transport cannot manufacture distinguishability. **Loss** is the exhibited remainder, and its bookkeeping is now discipline-consistent (the first draft's was not): under (T-refl), **mergers** (input pairs distinguishable, images not) are the *possible* strict case and the ledger counts them; under (T-pres) mergers would be impossible — which is exactly the sign that (T-pres) was the wrong discipline for a loss-accounting theorem. The **loss ledger** = exhibited unmatched input classes (where (T-cov) is not also declared input-side) plus exhibited mergers — per-exhibition, which is what tower view 995 declares and here acquires its derived floor. Fidelity-talk (how much survives) is ratio-valued and inherits the scalar-package conditionality (PL-GTOC-12).

**4.4 Classification sensitivity meets capacity (downgraded 2026-07-15).** The first draft claimed: $\Delta(x) = 0$ for all exhibited removals implies channel-idleness of $x$. The adversary pass refuted the implication under §2.2's definition: $\Delta$ counts *per-class status flips* (removable/residual; present/absent) and is therefore **blind to mergers** — two classes both residual in $K$ and in $K \setminus x$, differing only at $x$, give $\Delta(x) = 0$ while a window containing $x$ separates them and none omitting $x$ does. The claim is accordingly withdrawn to: **[INTERPRETIVE, per-exhibition]** — $\Delta(x)$ and $\mathrm{cap}$ measure related but non-equivalent sensitivities (status-sensitivity vs distinction-sensitivity), and for every *exhibited* declared channel one may check directly whether its distinctions run through $x$; no implication from $\Delta(x) = 0$ is asserted. A merger-sensitive refinement of $\Delta$ (counting flips of pairwise class-distinctness under removal) is the natural repair and is logged as an open line under PL-GTOC-17's scope note rather than claimed.

### Import Ledger — §4

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| capacity $\mathrm{cap}(F,J)$ | δ6 | §4.1 (max by finite comparison, A7 discharge) | exhibition-indexed — flagged |
| exhibited-pattern bound | δ6 | **Theorem 4.2(a)** | [PROVEN]; mechanization target PL-GTOC-17 |
| witness bound (brief's form) | δ6 | Corollary 4.2(b) | holds under sole-witness/disjoint-support hypothesis ONLY — flagged; counterexample displayed |
| $2^{|F|}$ pattern totality | — | — | REFUSED as totality (P0 §8.5); coincides with exhibited count only when exhibited |
| transport disciplines (T-pres), (T-refl), (T-cov) | δ3/δ6 | §3.3 | DECLARED, separately — flagged; (T-refl)+(T-cov) are the data-processing hypotheses |
| finite data-processing $\mathrm{cap}_{\mathrm{out}} \le \mathrm{cap}_{\mathrm{in}}$ | δ6 | **Theorem 4.3** (second-pass proof) | [PROVEN, CONDITIONAL on declared (T-refl)+(T-cov)]; (T-pres) neither used nor sufficient — flagged; PL-GTOC-17 (amended statement) |
| Δ-capacity link | — | §4.4 (downgraded) | [INTERPRETIVE] — Δ merger-blind; implication withdrawn |
| loss ledger; fidelity | δ6 | §4.3 | loss = tally (free); fidelity ratio-valued — conditional PL-GTOC-12; GTMUR (995) floor |

Connective audit: *forward* in §4.3 tracks the declared transport's orientation (a δ1-licensed asymmetry of the declared matching's role-typing), not time; maxima are per-exhibition finite comparisons.

---

## §5 — The minimal alphabet: 𝔻, the bit-shadow

**5.1 The two-class channel.** The basic two-class window distinguishes the $\mathbb{D}$-alphabet: one declared comparison, two exhibited outcome-patterns, capacity two-classes. Per the external review's placement ruling, this object is **bit-like, not qubit-like**: a *conditional two-state comparison alphabet* (conditional on K1 — the exhaustive bivalence ruling is what makes the alphabet two-valued; all of this section is K1-relative per the charter). The bit-shadow is not prior to difference; it is $\mathbb{D}$, obtained only through the K1 bivalence ruling.

**5.2 The unit-price note (multiplicativity conditioned, 2026-07-15).** Calling the two-class channel "one bit" imports the logarithmic unit ($\log_2$ of the class-count) — priced with Shannon in §6.1, not paid here. What is free is the class-count itself; its *multiplicativity* is **conditional on a declared hypothesis the first draft left unnamed** (adversary finding): declare two windows **jointly realized** when (a) they are disjoint fragments and (b) for every pair $(c_1, c_2)$ of their distinguishable classes an exhibited joint class restricts to $c_1$'s pattern on the one window and $c_2$'s on the other — the **pair-realization declaration** (a δ6 K6-style declaration). Pair-realization is not independence. It is an exhibited joint-realization table. Independence would be a later probabilistic or product-law reading and is not derived here. Exhibited class families can carry global constraints — parity around cycles — that leave combinations unexhibited. Under pair-realization, distinguishable families compose by pair-formation (Paper 2 §3.2 products, the repaired cancellation machinery governing the arithmetic) and class-counts multiply; without it only $\le$ holds. The pre-logarithmic content of additivity-of-bits is thus exhibited without logarithms, at the price of one named declaration. [PROVEN, CONDITIONAL: scalar package + the declared pair-realization hypothesis]

**5.3 Pointer to Paper 7.** What more a *qubit* is than this bit-shadow — phase fiber, non-commuting windows, ℓ²-readout — is exactly Paper 7's subject, where each increment is priced (QM_025/026/028 boundaries). Here only the floor is fixed: the two-state comparison alphabet is derived (K1-relative); everything "quantum" about a two-level system is not.

### Import Ledger — §5

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| two-class channel; 𝔻-alphabet (bit-shadow) | δ6 | §5.1 | K1-relative — flagged (charter major-cost note) |
| "one bit" (logarithmic unit) | — | — | IMPORTED if used — priced with Shannon (§6.1); not used |
| class-count multiplicativity (joint windows) | δ6 | §5.2 | conditional on scalar package (products) — PL-GTOC-12 |
| qubit | — | — | deferred to Paper 7 — priced there, not here |

Connective audit: clean.

---

## §6 — The priced doors (obstruction register)

**6.1 Shannon information.**

> **OBSTRUCTION.** The following cannot be derived from what is available at this degree: Shannon entropy, Shannon channel capacity, and the bit as logarithmic unit. The finite combinatorial channel discipline operates without these imports. To reach standard information theory, a stratified price ladder applies:
```text
Log-count information:
    log of finite distinction capacity
Finite Shannon entropy:
    finite probability valuation + logarithmic scalar extension
One-shot coding:
    finite code alphabet + code-length and prefix contracts
Asymptotic Shannon theory:
    source sequence, product law, typicality, limits
Operational chance reading:
    separate semantic adapter
```
Chance is an interpretation, not a mathematical prerequisite. The finite Shannon entropy requires a finite probability valuation and logarithmic scalars, but not a stochastic chance ontology. Binary code length can also be studied as a finite combinatorial quantity (e.g. least $k$ with $N \le 2^k$) before invoking real logarithms.
What finite obstructional information *does* support without those imports — stated as the positive deliverable the brief demanded: the class-count calculus (§4.1), the two bounds (§4.2), data-processing (§4.3), loss ledgers (§4.3), removal-sensitivity (§2.2), and multiplicative composition (§5.2). That is a combinatorial channel discipline with no logarithm anywhere.

**6.2 Mutual information; its finite surrogate.** Joint carriers and marginal tallies are δ2-constructible (pair-families; slice-tallies via the repaired block machinery — the review's "requires a joint carrier and marginalization" is satisfiable *for the carriers*). What is not constructible is the logarithmic functional $I(X;Y)$ on them (§6.1(a)). The derived finite surrogate of mutual dependence is the **product-defect**: the corpus's mechanized non-factorization mass $\Phi(w) = \sum_{a,b} |w(a,b) - w_A(a) w_B(b)/W|$ with $\Phi(w) = 0 \Leftrightarrow$ exact factorization (QM_019, `Phi_zero_iff_factors`, ENC-1123 — an $\ell^1$ object on rational tables, exactly this series' scalar grade). Correlation-as-obstruction is thus available where correlation-as-log-information is not; Paper 8 builds on precisely this floor.

**6.3 Quantum information.** Density operators as diagonal residual weights, channels as stochastic kernels with CPTP lifts, partial trace, Holevo-type bounds: each is an import the QM series has already located and fenced (QM_022, QM_023; QM_026's explicit "not a derivation or finite version of Holevo's theorem"). Q-gated wholesale; this paper adds only the observation that its Theorem 4.3 is the *classical, finite* shadow of data-processing — the quantum form requires the full imported CPTP apparatus, and no part of it is derived here.

### Import Ledger — §6

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| entropy, Shannon capacity, bit-as-unit | — | — | **OBSTRUCTION** §6.1 — log (R2b), chance (P2 §7.3), ergodicity (modality); three-part price |
| joint carrier, marginal tallies | δ2/δ6 | §6.2 (products + slices) | conditional on scalar package |
| mutual information $I(X;Y)$ | — | — | IMPORTED if used (log); finite surrogate = product-defect $\Phi$ (QM_019, MECHANIZED) — cited |
| density operator, CPTP, partial trace, Holevo | — | — | Q-gated imports (QM_022/023/026) — never used |

Connective audit: clean; "surprise/typicality" occur only inside the refused reading.

---

## §7 — Claim ledger, falsifiability, boundary

**7.1 Claim Ledger.**

| ID | Claim (location) | Type | Basis / notes |
|---|---|---|---|
| P6-C1 | Removal-sensitivity $\Delta(x)$ constructible; untested where no removal exhibited (§2.2) | [PROVEN, CONDITIONAL] | class discipline K2/K5; non-vacuity discipline inherited |
| P6-C2 | Channel as dissolved observer over a window (§3.1) | [PROVEN, CONDITIONAL] | composition of declared objects; no new conventions |
| P6-C3 | Exhibited-pattern bound (§4.2a) | [PROVEN, CONDITIONAL] | H: K5/K6 (class discipline + declared comparisons, per §3.2's scope); injectivity + tally comparison; Lean target PL-GTOC-17 |
| P6-C4 | Witness bound under sole-witness hypothesis; counterexample without it (§4.2b) | [PROVEN, CONDITIONAL] | hypothesis load-bearing — the brief's unconditional form is *corrected*, not adopted |
| P6-C5 | Finite data-processing inequality (§4.3, second-pass proof) | [PROVEN, CONDITIONAL] | H: declared (T-refl) + (T-cov) disciplines (K6); (T-pres) neither used nor sufficient — first-draft proof withdrawn; GTMUR ground form; PL-GTOC-17 (amended) |
| P6-C5b | Δ-capacity link (§4.4) | [INTERPRETIVE] | downgraded 2026-07-15 — Δ is merger-blind (counterexample); implication withdrawn; merger-sensitive Δ logged as open line |
| P6-C6 | Loss ledger (tally) free, discipline-consistent under (T-refl); fidelity ratio-conditional (§4.3) | [PROVEN, CONDITIONAL] | PL-GTOC-12 for ratios |
| P6-C7 | 𝔻-alphabet as bit-shadow; class-count multiplicativity under the declared pair-realization hypothesis (§5) | [PROVEN, CONDITIONAL] | K1-relative — flagged; scalar package + pair-realization DECLARED (2026-07-15); without it only $\le$ |
| P6-C8 | Shannon triple-priced; mutual-information surrogate = QM_019's $\Phi$ (§6.1–6.2) | [OPEN] + [STANDARD within corpus] | obstruction stated; ENC-1123 mechanized citation |
| P6-C9 | Quantum information Q-gated (§6.3) | [SCOPE FENCE] | QM_022/023/026 boundaries adopted |

**7.2 Falsifiability.** This paper fails if: (a) a distinguishable family is exhibited exceeding the exhibited-pattern bound (refuting 4.2a — a finite check); (b) a declared transport carrying (T-refl)+(T-cov) is exhibited that increases capacity (refuting 4.3 — a (T-pres)-only transport increasing capacity refutes nothing; that is the recorded failure scenario); (c) the sole-witness counterexample of §4.2b is shown ill-formed (then the brief's unconditional bound might stand and P6-C4's correction was wrong); (d) entropy or Shannon capacity is derived from δ0–δ6 resources without the §6.1 imports (the obstruction falls — a major positive result); (e) an unflagged totality (all patterns, all windows, all families) is found doing load-bearing work in §4.

**7.3 What this paper does NOT claim.** No Shannon theory; no entropy; no coding theorems; no semantic or pragmatic information; no "it from bit" — the direction here is bit-shadow *from* difference, under K1, priced; no physical channels; no quantum information; no authority.

**7.4 New proof obligations** (recorded in `omega_engine/research/encyclopedia/proof_ledger_20260715.md`):
- **PL-GTOC-17 (LEAN4, not-gating-honesty; statement amended 2026-07-15 second pass):** on finite types: (i) if classes map injectively to exhibited outcome-patterns then card(family) ≤ card(patterns) (`Fintype.card_le_of_injective`); (ii) the sole-witness corollary; (iii) pullback of a distinguishable family along a **difference-reflecting, covering** map is distinguishable of equal card, hence capacity monotonicity — the first-pass "difference-preserving" hypothesis was the converse of what the proof needs and is withdrawn; mechanizing P6-C3/C4/C5. Open line (not an obligation yet): a merger-sensitive refinement of Δ (§4.4).

**7.5 Why this matters.** Information talk is where finite programs most often cheat: a "bit" smuggles a logarithm, a "channel" smuggles a probability space, "information is physical" smuggles both plus dynamics. This paper shows how much of the working vocabulary survives with none of that: sensitivity (§2), distinguishability, capacity, two sharp bounds, data-processing, loss ledgers, and multiplicative composition — every one a tally-level theorem or a declaration with a visible price, and the exhibited-pattern bound (§4.2a) even corrects the brief's own folklore form (§4.2b's hypothesis). The deliverable is the same decision ledger as Papers 4–5: count distinctions free; take ratios at PL-GTOC-12 price; read proportions as chance never (obstructed); take logarithms only through the R2b/G7 gate with the price on record.

**7.6 Nearest neighbors (external positioning).** [Positioning [INTERPRETIVE]; citations [VERIFY].]
- **Shannon** (*A Mathematical Theory of Communication*, 1948) [VERIFY]: capacity as a log-rate over a stochastic source. This paper derives the pre-logarithmic, pre-stochastic core (class-count capacity, data-processing) and prices the rest in three named parts (§6.1) — deliberately the cheap half.
- **Data-processing inequality** (standard; Cover–Thomas [VERIFY]): $I(X;Z) \le I(X;Y)$ for Markov chains. Theorem 4.3 is the finite, log-free, chance-free shadow: matching-level capacity monotonicity under declared non-refining, covering transport.
- **Distinguishability-first foundations** (Hardy 2001's "five reasonable axioms" counting distinguishable states; Brukner–Zeilinger's information invariants [VERIFY]): also put distinguishable-state counts first, then *postulate* continuity/reversibility to reach quantum theory. This paper stops before every such postulate and ledgers each as a priced door.
- **Kolmogorov complexity** (Kolmogorov 1965; Li–Vitányi [VERIFY]): information as description length — requires a universal machine, an import this series nowhere pays; removal-sensitivity (§2.2) is the machine-free residue: dependence of a *diagnosis*, not of a description, on a component.
- **"It from bit"** (Wheeler 1990) [VERIFY]: physics from binary answers to yes/no questions. The charter's foundational-position box already refuses the identification; here the refusal is sharpened: the binary alphabet is K1-*relative* (a declared bivalence ruling, priced), so "bit" is not even foundation-free within this series.

In each case the direction is the same: this paper claims *less*, and states exactly what the neighbor adds.

### Import Ledger — §7 (consolidated, paper-level)

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| $\Delta(x)$, channel, distinguishability, capacity, pattern/witness bounds, data-processing, loss, bit-shadow | δ6 | §2–§5 | conditional on inherited K1/K2/K5/K6 (+ scalar package where ratios/products used); no new conventions declared at δ6 |
| Shannon triple (log, chance, ergodicity), mutual information | — | — | OBSTRUCTED/priced (§6.1–6.2); finite surrogate cited (ENC-1123) |
| quantum information stack | — | — | Q-gated (§6.3) — never used |

Connective audit (paper-level): per-exhibition quantifier discipline holds in every maximum and universal; *forward* (§4.3) is role-typed transport orientation; modal verbs occur in obstruction blocks, prices, quoted rulings (§1's division), and the named licenses of the section audits — none load-bearing as derived modality; no temporal connective load-bearing.

---

## Post-paper protocol (per the charter failure protocol and `../../001_gtoc_gtla/999_gtoc/theorem_ledger.md` §5)

**Degree index row (for the charter):**

| Degree | Paper | What becomes available |
|---|---|---|
| δ6 | Paper 6 | classification sensitivity (removal-sensitivity tally; merger-blind, flagged); channel as dissolved observer over a window; channel-distinguishability; capacity with the exhibited-pattern bound (theorem) and witness bound (disjoint-support corollary); the declared transport disciplines (T-pres)/(T-refl)/(T-cov); finite data-processing (theorem under (T-refl)+(T-cov) — GTMUR ground form); loss ledgers; the 𝔻 bit-shadow; pair-realization-conditional multiplicativity; priced doors to Shannon, mutual-information-as-log, and quantum information |

**What this paper supports:** counting distinctions, bounding them, and proving they never increase under declared transport; correlation-as-obstruction via the QM_019 surrogate.
**What it does not support:** entropy, log-capacity, chance readings, semantic information, quantum information.
**Narrowest defensible claim:** on an exhibited carrier with a declared window, no pairwise-distinguishable family of residual classes out-tallies the exhibited outcome-patterns, and no declared non-refining, covering transport ((T-refl)+(T-cov)) increases the maximal such tally.
**Next test needed:** mechanize PL-GTOC-17; then Paper 7 (the bit-to-qubit price list) on §5's floor.

## Changelog

- **2026-07-15 (second pass) — adversary-workflow repairs.** Three findings repaired at truth: **(i) the data-processing proof rebuilt** — the first draft declared difference-*preservation* and used its converse; the load-bearing disciplines are now named and declared separately in §3.3 ((T-pres), (T-refl) non-refinement, (T-cov) coverage), Theorem 4.3 re-proved from (T-refl)+(T-cov) with the (T-pres)-only failure scenario recorded, the loss ledger made discipline-consistent (mergers possible under (T-refl), impossible under (T-pres)), and PL-GTOC-17(iii) amended; **(ii) §4.4 downgraded to [INTERPRETIVE]** — Δ is merger-blind (counterexample), the idleness implication withdrawn, the modal window-quantification recast per-exhibition; **(iii) class-count multiplicativity conditioned** on the newly-declared pair-realization hypothesis (§5.2 — "independent windows" was undefined and joint realization unpriced; without the declaration only ≤ holds). Also: §3.2's well-definedness scoped to common shifts; P6-C3 retagged conditional (K5/K6); falsifiability (b) re-aimed at the true hypotheses; header main claim aligned.
- **2026-07-15 — first draft (v0.1).** Authored as Paper 6 of the Physics-Contact Extension under the review's three-way information split. Classification sensitivity delivered as removal-sensitivity; capacity delivered with the exhibited-pattern bound as the theorem and the brief's witness bound corrected to its disjoint-support scope; finite data-processing proved as GTMUR's ground form with loss ledgers; the 𝔻-alphabet fixed as bit-shadow (K1-relative); Shannon priced in three named parts; mutual information given its mechanized finite surrogate (QM_019/ENC-1123); quantum information Q-gated. New obligation PL-GTOC-17 opened in `encyclopedia/proof_ledger_20260715.md`.




## GTOC/GTLA Iteration Log

- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_007_gtoc_information.py`.

- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_007_gtoc_information.py`.
- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_007_gtoc_information.py`.
- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_007_gtoc_information.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_007_gtoc_information.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_007_gtoc_information.py`.
- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_007_gtoc_information.py`.
- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_007_gtoc_information.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_007_gtoc_information.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_007_gtoc_information.py`.
- **Pass 3 / Step 1**: Proposal `lp<refine_cochain_pass3_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass3_step001_007_gtoc_information.py`.
- **Pass 3 / Step 2**: Proposal `lp<refine_cochain_pass3_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass3_step002_007_gtoc_information.py`.
- **Pass 4 / Step 1**: Proposal `lp<refine_cochain_pass4_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass4_step001_007_gtoc_information.py`.
- **Pass 4 / Step 2**: Proposal `lp<refine_cochain_pass4_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass4_step002_007_gtoc_information.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step001_007_gtoc_information.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step002_007_gtoc_information.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass2_step001_007_gtoc_information.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass2_step002_007_gtoc_information.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step001_007_gtoc_information.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step002_007_gtoc_information.py`.
- **Pass 6 / Step 1**: Proposal `lp<refine_cochain_pass6_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass6_step001_007_gtoc_information.py`.
- **Pass 6 / Step 2**: Proposal `lp<refine_cochain_pass6_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass6_step002_007_gtoc_information.py`.
- **Pass 7 / Step 1**: Proposal `lp<refine_cochain_pass7_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass7_step001_007_gtoc_information.py`.
- **Pass 7 / Step 2**: Proposal `lp<refine_cochain_pass7_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass7_step002_007_gtoc_information.py`.
- **Pass 8 / Step 1**: Proposal `lp<refine_cochain_pass8_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass8_step001_007_gtoc_information.py`.
- **Pass 8 / Step 2**: Proposal `lp<refine_cochain_pass8_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass8_step002_007_gtoc_information.py`.
- **Pass 9 / Step 1**: Proposal `lp<refine_cochain_pass9_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass9_step001_007_gtoc_information.py`.
- **Pass 9 / Step 2**: Proposal `lp<refine_cochain_pass9_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass9_step002_007_gtoc_information.py`.
- **Pass 10 / Step 1**: Proposal `lp<refine_cochain_pass10_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass10_step001_007_gtoc_information.py`.
- **Pass 10 / Step 2**: Proposal `lp<refine_cochain_pass10_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass10_step002_007_gtoc_information.py`.
- **Pass 11 / Step 1**: Proposal `lp<refine_cochain_pass11_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass11_step001_007_gtoc_information.py`.
- **Pass 11 / Step 2**: Proposal `lp<refine_cochain_pass11_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass11_step002_007_gtoc_information.py`.
- **Pass 12 / Step 1**: Proposal `lp<refine_cochain_pass12_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass12_step001_007_gtoc_information.py`.
- **Pass 12 / Step 2**: Proposal `lp<refine_cochain_pass12_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass12_step002_007_gtoc_information.py`.
- **Pass 13 / Step 1**: Proposal `lp<refine_cochain_pass13_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass13_step001_007_gtoc_information.py`.
- **Pass 13 / Step 2**: Proposal `lp<refine_cochain_pass13_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass13_step002_007_gtoc_information.py`.
- **Pass 14 / Step 1**: Proposal `lp<refine_cochain_pass14_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass14_step001_007_gtoc_information.py`.
- **Pass 14 / Step 2**: Proposal `lp<refine_cochain_pass14_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass14_step002_007_gtoc_information.py`.
- **Pass 15 / Step 1**: Proposal `lp<refine_cochain_pass15_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass15_step001_007_gtoc_information.py`.
- **Pass 15 / Step 2**: Proposal `lp<refine_cochain_pass15_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass15_step002_007_gtoc_information.py`.
- **Pass 16 / Step 1**: Proposal `lp<refine_cochain_pass16_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass16_step001_007_gtoc_information.py`.
- **Pass 16 / Step 2**: Proposal `lp<refine_cochain_pass16_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass16_step002_007_gtoc_information.py`.
- **Pass 17 / Step 1**: Proposal `lp<refine_cochain_pass17_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass17_step001_007_gtoc_information.py`.
- **Pass 17 / Step 2**: Proposal `lp<refine_cochain_pass17_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass17_step002_007_gtoc_information.py`.
- **Pass 18 / Step 1**: Proposal `lp<refine_cochain_pass18_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass18_step001_007_gtoc_information.py`.
- **Pass 18 / Step 2**: Proposal `lp<refine_cochain_pass18_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass18_step002_007_gtoc_information.py`.
- **Pass 19 / Step 1**: Proposal `lp<refine_cochain_pass19_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass19_step001_007_gtoc_information.py`.
- **Pass 19 / Step 2**: Proposal `lp<refine_cochain_pass19_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass19_step002_007_gtoc_information.py`.
- **Pass 20 / Step 1**: Proposal `lp<refine_cochain_pass20_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass20_step001_007_gtoc_information.py`.
- **Pass 20 / Step 2**: Proposal `lp<refine_cochain_pass20_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass20_step002_007_gtoc_information.py`.
- **Pass 21 / Step 1**: Proposal `lp<refine_cochain_pass21_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass21_step001_007_gtoc_information.py`.
- **Pass 21 / Step 2**: Proposal `lp<refine_cochain_pass21_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass21_step002_007_gtoc_information.py`.
- **Pass 22 / Step 1**: Proposal `lp<refine_cochain_pass22_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass22_step001_007_gtoc_information.py`.
- **Pass 22 / Step 2**: Proposal `lp<refine_cochain_pass22_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass22_step002_007_gtoc_information.py`.
- **Pass 23 / Step 1**: Proposal `lp<refine_cochain_pass23_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass23_step001_007_gtoc_information.py`.
- **Pass 23 / Step 2**: Proposal `lp<refine_cochain_pass23_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass23_step002_007_gtoc_information.py`.
- **Pass 24 / Step 1**: Proposal `lp<refine_cochain_pass24_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass24_step001_007_gtoc_information.py`.
- **Pass 24 / Step 2**: Proposal `lp<refine_cochain_pass24_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass24_step002_007_gtoc_information.py`.
- **Pass 25 / Step 1**: Proposal `lp<refine_cochain_pass25_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass25_step001_007_gtoc_information.py`.
- **Pass 25 / Step 2**: Proposal `lp<refine_cochain_pass25_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass25_step002_007_gtoc_information.py`.
- **Pass 26 / Step 1**: Proposal `lp<refine_cochain_pass26_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass26_step001_007_gtoc_information.py`.
- **Pass 26 / Step 2**: Proposal `lp<refine_cochain_pass26_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass26_step002_007_gtoc_information.py`.
- **Pass 27 / Step 1**: Proposal `lp<refine_cochain_pass27_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass27_step001_007_gtoc_information.py`.
- **Pass 27 / Step 2**: Proposal `lp<refine_cochain_pass27_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass27_step002_007_gtoc_information.py`.
- **Pass 28 / Step 1**: Proposal `lp<refine_cochain_pass28_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass28_step001_007_gtoc_information.py`.
- **Pass 28 / Step 2**: Proposal `lp<refine_cochain_pass28_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass28_step002_007_gtoc_information.py`.
- **Pass 29 / Step 1**: Proposal `lp<refine_cochain_pass29_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass29_step001_007_gtoc_information.py`.
- **Pass 29 / Step 2**: Proposal `lp<refine_cochain_pass29_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass29_step002_007_gtoc_information.py`.
- **Pass 30 / Step 1**: Proposal `lp<refine_cochain_pass30_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass30_step001_007_gtoc_information.py`.
- **Pass 30 / Step 2**: Proposal `lp<refine_cochain_pass30_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass30_step002_007_gtoc_information.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass5_step001_007_gtoc_information.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:007_gtoc_information.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass5_step002_007_gtoc_information.py`.
