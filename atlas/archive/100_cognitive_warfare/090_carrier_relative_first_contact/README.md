# Carrier-relative first contact: a mechanized toy theorem on inscription, carrier, transport, and replay

**Research paper — recreated from the Zenodo deposit, version 0.1.0 (May 2026), with a 0.2.0 development section dated 2026-11-08 and revised 2026-11-09 after review.** Jeremy H. Carroll.

Paper 008 in the [papers index](../README.md). Companion to [Paper 007: Mathematics without a human container](../007_mathematics_without_a_human_container/README.md), whose referee pass could not read this deposit and asked for it; §16 below records what the two papers now prove about each other.

**Provenance.** Sections 0 to 15 are the text of `carrier_relative_first_contact_v0.1.0.pdf` (Zenodo `10.5281/zenodo.20439167`), transcribed into Markdown with the mathematics kept as written. Nothing in those sections is new. The supplied files are preserved byte for byte in [`sources/`](sources/): the paper PDF, the two-page summary `first_contact_not_formula_transmission.pdf`, and `WTFATA.lean`. The short summary's text is §11 of the paper and is not duplicated.

**Verification (2026-11-09).** [`lean/WTFATA.lean`](lean/WTFATA.lean) is the deposit file unchanged (sha256 `501313f9…28be`; CI checks it against `sources/`). It compiles under core Lean 4 with no imports; its five theorems depend on no axioms and contain no `sorry` ([`receipts/wtfata_axioms.txt`](receipts/wtfata_axioms.txt)). The deposit's claim "lake build passes" is therefore confirmed by an independent replay. [`lean/CarrierBridge.lean`](lean/CarrierBridge.lean) **imports** `WTFATA` and Paper 007's `ObserverBridge` and states its theorems about those modules' own types ([`receipts/carrier_bridge_axioms.txt`](receipts/carrier_bridge_axioms.txt)). All three modules are compiled on every CI run by [`tools/replay_papers_007_008.py`](../../../tools/replay_papers_007_008.py) under the repository's pinned Lean 4.35.0; they also compile under 4.33.0.

---

> **The claim, in one line.** The STFT equation is not wrong; it is not self-grounding. A mathematical inscription is not automatically shared merely because it is meaningful in the sender's carrier. First contact requires the prior construction or discovery of a shared carrier and a lawful transport, of which a formula is a late compression, not the first object.

## Abstract

This note presents a carrier-relative interpretation theorem motivated by first-contact communication protocols. A raw mathematical inscription is treated as a finite mark prior to interpretation; a carrier supplies the symbols, syntax, semantic domain, interpretation map, operations, units, gauge conventions, and verification procedure in which the mark becomes meaningful. A Lean 4 toy model proves that no carrier-independent interpretation function can agree with all admissible carrier interpretations, and also mechanizes an acceptance-obstruction theorem for lawful transport. The Short-Time Fourier Transform is used as a case study: the equation is not wrong, but it is not self-grounding. Formula transmission is downstream of carrier discovery, gauge alignment, lawful transport, finite replay, and terminalization.

## 0. How to read this (epistemic hygiene)

This document deliberately separates what is proved, what is stipulated, what is claimed about reality, and what is rhetoric. Every load-bearing statement is tagged with an authority level so a skeptical reader can audit it.

| Tag | Kind | Authority |
|---|---|---|
| A0 | Definition | Stipulative / by fiat (true internally by construction) |
| A1 | Theorem-in-model | Proved, relative to the stipulated toy model (mechanizable in Agda/Lean) |
| A2 | Structural / typing claim | Follows from the definitions' types; checkable by inspection |
| A3 | Empirical / normative claim | Defeasible; about real first contact or protocol design; judged against evidence (e.g. SETI practice) |
| A4 | Conjecture | Open; stated as a target, not assumed |
| A5 | Rhetoric | Framing only; carries no probative weight |

The most important honesty move in this paper: I do not claim that meaning is globally underdetermined for any sufficiently smart agent. I claim something weaker and defensible: that the inscription alone does not supply the carrier, and any process that recovers it (inference, priors, shared physics) is added shared structure that instantiates the thesis rather than refuting it.

## 1. Thesis

Theorem A: Raw inscription does not determine mathematical meaning. Theorem B: STFT is a high-compression inscription requiring a large carrier. Corollary: STFT is not a first-contact primitive; it is a late-stage compression.

A raw equation is a finite physical mark. It becomes mathematics only inside a carrier: a symbol system, syntax, operations, semantics, and verification procedure. The viral suggestion that the Short-Time Fourier Transform is "how to talk to aliens" silently identifies the inscription with its meaning. But the map from inscriptions to meanings is many-to-one and has no canonical inverse.

Between two parties whose carriers differ, an inscription acquires communicative authority only after a lawful transport between carriers has been built and certified by finite replay. First contact is, in order: carrier discovery → gauge alignment → transport proposal → finite replay → terminalization → formula compression.

## 2. Inscription vs equation

**Definition 2.1 (Inscription). (A0)** An inscription e ∈ Insc is a finite physical pattern (a glyph string, a bit-string, a modulated waveform) considered prior to interpretation. Insc has at most decidable equality and no further structure linking it to any semantics.

**Lemma 2.2 (Inscription–Equation Separation). (A1 + A2)** Meaning is not a function of the inscription: there is no map f : Insc → M with f(e) = ⟦e⟧_K for all carriers K. The evaluation ev : Insc × Carrier → M does not factor through the projection to Insc.

*Proof (toy model).* Take Insc = {e} and carriers K₁, K₂ with M_{K₁} = M_{K₂} = {0, 1}, ⟦e⟧_{K₁} = 0, ⟦e⟧_{K₂} = 1. Any f would need f(e) = 0 and f(e) = 1. Contradiction. Generically, for any inscription e and target meaning m, there is a carrier K with ⟦e⟧_K = m; nothing forbids it. □

(Related background exists in model-theoretic underdetermination, but the present argument relies only on the carrier-relative evaluation map.)

## 3. Carrier definition

**Definition 3.1 (Carrier). (A0)** A carrier is a tuple

K = (S_K, Σ_K, 𝒪_K, U_K, M_K, ⟦−⟧_K, V_K)

where S_K is a symbol system; Σ_K a syntax generating well-formed expressions Expr(S_K, Σ_K); 𝒪_K a set of permitted operations / inference rules; U_K a unit-and-measurement convention; M_K = Sem(K) a semantic domain (a model, or a category of meanings); ⟦−⟧_K : Expr(S_K, Σ_K) → M_K an interpretation map; and V_K a verification procedure, a (partial, and for cross-boundary use finite) certifier of which interpreted expressions are accepted.

**Definition 3.2 (Interpretation). (A0)** The meaning of e in K is ⟦e⟧_K ∈ M_K when defined. Truth, type, and well-formedness of e are properties of the pair (e, K), never of e alone.

## 4. Carrier-selection lemma

**Lemma 4.1 (Carrier-Selection Lemma). (A1/A2)** Let Insc be a set of finite marks and let Carrier be a class of structures with interpretation maps ⟦−⟧_K : Expr_K → M_K. There is no canonical interpretation of e ∈ Insc without either: 1. a selected carrier K, 2. a carrier-selection rule s : Insc → Carrier, or 3. a lawful transport from a known carrier. Therefore inscription alone does not determine communicative meaning.

**Lemma 4.2 (Shared Prior Lemma). (A2)** Inference is not magic. It requires a prior over possible carriers. A prior is itself shared structure. Smart inference does not refute carrier discovery; it is one method of carrier discovery.

## 5. STFT carrier expansion

**Lemma 5.1 (STFT Compression). (A2)** The formula e_STFT presupposes a large carrier whose data are not carried by the glyphs.

| STFT symbol | Hidden carrier assumption | Failure if unshared | Finite replay version |
|---|---|---|---|
| t | Oriented 1-D continuum (time) | Discrete/multi-D receiver has no referent | Sampled discrete indices |
| ω | Frequency dual ℝ̂ ≅ ℝ, chosen pairing | ω is unanchored without pairing | Discrete frequency bins |
| dt, ∫ | Measure theory (Lebesgue) | No denotation for the integral | Finite summation rule |
| e^{−iωt} | Phase orientation and Fourier sign convention | Conjugate/rescaled transform | Declared kernel convention |
| ωt | Unit convention | Phase not typed | Dimensionless calibration |
| x(t), w(t − τ) | Signal class (L² or 𝒮′), chosen window | Divergence; transform is a window-family | Finite arrays with specific w |

This is the exact content of Theorem B: STFT is not self-grounding; it compresses a large carrier.

## 6. Transport theorem

**Definition 6.1 (Lawful transport). (A0)** A lawful transport T : K_H → K_A is a pair (T_syn, T_sem) satisfying the coherence conditions: 1. Syntactic. T_syn sends well-formed expressions to well-formed expressions. 2. Operational. T_sem is a homomorphism for relevant operations: T_sem ∘ o_H = o_A ∘ T_sem. 3. Dimensional. T carries a units isomorphism. 4. Verification-preserving. V_H(φ) ⇒ V_A(T_sem φ). 5. Semantic adequacy. T_sem ∘ ⟦−⟧_H ≃ ⟦−⟧_A ∘ T_syn.

(This is analogous to an institution-style satisfaction condition: translation must commute with interpretation/truth.)

**Theorem 6.2 (Transport Necessity). (A2)** If K_H ≇ K_A, for A to obtain the intended meaning there must exist a lawful transport T : K_H → K_A. Absent this, e is interpretation-underdetermined and carries no communicative authority.

## 7. Finite replay theorem

**Lemma 7.1 (Continuum Non-Primitive Replay). (A3 + A2)** X(τ, ω) is a continuum object. Across a boundary only finite data can be transmitted and checked. Equality of operators must be witnessed on a finite probing set (samples of inputs/outputs) plus an approximation policy.

**Theorem 7.2 (Replayability). (A3)** A transport is certifiable only when its preservation claims can be checked by finite, mutually agreed replay.

## 8. STFT first-contact corollary

**Theorem 8.1 (First-Contact Ordering). (A2/A3)** Establishing communication of e across distinct carriers requires, in dependency order: 1. Carrier discovery: detect that the other side has a carrier. 2. Gauge alignment: identify and declare convention differences (units, sign, phase, sampling). 3. Transport proposal: exhibit a transport preserving relevant distinctions modulo gauge. 4. Finite replay: verify the transport by finite, mutually agreed replay. 5. Terminalization: deterministically classify the result: Contact, Noise, Ambiguous, GaugeMismatch, TransportFailed, ReplayFailed, OracleNeeded, or Refused. 6. Formula compression: only now does e inherit authority.

**Corollary 8.2.** Because e_STFT is a maximal compression of a continuum carrier, defined only up to convention and gauge, and verifiable only via finite shadows, it is a poor first message. It presupposes exactly the carrier that first contact must build.

## 9. Gauge, replay, and terminalization

Carrier discovery is not enough. Two carriers may share the same underlying structure while differing by gauge: units, sign conventions, or phase orientation. Separately, two carriers may differ by analysis profile: sampling policy, window choice, signal class, or verification tolerance.

**Definition 9.1 (Gauge). (A0)** A gauge on a carrier K is a group or groupoid G_K of convention changes that preserve the underlying mathematical structure while changing its representation. For STFT, the gauge is G_STFT = G_units × G_{2π} × G_phase. Examples: seconds vs another time scale; ω vs 2πf; e^{−iωt} vs e^{+iωt}.

**Definition 9.1b (Analysis profile). (A0)** An analysis profile P_K specifies which finite or analytic representative of the operator family is being used: P_STFT = (sampling policy, window w, signal class, tolerance). Gauge says: same structure, different convention. Profile says: which member of the operator family. Changing w changes the STFT operator. Changing from continuous to sampled changes the domain. These are not pure convention; they alter the mathematical object. A lawful transport must declare both gauge alignment and profile compatibility. A lawful transport must either preserve gauge or declare a gauge correction.

**Definition 9.2 (Gauge-aligned transport). (A0)** A transport from K_H to K_A is gauge-aligned when there exists a declared gauge element g ∈ G_A such that g · T(⟦e⟧_{K_H}) ≃ ⟦e⟧_{K_A}. Thus communication may succeed not by literal equality, but by equality modulo gauge.

**Definition 9.3 (Replay). (A0)** A replay is a finite test battery ρ = {(x_i, y_i, ε_i)}_{i=1..n} where x_i is an input, y_i is the expected transported output, and ε_i is the accepted tolerance. For STFT, a replay may contain finite triples (x_i, w_i, τ_i, ω_i) ↦ X_i under declared sampling, phase, unit, and window conventions. Replay does not certify the full continuum object. It certifies a finite shadow of the proposed transport.

**Definition 9.4 (Terminalizer). (A0)** A terminalizer is a deterministic decision function τ : (carrier evidence, gauge evidence, transport evidence, replay evidence) → 𝕋, with terminal set 𝕋 = {Contact, Noise, Ambiguous, GaugeMismatch, TransportFailed, ReplayFailed, OracleNeeded, Refused}.

**Theorem 9.5 (Terminalization Conditional). (A2)** Given the terminalizer definition (Def. 9.4), τ(⋯) = Contact requires all evidence fields to be non-empty. If any field is missing: for all E_c, E_g, E_t, E_r, (E_c = ∅ ∨ E_g = ∅ ∨ E_t = ∅ ∨ E_r = ∅) ⇒ τ(E_c, E_g, E_t, E_r) ≠ Contact. A raw equation may contribute to carrier evidence later, but it is not itself the full evidence tuple. This is a conditional theorem: it follows from the definitions by type inspection. □

**Judgment 9.6 (Protocol Recommendation). (A3)** Real first-contact authority should require τ(⋯) = Contact. This is a normative claim about protocol design, not a theorem of type theory. It is judged against SETI practice and engineering prudence. Consequently, a raw equation is not first contact. It is at most a candidate inscription awaiting carrier discovery, gauge alignment, transport, replay, and terminalization.

## 10. Objections and replies

**O1. "Mathematics is universal."** Reply. Granted for meanings, not inscriptions. Universality of the target does not supply the map from marks to meanings.

**O2. "Aliens would infer the structure from examples."** Reply. As proved in Lemma 4.2, inference is not magic. It requires a prior over possible carriers. A prior is itself shared structure. Smart inference does not refute carrier discovery; it is one method of carrier discovery.

**O3. "Physical constants give units."** Reply. Dimensionless constants (α) are excellent carrier-discovery anchors, which supports the thesis. Dimensionful constants fix units only relative to a chosen system. Using dimensionless anchors is carrier discovery performed before the formula lands.

**O4. "STFT can be sent as data, not notation."** Reply. Sending the array of X(τ, ω) presupposes a number encoding and axis meanings. However, sending finite input/output pairs is genuinely better than the symbol, because it lets the receiver fit and verify the operator. That is precisely the finite replay theorem: finite replay beats symbols.

## 11. Short post

> "This equation is how to talk to aliens." Not quite. A formula isn't first contact; it's a compression of a shared carrier: symbols, syntax, units, phase orientation, a measure, a way to verify. Strip that and the STFT means nothing across the gap. First contact is carrier discovery, gauge alignment, transport proposal, finite replay, terminalization. The equation comes last.

## 12. Appendix: HoTT and higher-category formalization

Work in a univalent universe 𝒰. Insc : 𝒰 is a set. A carrier K : Carrier unpacks to (Sem_K : 𝒰, ⟦−⟧_K, op_K, unit_K, gauge_K, ver_K). Lawfulness of T : Sem_H → Sem_A is a mere proposition:

Lawful(H, A, T) :≡ ‖ PresOp(T) × PresUnit(T) × PresGauge(T) × PresVer(T) ‖

Transport(H, A) :≡ Σ_{T : Sem_H → Sem_A} Lawful(H, A, T)

Comm(e, H, A) :≡ Σ_{(T, ℓ) : Transport(H, A)} ( T(⟦e⟧_H) =_{Sem_A} ⟦e⟧_A )

**Proposition 12.1 (Canonicality). (A1)** There is no carrier-independent canonical interpretation function Insc → Meaning unless a carrier-selection rule is supplied. Consequently, Comm(e, H, A) is not canonically inhabited from e alone. The raw inscription provides only e. It provides neither the carrier data, nor T, nor the lawfulness proof.

Higher-categorical formulation: First contact builds a 1-cell between world-categories and certifies it with 2-cells. An equation is internal 0-dimensional data inside a 0-cell. You can only assert a relation after the presentation exists. Hence: protocol (1-cell + coherence) ▷ presentation (theory) ▷ a single equation.

## 13. Appendix: AlienLife dependent type

A broader sequel would define alien life itself as a structure with carrier, gauge, difference, repair, closure, and observer boundary.

AlienLife(A) := Σ_{K : Carrier} Σ_{O : ObserverBoundary(K)} Σ_{D : DifferenceSystem(K)} Σ_{G : Gauge(K)} Σ_{R : Repair(D, G)} Σ_{C : Closure(R)} PotentialTransport(K, K_H).

Read: a system that generates distinctions (D), has a gauge (G) defining its internal convention freedom, repairs itself under disturbance relative to its gauge (R), maintains closure across time and boundary (C), exposes an observer boundary (O), and admits some bridge from its carrier to ours (K → K_H).

Note: ¬(A ≃ H) ("not already us") is rhetorically interesting but not load-bearing; it is an optional nonhuman condition, not central to the type's formal role. Transport connects carrier to carrier, not creature to creature.

## 14. Appendix: Lean 4 formalization kernel

File: [`lean/WTFATA.lean`](lean/WTFATA.lean) (deposit path `OmegaCore/WTFATA.lean`).

**What is mechanized.**

Theorem 1, `no_carrier_independent_interpretation` (A1):

```lean
theorem no_carrier_independent_interpretation :
    ¬ ∃ f : Inscription → Meaning,
        ∀ K : Carrier, ∀ e : Inscription, f e = K.interp e
```

Proves Lemma 2.2 / Lemma 4.1 in the toy model: two admissible carriers (`KFalse`, `KTrue`) interpret the same inscription differently. Any candidate `f` must satisfy `f () = false` and `f () = true` simultaneously; contradiction.

Theorem 2, `carrier_selection_suffices` (A2): if a selection rule `select : Inscription → Carrier` is supplied, interpretation exists. The selector is extra structure; the inscription does not provide it.

Theorem 3, `selected_carrier_suffices` (A2): if a carrier `K` is given directly, interpretation is unique and well-defined. Same conclusion: the carrier is the added data.

Theorem 4, `no_transport_accept_reject` (A1):

```lean
theorem no_transport_accept_reject :
    LawfulTransport KHAccept KAReject → False
```

Exhibits two `CarrierOp` instances where acceptance is incompatible: `KHAccept` accepts its interpreted mark, `KAReject` rejects it. Any lawful transport must preserve acceptance (`preserves_accept`). Since `KHAccept.accept () = True` and `KAReject.accept () = False`, the transport's preservation obligation forces `False`; contradiction.

Corollary, `no_comm_accept_reject` (A1): no communication event exists between acceptance-incompatible carriers. `CommEvent` is not automatically inhabited from inscription alone.

**Authority level.**

| Component | Level |
|---|---|
| `no_carrier_independent_interpretation` | A1, theorem-in-model; mechanically checkable |
| `carrier_selection_suffices` | A2, structural, follows from definition |
| `selected_carrier_suffices` | A2, structural, follows from definition |
| `no_transport_accept_reject` | A1, theorem-in-model; mechanically checkable |
| `no_comm_accept_reject` | A1, corollary of above |

**What this does NOT prove.** That cross-boundary communication is impossible. That the STFT is wrong. That alien contact cannot succeed. Anything about real physical carriers or real mathematical practice.

The toy model has `Inscription = Unit` (one mark) and `Meaning = Bool` (two values). It is minimal by design. The validity of the core claim does not depend on richening the model.

## 15. Proof ledger

**Claim:** Raw inscription does not determine shared meaning.

**Proved (A1, mechanized in Lean 4; lake build passes):**
- Toy model: no carrier-independent interpretation function exists (Lean Theorem 1).
- Acceptance-incompatible carriers block all lawful transports (Lean Theorem 4).
- No communication event exists between such carriers (Lean corollary).

**Structural (A2, follows from definitions by type inspection):**
- STFT presupposes carrier data not carried by its glyphs (Section 5 table).
- If carriers are non-isomorphic, a lawful transport is necessary (Theorem 6.2).
- The first-contact ordering is dependency-forced (Theorem 8.1).
- A raw equation cannot force the terminalizer to return Contact (Theorem 9.5).
- Carrier-selection rules and given carriers each suffice for interpretation.

**Normative (A3, defeasible protocol judgment):**
- First-contact authority should require terminalization (Judgment 9.6).
- Transport certification should require finite replay (Theorem 7.2).
- Inference is carrier discovery, not its refutation (Lemma 4.2).

**Not claimed:** Mathematics is not universal. The STFT equation is wrong. Alien contact is impossible. Meaning is globally underdetermined for sufficiently smart agents.

**Next test (as written in v0.1.0):**
- Mechanize gauge-aligned transport in Lean by extending `CarrierOp` with a gauge group.
- Quantify how the transport count collapses as carrier structure increases, starting with a monoid extension.

---

## 16. Development, 2026-11-08: what Paper 007 adds to this paper, and what this paper adds to Paper 007

Everything below is new and is tagged with the same A0–A5 scale. Lean statements are in [`lean/CarrierBridge.lean`](lean/CarrierBridge.lean), which imports `WTFATA` and `ObserverBridge` and proves its theorems about `WTFATA.CarrierOp`, `WTFATA.LawfulTransport`, `ObserverBridge.KerLE` and `ObserverBridge.Translates` directly. (The first version of this file re-declared parallel structures; the PR #19 review asked for a compiled bridge, and this is one.)

### 16.1 Independent replay of the deposit (A1)

`WTFATA.lean` compiles under Lean 4.33.0 core. All five theorems report "does not depend on any axioms". No `sorry`. This closes Paper 007 research item 4 and the "UNKNOWN" row of its §X table.

### 16.2 The carrier model is the observer model (A1)

A carrier's interpretation map `interp : Insc → Sem` is an observation map Q : S → O in the sense of Paper 007, with the inscription set as the admitted state space. The `preserves_interp` field of `LawfulTransport` says exactly `map ∘ KH.interp = KA.interp`, which is Paper 007's `Translates`. This is now a compiled adapter:

```lean
theorem translates_of_lawful (KH KA : WTFATA.CarrierOp) (T : WTFATA.LawfulTransport KH KA) :
    ObserverBridge.Translates KH.interp KA.interp
theorem kerLE_of_lawful    (KH KA) (T : WTFATA.LawfulTransport KH KA) : ObserverBridge.KerLE KH.interp KA.interp
theorem kerLE_of_commEvent (e) (KH KA) (c : WTFATA.CommEvent e KH KA)  : ObserverBridge.KerLE KH.interp KA.interp
```

`CarrierOn Insc` generalises `WTFATA.CarrierOp` to any inscription type; `ofCarrierOp`/`toCarrierOp` are mutually inverse by `rfl`, so the deposit's record is exactly the `Unit` case. Theorem 1 of this paper is the mirror shape (`MirrorNonIdentification.mirror_non_identification`, WDP-CH14-P01): two observers disagree on one state, so no single function agrees with both.

### 16.3 Interpretation transport exists iff kernel inclusion (A1)

```lean
theorem interpTransport_iff_kerLE (KH KA : CarrierOn Insc) [Inhabited KA.Sem] :
    InterpTransport KH KA ↔ ObserverBridge.KerLE KH.interp KA.interp
theorem interpTransport_computed (KH KA) [DecidableEq KH.Sem] [Inhabited KA.Sem]
    (l : List Insc) (hl : ∀ e, e ∈ l) (h : KerLE KH.interp KA.interp) :
    ∀ e, ObserverBridge.listTranslate l KH.interp KA.interp (KH.interp e) = KA.interp e
```

Both are Paper 007's theorems applied through the adapter. Necessity uses no axioms. Sufficiency in general uses `Classical.choice`. With an admitted enumeration of the inscriptions and decidable equality on the sender's semantic domain, the translation is computed by `ObserverBridge.listTranslate` with `propext` and `Quot.sound` only. So: the Transport Necessity theorem (6.2, A2) becomes a theorem-in-model (A1) for the interpretation component, and the price of constructing the transport is either choice or an enumeration of the inscriptions.

### 16.4 Acceptance is a separate obligation, not an identification condition (A1)

```lean
theorem acceptance_blocks_despite_interp_transport :
    ObserverBridge.Translates WTFATA.KHAccept.interp WTFATA.KAReject.interp ∧
    (WTFATA.LawfulTransport WTFATA.KHAccept WTFATA.KAReject → False)
```

The deposit's own `KHAccept` and `KAReject` interpret the one mark identically (`accept_reject_same_kernel`), so the interpretation transport exists; the second conjunct is the deposit's Theorem 4. The acceptance clause alone kills the lawful transport. Paper 007 had predicted that both deposit theorems would be instances of its kernel-inclusion criterion; that prediction was wrong for Theorem 4.

**Image-level conditions are not enough (review fixture).** Paper 007 draft 0.2 then proposed that lawful transport holds iff kernel inclusion plus homomorphism and acceptance-monotonicity *on the image*. The review refuted it, and the refutation is now a theorem:

```lean
def KHOffImage : WTFATA.CarrierOp :=   -- Sem = Bool, interp ≡ false, op ≡ false, accept x := x = true
def KANone     : WTFATA.CarrierOp :=   -- Sem = Unit, accept ≡ False
theorem image_conditions_insufficient :
    KerLE KHOffImage.interp KANone.interp ∧ ImageOp KHOffImage KANone ∧
    ImageAccept KHOffImage KANone ∧ (WTFATA.LawfulTransport KHOffImage KANone → False)
```

The sender accepts `true`, which no inscription denotes, and `preserves_accept` quantifies over all of `Sem`. Lawful transport therefore has at least these obligations, and the non-interpretation ones are global:

| Obligation | Field in `LawfulTransport` | Criterion | Status |
|---|---|---|---|
| Interpretation | `preserves_interp` | ker interp_H ⊆ ker interp_A | A1, §16.3 |
| Operations | `preserves_op` | a total homomorphism `Sem_H → Sem_A` extending the induced map | A4, open; image-level version refuted (A1) |
| Acceptance | `preserves_accept` | a total acceptance-monotone extension of the induced map | A1 for both countermodels; general criterion A4 |

A corrected candidate 11 (Paper 007 §IX item 7) either restricts `Sem_H` to the subalgebra generated by the image or adds the global extension as a fourth admission.

### 16.5 The sender's own map does not determine whether an interpretation transport exists (A1), and what that does not show (A3)

```lean
theorem kerLE_not_decidable_from_sender :
    ¬ ∃ d : (Fin 3 → Bool) → Bool, ∀ QH QA : Fin 3 → Bool, d QH = true ↔ KerLE QH QA
```

This is Paper 007's candidate 5 (`ObserverBridge.kerLE_not_decidable_from_A_alone`) under its carrier reading. What it proves (A1): kernel inclusion with an unknown receiver is not a function of the sender's interpretation map, and (Paper 007 `kerLE_not_decidable_misaligned`) not a function of the receiver's reports either when their attachment to occurrences is unknown. It is an *input-insufficiency* statement.

What it does not prove, as the PR #19 review pointed out and the first version of this section overstated: it is not undecidability in the computability-theoretic sense (every instance is a finite `decide` once both maps are given with aligned occurrences); it says nothing about the operation and acceptance obligations of full lawfulness; and it does not force a temporal order on a protocol. A transport may be proposed speculatively before any alignment and checked afterwards. The reading "carrier discovery and gauge alignment must precede transport proposal" (Theorem 8.1) is therefore a protocol recommendation (A3): a proposal made before alignment cannot be *certified* from the proposer's data, so a protocol that wants certification before authority should order the steps as 8.1 does. A full-lawfulness analogue of the A1 statement (no function of the sender's carrier decides the existence of a `LawfulTransport`) is an open candidate.

### 16.6 What the two papers now say together (A2/A3)

- The deposit's A2 claim 6.2 has an A1 core for its interpretation component: translation iff kernel inclusion, a finite `decide` from a shared vantage, not a function of either side's data alone. Claim 8.1 remains A2/A3; §16.5 says exactly which part of it the theorems support.
- The deposit's acceptance theorem is the first result in either paper that is not a kernel statement. Paper 007's novelty audit (its §II item 2: "the core non-identification theorems are instances of one trivial fact") applies to Theorem 1 here but not to Theorem 4.
- Gauge (§9) is not yet in Lean in either paper. The deposit's own "next test" (gauge-aligned transport) is the right next formal step; Paper 007 research item 3 (alignment as a third observer learned from a periodic signal) is the same step seen from the observer side.

### 16.7 Referee notes on v0.1.0 (A3)

Recorded so the next version can address them.

1. Lemma 4.2 is tagged A2 and §10 says "as proved in Lemma 4.2". It is an argument, not a typing fact; A3 fits better.
2. Theorem 9.5 depends on reading "requires all evidence fields to be non-empty" as part of Def. 9.4; the definition as printed does not state it. Add the clause to the definition or tag 9.5 as A0.
3. §2 mentions model-theoretic underdetermination without a citation. Paper 007 §IV names the relevant prior art (Newman 1928, Putnam 1977/1981, Quine 1960); de Bruin 2001 already makes the "key to the key" regress for Lincos-style messages.
4. The proof ledger says "lake build passes" but the deposit ships only the `.lean` file, no lakefile. The replay here used `lean` directly; a lakefile and a receipt would let others do the same.
5. The HoTT appendix (§12) and the AlienLife type (§13) carry no proofs and should stay tagged A5/A4; §13 says so, §12 does not.

### 16.8 Erratum to Def. 9.4 and Thm 9.5 (A0 → A1)

Def. 9.4 as printed defines a terminalizer as any deterministic function into 𝕋, and Thm 9.5 then asserts that Contact requires all four evidence fields. That clause is not derivable from the printed definition; note 2 above records this. The 0.2.0 correction puts the clause into the definition and makes 9.5 a theorem of it:

```lean
structure Evidence (C G T R : Type) where
  carrier : Option C;  gauge : Option G;  transport : Option T;  replay : Option R
structure Terminalizer (C G T R : Type) where            -- Def. 9.4′
  decide : Evidence C G T R → Terminal
  contact_needs_all : ∀ E, decide E = Terminal.contact →
    E.carrier.isSome ∧ E.gauge.isSome ∧ E.transport.isSome ∧ E.replay.isSome
theorem missing_field_not_contact (τ : Terminalizer C G T R) (E)
    (h : E.carrier = none ∨ E.gauge = none ∨ E.transport = none ∨ E.replay = none) :
    τ.decide E ≠ Terminal.contact                         -- Thm 9.5, A1
theorem raw_inscription_not_contact (τ) (e : C) : τ.decide (rawInscription e) ≠ Terminal.contact
```

`rawInscription e` is the evidence tuple a bare equation supplies: carrier evidence at most, nothing else. The archival transcript in §9 is unchanged; the correction lives here and in `CarrierBridge.lean`.
