# Mathematics without a human container: an adversarial referee report on shared mathematics between observers

**Research paper — draft 0.3, 2026-11-09.** Jeremy H. Carroll, with the referee pass run as an adversarial investigation.

Paper 007 in the [papers index](../README.md). Companion to [Paper 008: Carrier-relative first contact](../090_carrier_relative_first_contact/README.md), which holds the recreated Zenodo deposit and the bridge theorems that connect its carrier model to the observer model used here.

**Status.** Referee report written against a fixed research directive (recorded in §0). Every repository claim is pinned to a commit and was replayed; every Lean statement cited as "here" compiles in this folder with Lean 4.33.0 and no `sorry` (receipt: [`receipts/verification.json`](receipts/verification.json)). Draft 0.1 was the read-only report of 2026-11-08 22:55. Draft 0.2 added the proof of candidate 5 (§VII, §IX item 1) and resolved the Zenodo items that draft 0.1 could not read (§IV, §IX item 4), after the deposit files were supplied directly and recreated as Paper 008. Draft 0.3 answers the PR #19 review of 2026-11-08: the candidate-11 criterion in §IX item 7 was false and is replaced (the refuting fixture is now a Lean theorem in Paper 008); research item 3 gains the missing distinguishability hypothesis; the "oriented" observer in `architectures.py` is renamed to what it measures; `obs_factor.py` emits one JSON object; and the repository's CI (`tools/verify.py` → `tools/replay_papers_007_008.py`) now compiles all three paper Lean modules with real imports, audits their axioms and regenerates both census receipts, under the repository's pinned Lean 4.35.0.

**Folder.**

| Path | Content |
|---|---|
| [`lean/ObserverBridge.lean`](lean/ObserverBridge.lean) | 17 theorems on finite observers; core Lean 4, no Mathlib, no `sorry` |
| [`code/obs_factor.py`](code/obs_factor.py) | exhaustive search over observation maps on carriers of size 2, 3, 4 |
| [`code/architectures.py`](code/architectures.py) | six observer architectures on the eight graphs on three labelled nodes |
| [`receipts/`](receipts/) | axiom census, script outputs, verification record with hashes and upstream pins |
| [`../../tools/replay_papers_007_008.py`](../../../tools/replay_papers_007_008.py) | CI replay: compiles the three paper Lean modules, audits axioms, regenerates and compares both receipts |

## 0. The directive

The question investigated: is the assumption that any intelligent observer discovers the same mathematics justified, and does the Genesis / Omega Codex / Witnessed Difference Programme corpus expose a real obstruction to it? The brief was to act as the most demanding independent referee: no arguments from authority, no inflated theorems, no fabricated verification, record inaccessible sources rather than reconstruct them, and never claim a Lean theorem compiled until it has. Ten deliverables were required, §I to §X below.

Pins used for every repository citation below:

| Repository | Commit | What was done |
|---|---|---|
| `dbccpage/19L57G1` (Genesis) | `217130a61a1c` | Read README, paper, `lean4/Derivation/*`; replayed `lake build` under Lean 4.33.0 (80 jobs, exit 0; axiom census within `{propext, Quot.sound}`) |
| `dbccpage/omega_codex` | `1c8e51aaebc9` | Read `docs/research_map.md`, `docs/mirror_non_identification.md`, `docs/zero_equivalence.md`, `docs/symmetric_primitive_difference.md`; replayed default `lake build` (19 jobs, exit 0) |
| `dbccpage/theory_of_finite_quantum_mechanics` (WDP home) | `7a7f43e361e1` | Read `dag/derivation_dag.json` WDP, L1 and OBSERVER_PRESHEAF nodes, `dag/derivations/06_wdp/*`; WDP monograph read from the Omega Codex atlas copy `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md` |
| Zenodo `10.5281/zenodo.20439167` (Carrier-Relative First Contact, v0.1.0 PDF; record v1.0.1, 2026-05-29) | files supplied directly on 2026-11-08 | Draft 0.1 could read only the record page (zenodo.org blocked at the proxy; `dbccpage/carrier-relative-first-contact` not accessible). The two PDFs and `WTFATA.lean` were then supplied by the author, replayed with Lean 4.33.0 (exit 0, five theorems, no axioms, no `sorry`) and recreated as [Paper 008](../090_carrier_relative_first_contact/README.md). |

Experiment artifacts: `code/obs_factor.py` with `receipts/obs_factor_output.json` (exhaustive search over observation maps, carriers of size 2, 3, 4), `code/architectures.py` with `receipts/architectures_output.json` (six observer architectures on one admitted world), `lean/ObserverBridge.lean` with `receipts/observer_bridge_axioms.txt` (17 theorems, compiled with Lean 4.33.0, no `sorry`, no custom axioms; one theorem uses `Classical.choice` and is marked).

---

## I. Executive verdict

**The objection survives in a narrow, precise form, and fails in its broad form.**

What survives. Given any two observers with fixed observation maps, there are provable, finitely checkable conditions under which one observer's distinctions cannot be recovered from the other's, under which no nonconstant common invariant exists at all, and under which an added channel repairs or fails to repair the loss. These are theorems about accessibility and identification. The repositories prove several of them, I have reproduced the core ones independently, and the statements are relabeling-invariant. The SETI literature (de Bruin 2001, Dunér 2011, Whyte 2024) states the philosophical point, but none of them supplies a formal criterion for when a bridge exists; that criterion is the programme's contribution.

What fails. The strong version, that "mathematics itself" might not be shared, or that the obstruction is derived from a container-free start, does not survive. Every result, in the repositories and in my experiments, is stated inside Lean's type theory with equality, functions, finite case analysis and (for quotients) `Quot.sound`. The repositories say this openly (Genesis paper §2 "declared metatheory"; Omega Codex "Admissions from `<>`"). The results are therefore independence results relative to a declared metatheory, not derivations of structure from nothing. They constrain what an observer can *identify*, not what *exists*. Aaronson's claim is about the latter; the programme does not touch it.

Most important correction. The thing the directive frames as one obstruction is three separate questions with three different answers:

1. Are the consequences of shared axioms shared? Yes, trivially (Aaronson's "easy question").
2. Can observer B's distinctions be recovered from observer A's reports? Exactly when ker(Q_A) ⊆ ker(Q_B). Finite, decidable, proved (`ObserverBridge.kerLE_of_translates`, `translates_of_kerLE_classical`, `listTranslate_spec`; repository forms `ReportFiberDescent.unique_decoder_iff`, `MirrorNonIdentification.decodes_iff_fiber_constant`).
3. Do two observers share *any* nonconstant invariant? Exactly when the equivalence join of their kernels is not total. On a two-element carrier the answer is always yes; from three elements on, there are pairs of nonconstant observers with no common invariant (`fin3_no_common_invariant`; exhaustive count: 6 of 16 nonconstant pairs at |S| = 3, 90 of 196 at |S| = 4).

The honest headline is not "aliens may have different mathematics." It is: **shared mathematics is observer-independent in its consequences and observer-relative in its accessibility, and the boundary between the two is a kernel-inclusion condition that neither observer can verify from inside without an admitted alignment of occurrences.**

---

## II. The strongest case against us

These are the objections that stuck. None is softened.

**1. The container is imported at line one, and the repositories know it.** Genesis paper §2 declares a metatheory of "presentation tokens (strings), event sequences, indices, finite data structures, and arithmetic." Omega Codex `docs/zero_equivalence.md` says the construction "explicitly supplies a carrier α, value type β, a binary function δ, a predicate Zero, equality and logic." `ContactKernel.WitnessedDiff` has fields `delta : X → X → R`, `Zero : R → Prop`, designated `a b : X`. The difference, the carrier, equality and a designated pair are all *fields*, not derivations. The only things that are "free" are consequences of those fields (irreflexivity of apartness from `diag_zero`, endpoint inequality from `apart_ab`). So the programme does not avoid a container; it prices one. That is a legitimate and useful activity, but it means the title claim "mathematics without a human container" is not what the corpus does.

**2. The core non-identification theorems are instances of one trivial fact.** `mirror_non_identification` proves that no function takes two different values on one input. `WDP-CH14-P01` (presentation blind spot) says the same, and the monograph calls it "this trivial factorization fact." `ReportFiberDescent.unique_decoder_iff`, `ProposalAdmissionBridge.factorization_iff_fiber_constancy`, `ZeroEquivalence.unary_descends_iff` and my `kerLE_of_translates` are all the universal property of the quotient by a kernel. The programme's significance cannot rest on these statements; it has to rest on the *organisation* of admissions around them and on the nontrivial finite results (the 72-cell matrix in `PrimitiveCore`, the WD2 stabilization bounds, WDP-DIM-1 row counts).

**3. The nontrivial results are known mathematics under other names.** WD2 ("word kernel agreement," "refinement stabilization," "shortest separating word," "minimal deterministic quotient," `tfq_0559`–`0565`) is the Myhill–Nerode / Moore partition-refinement theory of finite automata. WDP-DIM-1 and the "sharp observer completion" row counts (`tfq_0571`, Appendix T) are the rank conditions of Kalman observability: the "hidden set ker A" is the unobservable subspace, and "additional rows" are added sensors. "Projection obstruction" as ker Q ∩ im D is standard linear algebra. The repositories do not cite Nerode, Moore, Kalman or Luenberger. This is the most damaging finding for any novelty claim about the mathematics.

**4. Non-identifiability of reference is a 1920s–1980s philosophical result.** Newman (1928) showed that purely structural knowledge fixes only cardinality. Putnam's permutation argument (1977, 1981) shows that identical truth conditions over all accessible sentences are compatible with permuted reference. Quine's inscrutability of reference and Keränen's identity problem for ante rem structuralism (the indiscernibility of i and −i) are the "no swap-invariant unary separator" theorem (`PrimitiveDifference.no_invariant_unary_separator`) in prose. The mirror construction is Putnam's permutation argument on a two-element carrier. The programme's docs do not mention any of these.

**5. The SETI point is already in print.** De Bruin (2001): "The search for extraterrestrial intelligence is a search for extraterrestrial human beings," with the explicit argument that universal truth does not imply universal use and that a Lincos-style key needs "a key to that key, and so on." Dunér (2011): "Basic mathematics, that usually is said to be universal, rests, like language, on human ways of experiencing the world." Whyte (2024): open texture makes even "prime number" historically contingent, so an alien could "have the concept and still be unable to decode the message." The directive's central challenge ("what exactly have they already assumed about the alien?") is de Bruin's IQ-test analogy from 2001.

**6. The strongest version of Aaronson is untouched.** His claim (Mindscape 99, about 0:48–0:53) is a *wager*, explicitly hedged: "I'd be willing to wager a lot that the aliens will have a concept of integers," because such concepts are "so ubiquitous" that "you would eventually have to reinvent" them. He separates agreeing on consequences (the "easy question") from independently arriving at the same axioms, and the communication clause is a conditional ("if … we are able to communicate"). No theorem in the corpus bears on a probabilistic claim about what technological intelligences will *construct*. The corpus addresses what a fixed observer can *decode*. Those are different variables.

**7. Some DAG labels overstate their evidence.** `PG-WDP-GENESIS-BRIDGE-OBLIGATIONS` carries status `PROVED_LEAN` while its statement begins "Five open bridge obligations" and `tfq_0343` (status `OPEN_OBLIGATION`) says "leave GEN-WDP-O01 through O05 open." The five nodes `PGW-WDP-BRIDGE-O01…O05` are each `PROVED_LEAN` while their `bottleneck` fields say "GEN-WDP-O04 remains open," "GEN-WDP-O05 remains open by design." What is proved is a *finite slice* or a *firewall*; the obligation itself is open. A reader taking the status column at face value would conclude the Genesis-to-WDP bridge is closed. The 19L57G1 README says the opposite ("three routes from GENESIS to WDP are `GAP_NO_DERIVATION`").

**8. Contact-with-the-world is never modelled.** Every observer in the corpus is a map out of an admitted state set S (or a packet with admitted carriers). The question "what licenses S?" is recorded as an admission (`OPS-AXIS2-META-CARRIER`: "that standard is not an element of K_n") and then not pursued. The second formulation requested by the directive (no shared S) is partially present as WDP-CH11-D04, a "relational correspondence span" R₁ ← K₁₂ → R₂, but K₁₂ is again supplied data; nothing says where it comes from.

---

## III. The strongest defensible version of our argument

Using only what the evidence supports:

**Claim A (admission ledger).** Every step from an inert inscription to a usable distinction requires a supplied structure, and these can be itemised: a carrier with equality (metatheory), a difference or relation (field), designated endpoints (field), irreflexivity (field or derived from a zero law), symmetry and transitivity of the zero side (fields; separately priced at carriers two and three: `ContactKernel.kernel_not_observer`, `kernel_zero_not_trans`), retention, protection and an operation family (never derivable: `kernel_not_c`, `kernel_not_f`), locatedness/decidability (open cells `open_cell_*_bl`, `open_kernel_bl`), and a choice of non-zero pair when passing from an observer to a kernel (`pair_choice_not_unique`, `ofPair_injective`). Status: PROVED_LEAN at the cited declarations; replayed here.

**Claim B (factorization criterion).** For observers Q_A : S → O_A, Q_B : S → O_B over an admitted S, a translation T with Q_B = T ∘ Q_A exists on the image exactly when Q_A(s) = Q_A(t) ⇒ Q_B(s) = Q_B(t). Necessity is axiom-free; sufficiency costs either `Classical.choice` or an admitted enumeration of S with decidable equality on O_A. Status: PROVED (repository and here). Known mathematics (universal property of quotients).

**Claim C (mutual loss with joint sharpness).** Two observers can each lose information the other keeps, while their joint observation is injective (`parity_half_mutual_loss`, `parity_half_joint_sharp`; 6 of 6 mutual-loss pairs at |S| = 3 are jointly sharp, 84 of 120 at |S| = 4). Status: PROVED, finite.

**Claim D (common-invariant criterion and the size-3 threshold).** A nonconstant readout computable by both observers exists iff the equivalence join of their kernels is not total (`commonInvariant_const_on_join`, `nontrivial_common_of_join_not_total`, `no_nontrivial_common_of_join_total`; exhaustively checked for |S| ≤ 4). On a two-element carrier any two nonconstant observers have identical kernels, so common structure is guaranteed (`bool_nonconstant_same_kernel`). On three elements the guarantee fails (`fin3_no_common_invariant`). Status: PROVED here; NEW CONDITIONAL RESULT only in the weak sense that I did not find it stated in the repositories; the mathematics is the lattice of partitions.

**Claim E (repair and its hidden admission).** Supplying A's report to B as an aligned extra channel always repairs (`aligned_channel_repairs`). If the channel's reports are attached to the wrong occurrences (a permutation of states), repair can fail (`misaligned_channel_fails`). Interactive repair therefore presupposes a shared indexing of occurrences — a shared "now" or a shared labelling of events. This is where the container re-enters communication, and it is checkable. Status: PROVED, finite; the philosophical reading is mine.

**Claim F (what this means for the ETI question).** The repositories make no claim about aliens or SETI (zero hits for "alien," "extraterrestrial," "SETI" in Genesis, Omega Codex docs and the WDP monograph). The defensible transfer is: a message designer who assumes the receiver can recover "prime number" from a bit string has assumed ker(Q_receiver) ⊆ ker(Q_designer) on the relevant distinctions, plus occurrence alignment (knowing which bit is which). Neither is derivable from the physics of the channel. This refines Whyte's open-texture point into a condition that could in principle be tested by interaction, which is Dunér's recommendation (joint attention before symbols).

Claims A–E are mathematics. Claim F is interpretation and should be labelled as such wherever it is written.

---

## IV. Literature comparison

| Source | What it claims | Agreement | Disagreement / what we add |
|---|---|---|---|
| Aaronson, Mindscape 99 (2020-06-01), ~0:45–0:53 | Working mathematicians are "in practice" Platonists; consequences of shared axioms are shared (easy question); he would "wager a lot" aliens have integers, Euclidean space, complex numbers because they are "so ubiquitous"; some human objects (chess, AES) will not be shared; communication is a conditional premise | Full agreement on the easy question; agreement that the convergence claim is a wager, not a theorem | The corpus says nothing about likelihood of convergence. It supplies the condition for *recognising* convergence once reports exist (Claim B). No conflict. |
| Aaronson, "Why Philosophers Should Care About Computational Complexity" (2011) | Logical omniscience fails for bounded agents; knowing axioms is not knowing consequences | Supports a complexity-sensitive reading of "shared mathematics" | Not engaged by the corpus. WDP-CH14-P01 is about information, not computation. A gap worth noting: two observers could share kernels and still not be able to *compute* the translation T. |
| Aaronson, Lee & Li 2026 (sparsity and OOD generalization) | Not accessible to me in this session; not used | — | Not used. Do not cite it on my account. |
| DeVito, preface to *Science, SETI, and Mathematics* (Berghahn 2013) | "A great deal of our mathematics would be understandable … to the members of any technologically sophisticated race"; admits our moon, evolution and "reliance on the sense of sight" have "influenced our mathematics" | Agreement that the contact filter (radio technology) restricts the receiver class | DeVito's chapter in Vakoch (ed.) *CETI* was not reachable; his detailed argument is unverified here. |
| Dunér, "Cognitive Foundations of Interstellar Communication" (2011, Vakoch ed., SUNY) | Universal-transcendental messages are incompatible with cognition and evolution; "Basic mathematics … rests, like language, on human ways of experiencing the world"; DeVito's naturals "can be workable if we assume that we share the same cognitive categorization of reality"; Lincos "will probably be in vain"; start with joint attention and indexical signs | Strong agreement with Claim E: alignment of occurrences first, symbols later | Dunér gives no criterion; the corpus gives one (kernel inclusion plus alignment). |
| de Bruin 2001 (Agora, pp. 184–189) | Mathematics may be universally true but is not universally *used*; Lincos-type two-part messages need "a key to that key"; SETI's definition of intelligence is circular like IQ tests; "The search for extraterrestrial intelligence is a search for extraterrestrial human beings" | **The directive's central challenge is already here.** Acknowledged. | De Bruin's regress is informal. The corpus turns one step of it into a finite theorem (no decoder without fibre-constancy; `mirror_non_identification`) and shows exactly what extra observation closes it (`extra_observation_completion`). |
| Whyte 2024 (*Int. Stud. Phil. Sci.*, DOI 10.1080/02698595.2024.2426194) | Open texture (Waismann, Lakatos, Shapiro) makes "prime number" historically contingent; the Arecibo/Cosmic Call semiprime trick presumes the receiver's "prime" has our extension; this is "more trenchant than the Lion argument" | Agreement; her two fables (twin-prime "prime," Gaussian/Eisenstein primes) are concrete instances of a receiver whose kernel differs from the sender's on the relevant distinction | Whyte names no criterion for when a different closure still decodes. Kernel inclusion on the finite message domain is such a criterion. Her point is strictly stronger than ours in one respect: she locates the divergence *inside* mathematics, not in observation. |
| Operational SETI (Arecibo 1974 NAIC note, Cosmic Call 1999/2003, Tarter 2001, technosignature reviews) | Detection → artificiality → symbol recovery → format inference (semiprime) → image → meaning; Tarter: intelligence = "the ability to build a transmitter" | SETI practitioners already separate detection from decoding; the semiprime device is explicitly a *format* hint, not semantics | The unexamined step is from "recipient discovers the 23 × 73 arrangement" to "recipient sees the same picture." That is a kernel-inclusion assumption on the receiver's pattern observer. Fourier analysis is a detection tool and is correctly not offered as an interpretation protocol. |
| Zenodo 20439167, Carroll 2026, now [Paper 008](../090_carrier_relative_first_contact/README.md) | A raw inscription is meaningful only relative to a carrier (Def. 3.1); no carrier-independent interpretation agrees with all admissible carriers (Lemma 4.1, Lean Theorem 1); acceptance-incompatible carriers admit no lawful transport (Lean Theorem 4); the STFT equation is a late compression, not a first-contact primitive; first contact is ordered carrier discovery → gauge alignment → transport → finite replay → terminalization → formula (Thm 8.1) | **Verified.** `WTFATA.lean` replays (five theorems, no axioms). Theorem 1 has the shape of `mirror_non_identification`: two carriers disagree on one mark, so no uniform function agrees with both. The ordering theorem is the protocol form of Claim E (alignment before symbols). | Theorem 4 is **not** an instance of Claim B. `KHAccept` and `KAReject` have identical interpretation kernels, so an interpretation transport exists (`CarrierBridge.accept_reject_interp_transport`), yet acceptance preservation blocks every lawful transport. Lawful transport therefore has three independent obligations: kernel inclusion (interpretation), homomorphism (operations) and monotonicity (acceptance). Paper 008 §16 records this. The paper's A0–A5 authority tags are the discipline this report asks the repositories to adopt (§VIII item 1). |
| Newman 1928; Putnam 1977/1981; Quine 1960; Keränen 2001; Ladyman/French (OSR); Abramsky–Brandenburger 2011 | Structure alone fixes cardinality; permutation argument; inscrutability of reference; indiscernibles in structures; sheaf-theoretic contextuality | The mirror slice is Putnam on two points; `no_invariant_unary_separator` is Keränen's i/−i; WDP Ch. 11 descent is Abramsky–Brandenburger with the sheaf condition deliberately withheld | None of these are cited in the repositories. They should be. |

---

## V. Formal dependency and admission map

Where each structure enters. "R" = repository result replayed; "M" = metatheory (Lean core); "A" = explicit admission (field or hypothesis).

```
<>  (Genesis Challenge 0)
 │  R: supply_no_op, genesis_underivable — nothing follows   [19L57G1 paper §4]
 │  M: tokens, string equality, indices, lists, Nat            [paper §2 declared metatheory]
 ▼
Carrier X with equality                                        M (Lean Type, Eq)
 │
 ├─ Relation r : X → X → Prop  / difference δ : X → X → R       A (field: PrimitiveCore.Setting.r, WitnessedDiff.delta)
 │    └─ Zero : R → Prop                                       A (field)
 │         └─ diag_zero (irreflexivity of apartness)           A (field) → R: kernelApart_irrefl is free
 │
 ├─ Designated pair a, b and witness ¬Zero(δ a b)              A (fields) → R: kernel_endpoints_ne, no_kernel_on_subsingleton
 │    └─ choice of pair from an observer                       A: pair_choice_not_unique; ofPair_injective (pair = kernel)
 │    └─ no equivariant selection                              R: no_equivariant_pair_valued_map, PrimitiveDifference.no_invariant_unary_separator
 │
 ├─ Symmetry of zero side                                      A, priced at carrier 2: kernel_not_observer, d2_not_obs_complement
 ├─ Transitivity of zero side                                  A, priced at carrier 3: kernel_zero_not_trans; isolatedEdge_not_equivalence_complement
 ├─ Decidability / locatedness                                 A, open cells open_cell_*_bl, open_kernel_grade (DNE price)
 ├─ Retention, protection, operation family                    A, never derivable: kernel_not_c, kernel_not_f, kernel_not_e_merged
 │
 ▼
Observer = DiffObs (δ, Zero, refl, symm, trans)                A (structure); R: ObsQuotient built only after zeroRel_equivalence
 │  Quotient X / Zero                                          M: Quot, Quot.sound
 │  Descent of a readout f                                      R: descend_exists_iff ⇔ ClassConstant (= kernel inclusion)
 │
 ▼
Two observers Q_A, Q_B over one admitted S                      A: S itself (OPS-AXIS2-META-CARRIER records this as a typing admission)
 │  Translation exists ⇔ ker Q_A ⊆ ker Q_B                     R (repo) + here: kerLE_of_translates (axiom-free), translates_of_kerLE_classical (Classical.choice), listTranslate_spec (enumeration + DecidableEq)
 │  Common invariant exists ⇔ join not total                   here: commonInvariant_const_on_join, nontrivial_common_of_join_not_total (propext), joinQuot_common (Quot.sound)
 │  Repair by channel                                          here: aligned_channel_repairs (axiom-free); misaligned_channel_fails — alignment of occurrences is A
 │
 ▼
No shared S: span R₁ ← K₁₂ → R₂                                A: K₁₂ is supplied (WDP-CH11-D04); four annihilators α are checks on supplied data
 │
 ▼
Interpretation, meaning, truth, intelligence                   never defined in the corpus (paper §2: "semantic interpretation (never assigned)")
```

Admissions that are easy to miss:

* `Classical.choice` is needed to *build* a translation from kernel inclusion unless the carrier is enumerated. An observer that cannot enumerate the other's states cannot construct T even when it exists.
* `Quot.sound` is used wherever a quotient or `funext` appears (`swapObs_boolEqObs`, `joinQuot_common`). The ContactKernel header says so; the Omega Codex PrimitiveDifference and Mirror modules stay within `propext`.
* The "observer" of WDP Ch. 10 is a four-layer packet (presentation, memory, evaluator, policy). The Lean `ObserverPacket` has `present`, `store/retrieve`, `evaluate/accepts`. Memory with `retrieve_store` is an admitted perfect-recall law. Nothing is derived about where the packet comes from.

---

## VI. Countermodels and positive models

All are minimal in the stated sense and were checked exhaustively or compiled.

**CM1 — Non-identification (Omega Codex mirror, replayed).** Carrier Bool, accessible relation XOR, referent maps Bool → Unit and Bool → Bool. Same observation (false,true,true,false), different answers to "same referent?". No decoder. Minimal: one presentation carrier of size two. Generalisation checked: every partition of 2 or 3 presentations is compatible with the presentation-level table (5 of 5 at size 3), so the referent assignment is entirely undetermined by relational observation.

**CM2 — Factorization failure (here).** S = Fin 4, Q_A = parity, Q_B = half (integer division by 2). Neither factors through the other. Smallest carrier on which mutual loss occurs is 3 (six such pairs, e.g. {0,1}|{2} vs {0}|{1,2}).

**CM3 — No common invariant (here).** S = Fin 3, Q_A = {0,1}|{2}, Q_B = {0}|{1,2}. Both nonconstant, join total, so every common readout is constant. This is the smallest carrier where two nonconstant observers can share *nothing*; on Bool it cannot happen.

**CM4 — Misaligned repair (here).** S = Fin 4; B receives A's parity report but attached to the occurrence permuted by the transposition (1 2). The channel (half, parity ∘ swap12) does not determine parity. A channel without occurrence alignment is not a repair.

**CM5 — Incompatible observational structure (Genesis, replayed).** `ContactBridge.d2_not_obs_complement`: no observer with a symmetric zero side can present the oriented two-element difference as its apartness. An observer whose "sameness" is an equivalence relation is structurally blind to orientation. This is the directive's orientation-sensitive observer realised in Lean; the Python observer E of PM2 is a labelled-edge witness, not an orientation witness, and does not instantiate CM5.

**CM6 — Label inflation (repository).** `PG-WDP-GENESIS-BRIDGE-OBLIGATIONS` status `PROVED_LEAN`, statement "Five open bridge obligations." See §VIII.

**PM1 — Joint sharpness (here).** CM2's two observers together are injective on Fin 4 (`parity_half_joint_sharp`). Mutual loss does not mean joint loss.

**PM2 — Different architectures, same structure (here, `architectures.py`).** Admitted world: the 8 simple graphs on 3 labelled nodes. Observer A counts nodes and edges; Observer B sees only the unlabelled isomorphism class (no persistent identities). Their kernels coincide (4 blocks each; each factors through the other). Observer D (connected/disconnected) and a parity observer A2 factor through both. Observer E (membership of one labelled edge; the graphs are undirected, so this observer tests a labelled edge, not an orientation) shares nothing with any of them. Observer C (changes without order) recovers the parity of the edge-count change but not its sign. So: an object-counting observer and a pure-relation observer *do* recover the same structure here, because on 3 nodes a graph is determined up to isomorphism by its edge count. The convergence is real and it is a theorem about the admitted world, not about the observers' concepts.

**PM3 — Completion criterion (Omega Codex, replayed).** `extra_observation_completion`: an added channel completes the mirror task iff it separates the two models. Constant channels fail; the target bit succeeds as an oracle. The repository is explicit that no acquisition mechanism is implied.

**PM4 — Two-element guarantee (here).** `bool_nonconstant_same_kernel`: on a two-element carrier, any two observers that distinguish anything distinguish the same thing. The smallest "universal mathematics" theorem there is, and it is exactly as strong as it looks.

---

## VII. Lean 4 research candidates

Ordered by consequence. Status codes: COMPILED (this report, `ObserverBridge.lean`), REPO (exists in a repository), PROPOSED (not written). Axiom budget target for all: `{propext, Quot.sound}`; anything using `Classical.choice` is flagged.

| # | Statement | Hypotheses | Why it matters | Prior | Status / declaration |
|---|---|---|---|---|---|
| 1 | Translation exists on the image iff kernel inclusion | `S OA OB : Type`; for ⇐ either `Classical.choice` + `Inhabited OB`, or `l : List S` exhausting S + `DecidableEq OA` | The single criterion behind every "observer-relative identification" claim | Universal property of quotients; `ReportFiberDescent.unique_decoder_iff` | COMPILED: `kerLE_of_translates` (no axioms), `translates_of_kerLE_classical` (Classical.choice), `listTranslate_spec` (propext, Quot.sound) |
| 2 | Nonconstant common invariant iff join of kernels not total | none beyond the maps | Decides whether two observers share *anything*; the honest form of "shared mathematics" | Lattice of partitions; not found in repos | COMPILED: `commonInvariant_const_on_join`, `nontrivial_common_of_join_not_total`, `no_nontrivial_common_of_join_total`, `joinQuot_common` |
| 3 | Carrier threshold: guaranteed on 2, fails on 3 | none | Shows "universality" is a cardinality effect at the bottom | Trivial but sharp | COMPILED: `bool_nonconstant_same_kernel`, `fin3_no_common_invariant` |
| 4 | Aligned channel repairs; permuted channel can fail | none | Locates the container re-entry in communication (occurrence alignment) | Not found | COMPILED: `aligned_channel_repairs`, `misaligned_channel_fails` |
| 5 | **Unverifiability of kernel inclusion from inside.** No function of A's reports alone decides whether ker Q_A ⊆ ker Q_B; no function of misaligned joint reports decides it either; aligned joint reports decide it | `Fin 3`, `Bool` reports | Turns the obstruction into a self-knowledge limit: A cannot tell from its own data whether it has lost what B keeps, and cannot tell from B's reports either unless occurrences are aligned | Instance of #1 applied to the meta-question; cf. WDP-CH14-P01 | COMPILED (draft 0.2): `kerLE_not_decidable_from_A_alone` (propext), `kerLE_not_decidable_misaligned` (propext, Quot.sound), `aligned_decides_pos`, `aligned_decides_neg` (propext). See §VII.1 |
| 6 | **Interactive convergence.** Alternating aligned exchanges of reports stabilise at the meet of kernels in at most \|S\| − 1 rounds | finite S, aligned channel, each round sends the current joint report | Positive repair theorem; the finite analogue of WD2 refinement stabilization | Myhill–Nerode/Moore refinement; `Wd2.refinement_stabilization` | PROPOSED: port `Wd2` statements to the two-observer setting |
| 7 | **Rigid bridge.** If both presentations are rigid (trivial automorphism group) and isomorphic, the bridge is unique | admitted iso | The Platonist's best case: canonical translation without choice | Standard (uniqueness of iso between rigid structures); `PrimitiveCats.d2_initial` is the pointed version | PROPOSED: `theorem rigid_bridge_unique (hA : ∀ f : A ≃ A, f = id) (e₁ e₂ : A ≃ B) : e₁ = e₂` |
| 8 | **Symmetric observers cannot carry orientation** | `DiffObs` with `zero_symm` | Observer E realised; already proved | — | REPO: `ContactBridge.d2_not_obs_complement` (replayed) |
| 9 | **Bridge obligations are open.** A Lean `def` recording that `GEN-WDP-O01..O05` have status OPEN, cross-checked by the DAG validator | — | Fixes the label inflation of §VIII without touching mathematics | — | PROPOSED (repository maintenance) |
| 10 | **Complexity gap.** ker Q_A ⊆ ker Q_B can hold while no translation T is computable within a declared bound | declared cost model | Engages Aaronson's logical-omniscience point; separates information-theoretic from computational accessibility | Aaronson 2011 | PROPOSED; needs a cost model the corpus does not yet have |

Candidate 5 was proved first. It converts "observer-relative identification" from a statement about *us* describing two observers into a statement about what an observer can know about its own blind spots, which is the question the directive actually asks.

### VII.1 Candidate 5, proved

Three statements, all on the carrier `Fin 3` with `Bool`-valued observers. `q3A` reports whether the state is 2; `q3B` reports whether the state is 0.

```lean
theorem kerLE_not_decidable_from_A_alone :
    ¬ ∃ d : (Fin 3 → Bool) → Bool,
        ∀ QA QB : Fin 3 → Bool, d QA = true ↔ KerLE QA QB

theorem kerLE_not_decidable_misaligned :
    ¬ ∃ d : (Fin 3 → Bool) → (Fin 3 → Bool) → Bool,
        ∀ (QA QB : Fin 3 → Bool) (τ : Fin 3 → Fin 3),
          (∀ s, ∃ t, τ t = s) →
          (d QA (fun s => QB (τ s)) = true ↔ KerLE QA QB)

theorem aligned_decides_pos : KerLE q3A q3A        -- by decide
theorem aligned_decides_neg : ¬ KerLE q3A q3B      -- by decide
```

Reading. The first theorem: any decider that sees only A's map must answer the same for the pair (q3A, q3A), where inclusion holds, and the pair (q3A, q3B), where it fails. The second theorem: even given B's reports, if they are attached to occurrences through an unknown surjection τ, the decider sees `q3A ∘ tr12` (the transposition 1↔2 applied to q3A) as the same table whether or not τ was the identity, and inclusion holds in one case and fails in the other. The third pair: with aligned reports the question is a finite `decide`. So the boundary between accessible and inaccessible is decidable from a shared vantage and undecidable from either side alone, which is the headline of §I made exact.

What this does not show: anything about infinite carriers, about probabilistic deciders, or about observers that can *intervene* on S rather than read reports. Those are candidates 6 and 10 and research item 3.

---

## VIII. Repository critique

Each item names the defect first.

1. **Status overstates evidence — `theory_of_finite_quantum_mechanics/dag/derivation_dag.json`, node `PG-WDP-GENESIS-BRIDGE-OBLIGATIONS` (`PROVED_LEAN`).** Statement text: "Five open bridge obligations." Companion `tfq_0343` is `OPEN_OBLIGATION`. Nodes `PGW-WDP-BRIDGE-O01` … `O05` are each `PROVED_LEAN` with bottleneck fields saying the obligation "remains open." The 19L57G1 README says the routes are `GAP_NO_DERIVATION`. Suggested fix: split each node into a `PROVED_LEAN` "finite slice / firewall" node and an `OPEN` obligation node, as was done for `FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION` vs `FQ-GAP-CONTINUUM-HILBERT-LIFT`.

2. **Missing prior-art citations — `omega_codex/docs/research_map.md`, `docs/mirror_non_identification.md`, WDP monograph Ch. 4, 10, 14, and WD2 ledger.** Defect: results are presented without naming their standard forms (Myhill–Nerode and Moore refinement for WD2-T1…T6; Kalman observability and Luenberger observers for "projection obstruction," "sharp observer completion" and WDP-DIM-1; Putnam's permutation argument and Newman's objection for mirror non-identification; Keränen's identity problem for `no_invariant_unary_separator`; Abramsky–Brandenburger for Ch. 11 descent). The monograph's own `docs/references.md` should carry these so that the novelty claim is the organisation, not the theorems.

3. **"Common replacement kernel" is a meet, not a derivation — `19L57G1/lean4/Derivation/ContactKernel.lean`, header and `WitnessedDiff`.** The header is careful ("deliberately absent: symmetry, transitivity…"), but the phrase "what both sides *can* share" invites reading the kernel as derived common ground. It is the intersection of two admitted signatures. One clarifying sentence in the header would close the gap.

4. **Observer-to-kernel passage silently uses `zero_symm` — `ContactKernel.transpose_kernel_ne`, `kernel_not_unique_of_pair`.** The docstrings already say so. The defect is downstream: `docs/research_map.md` (N09–N11) describes the mirror slice as showing "presentation difference does not factor" without noting that the observer side's symmetry is what makes the pair choice two-valued. Add the dependency to the DAG edge label.

5. **`WDP-CH11-D04` relational correspondence span — monograph §11.6.** Defect: K₁₂ ⊆ R₁ × R₂ is introduced as "replacing the unconstructed categorical pullback apex" but nothing states who supplies K₁₂ or what makes it admissible beyond the four annihilators. The directive's second formulation (no shared S) lives exactly here, and the text does not say that K₁₂ is an admission of the same kind as S. One sentence fixes it.

6. **Universe-polymorphic iff missing — my `ObserverBridge.nontrivial_common_of_join_not_total`.** Self-critique: I state the two directions separately because the quotient lives in the carrier's universe while the readout type is `Type`. A clean iff needs `Z : Type u`. Trivial to fix; recorded so the file is not mistaken for a finished module.

7. **`OPS-AXIS2-META-CARRIER` is the right admission, filed in the wrong place — `theory_of_finite_quantum_mechanics` OBSERVER_PRESHEAF stage, `IMPORTED_ASSUMPTION`.** It records that "the standard of correctness for K_n is not an element of K_n." That is the shared-state-space admission the directive asks about, but it is attached to a Tarski-flavoured self-reference note. It should be cross-referenced from the WDP Ch. 10 observer definition, where S (= X_O) is first admitted.

8. **Zenodo deposit not mirrored — Omega Codex / Genesis.** Defect: the carrier-relative first-contact paper and `WTFATA.lean` are cited nowhere in the three repositories, and the linked GitHub repository is private or absent. Partially repaired on 2026-11-08: the deposit is now recreated as [Paper 008](../090_carrier_relative_first_contact/README.md) in this repository with a replay receipt. The three upstream repositories still do not cite it.

---

## IX. Research programme

Smallest decisive experiments first. Each is bounded and falsifiable.

1. **Prove candidate 5** (inside-unverifiability of kernel inclusion) on `Fin 3` in core Lean. **Done** (draft 0.2, §VII.1). The statement was provable as written, with the misaligned-joint-report strengthening added. Claim F stands as an interpretation of a theorem rather than of a conjecture.

2. **Port WD2 refinement to two observers** (candidate 6): alternating aligned exchange stabilises at the meet in ≤ \|S\| − 1 rounds; exhaustive Python check for \|S\| ≤ 6 first, then Lean. This is the positive theorem the programme lacks: communication *does* construct shared structure, with a bound, given alignment.

3. **Make alignment itself an observer.** Model occurrence alignment as a third map `τ : Occ_A → Occ_B` and ask when the pair (reports, τ) can be *learned* from a shared physical signal with no prior agreement. Start with the finite case: a periodic signal of period k sampled by two observers with sampling strides a and b. Coprimality of k with a and b is not sufficient on its own: a constant waveform, or any waveform fixed by a nontrivial cyclic shift, has no recoverable phase however it is sampled. The conjecture to test exhaustively (small k) is therefore: alignment is recoverable exactly modulo the stabiliser of the waveform under cyclic shifts, and it is recoverable up to identity iff the waveform has trivial stabiliser and both strides are units modulo k. This is where Paper 008's STFT motivation enters: the waveform's symmetry class is the gauge that §9 of that paper names.

4. **Read the Zenodo deposit** and classify its theorems. **Done** (draft 0.2). `WTFATA.lean` replays with Lean 4.33.0, five theorems, no axioms. Theorem 1 is the mirror shape (an instance of Claim B's necessity direction). Theorem 4 is not: it is an acceptance-monotonicity obstruction orthogonal to interpretation kernels (`CarrierBridge.acceptance_blocks_despite_interp_transport` in Paper 008). The expected outcome was therefore half wrong, and the half that was wrong is worth promoting: lawful transport decomposes into kernel inclusion, operation homomorphism and acceptance monotonicity, and only the first is an identification condition. Candidate 11 below.

5. **Rigid-bridge experiment** (candidate 7): enumerate all structures of a small signature on ≤ 4 elements, compute automorphism groups, and count how many admissible bridges exist between isomorphic pairs. Hypothesis: the Platonist's canonical translation exists exactly for rigid structures, and the integers-as-a-successor-structure are rigid, which is the strongest formal content of Aaronson's "integers are ubiquitous." If this holds, the programme and Aaronson agree on *why* integers are a good bet: rigidity, not universality.

6. **Repository hygiene** (§VIII items 1, 2, 5, 7). No new mathematics; prevents the next reader from inheriting the inflated statuses.

7. **Candidate 11, transport decomposition.** Draft 0.2 proposed: lawful transport iff kernel inclusion plus homomorphism and acceptance monotonicity *on the image*. **That criterion is false**, as the PR #19 review showed: `preserves_op` and `preserves_accept` in `WTFATA.LawfulTransport` quantify over every semantic element, not only the image. Sender `Sem = Bool` with constant interpretation `false` and acceptance only of `true`, receiver `Sem = Unit` accepting nothing: kernel inclusion, image-level homomorphism and image-level acceptance all hold and no lawful transport exists. The fixture is now `CarrierBridge.image_conditions_insufficient` (Paper 008 §16.4). The corrected target: lawful transport iff (i) kernel inclusion, and (ii) the induced map on the image extends to a total map that is a homomorphism and acceptance-monotone on all of `Sem_H`, which is a *global extension* obligation. Two candidate repairs: restrict the semantics to the subalgebra generated by the image, or add the extension obligation as a fourth admission. Only (i) is proved; (ii) is open.

Do not do next: a general theory of "container-free mathematics," a Genesis-to-WDP derivation, or any claim about alien cognition. The evidence does not support them and the experiments above will say more.

---

## X. Final scientific judgment

**1. Is mathematical universality being confused with universal accessibility?** Yes, in the directive's framing and in much popular discussion; no, in the repositories, which never claim anything about universality of mathematics. Aaronson's claim is about what intelligences will construct (universality). The corpus proves things about what an observer can recover from another's reports (accessibility). Claim D shows accessibility can fail totally between two nonconstant observers on three states while both are doing perfectly good finite mathematics.

**2. Is human mathematical cognition being imported into models of alien intelligence?** In SETI message design, yes, and de Bruin (2001), Dunér (2011) and Whyte (2024) said so before this programme. In the repositories, the import is of Lean's metatheory, not of human cognition; the corpus does not model intelligence at all (paper §2: "semantic interpretation (never assigned)"). The directive's "human with tentacles" is a fair description of the Arecibo/Lincos receiver; it is not a fair description of anything in the corpus, which has no receiver.

**3. Does our programme expose a mathematically substantive obstruction?** It exposes a *precise* obstruction (kernel inclusion; join totality; alignment) and prices its removal. "Substantive" in the sense of new mathematics: no. The theorems are the universal property of quotients, partition-lattice facts, Myhill–Nerode and Kalman-style rank conditions. "Substantive" in the sense of a checkable criterion that the SETI literature lacks: yes.

**4. Is the obstruction already known under another name?** Yes. Non-identifiability (Bellman–Åström 1970; structural identifiability), unobservable subspace (Kalman 1960), Nerode equivalence (1958), Putnam's permutation argument (1977), Newman's objection (1928), inscrutability of reference (Quine 1960). The programme's organisation of admissions around these is its own.

**5. Does our proposed container-free starting point actually avoid importing a container?** No. It replaces an unexamined container with a declared one: Lean's `Type`, `Eq`, `Prop`, `Bool`, `decide`, `Quot.sound`, plus structure fields. The repositories say this plainly. The correct description is "container-priced," and the pricing is the real deliverable (the 72-cell matrix, the carrier-2 and carrier-3 prices, the open decidability cells).

**6. Can we establish rigorous conditions for shared mathematics between observers?** Yes, under an admitted shared state set and admitted alignment: translation ⇔ kernel inclusion; any common invariant ⇔ join not total; repair ⇔ aligned channel; everything via interactive refinement ⇔ meet, bounded (proposed). Without a shared S, the only available object is a supplied correspondence span; no result tells you where it comes from, and that is the open problem (research item 3).

**7. Which results are proven, conditional, refuted, open?**

| Result | Status |
|---|---|
| Admission ledger of the kernel (irreflexivity free, symmetry/transitivity/retention/protection priced) | PROVED_LEAN (19L57G1, replayed) |
| Mirror non-identification; completion iff separating channel | PROVED_LEAN (Omega Codex, replayed; 19 theorems, `propext` only) |
| Zero-equivalence coarsest identification; reverse bridge fails (isolated edge) | PROVED_LEAN (Omega Codex, replayed; 62 theorems) |
| Translation ⇔ kernel inclusion | PROVED (repo + here); KNOWN |
| Common invariant ⇔ join not total; size-3 threshold | PROVED here; REFORMULATION of partition-lattice facts |
| Aligned repair / misaligned failure | PROVED here (finite) |
| Symmetric observers cannot carry orientation | PROVED_LEAN (19L57G1) |
| Genesis → WDP bridge | OPEN (DAG labels overstate; see §VIII.1) |
| Carrier-Relative First Contact theorems | PROVED_LEAN (replayed 2026-11-08; Paper 008); Theorem 1 KNOWN shape, Theorem 4 a distinct acceptance obstruction |
| "Aliens may have different mathematics" | not a claim of the corpus; as a probabilistic claim, UNKNOWN; as a guaranteed-recoverability claim, REFUTED in general by CM3 and supported on two-element carriers by PM4 |
| Aaronson's convergence wager | CONJECTURE (his own label); nothing here refutes or confirms it |
| Inside-unverifiability of kernel inclusion (candidate 5) | PROVED here (draft 0.2; `kerLE_not_decidable_from_A_alone`, `kerLE_not_decidable_misaligned`). Scope: no function of the stated inputs decides it. Not a computability-theoretic undecidability result, and not a statement about full lawful transport or about protocol order. |
| Candidate 11 image-level criterion | REFUTED (draft 0.3; `CarrierBridge.image_conditions_insufficient`) |

**8. What discovery would most seriously undermine the entire programme?** A proof that, for any two observers over a shared physical world satisfying weak operational axioms (finite distinguishability, repeatability, a stable interaction channel), occurrence alignment and a nontrivial common invariant are *forced* without being admitted. That would mean the container is not an import but a theorem of physics-plus-finiteness, and the "admission" vocabulary would be describing necessities as choices. Research item 3 is the cheapest way to look for it. The second most damaging discovery would be that `WTFATA.lean` or the WDP "bridge" theorems contain a hidden `sorry`, axiom or vacuous hypothesis; all three were checked (the two repository trees in draft 0.1, `WTFATA.lean` in draft 0.2) and none was found.

---

### Sources

Repository files are cited inline with commit pins in the header table. External sources read in this session: Carroll–Aaronson, *Mindscape* 99 transcript, preposterousuniverse.com, 2020-06-01 (passages ~0:45–0:53); de Bruin, *Agora/ALWS* 2001, pp. 184–189 (full text); Whyte, *Int. Stud. Phil. Sci.* 2024, DOI 10.1080/02698595.2024.2426194, PhilSci-Archive preprint 24162 (first ~60 % verbatim, remainder summarised); Dunér, "Cognitive Foundations of Interstellar Communication," in Vakoch (ed.) *CETI*, SUNY 2011, pp. 449–467 (first ~70 % verbatim); Dunér, "Interstellar Intersubjectivity," in Vakoch (ed.) *Extraterrestrial Altruism*, Springer 2014 (first ~45 % verbatim); DeVito, preface to *Science, SETI, and Mathematics*, Berghahn 2013 (full); Zenodo record 20439167 metadata page (files not readable). Supplied directly by the author on 2026-11-08 and preserved byte for byte in [Paper 008 `sources/`](../090_carrier_relative_first_contact/sources/): `carrier_relative_first_contact_v0.1.0.pdf`, `first_contact_not_formula_transmission.pdf`, `WTFATA.lean`. Not reachable: DeVito's chapter in Vakoch (ed.) *CETI*; Aaronson, Lee & Li 2026; the repository `dbccpage/carrier-relative-first-contact`.
