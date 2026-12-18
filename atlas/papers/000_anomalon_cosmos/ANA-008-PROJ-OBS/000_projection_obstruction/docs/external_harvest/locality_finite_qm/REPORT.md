# Slice D — Locality / AQFT / finite QM / MUB / gravity (15%)

AuthorityEffect: None. Relationship ≠ verification. All external statements below are
**listing/head-level** unless marked recomputed. No source was copied; finite witnesses
are independently constructed. Licences noted for any future reuse.

## Evidence actually obtained
- Destination listings + heads (sequential, throttled `get_file_contents`, no 429):
  `atlas/papers/006_quantum_mechanics_and_gravity/` = 000 GR, 001 quantum waves,
  004, 005, 006_mub, 007 QC, 010 finite QM, 011 sheaf/Born (+ QC DAG files).
  Heads read: 010 README, 011 CROSSWALK.md + `lean/SheafBornCausalCore.lean` (full, 1,948 B),
  006_mub/000/001/007 READMEs. **Fence:** 010 `lean4/` listing returned exactly 1,000 entries
  (API cap) — census incomplete, tail unseen. Relevant owners seen in the visible part:
  `BornRedundancy.lean`, `BornEffectValuation.lean`, `BellClassicalJointExtension.lean`,
  `ContextualityObstruction.lean`, `CptpChannelsStinespring.lean`, `Descent.lean`,
  `LocalNetAxiomsImport.lean`, `MUB.lean`, `Level23SheafDescent.lean`. **Before landing
  anything from this slice, diff against those owners — duplicate-owner risk is real.**
- Local: `~/workspace/observer-qm/` (monograph, Terms Q-01–Q-36, ObserverQM.lean),
  `~/workspace/discovery_po/` (descent owners). Observer-QM values labelled SUPPLIED there
  (PR-box pair, LP optima CF/N_min) remain supplied; this slice recomputes only its own witnesses.
- External (root listings + aggregator imports): etjoa002/{LocalityLean, LocalAlgebrasLean,
  LinearAQFT, BosonicLean, QCALean, QIGame} (Apache-2.0, Mathlib-based, updated 2026-11/12),
  inQWIRE/LeanQuantum (MIT), leanprover-community/physlib (Apache-2.0).
  Hayata-Yamasaki-Group/lean-quantum seen only via web search (arXiv:2607.05492 abstract:
  finite-dim states/channels/tensor/partial trace/Choi/Kraus/Stinespring) — **not fetched, fence**.

## External → destination map (what each actually offers)
| External | Content (listing/import level) | Use for 006 | Boundary |
|---|---|---|---|
| LocalAlgebrasLean | Region/Basic, Net/{Basic,Generated,Comap,HaagDuality}, Lattice, Qudit/{QuasiLocal,QuasiLocalUniversal,Placement,…} | 010/011: net axioms as priced Terms; quasilocal colimit = local-to-global construction with hypotheses explicit | C*-algebra/Mathlib host; importing = buying continuum + norm completion. Definitions are a checklist, not evidence for finite claims |
| LinearAQFT | Causal, Symplectic/{PhaseSpace,Net,NetWeyl,Axioms}, Lattice/{Kernel,Propagator,TimeSlice,Cauchy}, Minkowski/{Wave,Kirchhoff,Lorentz,…}, Dimock axioms (repo description) | 000/001/011: causal complement, time-slice, propagator as separate purchases; free-field net is the *model* where descent works | Free scalar field only; no interacting/GR content; Minkowski background is a Term 000 must price |
| LocalityLean | Core/{Support,Generator,Duhamel,Path,Bound,Graded,SiteMatrix,Decay}, Qudit bounds, Approx/{Twirl,Truncated,Lindblad}, Bosonic harmonic; Lieb–Robinson from G1 locality-in-argument, G2 support closure, G3 contraction | 010/007: locality as quantitative bound, not binary; graded module = sign discipline | Bounds need bounded generators + norms; finite exact analogue must restate G1–G3 combinatorially (below) |
| BosonicLean | PhaseSpace/{Covariance,Contraction,Subsystem}, Weyl/{Primitive,System,State,Automorphism}, CStar/{Commute,Primitive}, Fock formal, Gaussian channels/MPS | 010: CCR/Weyl relations, Gaussian covariance as finite-ish data; subsystem = partial-trace analogue | CCR exponentiated form hides domain problems; covariance ≠ state outside Gaussian sector |
| QCALean | QCA symbols, locality-preserving automorphisms, brickwork/MPO, stationary covariance convergence | 007: locality-preserving ⇒ finite propagation speed, exact symbol algebra | Convergence statements are analytic Terms |
| QIGame | Lean game: qubit → MPS → stabilizer (WIP) | 007 pedagogy only | Not evidence |
| LeanQuantum (inQWIRE) | Quantumlib, QC library | 007 gates/circuits reference | Mathlib host |
| physlib | Physlib/{Relativity,SpaceAndTime,Cosmology,QFT,QuantumMechanics,LatticeQFT,…}, QuantumInfo/{States,Channels,Measurements,Entropy,Operators,…} | 000: Lorentz/tensor/variational infrastructure to *state* GR-adjacent claims rigorously; QI: density/channel vocabulary | **No GR derivation exists there or here.** Listing-level only; Einstein-equation content unverified in this slice |

## Local-descent failure taxonomy (each mode = distinct obstruction; none implies another)
1. **Incompatible kernels** — report fibers collide where protected question separates
   (observer-qm s3 pair). Descent fails at one map, before any cover.
2. **Pairwise compatible, no global section** — triangle parity x=y, y=z, x≠z:
   every pair of windows satisfiable, 0/8 global. Lean `triangle_no_global`.
3. **Cocycle obstruction** — transition signs (+1,+1,−1), product −1: local trivialisations
   exist, no global gauge. Lean `sign_cocycle_no_trivialisation`. This is H¹, not a
   compatibility failure of the sections themselves.
4. **Noncommuting restrictions** — order of restricting matters (`restrictions_noncommute`);
   a presheaf with noncommuting restriction maps is not a presheaf. AQFT analogue:
   spacelike commutativity is exactly the axiom that forbids this; dropping it is a
   different theory, not a small perturbation.
5. **Graded sign** — graded swap² = −id vs plain swap² = +id (`graded_swap_sq`).
   Fermionic locality is graded commutativity; ungraded descent silently flips signs
   (cf. LocalityLean `Core/Graded`, 004 sign problem).
6. **Missing joint witness despite all local data** — Bell density vs classically
   correlated mixture: both one-party reductions = I/2 on *both* sides, globals differ
   (off-diagonal 1/2 vs 0). Lean `bell/mix_reduction_is_half_identity`, `global_states_differ`.
   Local algebras + local states do not determine the global state; entanglement is
   precisely the missing joint witness. Dephasing maps one to the other preserving
   reductions (`dephasing_kills_joint_witness`) — channel action invisible locally.
7. **Positive-extension failure (Bell)** — deterministic CHSH |S|≤2 over all 16 assignments
   (Lean, exhaustive); PR box S=4 no-signalling (Python exact) shows no-signalling alone
   does not give the quantum bound; 2√2 needs the ℓ²/Born Term. Contextuality = mode 2/6
   with positivity constraint added.
8. **Causal/time-slice failure** — data on a region need not determine data on its causal
   completion (LinearAQFT TimeSlice is an axiom/purchase, not a theorem of locality alone);
   Haag duality (algebra = commutant of causal complement) likewise independent.
   Finite analogue owed: explicit finite net where isotony+locality hold, duality fails.
   **Not constructed in this slice — open, do not claim.**

Adversarial note: modes 2,3,6,7 are routinely conflated as "nonlocality/contextuality".
They have different repairs: refine cover (2), twist by cocycle (3), add joint witness/
entanglement resource (6), add positivity+ℓ² (7). A manuscript claim naming only
"descent fails" without the mode is under-specified.

## Finite QM: Born redundancy — sharpened to a counterexample
Claim tested: post-mixing proportion distance bounded by pre-mixing proportion distance
(any finite Lipschitz constant). **Refuted exactly.** Amplitudes (3/5, ±4/5): identical
proportions (9/25,16/25), pre TV = 0; after mixing (a+b,a−b), normalised proportions
(49/50,1/50) vs (1/50,49/50), TV = 24/25. No finite C with TV_post ≤ C·TV_pre.
Phase family (3/5, (4/5)e^{iθ}), rational circle points: proportions fixed for all θ,
post-mixing proportions sweep (49/50,1/50) → (1/2,1/2) at θ=π/2 → (29/250,221/250) at
tan(θ/2)=3 (Python exact table). Valid direction only: proportions are Lipschitz image
of amplitudes, a²−b²=(a−b)(a+b) (Lean). So ℓ¹ proportions → ℓ² amplitudes is redundant
**iff** no mixing/dynamics is ever applied; the redundancy bound is not merely loose,
it is infinite. Proportions vs phase/dynamics: dynamics acts on the phase fiber that
proportions quotient out — any proportion-only dynamics is underdetermined, not approximate.
This strengthens observer-qm Ch.3 / 010 BornRedundancy stand; check owner before merging text.

Density/tensor/partial trace/channels: exact finite model above (mode 6) + product-state
reduction sanity + dephasing = mixture. CPTP/complete positivity, Stinespring, Choi:
**Terms** (external LeanQuantum/QI formalise them over Mathlib/ℂ; nothing here reproves them).
Contextuality: CHSH + PR box exact; Mermin–Peres/Cabello remain supplied (observer-qm).

## MUB
- d=2: 3 bases exact (Gaussian pairs), cross ratio 1/2. d=3: 4=d+1 bases exact in ℚ(ω),
  ω²+ω+1=0, finite-field slope construction a∈F₃, cross ratio 1/3 (Python).
  Hadamard H₂,H₄,H₈ orthogonality exact. Usefulness: prime-power constructions are
  *seed* constructions — they prove existence where the field exists and say nothing at d=6.
- Seed exclusion ≠ universal nonexistence: excluding Hadamard/finite-field seeds, or
  bounded-height algebraic seeds, at d=6 leaves MUB(6) open (observer-qm Terms; 006_mub
  estate). Any 006_mub claim must state the seed class excluded. External orthogonality
  results (Hadamard equivalence classes) transfer only with the equivalence relation priced.

## Gravity / physlib boundary
Rigorous opportunities: state Lorentz/causal/tensor claims in physlib vocabulary;
finite causal-set/Regge analogues with exact arithmetic; LinearAQFT Minkowski net as the
free-field benchmark a relational construction must reproduce or explicitly refuse.
Boundaries: no Einstein equations, no continuum limit, no derivation of GR from descent/
locality is established by anything in this slice or seen in physlib listings.
Descent ⟺ manifold-like already REFUTED as stated in 011 CROSSWALK; do not revive via AQFT.

## Deliverables (stage/)
- `LocalDescentBorn.lean` — core-only, 17 theorems, compiles Lean 4.33.0, standard axioms only
  (propext/Classical.choice/Quot.sound on Rat lemmas; several axiom-free). No sorry/admit.
- `checks.py` — 17 exact checks (Fractions, ℚ(ω)), all pass, no floats.
- `snippets.md` — per-paper manuscript/ledger snippets (010, 011, 006_mub, 000, 001, 007).
- `ledger.tsv` — claim rows with holds_on / evidence class / boundary.
