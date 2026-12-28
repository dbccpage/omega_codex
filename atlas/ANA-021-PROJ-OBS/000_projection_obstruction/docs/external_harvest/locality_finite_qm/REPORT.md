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

## Local-descent failure modes — observed witnesses, not a classification

The list below is a set of **observed finite witnesses**, each establishing
the named failure on its named carrier. It is not a classification: it does
not prove the modes are exhaustive, minimal, mutually exclusive, or that
none implies another in general. One concrete failure can exhibit several
modes at once (e.g. modes 2 and 3 are both visible on a signed triangle;
mode 7 contains mode 2/6 structure with positivity added, as noted), and
non-implications are claimed only where a separation witness is cited.
Mode 8 is open and unconstructed. Repairs listed per mode are the repair
for that witness, not a proof that no other repair exists.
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
5. **Graded sign (PR1512 corrected)** — Koszul swap
   τ(v⊗w) = (−1)^{|v||w|}(w⊗v) satisfies **τ² = id always**, including
   odd–odd (sign paid twice; Lean `graded_swap_sq`). The genuine discrepancy
   is relative: odd–odd τ = −(plain swap) (`graded_swap_odd_odd_ne_plain`),
   even-involved τ = plain swap. Dropping the Koszul sign therefore flips
   odd–odd exchange terms — fermionic locality is graded commutativity;
   ungraded descent silently flips those signs (cf. LocalityLean
   `Core/Graded`, 004 sign problem). The formerly staged map
   J(x,y) = (−y,x) with J² = −id is the rotation/complex structure on one
   space, **not** τ (no tensor factors, no parity); retained only as
   `rotationJ_sq` to fence the error.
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
Their witnesses differ and their repairs differ: refine cover (2), twist by
cocycle (3), add joint witness/entanglement resource (6), add positivity+ℓ²
(7). That is a statement about these witnesses, not a classification of all
descent failures. A manuscript claim naming only "descent fails" without
naming the witness/mode and carrier is under-specified. Likewise a search
or normalizer failing to find a section/seed/normal form is not a
nonexistence proof (cf. MUB(6) below); nonexistence requires a complete
argument over the stated class.

## Finite QM: Born fiber preservation — monomial criterion, Hadamard counterexample
**Criterion (written proof; Lean/Python exact positive + negative witnesses).**
A unitary U maps every Born fiber (fixed proportions w_i = |c_i|², phases free)
into a Born fiber iff U is **monomial**: permutation ∘ diagonal phases.
Indeed |(Uc)_i|² = Σ_j |U_ij|²|c_j|² + cross terms
2Re[U_ij conj(U_ik) c_j conj(c_k)] (j≠k); independence of relative phases for
all c forces U_ij·conj(U_ik) = 0, so each row has ≤1 nonzero entry; unitarity
then forces exactly one entry of modulus 1 per row/column. Conversely:
identity and diagonal phases leave proportions exactly unchanged, a
permutation permutes them (TV preserved) — Lean
`born_identity/diagonal_phase/permutation/monomial_preserves`, Python
`born_identity_diagonal_phase_preserve`, `born_permutation_monomial_preserve`.
Finite row necessity: row (a,b), ab≠0, separates (1,1) from (1,−1) by 4ab
(Lean `born_row_two_nonzero_separates`).
**Negative (Hadamard).** Claim tested: post-mixing proportion distance bounded
by pre-mixing proportion distance (any finite Lipschitz constant).
**Refuted exactly.** Amplitudes (3/5, ±4/5): identical proportions
(9/25,16/25), pre TV = 0; after Hadamard mixing (a+b,a−b) (unnormalised;
unitary Hadamard gives same normalised proportions), proportions
(49/50,1/50) vs (1/50,49/50), TV = 24/25 (Lean `born_tv_counterexample`,
Python `born_hadamard_tv_24_25`). No finite C with TV_post ≤ C·TV_pre.
**Static QM-020 intact:** the fixed-basis static proportion statement is
unchanged and unrefuted; preservation fails only under non-monomial
mixing/dynamics.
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
  Same distinction as normalizer failure: a seed search/normalizer failing
  over a class proves nonexistence only if the search is complete over
  exactly that class, and then only for that class.

## Gravity / physlib boundary
Rigorous opportunities: state Lorentz/causal/tensor claims in physlib vocabulary;
finite causal-set/Regge analogues with exact arithmetic; LinearAQFT Minkowski net as the
free-field benchmark a relational construction must reproduce or explicitly refuse.
Boundaries: no Einstein equations, no continuum limit, no derivation of GR from descent/
locality is established by anything in this slice or seen in physlib listings.
Descent ⟺ manifold-like already REFUTED as stated in 011 CROSSWALK; do not revive via AQFT.

## Deliverables (stage/)
- `LocalDescentBorn.lean` — core-only, 26 theorems, compiles Lean 4.33.0, standard axioms only
  (propext/Classical.choice/Quot.sound on Rat lemmas; several axiom-free). No sorry/admit.
- `checks.py` — 24 exact checks (property=1, fixture=21, control=2, external=0) (Fractions, ℚ(ω)), counted
  property/fixture/control separately with external=0, all pass, no floats,
  no vacuous checks, fail-closed on malformed input.
- `snippets.md` — per-paper manuscript/ledger snippets (010, 011, 006_mub, 000, 001, 007).
- `ledger.tsv` — claim rows with holds_on / evidence class / boundary.
