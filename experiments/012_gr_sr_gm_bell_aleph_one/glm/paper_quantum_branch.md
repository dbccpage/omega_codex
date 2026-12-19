# Paper 012 — The Quantum Mechanical Branch
## Reconstruction from the public TFQM corpus (integrated receipt edition)

> **Scope note.** The private `omega_codex` tree and the Paper 012 files it
> holds were not accessible (repository, branches and raw paths all return
> 404). This document reconstructs the quantum branch of Paper 012 from the
> author's public, Lean-verified sources (`19L57G1`: `qm_bridge`, `p208b`,
> `two_theorems`, sealed `Derivation`), preserving the paper's operational
> foundations. Full provenance: `INTEGRATION_RECEIPT.md`. Lean package:
> `lean/` (compiles clean; axiom audit included).

---

## 1. What is experimentally stipulated

**[ASSUMED]** Operational foundations, carried unchanged from the paper's
programme and formalized in `Records.lean`:

- **Local witnessed distinctions.** A record carrier `D : List Nat` — the
  labels a participant actually holds. No outside carrier.
- **Participant-relative records.** Questions are presentations
  `Nat → Nat` on `D`; a family `Q` is finite represented data.
- **Coincidence and comparison.** `SigEq Q x y`: two labels the family
  cannot tell apart (`P012Q.sigEq_iff_sigList`). `information D Q` counts
  the classes (`P012Q.classCount_le`).
- **Explicitly admitted experimental demands.** Each demand below is stated
  before any mathematics is built to meet it.
- **Information deliberately forgotten.** Adjoining a question the records
  already know changes nothing; a *strict* information rise is exactly a
  question not known (`P012Q.information_lt_of_not_knows`).
- **Alternative models compatible with identical records** — the point of
  the obstruction/repair structure below.

No external Hilbert space, global probability space, universal clock, or
globally accessible observer is assumed anywhere. Amplitudes enter once,
flagged as a priced admission (§3).

## 2. The interference obstruction (weights cannot know the readout)

**[PROVED]** (`Amplitudes.lean`)

- `InterferenceChallenge D Q₀ r` — the experimental demand: two
  preparations whose sector *weights* (the ℓ¹ data a weight-record
  institution holds) coincide, on which the mixing readout `r` differs.
  The statement mentions no group, ring, or amplitude.
- `P012Q.challenge_iff_not_knows`: the challenge holds **exactly** when the
  weight records do not know `r`; `challenge_or_knows`: on every
  represented carrier one of the two holds (decidable, no excluded middle
  beyond `Bool`); `challenge_information_lt`: the challenge is exactly a
  strict information residual.
- **The instance** (`instance_information`, `instance_not_knows`,
  `instance_challenge`): three preparations `(1,1), (1,i), (1,-1)` over
  `ℤ[i]`. The weights cut the carrier into **one** class; with the mixing
  readout, **three**. The weights know nothing of the readout. This is the
  finite, exact content of "ℓ¹ records do not determine ℓ² readouts".

## 3. Amplitude structure: the least repair (admitted at a price)

**[ASSUMED → PROVED consequences]** (`Amplitudes.lean`)

- **A_amp (priced, not derived)**: amplitudes in `ℤ[i]`, involution `conj`,
  modulus `norm`, add-then-square mixing readout `mix(c₁,c₂) = norm(c₁+c₂)`.
- `polarization`: `mix = weights + 2·cross`. `separates_iff_cross`: with
  weights fixed, separation is **exactly** difference of cross terms — the
  relative phase is the only carrier of new information.
- `fiber_necessary`: any model meeting the challenge carries two amplitude
  pairs on one weight fiber. The nontrivial phase is *forced*, not
  decorative.
- **Phase multiplicity** (`realizable_iff`): `k` separated readouts on one
  fiber are realized by the order-`N` cyclic group iff `2k−2 ≤ N`; least
  order `2k−2`; the sign group carries exactly two; three need order four
  (`three_needs_four`, witnesses 4, 2, 0 over μ₄).
- `finite_order_suffices`: **every finite multiplicity is realized by a
  finite phase group. The circle is never needed for a finite interference
  demand of this form.** (What is *not* claimed: any continuum limit —
  residual R-2.)

## 4. Paired outcomes: Bell-CHSH, and what each obstruction excludes

**[PROVED]** (`BellCHSH.lean`)

1. **Deterministic local models**: `chsh A B = ±2` for every `{±1}`-valued
   response pair (`bell_chsh_lhv_values`). *Excluded by any record with CHSH
   value outside [−2, 2].*
2. **Convex local models** — `bell_chsh_convex_bound` (new; the corpus had
   an exhaustive 65535-mixture computation only): every normalized rational
   mixture of deterministic strategies has `−2·den ≤ V ≤ 2·den`.
   *Excluded the same way, now by a uniform theorem.*
3. **The rational witness**: Pythagorean vectors in `ℚ²` give
   `E = 4/5, 4/5, 3/5, −3/5`, CHSH `S = 14/5 > 2`, within the algebraic
   bound 4 (`pythagorean_chsh_eq`, `pythagorean_exceeds_lhv`).
   `convex_local_cannot_match_witness`: no convex-local model reproduces it,
   in either sign — because `10·den < 14·den`.
4. **The witness is a genuine record**: its table `P(a,b|x,y) = (5+ab·e)/20`
   is entrywise non-negative, normalized, and **no-signaling** on both sides
   (`table_nonneg`, `table_normalized`, `table_no_signaling_alice/bob`);
   the expectations and the CHSH value are recovered from the table
   (`table_expectation`, `table_chsh_eq_witness`). The exclusion is not an
   artifact of signaling.

## 5. Contextuality: the Cabello configuration

**[PROVED]** (`Cabello.lean`) — 18 rays of `ℤ⁴` in `{−1,0,1}`, 9 contexts of
4 mutually orthogonal rays (decided), every ray in exactly 2 contexts
(`9×4 = 18×2 = 36`, decided). **No non-contextual valuation** marks exactly
one ray per context: the demand sum 9 is odd, the incidence sum `2·Σ` is
even (`cabello_valuation_obstruction`); the parity class is the nonzero
Čech-style obstruction (`cech_cochain_obstruction_nonzero`).

## 6. The unification: one mechanism behind two obstructions

**[PROVED — new]** (`Unification.lean`)

The **parity fibration**: entries, contexts (incidence lists), a parity
demand per context, contexts without repeated entries, and every occurring
entry covered by **exactly two** contexts.

- `totalPar_eq_false`: under these hypotheses the XOR of all context
  parities is `false` for **every** assignment. Proof: flipping one entry
  toggles exactly the two covering contexts (cancel in the total XOR);
  every assignment is reached from the all-`false` one by flips below a
  bound enclosing all occurring entries.
- `odd_demand_unsat`: an assignment meeting the demands forces even demand
  parity; contrapositive, an odd demand vector **excludes every
  assignment**.
- `one_mechanism_two_obstructions`: the 3×3 square obstruction
  (`sq_obstruction`) and the Cabello obstruction (`cabello_obstruction`)
  are **this one theorem, read over two incidence structures**. This is the
  correspondence the assignment's §6 asked for — proved, and *only* this:
  what the fibration forgets (ray orthogonality; correlator values) is
  exactly what distinguishes the experiments.
- What the mechanism does **not** cover: the CHSH exclusion is an order
  obstruction over `ℤ` (witness `14/5` against `[−2,2]`), not a `ℤ₂` class.
  `parity_silent_chsh_live` witnesses the incomparability: the all-even
  square demand is met, while the CHSH witness still excludes the
  convex-local class. Neither mechanism subsumes the other; no theorem here
  identifies them.
- Sufficiency on the square: every even demand is met
  (`sq_even_demand_met`), so on the square the obstruction is exactly the
  odd parity class. General evenness-sufficiency: open (R-1).

**The GR/SR branch interface**: whether the geometric/Schur-type
obstructions instantiate the same fibration could not be examined — that
material is in the inaccessible private tree (R-3). No claim is made.

## 7. What remains unresolved

| # | Residual | Type |
|---|---|---|
| R-1 | General evenness-sufficiency for parity fibrations | open theorem |
| R-2 | Finite→continuum bridge (no convergence theorem claimed or imported) | not attempted, by discipline |
| R-3 | GR/SR-branch correspondence to the fibration | blocked: private corpus |
| R-4 | p204 composition ports (non-signaling identity, decomposition uniqueness) | deferred: duplicate risk |
| R-5 | Two theorems use `Classical.choice` via `nlinarith` (32/34 meet the constructive standard) | hygiene |

## 8. Verification receipts

- `build_receipt.txt` — `lake build` succeeds, all 6 modules, toolchain
  `leanprover/lean4:v4.33.1`, zero mathlib, **zero `sorry`/`admit`**.
- `axiom_audit.txt` — 34 declarations audited by `#print axioms`: 32 within
  `{propext, Quot.sound}`; 2 additionally `Classical.choice` (recorded, R-5).
- `finite_checks_receipt.txt` — 18/18 exact-arithmetic checks pass
  (deterministic CHSH, 65535 vertex mixtures, 14/5 table, Cabello,
  minimality of the square, μ₄ readouts, least phase orders).

All cross-references above are to real declarations in `lean/Paper012Quantum/`.
