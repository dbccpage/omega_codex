# The involution as Codex primitive: findings

omega_codex main @ 74299bf; 19L57G1 @ 217130a. Trial Lean: `InvolutionPrimitiveTrial.lean` (here), Lean 4.33 core, 21 theorems, compiles, no `sorry`, no `Classical.choice` (axioms: propext, Quot.sound at most).

## Verdict

**Derived, not primitive.** The involution is the *symmetry* of the witnessed difference (WIR), not something under it. It is interderivable with WIR only after paying decidable equality, and it loses orientation on the way. Its genuinely new content is the C2-torsor / BZ₂ reading (difference with no chosen side), which the Codex already carries (DER-02, DER-04, ASS-03).

## 0. Where the inventories are (no re-scan needed)

| Index | Covers |
|---|---|
| `research/integration/legacy_2026-11-09/claim_registry.json` (repo; Library copy `integration/claim_registry.json`) | 1,455 claims of 19L57G1 + H3V7N5QF, schema repo→commit→file→theorem→admissions→result→countermodel→open |
| `/mnt/project-files/repo_catalog/{19L57G1,H3V7N5QF,PFP,LGGR,CW}_catalog.json` | every file of each repo, 150-char description + relevant flag |
| `dag/derivations/integration/legacy_2026-11-10/units/*.map.json` (+ waveA/B.json) | LGGR/PFP/CW mapping units |
| `dag/derivation_dag.json` | every integrated node with statement |

"Genesis" = 19L57G1 (`atlas/finite_obstruction_calculus/genesis/`); "Genesis ongoing" = H3V7N5QF (`.../genesis_ongoing/`).

## 1. Prior work

| Where | What it concluded |
|---|---|
| DER-01 `fm/lean/PrimitiveDifference.lean` | On Bool, S2 has a unique counterpart involution (`counterpart_unique`), fixed-point free; no swap-invariant unary separator |
| DER-02 `fm/lean/TorsorAndOperations.lean` | 4 irreflexive relations on Bool; oriented D2 has trivial Aut; S2Bool has Aut = C2 acting as a **torsor** |
| DER-04 `MirrorNonIdentification.lean` | internal swap-equivariant observation cannot tell the slots apart ("not two, not yet one") |
| DER-102 `PointedInitiality.lean` | the *oriented* d2 is initial; symmetric s2 is not; the Bool swap preserves S2 but is not a pointed morphism |
| OWE-04 | one non-identity involution on S2Bool freezes growth at 2; going further needs M1/M2/M3 |
| DER-183 `Computation/BooleFromDifference.lean` | fixed-point-free involution + two-slot hypothesis ≅ (Bool, not) |
| DER-156 `WitnessedDifference/InvolutionCancellation.lean` (from PFP InvolutionLaws.lean) | sign-reversing involution cancels a signed sum (the fermion-sign cancellation certificate) |
| DER-15, DER-155, DER-192 | Z/2 twisted holonomy: pairwise solvable, no global section; gauge iff every closed walk even |
| OWE-20 (from 19L57G1 `research/exchange_coefficients`) | two-occupant exchange matrix sign-rephasable iff each component a path; owed for all graphs |
| 19L57G1 `research/admission_sign_shadow` (registry: REFERENCE, not integrated) | ASS-01 exchange is a free involution; ASS-02 its characters are exactly trivial and sign, **laws don't choose**; ASS-03 sign is CONDITIONAL on imported "operational nontriviality" |
| 19L57G1 `research/sign_tower/FINDINGS.md` | sign = w₁ ∈ H¹(BS(n);Z₂); SIGN-ABSENT on certified observables (does not descend to the quotient) |
| 19L57G1 sealed paper (per EXCHANGE_SIGN_INDEX.md) | refuses inference of an orientation from two-ness |
| Spencer-Brown | no Lean or DAG node; only PFP education lesson `curriculum/000_beginners/concepts/lesson_000_03_the_law_of_crossing.md` |

## 2. What the involution presupposes

The presentation ⟨s | ss = ε⟩ is carrier-free (trial §5: words over one letter, `cross_twice`, two normal forms). But it does **not** say s ≠ id: the one-point model satisfies every law (`trivialModel`, `subsingleton_invol_id`), exactly ASS-02. Nontriviality is an inequation, so it needs:

1. a carrier X closed under s (to apply s to its own output: the "container");
2. two distinct relata (`moved_gives_two`), i.e. WIR;
3. a moved *point*, not just s ≠ id: going from s ≠ id to ∃x, s x ≠ x needs decidable equality plus a listed carrier (`moved_of_ne_id_list`); `ne_id_iff` is all you get for free.

The normal forms {ε, s} are the two relata; the word type is the container. BZ₂ hides the same cost in the universe.

## 3. WIR vs involution

- Involution → WIR: `Moves I x y := y = s x ∧ x ≠ y` is irreflexive, symmetric, witnessed by a moved point (`moves_irrefl`, `moves_symm`, `moves_witnessed`). Cost: a moved point (see 2.3).
- WIR → involution: a ≠ b plus DecidableEq gives the transposition (`wir_gives_invol`). Without DecidableEq the swap can't be defined (metatheoretic; not proved).
- **Obstruction:** the involution's graph is always symmetric. Oriented D2 is irreflexive and witnessed, but only the identity preserves it (`D2_preserver_is_id`, `D2_not_symm`). So the oriented witness (initial, DER-102) does not come from an involution; the involution only sees its symmetrisation S2 = D2/C2.

Net: WIR + decidability ⇒ involution ⇒ unoriented WIR. Each arrow costs something; neither is free.

## 4. Double cover (Jeremy's follow-up)

The involution is the **deck group / fibre** of a double cover, not the cover. S2Bool → Unit is the trivial double cover of a point (= a point of BZ₂, a C2-torsor). A cover becomes non-trivial only over a base with loops, when some loop's holonomy is the swap. The Codex has that piece already: DER-15 (twisted triangle), DER-155 (odd closed walk ⇒ no gauge), and the Genesis line ASS-01..03 → sign_tower (w₁, the orientation double cover's class) → exchange_coefficients/OWE-20 (sign-rephasability = triviality of the Z/2 cover on the configuration graph). That last one is the fermion sign problem in its finite form. So: **precursor, yes; the cover, no.** Spin (SU(2)→SO(3), 4π) is not in the Codex; no file found.

Trial §6: characters χ with χ² = 1 are exactly ±1 and both exist (`char_classification`, `both_characters`): boson vs fermion is a choice the involution cannot make.

## 5. What a slice would owe

- Admission: two-slot carrier with decidable equality (already DER-183 `two_slot_carrier`).
- Admission: operational nontriviality (ASS-03), to pick the sign character.
- Admission: a base with loops (graph or configuration graph) and transports, for any non-trivial cover.
- Owed: integrate ASS-01..03 (currently REFERENCE) as a DER node; discharge OWE-20 for all graphs.
- Not claimable core-only: BZ₂ itself (needs univalence; Lean has proof-irrelevant Prop and no univalence).

## 6. Gemini audit of ⟨s | ss = ∅⟩ (2026-11-11), checked

| Claim | Holds? | Codex anchor |
|---|---|---|
| Associativity free in a unital magma | Holds (every s-tree evaluates to leaf parity, an XOR). Removes associativity, not the binary operation or the trees | — |
| Type vs token debt | Holds; it is the occurrence debt | PreWitnessLadder `Occ`, `relation_is_truncation`; ASS-05 |
| Erasure must be strict | Overclaim. "Literal" erasure has no observer-free criterion; it contradicts the token claim | `no_observer_free_criterion`, `occurrence_not_decodable`, ASS-05 |
| Three degree-2 candidates; idempotence is a latch | Holds within one operation. But Spencer-Brown's calling is juxtaposition and crossing is nesting, two operations. The latch is the receipt the Codex needs for witnessing | OccurrenceLadder `witnessedAt_persists` |
| Unary othering replaces composition | Moves the debt: an endomorphism of {∅, s} is (Bool, not), the carrier is back as state space | PreWitness §4, DER-183 |
| Succession and involution as one oscillation | Overclaim. A period-2 orbit acquires nothing new after step 2 | DER-56 `two_state_autonomous_orbit_exhausted_by_step_two`, OWE-07 |

Verdict unchanged: derived. Choosing the involution over idempotence means choosing no record.
