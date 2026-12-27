# Observer-relative nonidentifiability

AuthorityEffect: None.

PR #1458; source staging base `d54ac5a1afea9b48b35f5f01d1b70d388d4c21af`.
Module: `fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean`.
Namespace: `Aleph.Discovery.ObserverRelativeNonidentifiability`.

## Current scope

- 45 theorem declarations and 45 corresponding `#print axioms` commands.
- One import: `Aleph.«0.0.0.0.3.Obstruction»`; the no-decoder results specialize the canonical `O_blocks_factors` theorem.
- `fm/lean/Aleph.lean` adds one import for this module.
- Exact identifiability is a singleton residual; witness-relative identifiability additionally requires nonempty evidence and witness agreement.
- A completing extension restricts the original admissible class. For natural-number costs, a minimum exists conditional on at least one completing extension; uniqueness is not guaranteed.
- The displayed fixed-pair one-bit receipt reads the answer; no independent measurement procedure is constructed.

## Verification and reproduction

The prior repair reported successful Lean 4.33.0 and 4.35.0 checks in the fetched Obstruction dependency closure, with identical axiom output. The module's own 45 `#print axioms` commands reproduce the axiom audit on any build; the recorded headline is 31 axiom-free theorems, 12 depending only on `propext`, and 2 depending on `propext`, `Classical.choice` and `Quot.sound`; none report `sorryAx`. (The captured `AXIOM_AUDIT.txt` was deleted in the 2026-12-26 Documentation consolidation as a regenerable output whose headline is preserved here.) These are recorded results, not a fresh aggregate build.

From the repository root:

```sh
python3 fm/lean/Documentation/observer-relative-nonidentifiability/check_observer_nonident.py
cd fm/lean
lake build Aleph
```

The Python checker enumerates the 16 finite models, all 65,536 admissible subsets, finite decoders and receipt controls. Its general-type counterparts require Lean verification. The previous repair reported 327,805 checks; the current checker strengthens the criterion comparisons without increasing the number of check calls. The exact-tree aggregate build remains unverified here.

## Boundaries

- Other owner relationships remain statement-level; no joint build with those owners is claimed.
- The particular coupling law supplied in the module is sufficient, not necessary, for identifiability.
- Existence of a permitted completing extension, a uniqueness condition when required, and an equivalence relation for the quotient reading are additional terms, not consequences of the finite example.
- No empirical application, independent sensor, irreducibility, metric interpretation, or product defect is established.

The root README is unchanged from the PR base; the obsolete root crosswalk is removed. The claim mapping (formerly the separate `CROSSWALK.md`, folded in on 2026-12-26) follows.

---

# Crosswalk — C1–C14 claim mapping

## Counterexample search on bridge claims (done before formalizing)

- **C3** (forward change ⇒ reverse change?): **Refuted both directions.**
  Forward change with constant reverse (`M0`), forward change with reverse
  change (`M1`), and reverse change with constant forward all exist in the
  16-model exhaustive space. Forward change settles neither reverse
  alternative. Formalized: `forward_change_settles_neither_reverse`,
  `reverse_change_does_not_entail_forward_change`.
- **C9:** Restriction preserves residual inclusion. Empty original evidence cannot be completed. For Nat costs, existence of a completing extension implies an attained minimum; a concrete pair has two distinct minima. A total relation collapses all nonempty residuals. Existence in a permitted extension family, uniqueness if required, and a justified quotient relation remain OPEN. An already identifiable class is completed by a no-op only if that no-op belongs to the family.
- **C10 one-bit:** Fixed pair with distinct reverse predictions: one
  discriminating bit suffices (formalized). Universal form **refuted**:
  `FiberDescent.one_bit_side_insufficient` (no `Bool` side record repairs
  constant report on `Fin 3`, identity demand) — scope is exactly
  ≥3 distinguishable answers / nontrivial fiber; three-value reading
  formalized as `one_bit_cannot_separate_three`. Constant/misaligned
  receipt also fails (`constant_receipt_fails`; cf. Mirror
  `constant_extra_fails`, ObserverBridge `misaligned_channel_fails`).
- **C7 criterion edges:** Empty residual (empty admissible class) is not
  identifiable despite vacuous agreement — criterion needs nonemptiness
  (`identifiable_iff`, `empty_class_not_identifiable`). Unrealized query:
  reverse map is total, so with a nonempty class every query value is
  realized by some model; the only unrealized case is the empty class
  above. Two residual values that the witness cannot distinguish:
  witness-identifiable but not exactly identifiable
  (`witness_identifiable_not_exact`) — exact singleton vs quotient
  singleton must not be conflated. Singleton residual ⇒ witness-relative
  identifiability for every witness, by irreflexivity.

## Per-claim crosswalk

| Claim | Relationship to owners | Verification status (this slice) | Evidence class |
|---|---|---|---|
| C1 reported display | No owner (empirical) | Not formalized; not verified | REPORTED |
| C2 typed directed presentations, sampled contexts, constancy not certified | Partial: ObserverBridge two maps/one carrier, no contexts. Residue built: `DirectedPresentation`, `sampledForward` | Reported kernel-checked in owner closure: structure + `sampled_presentations_do_not_certify_constancy` | MODEL/DEF + finite countermodel pair |
| C3 forward ≠ does not entail reverse ≠ | Partial: consequence of owned schema, toggle form unowned | Kernel-checked: `forward_change_settles_neither_reverse` + converse | PROVED-FINITE |
| C4 `D_w` irreflexivity, resolution fence | Generic part owned: Obstruction `O_irrefl`, `relWitness_irrefl`. Parameterized procedure residue built: `WitnessProcedure`, `neWitness`, `trivialWitness` | Kernel-checked: `witness_not_distinguishes_self`, `trivialWitness_distinguishes_nothing`, `reported_distinction_witnessed` | MODEL + finite boundary |
| C5 finite non-identifiability | General schema owned 3× (CapabilityAdequacy `same_public_different_capability_no_decoder`; Mirror `mirror_non_identification`; ObserverBridge `kerLE_not_decidable_from_A_alone`); canonical `O`/`Factors` Obstruction. Exact directed instantiation residue built | Reported kernel-checked in owner closure: `transcript_agree`, `reverse_answer_disagree`, `schema_shape_instantiation` (hypotheses in CapabilityAdequacy shape), `no_decoder_from_transcript`, `no_decoder_over_uncoupled_class`. Canonical Obstruction imported and its closure reportedly compiled; other owners not co-imported | PROVED-FINITE (instantiation); canonical schema supplied by Obstruction |
| C6 scope fence | House headers carry analogues | Stated in module header; no theorem | FENCE |
| C7 residual `R(E_A;q)` + criterion | Partial: fiber-constancy content owned (CapabilityAdequacy `Adequate`, FiberDescent `factors_iff_fiberConstant`, Mirror `FiberConstant`); set-valued `R` + criterion residue built | Kernel-checked: `Residual`, `Identifiable`, `identifiable_iff` (nonempty + constant), two-value blocks, empty/singleton edges, `transcript_residual_not_identifiable`, witness-vs-exact boundary. Exhaustive Python: criterion over all 2^16 admissible subsets | DEF + PROVED (general, arbitrary types) |
| C8 `R` not obstruction/irreducible/metric | No owner; fence stands | Stated; irreducibility OPEN (needs permitted-extension family + non-separation proof) | FENCE + OPEN |
| C9 sharp min-cost completion | Partial: ObserverCompletion panel covering, Mirror pair criterion | Restriction, conditional Nat-cost minimum existence, and non-uniqueness countermodel proved; existence in a permitted family and justified quotient/uniqueness terms OPEN | CONDITIONAL + COUNTERMODEL + OPEN |
| C10 fixed-pair one-bit; no universal minimum | Fixed pair owned (Mirror `extra_observation_completion`, `target_bit_extra_suffices`, `constant_extra_fails`); universal refuted by FiberDescent `one_bit_side_insufficient` | Kernel-checked instantiation: `one_bit_receipt_separates_pair`, `constant_receipt_fails`, `one_bit_cannot_separate_three` | PROVED-FINITE + FENCE |
| C11 experimental protocol | No owner (prescription) | Not formalized | PROTOCOL |
| C12 classification / LGGR reading | Ledger restates above; LGGR owners name-only, not fetched | Ledger only; product-defect reading OPEN (needs interpretation+contract+test) | Ledger + OPEN |
| C13 programme placement | None | Provenance only | Placement |
| C14 one-line anchor | As C5 | As C5 (`no_decoder_over_uncoupled_class` + coupling boundary `coupled_transcript_identifiable`: adding coupling flips verdict, so "without coupling law or receipt" is load-bearing) | PROVED-FINITE |

## Boundary checks summary

- Coupling added ⇒ identifiable on same transcript (`coupled_transcript_identifiable`,
  residual `{v}`; `M0_not_coupled`, `M1_coupled`). Python positive detection:
  uncoupled `NOT-IDENTIFIABLE` → coupled `IDENTIFIABLE`.
- Empty admissible class ⇒ residual empty, not identifiable, no completion.
- Singleton admissible class ⇒ identifiable; a permitted no-op would complete.
- Incomplete witness ⇒ witness-identifiable without exact identifiability.
- Three reverse values ⇒ no one-bit receipt; constant receipt ⇒ pair not separated.
- Constant cost / total relation ⇒ C9 notions degenerate as above.

## Fences

- Obstruction is imported; its dependency closure was reportedly compiled in the previous repair. Other owner relationships are statement-level. Exact-tree aggregate build not independently verified here.
- Address `0.2.3.1.7` is a proposal; assignment semantics unverified.
- Controls location (`fm/lean/docs/observer-relative-nonidentifiability/`)
  is a proposal: no Aleph controls convention was recovered in slice 1.
- Nothing about any app's implementation, novelty, or product defect.
