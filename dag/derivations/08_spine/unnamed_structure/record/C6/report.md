# C6

A supplied single orbit can recover the ordered floor once an end is chosen and equality can be decided.
Uniform binary selection supplies both pieces. The Bool comparison supplies them directly.
The ordered floor theorems replay. Claims about every host, quantum selection and performed witnessing remain open.

| Statement | Lean name under `Unnamed.Rebuild` | Axioms | Status |
|---|---|---|---|
| Orienting the Bool presentation at false yields `d2` | `bool_orientation_is_d2` | none | FORCED |
| The recovered Bool presentation is pointed-initial by the C2 proof | `d2_initial_rebuilt` | Quot.sound | FORCED |
| At a chosen end, C1's local bill is equivalent to existence of carrier equality decisions | `oriented_local_iff_decidable_eq` | propext, Quot.sound | PRICED |
| Binary selection gives an oriented model of the local bill | `selection_rebuilds_local` | propext, Quot.sound | PRICED |
| Existence in Prop of a locally characterized orientation for each single orbit is equivalent to unique choice into Bool | `per_object_orientation_iff_unique_choice_bool` | propext, Quot.sound | PRICED |
| The pointed irreflexivity bill forces distinct designated ends | `ne_forced_rebuilt` | none | FORCED |
| Starting from an arbitrary C2 object, the bill allows a reverse pair and, in a separate extension, a third place | `bill_leaves_open_from_pair` | none | FORCED |
| The supply is equivalent to an embedding of a supplied decidable single orbit | `floor_supply_iff_pair_embeds` | none | PRICED |
| The Bool specialization recovers the main supply equivalence | `floor_supply_iff_bool_embeds_rebuilt` | none | FORCED |

## What is owed

- The orientation relation is definable with one chosen end. To have pointed
  initiality on an arbitrary presentation, existence of `DecidableEq p.H` is
  an exact price at that end. Combine `oriented_local_iff_decidable_eq` with
  C1's `local_iff_initial`. OPEN is a decision procedure or a separation
  result for deriving this price from C2's propositional orbit coverage and
  a chosen end alone.
- The existing bill's consequences use pointed relations as targets. The
  universal property of the unpointed candidate compares equivariant maps
  modulo swap. OPEN is a local/universal equivalence for a declared larger
  class of unpointed candidates.
- The comparison class for the proposed admissions is the pinned Lean floor
  and its C2 presentations. The attached prompts give no grammar-wide cost
  for a least bill. C1 supplies a pointed grammar and refutes its all-bills
  atom claim. OPEN is an analogous claim for a common grammar that includes
  the C2 bill.
- The host distinction, arbitrary-host reflection, physical regime selection,
  untruncated univalence and performance of any event remain open in the
  precise senses stated in the preceding reports.

## Proposed order of admissions

1. **Host.** Lean 4.33 core supplies `Type`, `Prop`, equality, functions and
   inductives. The scoped proofs use `propext` and `Quot.sound` where listed.
2. **One supplied orbit.** Supply a carrier and one fixed-point-free involution
   with propositional single-orbit coverage. Freeness and coverage force the
   involution law. The orbit quotient recovers the
   one occurrence; every end is supported. The Bool implementation borrows
   constructor disjointness and its native equality decisions.
3. **Orientation for the ordered comparison.** Supply one end. The other is
   its partner. With equality decisions the result has the local bill and is
   pointed-initial. Uniform extraction from a proposition-valued pair is
   equivalent to `BinarySelection`, which also yields equality decisions
   through unique choice for a label. The uniform problem returns a function.
   Existence in Prop of an orientation for each supplied object costs exactly
   unique choice into Bool.
4. **Interpret the established comparisons.** The chosen Bool presentation
   oriented at false supplies `d2`. A symmetric comparison uses the same
   orbit. The third-place comparison adds an Option constructor solely for
   the countermodel. It adds nothing to the floor bill.

## Existing work

The source pin and all five dependencies are listed in [RECONCILE.md](reconcile.md).
DER-102 supplies the ordered comparison and DER-333 its one-occurrence
comparison and bill. DER-401 supplies the embedded Bool equivalence and its
declared comparison classes. C6 uses the local bill from C1, C2's own
initiality proof and generic fixtures on the same orbit. DER-401's
`ne_iff_bool_embeds` is reused in the forward supply proof.
The C3–C5 routes and their separate inputs are in the [proposal](../proposal.md).

The [prompt review](prompt_review.md) records the follow-up against the five merged PRs.
