# OWE-05 occurrence from the received mark

AuthorityEffect: None.

- **Claim and status.** The finite supplied-record case is checked. The OWE-05 question of what binds a received frame to this occurrence remains open.
- **Terms.** The caller supplies a named occasion and two named, distinct parties’ reciprocal performances on that occasion. Each input row identifies the actor, recipient, act and occasion. Each party’s incoming row is projected from this common input.
- **Task, comparison class and cost.** Recover the reciprocal pair on one occasion. Compare readers of the byte report alone with readers who also receive these rows. Count additional records beyond the byte report. The supplied format takes three records, one occasion and two performances. The byte collision rules out zero additional records on the two histories. The example gives no lower bound of three across other encodings.
- **Receipt.** The [Python checker](../../../0_jeremys_insanity/genesis_original/open_owe05.py) returns the unordered pair and the per-recipient rows. Its [tests](../../../0_jeremys_insanity/genesis_original/test_open_owe05.py) check reversal of input order, distinct parties, missing fields and mismatched occasions. Agreement here means internal consistency of those rows. Independent observations by the parties and the binding of the byte receipt to the occasion require additional terms.
- **Countermodel and boundary.** The live history and the stored replay both report `3c 3e` and have different acts. A deterministic byte decoder returns the same value in both histories. A grammar-relative parse or MSS-N `raw_glyphs` accept supplies no actor or occasion. The four free-orbit verdicts `0,1,1,0` use a separately supplied comparison. The [OWE-05 license](../../../../../dag/derivations/owe_05_occurrence_license/README.md) records the wider question and the existing scoped route.

From `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original`, run `python -B -m unittest -v test_open_owe05`.
