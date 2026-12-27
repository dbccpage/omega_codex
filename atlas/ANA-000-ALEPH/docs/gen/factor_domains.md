# Where does the answer have to agree?

Lay out red cards A and B and a blue card C. Sort them by color. Cover the letters. Write the answer to “is red?” on each pile. Now put an empty box marked **green** alongside the piles. Could two people follow the card rule exactly and put different answers on that box?

| Decoder domain | What an input contains | Where two correct answers must agree |
| --- | --- | --- |
| A quotient class | A pile formed by equal reports | On every class. Every class comes from a card. |
| The realized report image | A color together with evidence that some card reports it | On every element of that image. There is no green element in this example. |
| Reports seen in a list | A card in the specified list and its reported color | On each color attained by that list. A total decoder can assign green either answer. |
| A report type with a supplied section | Every declared color comes with a card reporting exactly that color | On the whole report type. A section for green would require a card reporting green. |

**Try removing C.** The full carrier can still contain C while the list contains only A and B. On that list even blue becomes unconstrained. An empty list constrains no outputs. For an empty carrier the quotient and realized image are empty. These are different changes to the experiment.

## From the experiment to Lean

Supply a report `p : X → Q`, a question `f : X → Y`, and the output domain of the proposed decoder. Agreement of answers on equal reports is `Descends p f`. Each row below has its own terms.

| Maintained declaration | Terms and consequence |
| --- | --- |
| `quotient_factor_iff` | The observer `kernelObs p` compares two reports for equality. Existence of a factor on its class type is equivalent to `Descends p f`. The previous lesson proves the factor unique on every class. |
| `ReportImage`, `inImage` | An element pairs a report value with a proposition asserting it has a preimage. Each input gives such a report directly. |
| `image_factor_iff`, `image_factor_unique` | The recovered PreMssn proof constructs the factor by choosing a preimage. Class constancy makes its answer correct. The uniqueness proof opens each image witness to establish equality at that report. Only the construction reports `Classical.choice` in its audit. |
| `list_factor_iff` | On a supplied finite list, decidable equality of report values and a fallback answer give a first-match decoder. This reuses the maintained constructive decoder. The types themselves can be infinite. |
| `factor_unique_on_image`, `factor_not_unique_off_image` | Correct total factors agree at reports reached by list members. For the list `[0]` with identity report and question, two decoders agree at 0 and send the unused value 5 to 5 and 6 respectively. |
| `section_factor`, `section_factor_unique` | Supply `s : Q → X` and `∀ q, p (s q) = q`. Agreement gives the explicit answer `f (s q)`. Any total decoder agreeing at every input equals `f ∘ s` everywhere. |

The archived image construction exhibits one proof using choice. The checksum and declaration audit describe that proof. Whether another construction needs a given resource requires its own argument. None of these factor theorems schedules an observation or establishes that a physical record was made.

Native proofs (`../../../../lean4/OmegaCodexEschaton/FactorDomains.lean`, historical path, not in current tree) · Frozen list comparison (`../../../../lean4/OmegaCodexEschaton/FactorDomainsCompat.lean`, historical path, not in current tree) · [Archived image proof](https://github.com/dbccpage/omega_codex/blob/13ddfcd35f68b350af528a77ce3a2f2431b28e2c/atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean#L7-L34) · Native audit (`primitives__omega_codex_eschaton__verification__factor_domains.json`, historical path, not in current tree) · Compatibility audit (`primitives__omega_codex_eschaton__verification__factor_domains_compat.json`, historical path, not in current tree)

Run `python lesson_checks.py` for the finite examples. Run `python verify_obs_descent.py --target factors` and `--target factors-compat` to check the general Lean statements. The command `python verify_archived_profiles.py --factors` checks the maintained proofs at the literal archived signatures.

**Teach-back.** If blue appears somewhere on the carrier but nowhere on today's list, which theorem forces agreement on blue? The carrier-wide image theorem does, when both factors agree on every carrier input. List-local agreement alone leaves blue free.
