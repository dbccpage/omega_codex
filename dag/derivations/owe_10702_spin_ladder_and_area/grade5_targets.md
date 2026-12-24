# OWE-10702 · Grade 5 acceptance tests

The numbers retain the campaign’s original priorities. The [node report](campaign.md) records the scoped findings. [All five owners](../integration/grade5_directed_search/README.md#ranked-acceptance-tests)

## Rank 2

Find an independently authorized surface measurement comparing panels of equal Casimir signal. Work out its readings on three spin-one hits and eight spin-half hits. The squared-reading numerators are 72/72 for the root law and 192/72 for the linear rival. Identify whether the source licenses the comparison at every spin.

[Checked result and remaining terms](../integration/grade5_directed_search/thirteen_targets.md)

## Rank 10

Connect an actual spin-labelled hit or miss to an independently defined geometric readout. Carry one measured half-spin reference through the conversion and identify the remaining freedom in its unit. A label-to-number convention alone leaves the same rivals.

[Checked result and remaining terms](../integration/grade5_directed_search/thirteen_targets.md)

## Rank 18

**Can the finite model identify spin before being told the area?** Use the existing integer Casimir action on a nonzero one-site state and a nonzero six-site symmetric state. [Casimir owner](../../../fm/lean/Math/WitnessedDifference/SpinSubsetArea.lean) · [Panel comparison](measurement_comparison.md)

**Acceptance test.** Build a finite check from the state amplitudes and the operator. It should recover normalized Casimir values 3 and 48 for spin ½ and 3, respectively, without reading an area value or an asserted spin label. Reject the zero vector as an ambiguous input and challenge a label inferred solely from the number of sites with a two-site singlet. State which preparation and sector terms the model supplies.

**Checked outcome.** The finite checker recovers spin ½ and 3 from the amplitudes at one and six sites. On two sites it distinguishes a spin-1 state from a nonzero spin-0 singlet. It rejects zero and an explicit mixed-sector input.

**First outstanding term.** A preparation and independently identified crossing binding the finite spin reading to a geometric event. [Operator, controls and scope](spin_before_area.md)

## Rank 23

**Can an independently identified spin follow one resolved crossing?** Use the elementary signed-cut detector and a spin comparison from rank 18, or use explicit test labels while the spin check is pending. [Crossings and calibration](measurement_comparison.md)

**Acceptance test.** Give the geometry record and spin record a common event identifier. Join them, reverse an edge, and subdivide an edge at a point off the surface under a declared one-crossing condition. Check that the tagged hit and unsigned count survive. Reject a swapped pair of distinct spin labels against independent event records, and a two-crossing return offered as a single miss. Identify the source of the common identifier.

[Checked result and remaining terms](../integration/grade5_directed_search/final_targets.md)

## Rank 28

**How accurate must the spin-three versus four-half comparison be?** Follow ranks 18 and 23 for identified events, then use a common independently transferred gain. Compare one ordinary area with the sum of four individual areas. [Spin-three discriminator and gain controls](measurement_comparison.md)

**Acceptance test.** Write a decision rule with explicit error intervals. For a positive half-spin area a, check the two rivals' predicted differences (0 and 12a). With absolute error at most ε per hit, derive when the two five-reading intervals are disjoint and what happens at equality. Replay a cross-site gain mismatch and record the higher-spin freedom that survives a successful panel.

[Checked result and remaining terms](../integration/grade5_directed_search/final_targets.md)

## Proposed follow-up to the 05-C pilot

A next PFP experiment would transfer the 05-C coverage guard to a held-out OWE-10702 sector claim. Include both an invalid extension from the symmetric sector to the full tensor carrier and a correct symmetric-sector proof. Freeze a separate sector checker and score false acceptances and false rejections under equal budgets. For operad mining, try the typed composition “challenge a candidate → reduce its countermodel → replay the reduced witness.” Check preservation of the outstanding terms, identity and associativity before proposing a registry entry. The separate Fugu workspace contains a Symbol Game runner and operad templates for such a trial. [Fugu workspace at its submitted revision](https://github.com/dbccpage/omega_codex/tree/c3cf5ba3c83852e983f3f6341aa48d7f82a0386a/fugu)
