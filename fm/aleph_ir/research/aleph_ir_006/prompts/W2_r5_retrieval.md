Disagreement target: R5 how to bound `detect.py` pair enumeration.

Recorded responses:

- `responses/R5/meta_muse-ember-1.1_free.md` says replace exhaustive bucket enumeration with indexed retrieval whose coverage fraction is reported and never implied to be 1. It proves, on the stated loop, that a bucket of n declarations examines n(n-1)/2 pairs regardless of `max_pairs_per_bucket`.
- `responses/R5/nvidia_nemotron-3-ultra-550b-a55b_free.md` says do not replace inventory, index, or Ball. It says prune with the existing `dependency_fingerprint` and package identity before `itertools.combinations`, and classifies the claim that fingerprint similarity reduces pairs examined as CONJECTURED.

Muse's repair reports incomplete coverage. Ultra's repair claims a prune whose recall is not established. Say which repair preserves the packet's statement that the emission cap does not bound the combinations loop, and which one would silently drop a pair that a later equivalence check still needs. Do not claim corpus-scale recall.
