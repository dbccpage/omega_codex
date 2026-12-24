# OWE-10702 · Identify spin before measuring area

Rank 18 recovers spin ½ and spin 3 from two explicitly prepared finite states. The checker takes the site count and an integer amplitude for each subset. It applies the existing Casimir to those amplitudes. Neither the proposed spin nor any area reading is an input. A second preparation on the same two-site carrier produces a singlet, so the site count alone cannot perform the identification. [Lean checker and controls](../../../fm/lean/Math/WitnessedDifference/SpinBeforeArea.lean)

| Finite preparation | Number of subset coordinates | Recovered four-times Casimir | Identified spin |
| --- | ---: | ---: | --- |
| One site, amplitude 1 on the occupied subset | 2 | 3 | ½ |
| Six sites, amplitude 1 on each of the 20 three-element subsets | 64 | 48 | 3 |
| Two sites, amplitudes +1 on both one-element subsets | 4 | 8 | 1 |
| Two sites, amplitudes +1 and −1 on the two one-element subsets | 4 | 0 | 0 |
| Two sites, amplitude 1 on just the first one-element subset | 4 | Rejected | Mixed sectors |
| Zero amplitude at every subset, any finite site count | All coordinates | Rejected | Undetermined |

## How the readout works

1. Enumerate the subset words of exactly the supplied length, using the native weight-layer enumerator. A word belongs to the list exactly when its length equals the site count. The finite model supplies a binary occupation basis, integer amplitudes, and the collective single-site flip operators with the previously specified Gram form. [Subset operator](../../../lean4/WitnessedDifference/SpinSubsetArea.lean) · [Enumeration owner](../../../lean4/WitnessedDifference/H3SeedThirdFourth.lean)
2. Find a coordinate with nonzero amplitude. Divide its transformed amplitude under `Q=4LR+K²+2K` by its original amplitude to obtain a candidate integer `q`. Demand `(Qψ)(w)=qψ(w)` at **every** coordinate including zeros. A complete successful check therefore covers two equations at one site and 64 at six sites. In the mixed two-site control the pivot suggests 4, but the transformed amplitude at the other one-element subset is 4 although its input amplitude is zero. A pivot-only rule would accept this invalid label. [recover_iff and mixed_control](../../../fm/lean/Math/WitnessedDifference/SpinBeforeArea.lean)
3. Search doubled-spin labels `d=0,…,sites` for `d(d+2)=q`. This is the representation's four-times Casimir polynomial for `j=d/2`. Strict increase makes such a label unique. The two-way specification `identify_iff` proves that the checker returns a label exactly when it lies within the bound and the input is a nonzero eigenstate with that eigenvalue. The decoder leaves values outside this bounded ladder undecoded. The zero vector satisfies all coordinate equations for every integer, while its missing nonzero pivot gives a distinct rejection from the measured zero of the singlet. [Spin decoding theorem](../../../fm/lean/Math/WitnessedDifference/SpinBeforeArea.lean) · [Casimir normalization](../../../fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean)

## What the result supplies

The one- and six-site preparations are explicit nonzero exchange-invariant states of the native subset model. The general symmetric-sector theorem explains their readings; the executable check computes them from the full amplitudes and does not require exchange symmetry as an argument. The singlet exercises this distinction. Its opposite amplitudes are antisymmetric under site exchange, and the same operator still recovers its zero-spin label. The preparations are mathematical state specifications. OWE-10702 still needs a way to prepare or identify these states at individual geometric punctures, a source for the area instrument, and calibration transfer between sites. Four copies of the identified one-site state and one identified six-site state can now supply independent spin labels for the proposed area comparison *within this finite model*. No area was observed here. [Measurement comparison and remaining terms](measurement_comparison.md) · [Earlier sector proof](campaign.md)

## Replay

With Lean 4.33.0 and the dependency sources at `34910544298f5798ba48bbb7c90ab14c186c427c`, run `lake env lean fm/lean/Math/WitnessedDifference/SpinBeforeArea.lean`. The ten public theorems passed. The one- and six-site readings and preparation sizes have no axiom dependencies. The mixed and two-site control theorems use `propext`. The six general results use `propext` and `Quot.sound`. [Formal source](../../../fm/lean/Math/WitnessedDifference/SpinBeforeArea.lean)
