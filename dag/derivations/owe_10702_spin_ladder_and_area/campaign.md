# OWE-10702 · Spin coefficients and the area reading

**Part (a) is proved on a declared finite carrier. Part (b) has a checked countermodel to selection by the stated crossing laws and a conditional measurement theorem. OWE-10702 remains open.** The source asks for the coefficients from a declared carrier and for an account of what makes the square root of the Casimir an area. A measurement channel with the required behavior still needs a source.

## Carrier and terms

For fixed `n`, use length-`n` Boolean words as subsets of `n` labelled sites, with `false` denoting membership as in the existing word enumeration. An integer state assigns an amplitude to each subset. Supply exchange of sites, unit-weight addition of one absent site, unit-weight deletion of one present site, and the orthonormal subset-basis dot product. The state `vᵣ` is the indicator of all subsets of size `r`. Counting preimages of a target computes the coefficients. The doubled-label ladder appears only in the final comparison. [Word and binomial owner](../../../lean4/WitnessedDifference/H3SeedThirdFourth.lean) · [Subset proof](../../../lean4/WitnessedDifference/SpinSubsetArea.lean) · [Integer ladder owner](../../../lean4/WitnessedDifference/AreaSpectrumLadder.lean)

## Seven task outcomes

| Task | Result and boundary |
| --- | --- |
| 10702-A · Flips | `raise_orbit` gives Rvᵣ=(r+1)vᵣ₊₁. At the lower target of size r, `lower_orbit` gives Lvᵣ₊₁=(n−r)vᵣ. `endpoint_flips` gives both zeros. At n=2 the two singleton sources each contribute to the top subset. The Rust fixture checks all four columns of both matrices. |
| 10702-B · Norm | `orbit_gram` and `orbit_norm_pos` give squared norm C(n,r)>0 for each actual layer. `flip_adjoint` and `raised_squared_norm` give ‖Rvᵣ‖²=(n−r)(r+1)‖vᵣ‖². Thus the squared normalized coefficient is (j−m)(j+m+1) for j=n/2 and m=r−n/2. Using layer weights (1,1,4) at n=2 preserves exchange and changes the upper squared ratio from 2 to 8. The same raw flips then fail the adjoint test. |
| 10702-C · Integer Casimir | `casimir_symmetric` gives (4LR+K²+2K)f=n(n+2)f for every integer layer-coordinate state, with K acting at weight k=2r−n. `weight_bounds_parity` gives −n≤k≤n and k+n=2r. The latter excludes k=0 at n=1. `doubled_ladder` identifies the existing doubled coefficient with 4(n−r)(r+1). |
| 10702-D · Compression | `exchange_iff_layer_coordinates` characterizes exchange-invariant states by their amplitudes u(r). `raise_embed` and `lower_embed` give output amplitudes k·u(k−1) and (n−k)·u(k+1) at layer k. `compressed_gram` proves the full inner product is Σ C(n,k)u(k)v(k) for arbitrary integer coordinates. A mixed-vector Rust fixture detects replacement of this Gram matrix by identity. |
| 10702-E · Sector | `two_site_sector` checks every two-site coordinate. Q applied to the symmetric vector (0,1,1,0) has eigenvalue 8. Q kills the nonzero antisymmetric vector (0,1,−1,0). The full two-site tensor carrier therefore refutes the unrestricted eigenvalue claim. |
| 10702-F · Rival areas | A record is a miss or one hit with a Boolean orientation. Both models give zero on misses and at zero spin, increase strictly and positively on nonzero hits, respect reversal, and calibrate to one at spin ½. For C=j(j+1), C₀=3/4, their squared readings are C/C₀ and (C/C₀)². `calibrated_pair` checks both for every natural doubled spin and distinguishes them at j=1, giving 8/3 and 64/9. The proof stores exact numerators in ninths. |
| 10702-G · Selector | `AdditiveFlux` asks for an independently supplied natural-valued response f on **all** natural signal levels, additive under signal composition, with each hit's squared-reading numerator equal to f(4C). Calibration forces f(3)=9 and additivity forces f(k)=3k. `additive_flux_selects` then gives equality of readings on hits and misses. `root_has_additive_flux` realizes the term and `linear_lacks_additive_flux` rejects it for the rival. The existence of such a channel and its interpretation as a surface measurement are outstanding. The finite-calibration bound below applies even if every tested reading agrees with the root model. |

**How far could extra calibrations go?** `finite_calibration_boundary` constructs an explicit rival for every cutoff N≥1 in doubled-spin labels. Let k=n(n+2) and K=N(N+2). The new numerator, in the same ninths of a squared reading, is 3k+max(k−K,0)² on either oriented hit and zero on a miss. All baseline terms hold at every spin. Every reading through N agrees with the original 3k, and the rival is strictly larger on either hit at N+1. `finite_panel_cannot_select` applies this to any finite list of calibration labels, including an empty panel or one with repetitions, and returns a fresh distinguishing label. Finite calibration alone cannot establish the full functional law on this declared comparison class. It can still reject a particular candidate at a chosen spin.

The area owner records that “the reading of the Casimir as an area and the factor 8 pi gamma l_P^2 are imported and not claimed.” The incoming OWE-01 edge supplies the Lean core host. DER-12710 establishes scale freedom. None of those records supplies the independently composable flux signal used in 10702-G. Adding areas over several punctures is a different operation from composing flux signals before readout. The physical unit remains under OWE-10704. [DER-12701](../03_finite_obstruction/gravity/der_12701_area_spectrum_ladder.md) · [DER-12710](../03_finite_obstruction/gravity/der_12710_finite_gravity_obstructions.md) · [Measurement proof](../../../lean4/WitnessedDifference/SpinAreaReadings.lean)

## Replay

From the repository root, the two focused checks passed on the campaign based at `b63540dbaca7801b252254c701a081850af6f84a`:

```sh
lake build WitnessedDifference.SpinSubsetArea WitnessedDifference.SpinAreaReadings
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --test test_spin_subset_area
```

Pinned Lean 4.33.0 checked the general statements. The printed axioms for `raise_embed`, `lower_embed` and `two_site_sector` are `propext`. The other printed subset results use `propext` and `Quot.sound`. For the area proofs, `root_has_additive_flux` uses no axioms and the other five printed declarations use `propext` and `Quot.sound`. The five Rust tests passed. They enumerate 45 subset layers through n=8, exercise the matrices, norms and sector controls, test mixed integer amplitudes, compare four calibrated spins, and detect delayed rivals on four calibration panels. [Rust checks](../../../code/rust/src/checks/checks_g02/tests/test_spin_subset_area.rs)
