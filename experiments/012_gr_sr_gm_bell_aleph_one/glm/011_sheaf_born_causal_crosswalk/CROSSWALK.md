# 006 update crosswalk — External + ANA000000001/002

AuthorityEffect: None. Relationship and verification status are separate columns.
Supplied values are not promoted by checking arithmetic around them.

| Claim | Relationship to 006 | Verification | Evidence |
|---|---|---|---|
| Born rule from sheaf descent (ANA-002) | would bear on 010 Born/Gleason cluster, 000 presheaf | REFUTED as stated | scaling ψ↦2ψ normalization counterexample; H¹ both directions fail (singleton vs crown); Gleason hypotheses absent; Lean `born_scaled_not_normalized` |
| I₃=0 from local finiteness | 010 interference | REFUTED | μ singletons/pairs 0, triple 1 ⇒ I₃=1; Lean `i3_counterexample` |
| Preclusion ⇒ Born exponent 2 | 010 | REFUTED | quartic rule satisfies preclusion+descent; Lean `preclusion_quartic` |
| Descent ⟺ manifold-like (ANA-001) | 000 causal_set.py/CDT fence | REFUTED as stated | singleton-valued F descent vacuous, noise included (doc's own table); prose singleton-site argument conditional on a defined site; Lean proves only pointwise equality under global uniqueness; code verdict INDETERMINATE |
| Sprinkling adjunction / Hauptvermutung | 000 | OPEN, conjectural in source §8 | Lan_K type, unit iso fails Poisson cardinality |
| Curvature-variance discriminator | 000 code | SUPPLIED, single seed n=40 | 12.3 vs 474.7 not recomputed; thresholds unstated |
| MM fractions | 000/010 diagnostics | CONVENTION CORRECTED | Lean `mm_fractions` checks supplied R/n² constants only; Python uses 1,1/2,8/35,1/10 for R/binomial(n,2) |
| Lambda-060 Rust port parity/speed | new code | SUPPLIED, parity refuted by own matrix | 32 tests/0.34s supplied; unlike workloads |
| External Born owners (physlib/cslib/QIGame) | 010 | topic match only, UNVERIFIED equivalence | carriers differ; continuum/Mathlib fence |
| External sheaf/causal-set owners | 000/010 | none found by search | zero sheaf/causal-set hits in External |
| Aleph sheaf candidates | 000/010 | UNVERIFIED bridge | LocalDifference/Gluing/LGGR; statement comparison owed |

## Updates made
- New `011_sheaf_born_causal_crosswalk/` (this dir): Lean finite core
  (8 theorems, core-only, both 4.33.0/4.35.0 exit 0; grind footprint
  [propext, Classical.choice, Quot.sound], singleton theorem axiom-free),
  initial Python causal core (historical controls reported passed, vacuity control fires,
  cycle/non-transitive/reflexive refused), INVENTORY/SCRUTINY/CODE_MAP.
- No existing paper text edited: 006 is 4,804 files; statement-level
  bridges to 000/010 owners are owed before paper edits, per owner-first rule.
  Paper update = this crosswalk + per-paper notes in SCRUTINY.md.
- Code clean-room reimplemented from published estimators; archive code
  not copied (license texts unverified, 429 fence).

## Fences
External recursion partial (complexitylib remainder, cslib, physlib);
main moved mid-walk (bc514db1→d97c6593), counts not single-ref;
006 code/lean contents unfetched after 429 (slice C);
licenses unverified; discriminator/BD convergence/Hauptvermutung OPEN.
Hilbert/ℂ/Born/tensor/Stone/continuum remain priced Terms.

## Review correction — estimator conventions and evidence
The published Myrheim–Meyer ratio of expectations R/n² has reference values 1/2, 1/4, 4/35, 1/20; the comparable-pair fraction 2R/[n(n−1)] has fixed-size Alexandrov reference values twice those. See S. Surya, *The causal set approach to quantum gravity*, Living Rev. Relativ. 22, 5 (2019), eqs. 14, 17–18, https://doi.org/10.1007/s41114-019-0023-1. For the dimensionless unsmeared 2D BD bracket use N−2H₀+4H₁−2H₂, Hₖ counting intervals with k interior events (e.g. Surya, *Directions in Causal Set Quantum Gravity*, eq. 8). The archived estimator coefficients are not adopted. The previous chain histogram {0:6,1:4,2:1} on four events was impossible (11 pairs > 6); corrected Python computes the actual histogram. The revised Python controls and Lean comment changes are not a fresh full-toolchain receipt. Lean arithmetic does not derive MM or BD, and the uniqueness lemma does not prove descent. No calibrated classifier, causal-set reconstruction, or continuum convergence is established. Existing 000/010 owners and licensing remain open checks before integration; this package remains a scoped review/diagnostic.
