# ANA-001-SN Claim Ledger

- **Level ID:** `ANA-001`
- **Status:** `ARCHIVE RECEIPT RECORDED / LEAN4 INTEGRATED` ([`lean4/`](lean4/lakefile.lean) integrates the 5 `SnPresentation` modules from former `education/lean4/` and `SnArithmetic.lean`; archived suite modules remain in [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip))
- **AuthorityEffect:** None.

---

## 1. Module & Claim Inventory (`Anomalon/ANA001/`)

Counts below come from `verification/receipt.json` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) (Lean `4.33.0`, `-DwarningAsError=true`, `416` explicit public theorems + `492` Lean-generated support constants = `908` audited; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms):

| Claim Band | Owner Module | Key Theorems / Countermodels | Recorded Axiom Footprint | Notes / Scope Terms |
| --- | --- | --- | --- | --- |
| `ANA001-PRE` | `Prelude.lean` | `IsApart` | None | Constructive apartness relation interface. |
| `ANA001-FR` | `FirstReports.lean` | `first_four_terms_force_second_distinct_report`, `cm_fa_drop_report_only_singleton` | None | Constrains supplied carrier under 4 terms; repaired 1-term singleton omission witness. |
| `ANA001-FRM` | `Framework.lean` | `HasCapacity`, `LawfulLift`, `empty_expr_no_lawful_lift_to_unit`, `ch03_counting_forces_minimal_lift` | None / `propext` | Attained cost-1 lift on canonical `Fin (n+1) -> Fin (n+2)` under `cap(g) = g`; arbitrary-stage transport stays open. |
| `ANA001-CNT` | `Counting.lean` | `Tally`, `repCount_tower`, `tower_mem_iff`, `not_mem_tower`, `{0, 1, 3}` counterexample, `g1_exact_threshold`, 2-glyph unary encoder | None / `propext` / `Quot.sound` | Consecutive preserved construction; `{0, 1, 3}` blocks unrestricted self-counting growth claim. |
| `ANA001-INT` | `Integers.lean` | `BalInt`, `bInt_sufficient`, `neg_one_not_in_tally_image`, 2-glyph & 3-glyph encodings | None / `propext` / `Quot.sound` | Resolves `a + x = b`; `bInt_sufficient` takes explicit inverse data rather than deriving it from `I_inv`. |
| `ANA001-GI` | `GaussianIntegers.lean` | `SnGauss` (`Z[i]`), `imaginary_unit_not_in_integer_image`, `2z != 1`, 2-glyph & 4-glyph encodings | None / `propext` / `Quot.sound` | Chosen root `i^2 + 1 = 0`, norm multiplicativity, integral domain; excludes `1/2`. |
| `ANA001-GR` | `GaussianRationals.lean` | `SnGaussRat` (`Q(i)`), zero-divisor countermodel, `half_not_in_gaussian_integer_image`, `snGaussRat_no_sqrt_two`, `heron_step_residual`, 2-glyph & 5-glyph encodings | `propext` / `Quot.sound` | Resolves nonzero division; algebraic `heron_step_residual` separated from convergence (`x = 1/10` grows residual). |
| `ANA001-TP` | `TowerPolicies.lean` | `CertifiedStage`, `witness_carrying_image_has_decoder`, `SubsetSchedule` bounds & lookahead tie controls | None / `propext` / `Quot.sound` | Retraction vs. total forgetting map separation; `SubsetSchedule` scoped explicitly. |
| `ANA001-CB` | `CarrierBoundary.lean` | Small-carrier & Boolean swap-invariance controls | None | Fixes invariant-classifier naming; equivariant maps remain admissible where target carries matching swap. |
| `ANA001-RB` | `ReportBoundary.lean` | 6 direct quotient/collision/augmentation factorization theorems | None / `Quot.sound` | Replaces legacy wrappers using equality kernel on realized reports. |
| `ANA001-OPT` | `PacketContracts.lean`, `TowerProfiles.lean` | `LicensedLift` packet check, arbitrary arithmetic `TowerProfiles` (`zetaAt`) | None / `propext` | Isolated under `Anomalon.ANA001.Optional`; establishes no analytic zeta or RH claim. |

---

## 2. Renamed / Corrected Claims in This Revision

| Previous Upload Name / Issue | Updated Name / Fix in `ANA-001_Sn_Suite.zip` | Reason |
| --- | --- | --- |
| Empty-carrier omission example for term 1 | `cm_fa_drop_report_only_singleton` | Empty carrier failed both term 1 and term 4; singleton isolates term 1 alone. |
| Empty-stage premise in lift example | `empty_expr_no_lawful_lift_to_unit` | Replaces untenable start premise with total-forgetting obstruction into `Empty`. |
| Three zero-new-glyph impossibility names | `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image` | Actual theorems witness absence from earlier value carriers, not impossibility across all encodings. |
| Unmarked input-carrying decoder | `witness_carrying_image_has_decoder` | Clarifies decoder reads bundled input rather than reconstructing from report alone. |

---

## 3. Open Frontier Obligations (`ANA-001`)

1. **`Q-01` Initial admission transition:** Connect empty expression carrier admission to later refinement without reusing an unchanged total forgetting map.
2. **`Q-02` Obstruction-to-repair transport:** Relate arbitrary obstructed stages to the canonical repaired stage in `ch03_bridge_tower_exact_obstruction`.
3. **`Q-03` Multi-stage evolving system:** Assemble finite stages, inclusions, demand transport, and capacity certificates into one tower excluding stationary blind towers.
4. **`Q-04` Rival grammar/reader lower bounds:** Quantify over competing encoders/readers to establish positive fresh-glyph minima for sign, `i`, and fraction policies.
5. **`Q-05` Constructive inverse extraction:** Align `bInt_sufficient` assumptions with `I_inv` or extract inverse operations constructively.
6. **`Q-06` Realized-report quotient decoding:** Supply explicit representative/output assumptions on actual realized reports without bundling input witnesses.
7. **`Q-07` Separated analytic completion (future level):** Formalize seed, norm/order, and convergence bounds separately from the `Q(i)` algebraic identity.

## 4. Analytic appendix at modulus one

| Result | Terms and status |
| --- | --- |
| Sharp dyadic sum | Exact signed Möbius tail and Mellin zero-detection implication in the appendix; the classical RH consequence $B(x)=O(\sqrt{x}\log^2(2x))$ from $\psi(x)-x$ is not re-derived in the appendix, and a direct prime-side derivation from this tail remains open here. |
| Gaussian-centered sum | Prose derivation of the exact growth exponent $\sup_\rho\Re\rho-1/2$ using the zeta functional equation, partial fractions and zero counting. The checked critical-line theorem (`riemannHypothesis`, `riemannZeta_eq_zero_re`, axioms `propext`, `Classical.choice`, `Quot.sound`) sets the exponent to zero. The endpoint gives $D(u)=O(1)$, bounded unit-window energy for every $N\ge0$, and the two localized estimates. |
| Positivity | A smooth compactly supported test refutes the prime-only inequality in the appendix. On the checked critical-line theorem, the zero side of the completed Weil form becomes a sum of nonnegative squares for admissible tests (classical consequence outside the appendix's conditional section); a direct arithmetic positivity derivation remains a separate question. |

The [signed-sum appendix](docs/signed_sum_audit.md) gives the Gaussian derivations, the corrected Vaughan identity, the counterexamples, and the scope of the finite and quotient-height receipts. The Lean counts in §1 belong to the archived suite (`0 Classical.choice`).
