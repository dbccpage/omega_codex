import WitnessedDifference.CfNegativeMassFixtures
import WitnessedDifference.EmpiricalRepair

/-!
# Contextual fraction in certificate form, and the contextual L1 defect

Sources (read in full; Mathlib, `Real` and `Classical` in the legacy).
* CW (Cognitive Warfare repository, github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
  at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`:
  - `papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/ContextualFraction.lean`
    (`Packing`, `fraction`, `packing_weak_duality`, `lower_of_dual`, `positive_parts`,
    `packing_from_signed`, `fraction_le_negative_mass`);
  - same paper, `lean4/Bell/FiveData.lean`, `lean4/Bell/FiveComparison.lean`
    (`contextual_fraction`, `negative_mass_lower`, `extension_mass`, `exact_counterexample`)
    and `lean4/Bell/SparseCertificates.lean` (`push`, `push_mix`, `push_negative_le`);
  - same paper, `lean4/Bell/ChainedData.lean`, `lean4/Bell/ChainedComparison.lean`
    (`local_feasible`, `contextual_fraction`, `extension_mass`, `negative_mass_lower`,
    `exact_comparison`), `lean4/Bell/BinaryScenarios.lean` (`bit`, `spin`);
  - same paper, `lean4/Bell/NegativeMassFamilies.lean` (`contextual_fraction_exact`,
    `negative_mass_exact`; read, not carried) and the paper text
    `036_bell_positive_extensions_and_projection_residuals.md` (the bound
    `CF(p) <= (m-1) N(q)` and its proof sketch);
  - `papers/001_contextual_prediction_and_self_certification/lean4/ContextualDuality.lean`
    (`weak_duality`, `zero_gap_certificate_optimal`, `slacks_l1_lower_bound`,
    `exact_slacks_exist`), `lean4/RationalCertificates.lean` (`classical_certificate`,
    `pr_certificate`, `near_certificate`, `boundary_certificate`, `triangle_certificate`
    and their `*_optimal_over_reals`) and `docs/lp_certificates.json`.
This module is a Lean 4.33 core-only reconstruction; definitions and proofs are new.

Already on main and reused by import, not restated: from
`WitnessedDifference.CfNegativeMassFixtures` the sums `sumL` (`sumL_le`, `sumL_eq`,
`sumL_mul`, `sumL_swap`), `negPart`, `packing_weak_duality`, `nmin_weak_duality`,
`packing_optimum_of_certificate`, the 64-cell incidence `inc`, `PackFeasible`,
`SignedExt`, `negMass`, `PackingOptimum`, `NminOptimum`, the tables `pstar`, `q58` and the
reader `fn`; from `WitnessedDifference.EmpiricalRepair` the sums `sum` and the
standard-form `weak_duality` (`Ax = b`, `x >= 0`, `yA <= c`), of which the contextual L1
weak duality here is an instance after slack encoding.

Layer: formal distinction. General certificate inequalities for every finite nonnegative
incidence with constant column sums, and decided optima on declared finite tables. No
statement about quantum realisability of any table, about experiments, or about real-valued
weights. Not an operational specification, not a performed witnessing.

Content.
* General packing (`packing_from_signed`): for cells in a list `cs`, assignments below `n`,
  a nonnegative Int incidence with every column summing to `m`, a nonnegative table `P` and
  signed weights `q` with marginals `P`, there are nonnegative weights `b` under `P` of total
  at least `sum q - (m - 1) * negMass q`. The weights are built by splitting, cell by cell,
  the negative contribution among the positive parts (`greedy_split`), with no division.
  With `sum q` the table scale this is "every signed normalised extension packs into a local
  subdistribution of weight `>= 1 - (m - 1) N`". The contextual fraction is never defined as
  a supremum; `packing_from_signed` is the primal form of `CF <= (m - 1) N`, and its
  dual-side corollary `cf_certificate_le_signed_mass` states that every cover-dual value
  `sum q - y . P` (through `packing_weak_duality`; a lower bound on the contextual fraction
  times the scale when `sum q` is the table scale) is at most `(m - 1)` times the negative
  mass of every signed extension.
* The 8-context, 64-cell scenario of `CfNegativeMassFixtures` (`column_sum_eight`):
  `cf_le_seven_negmass` (for every table of total `8 * 768` with packing optimum `v`, every
  rational signed extension at every scale `k`: `(768 - v) k <= 7 N(q)`), `cf_le_seven_nmin`
  (in terms of both optima), and the instances `pstar_cf_le_seven_nmin` (19/64 <= 7 * 25/256)
  and `q58_cf_le_seven_nmin`, from the general bound and not from the values.
* The complete five-setting table (two parties, 25 contexts, 100 cells, 1024 assignments,
  scale 136900), with sparse certificates read through `spread` (`spread_sum`,
  `spread_negMass_le`): an explicit packing of total 33596 (`five_packing_feasible`), every
  packing at most 33596 k (`five_cover_bound`), every signed extension of negative mass at
  least 24716 k (`five_nmin_lower`), an extension attaining 24716 (`five_extension`); hence
  CF = 698/925 and N_min = 167/925 as optima over rational points. `five_cf_le_seven_nmin`
  states `CF <= 7 N_min` and `CF <= (698/167) N_min` in certificate form, and
  `five_four_fails` that the minimising extension has `4 N < CF` against every packing. The
  general bound gives only the factor `m - 1 = 24` on this table.
* The complete three-setting chained line (9 contexts, 36 cells, 64 assignments) at every
  rational visibility `v = a / d`, table `d + a c_i` at scale `4 d`: for `2/3 <= v <= 1`
  the packing `(d - a)` on the twelve `+4` assignments is feasible (`chain_packing`), every
  packing is at most `12 (d - a) k` (`chain_cover_bound`), every signed extension has negative
  mass at least `(3a - 2d) k` (`chain_nmin_lower`, for every `v`), and an explicit extension at
  scale 12 attains it (`chain_extension`, `chain_extension_negmass`); so CF = 3v - 2 = 4 N_min
  (`chain_exact`), `chain_cf_le_four_nmin`, `chain_cf_le_seven_nmin`. The general bound gives
  `m - 1 = 8` here.
* Contextual L1 defect: `l1_weak_duality` (weights `p >= 0` of total `k S`, dual `|y_i| <= D`
  and offset `z` with `y . A_g + z <= 0` for every assignment: `k (y . e + z S) <= D * cost`),
  obtained from `EmpiricalRepair.weak_duality` on the encoding `marg - u + v = k e`,
  `sum p = k S` with cost `D` on the slacks (`slackA`, `slackX`, ...);
  `l1_optimum_of_certificate`; decided optima on the CHSH incidence (16 cells, 16
  assignments): classical mixture 0 (`chsh_classical_defect`), PR box 2
  (`chsh_pr_defect`, scale 2, value 4), near-Tsirelson `E = 7/10` 4/5 (`chsh_near_defect`,
  scale 40, value 32), boundary table `1/25000000` (`chsh_boundary_defect`, scale `4 * 10^8`,
  value 16), and the anticorrelated triangle (12 cells, 8 assignments) 2
  (`triangle_defect`); `pr_box_not_local`.
  Sibling, cited and not imported: `WitnessedDifference.ChshRepairFloor` carries the general
  isotropic CHSH line (`iso_matched`: exact L1 repair `16 (i - h)` of `2h + i * coeff` at every
  scale, same cell order and sign pattern) and `prBox_not_local`. The PR box (`h = 1`,
  `i = 2`), near-Tsirelson (`h = 5`, `i = 7`) and boundary (`h = 5 * 10^7`, `i = 50000001`)
  tables here are instances of that family; new here are the general `l1_weak_duality`, the
  classical defect 0 and the triangle defect 2.

Optimisation statements.
* Packing (`five_cover_bound`, `chain_cover_bound`, `cf_le_seven_*` through
  `PackingOptimum`): TASK maximise total weight of nonnegative weights on the assignments
  under the table cell by cell; COMPARISON CLASS all rational packings, as Int vectors at every
  scale `k`; COST MEASURE total weight in units of the table scale.
* Negative mass (`five_nmin_lower`, `five_extension`, `chain_nmin_lower`,
  `chain_extension_negmass`): TASK minimise total negative part of signed weights whose
  marginals are the table; COMPARISON CLASS all rational signed extensions at every scale `k`;
  COST MEASURE total negative part in units of the table scale.
* `packing_from_signed` is a lower bound for the packing TASK above, with COMPARISON CLASS
  one constructed Int packing per signed extension and COST MEASURE total weight.
* L1 defect (`chsh_*_defect`, `triangle_defect`): TASK minimise the L1 distance over all
  cells between the table and a mixture of deterministic columns; COMPARISON CLASS all
  rational mixtures, nonnegative Int weights of total `k S` for every `k`; COST MEASURE
  unweighted L1 over every cell, in units of `1 / (k S)`.
All of this covers rational data only; no real-valued version is claimed.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Int scaling of rational data: scales 768 (three-party), 136900 (five-setting), `4 d`
  (chained), 2, 40, `4 * 10^8` (CHSH), 2 (triangle).
* Chosen carriers: cells and assignments indexed by `Nat`, sums `sumL` over `List.range`
  and `EmpiricalRepair.sum`, incidences by bit arithmetic, sparse vectors as index and value
  lists.
* Supplied certificates: the five-setting table, packing, extension and duals, and the CHSH
  primal and dual vectors are literals transcribed from the legacy Lean files and checked
  here; the chained `+4`/`-4` assignment lists and coefficients were generated once and are
  decided against the incidence.
* Kernel-evaluated decisions (`decide +kernel`), no native evaluation; `DecidableEq` on
  `Nat` and `Int`.
* Declared tables only: no claim that any table is quantum realised.

Differences from the legacy.
* The legacy is over `Real` with Mathlib and defines `fraction = 1 - sSup weights`; here the
  contextual fraction is never defined, every statement is a certificate inequality over Int
  vectors at every scale (rational points).
* The legacy packing uses the ratios `r_i / s_i`; here an integer greedy split gives the same
  bound, and the incidence needs only to be a nonnegative integer (multiplicity) incidence
  with constant column sums (0/1 is not needed; `packing_needs_nonneg_incidence` shows
  nonnegativity is). For fractional entries the bound can fail: one cell, two assignments
  with incidence `1/2`, `m = 1/2`, `q = (1, -1)`, table 0 would need weight `1/2` under 0.
* The bound `CF <= 7 N_min` holds by the general theorem only on the 8-context scenario; on
  the five-setting table it is carried by certificates (the legacy states the exact values and
  a coefficient lower bound 698/167), on the chained line by the exact factor 4.
* The chained line is carried for rational `v` only; the CHSH/Mermin line families
  `CF = max(0, 2v - 1)`, `N_min = max(0, v - 1/2)` are not carried.
* The L1 weak duality is an instance of `EmpiricalRepair.weak_duality`, not a second
  duality; the legacy strong duality by separation (`contextuality_strong_duality`) and the
  real optimality statements (`*_optimal_over_reals`) are not carried.
* The five-setting table is not shown to be no-signalling here, only nonnegative and
  normalised (`five_is_table`); the statements do not use no-signalling.

Countermodels and negative fixtures. `packing_needs_nonneg_incidence`,
`packing_needs_column_sums`, `packing_needs_nonneg_table`, `packing_needs_marginals`
(each hypothesis of `packing_from_signed`), `cf_bound_needs_total` (zero table),
`chain_packing_needs_lower` (`v = 1/2`), `chain_packing_needs_upper` (`v = 2`),
`l1_needs_nonneg_weights`, `l1_needs_normalisation`, `l1_needs_dual_bound`,
`l1_needs_dual_columns`; `forged_five_packing_infeasible` (one weight raised by one unit),
`forged_five_dual_fails_range` (one dual entry 1 to 2), `forged_five_cover_fails` (one cover
cell dropped), `forged_pr_offset_fails` (offset `-2` to `-1`), `pr_box_signed_exact` (a signed
extension reproduces the PR box with cost 0).
-/

namespace WitnessedDifference.ContextualFractionCertificates

open WitnessedDifference.CfNegativeMassFixtures

/-! ### Sums over index lists (additions to the helpers of `CfNegativeMassFixtures`) -/

theorem sumL_append (f : Nat → Int) (l1 l2 : List Nat) :
    sumL f (l1 ++ l2) = sumL f l1 + sumL f l2 := by
  induction l1 with
  | nil => exact (Int.zero_add _).symm
  | cons a l ih =>
    show f a + sumL f (l ++ l2) = f a + sumL f l + sumL f l2
    rw [ih, Int.add_assoc]

theorem sumL_range_succ (f : Nat → Int) (n : Nat) :
    sumL f (List.range (n + 1)) = sumL f (List.range n) + f n := by
  rw [List.range_succ, sumL_append]
  show sumL f (List.range n) + (f n + 0) = sumL f (List.range n) + f n
  rw [Int.add_zero]

theorem sumL_add (f g : Nat → Int) (l : List Nat) :
    sumL (fun a => f a + g a) l = sumL f l + sumL g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + g a + sumL (fun a => f a + g a) l = f a + sumL f l + (g a + sumL g l)
    rw [ih]
    omega

theorem sumL_sub (f g : Nat → Int) (l : List Nat) :
    sumL (fun a => f a - g a) l = sumL f l - sumL g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a - g a + sumL (fun a => f a - g a) l = f a + sumL f l - (g a + sumL g l)
    rw [ih]
    omega

theorem sumL_zero (l : List Nat) : sumL (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show 0 + sumL (fun _ => 0) l = 0
    rw [ih]
    rfl

theorem sumL_nonneg (f : Nat → Int) (l : List Nat) (h : ∀ a, a ∈ l → 0 ≤ f a) :
    0 ≤ sumL f l := by
  have := sumL_le (fun _ => 0) f l h
  rw [sumL_zero] at this
  exact this

theorem single_le_sumL (f : Nat → Int) (l : List Nat) (c : Nat) (hc : c ∈ l)
    (h : ∀ a, a ∈ l → 0 ≤ f a) : f c ≤ sumL f l := by
  induction l with
  | nil => exact absurd hc (List.not_mem_nil)
  | cons a l ih =>
    have hl := sumL_nonneg f l (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    show f c ≤ f a + sumL f l
    rcases List.mem_cons.mp hc with e | hm
    · rw [e]; omega
    · have := ih hm (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

theorem sumL_mul_right (f : Nat → Int) (c : Int) (l : List Nat) :
    sumL (fun a => f a * c) l = sumL f l * c := by
  rw [Int.mul_comm, ← sumL_mul]
  apply sumL_eq
  intro a _
  exact Int.mul_comm _ _

/-! ### Positive and negative parts -/

theorem negPart_nonneg (q : Int) : 0 ≤ negPart q := by
  unfold negPart
  split <;> omega

theorem posPart_nonneg (q : Int) : 0 ≤ q + negPart q := by
  unfold negPart
  split <;> omega

theorem negPart_add_le (a b : Int) : negPart (a + b) ≤ negPart a + negPart b := by
  unfold negPart
  split <;> split <;> split <;> omega

/-! ### Splitting a nonnegative amount among the assignments of a cell -/

/-- For every cell, any amount `r c` between `0` and the total `sum_g a g c` splits into
pieces `0 <= e g c <= a g c` whose sum over the assignments is exactly `r c`. -/
theorem greedy_split (cs : List Nat) (a : Nat → Nat → Int) :
    ∀ (n : Nat) (r : Nat → Int),
      (∀ g, g < n → ∀ c, c ∈ cs → 0 ≤ a g c) →
      (∀ c, c ∈ cs → 0 ≤ r c ∧ r c ≤ sumL (fun g => a g c) (List.range n)) →
      ∃ e : Nat → Nat → Int,
        (∀ g, g < n → ∀ c, c ∈ cs → 0 ≤ e g c ∧ e g c ≤ a g c) ∧
        ∀ c, c ∈ cs → sumL (fun g => e g c) (List.range n) = r c := by
  intro n
  induction n with
  | zero =>
    intro r _ hr
    refine ⟨fun _ _ => 0, fun g hg => absurd hg (Nat.not_lt_zero g), ?_⟩
    intro c hc
    have h := hr c hc
    have h0 : sumL (fun g => a g c) (List.range 0) = 0 := rfl
    rw [h0] at h
    show (0 : Int) = r c
    omega
  | succ n ih =>
    intro r ha hr
    let en : Nat → Int := fun c => if a n c ≤ r c then a n c else r c
    have hS : ∀ c, c ∈ cs → 0 ≤ sumL (fun g => a g c) (List.range n) := by
      intro c hc
      apply sumL_nonneg
      intro g hg
      exact ha g (Nat.lt_succ_of_lt (List.mem_range.mp hg)) c hc
    obtain ⟨e', he'1, he'2⟩ := ih (fun c => r c - en c)
      (fun g hg c hc => ha g (Nat.lt_succ_of_lt hg) c hc) (by
        intro c hc
        have h := hr c hc
        rw [sumL_range_succ] at h
        have hs := hS c hc
        have hn := ha n (Nat.lt_succ_self n) c hc
        show 0 ≤ r c - (if a n c ≤ r c then a n c else r c) ∧
          r c - (if a n c ≤ r c then a n c else r c) ≤ sumL (fun g => a g c) (List.range n)
        split <;> exact ⟨by omega, by omega⟩)
    refine ⟨fun g c => if g = n then en c else e' g c, ?_, ?_⟩
    · intro g hg c hc
      show 0 ≤ (if g = n then en c else e' g c) ∧ (if g = n then en c else e' g c) ≤ a g c
      by_cases hgn : g = n
      · rw [if_pos hgn, hgn]
        have h := hr c hc
        have hn := ha n (Nat.lt_succ_self n) c hc
        show 0 ≤ (if a n c ≤ r c then a n c else r c) ∧
          (if a n c ≤ r c then a n c else r c) ≤ a n c
        split <;> exact ⟨by omega, by omega⟩
      · rw [if_neg hgn]
        exact he'1 g (by omega) c hc
    · intro c hc
      rw [sumL_range_succ]
      have h1 : sumL (fun g => if g = n then en c else e' g c) (List.range n)
          = sumL (fun g => e' g c) (List.range n) := by
        apply sumL_eq
        intro g hg
        have : g ≠ n := Nat.ne_of_lt (List.mem_range.mp hg)
        exact if_neg this
      rw [h1, he'2 c hc]
      show r c - en c + (if n = n then en c else e' n c) = r c
      rw [if_pos rfl]
      omega

/-! ### Packing from a signed extension (general incidence, cells in a list) -/

/-- The positive parts of a signed extension, with enough mass removed cell by cell to
cover every cancellation, give nonnegative weights under the table whose total weight is
at least the total signed weight minus `(m - 1)` times the negative mass, when every
assignment lies in exactly `m` cells (counted with the incidence). -/
theorem packing_from_signed (cs : List Nat) (n : Nat) (inc : Nat → Nat → Int)
    (P q : Nat → Int) (m : Int)
    (hinc : ∀ c, c ∈ cs → ∀ g, g < n → 0 ≤ inc c g)
    (hcol : ∀ g, g < n → sumL (fun c => inc c g) cs = m)
    (hext : ∀ c, c ∈ cs → sumL (fun g => q g * inc c g) (List.range n) = P c)
    (hP : ∀ c, c ∈ cs → 0 ≤ P c) :
    ∃ b : Nat → Int, (∀ g, g < n → 0 ≤ b g) ∧
      (∀ c, c ∈ cs → sumL (fun g => b g * inc c g) (List.range n) ≤ P c) ∧
      sumL q (List.range n) - (m - 1) * sumL (fun g => negPart (q g)) (List.range n)
        ≤ sumL b (List.range n) := by
  let u : Nat → Int := fun g => q g + negPart (q g)
  let ν : Nat → Int := fun g => negPart (q g)
  let r : Nat → Int := fun c => sumL (fun g => ν g * inc c g) (List.range n)
  have hdiff : ∀ c, c ∈ cs →
      sumL (fun g => u g * inc c g) (List.range n) - r c = P c := by
    intro c hc
    rw [← hext c hc]
    show _ - sumL (fun g => ν g * inc c g) (List.range n) = _
    rw [← sumL_sub]
    apply sumL_eq
    intro g _
    show (q g + negPart (q g)) * inc c g - negPart (q g) * inc c g = q g * inc c g
    rw [Int.add_mul]
    omega
  obtain ⟨e, he1, he2⟩ := greedy_split cs (fun g c => u g * inc c g) n r
    (fun g hg c hc => Int.mul_nonneg (posPart_nonneg (q g)) (hinc c hc g hg)) (by
      intro c hc
      have h0 : 0 ≤ r c := by
        apply sumL_nonneg
        intro g hg
        exact Int.mul_nonneg (negPart_nonneg (q g)) (hinc c hc g (List.mem_range.mp hg))
      have h1 := hdiff c hc
      have h2 := hP c hc
      exact ⟨h0, by omega⟩)
  let L : Nat → Int := fun g => sumL (fun c => e g c) cs
  have hL : ∀ g, g < n → ∀ c, c ∈ cs → e g c ≤ L g ∧ 0 ≤ L g := by
    intro g hg c hc
    have hnn : ∀ x, x ∈ cs → 0 ≤ e g x := fun x hx => (he1 g hg x hx).1
    exact ⟨single_le_sumL (fun x => e g x) cs c hc hnn, sumL_nonneg (fun x => e g x) cs hnn⟩
  refine ⟨fun g => if L g ≤ u g then u g - L g else 0, ?_, ?_, ?_⟩
  · intro g _
    show 0 ≤ if L g ≤ u g then u g - L g else 0
    split <;> omega
  · intro c hc
    calc sumL (fun g => (if L g ≤ u g then u g - L g else 0) * inc c g) (List.range n)
        ≤ sumL (fun g => u g * inc c g - e g c) (List.range n) := by
          apply sumL_le
          intro g hg
          have hgn := List.mem_range.mp hg
          have ⟨hle, hL0⟩ := hL g hgn c hc
          have ⟨he0, hea⟩ := he1 g hgn c hc
          have hi := hinc c hc g hgn
          show (if L g ≤ u g then u g - L g else 0) * inc c g ≤ u g * inc c g - e g c
          split
          · rw [Int.sub_mul]
            rcases Int.lt_or_le 0 (inc c g) with hpos | hz
            · have hk : L g ≤ L g * inc c g := by
                have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ inc c g by omega) hL0
                rw [Int.mul_one] at this
                exact this
              omega
            · have hz' : inc c g = 0 := by omega
              rw [hz', Int.mul_zero] at hea
              rw [hz', Int.mul_zero, Int.mul_zero]
              omega
          · rw [Int.zero_mul]
            omega
      _ = sumL (fun g => u g * inc c g) (List.range n) - r c := by
          rw [sumL_sub, he2 c hc]
      _ = P c := hdiff c hc
  · have hsumL : sumL L (List.range n) = m * sumL (fun g => negPart (q g)) (List.range n) := by
      calc sumL L (List.range n)
          = sumL (fun c => sumL (fun g => e g c) (List.range n)) cs :=
            sumL_swap (fun c g => e g c) cs (List.range n)
        _ = sumL (fun c => sumL (fun g => ν g * inc c g) (List.range n)) cs := by
            apply sumL_eq
            intro c hc
            exact he2 c hc
        _ = sumL (fun g => sumL (fun c => ν g * inc c g) cs) (List.range n) :=
            (sumL_swap (fun c g => ν g * inc c g) cs (List.range n)).symm
        _ = sumL (fun g => m * negPart (q g)) (List.range n) := by
            apply sumL_eq
            intro g hg
            rw [sumL_mul, hcol g (List.mem_range.mp hg)]
            exact Int.mul_comm _ _
        _ = m * sumL (fun g => negPart (q g)) (List.range n) := sumL_mul _ _ _
    have hu : sumL u (List.range n)
        = sumL q (List.range n) + sumL (fun g => negPart (q g)) (List.range n) :=
      sumL_add q (fun g => negPart (q g)) (List.range n)
    have hlow : sumL (fun g => u g - L g) (List.range n)
        ≤ sumL (fun g => if L g ≤ u g then u g - L g else 0) (List.range n) := by
      apply sumL_le
      intro g _
      show u g - L g ≤ if L g ≤ u g then u g - L g else 0
      split <;> omega
    rw [sumL_sub, hu, hsumL] at hlow
    rw [Int.sub_mul, Int.one_mul]
    omega

/-- Dual-side corollary of `packing_from_signed`, which is the primal form of
`CF <= (m - 1) N` (an explicit packing of weight at least `sum q - (m - 1) N`). For every
nonnegative cover dual `y` (each assignment covered at level 1, so `y . P` bounds every
packing from above) and every signed extension `q` of the table, the cover-dual value
`sum q - y . P` is at most `(m - 1)` times the negative mass of `q`. That value is a lower
bound on the contextual fraction times the scale when `sum q` is the table scale; without
strong duality (not carried) this corollary alone does not give `CF <= (m - 1) N`. Uses
`packing_weak_duality` of `CfNegativeMassFixtures`. -/
theorem cf_certificate_le_signed_mass (cs : List Nat) (n : Nat) (inc : Nat → Nat → Int)
    (P q y : Nat → Int) (m : Int)
    (hinc : ∀ c, c ∈ cs → ∀ g, g < n → 0 ≤ inc c g)
    (hcol : ∀ g, g < n → sumL (fun c => inc c g) cs = m)
    (hext : ∀ c, c ∈ cs → sumL (fun g => q g * inc c g) (List.range n) = P c)
    (hP : ∀ c, c ∈ cs → 0 ≤ P c)
    (hy : ∀ c, c ∈ cs → 0 ≤ y c)
    (hcover : ∀ g, g ∈ List.range n → 1 ≤ sumL (fun c => y c * inc c g) cs) :
    sumL q (List.range n) - sumL (fun c => y c * P c) cs
      ≤ (m - 1) * sumL (fun g => negPart (q g)) (List.range n) := by
  obtain ⟨b, hb0, hbP, hbw⟩ := packing_from_signed cs n inc P q m hinc hcol hext hP
  have hwd := packing_weak_duality cs (List.range n) inc P b y 1 1
    (fun g hg => hb0 g (List.mem_range.mp hg)) hy
    (fun c hc => by rw [Int.one_mul]; exact hbP c hc) hcover
  rw [Int.one_mul, Int.one_mul] at hwd
  omega

/-! ### The three-party scenario of `CfNegativeMassFixtures` (8 contexts, 64 cells) -/

/-- Every one of the 64 assignments lies in exactly 8 of the 64 cells, one per context. -/
theorem column_sum_eight : ∀ g, g < 64 → sumL (fun c => inc c g) (List.range 64) = 8 := by
  decide +kernel

theorem packing_table_nonneg (P : Nat → Int) (k : Int) (b : Nat → Int)
    (h : PackFeasible P k b) : ∀ c, c ∈ List.range 64 → 0 ≤ k * P c := by
  intro c hc
  have h1 := h.2 c hc
  have h2 : 0 ≤ sumL (fun g => b g * inc c g) (List.range 64) := by
    apply sumL_nonneg
    intro g hg
    apply Int.mul_nonneg (h.1 g hg)
    unfold inc
    split <;> decide
  omega

/-- On the 8-context scenario, a signed extension of a table of total mass `8 * 768` at
scale `k` has total signed weight `768 * k`. -/
theorem signed_total (P : Nat → Int) (k : Int) (q : Nat → Int)
    (htot : sumL P (List.range 64) = 6144) (hq : SignedExt P k q) :
    sumL q (List.range 64) = 768 * k := by
  have h1 : sumL (fun c => sumL (fun g => q g * inc c g) (List.range 64)) (List.range 64)
      = 6144 * k := by
    rw [sumL_eq _ (fun c => k * P c) _ hq, sumL_mul, htot]
    exact Int.mul_comm _ _
  rw [← sumL_swap (fun c g => q g * inc c g)] at h1
  have h2 : sumL (fun g => sumL (fun c => q g * inc c g) (List.range 64)) (List.range 64)
      = sumL (fun g => 8 * q g) (List.range 64) := by
    apply sumL_eq
    intro g hg
    rw [sumL_mul, column_sum_eight g (List.mem_range.mp hg)]
    exact Int.mul_comm _ _
  rw [h2, sumL_mul] at h1
  omega

/-- `CF <= 7 N` on the three-party scenario, for every table of total mass `8 * 768` with
packing optimum `v`, and every rational signed extension `q` (every scale `k`). -/
theorem cf_le_seven_negmass (P : Nat → Int) (v : Int)
    (htot : sumL P (List.range 64) = 6144) (hv : PackingOptimum P v) :
    ∀ k q, SignedExt P k q → (768 - v) * k ≤ 7 * negMass q := by
  intro k q hq
  obtain ⟨⟨b0, hb0, hb0v⟩, hub⟩ := hv
  have hN : 0 ≤ negMass q := sumL_nonneg _ _ (fun g _ => negPart_nonneg (q g))
  have hP1 := packing_table_nonneg P 1 b0 hb0
  have hv768 : v ≤ 768 := by
    have hb1 := signed_total P 1 b0 htot
    have hpk := packing_weak_duality (List.range 64) (List.range 64) inc P b0 (fun _ => 1) 1 8
      hb0.1 (fun _ _ => by decide) hb0.2 (fun g hg => by
        rw [sumL_eq _ (fun c => inc c g) _ (fun c _ => Int.one_mul _)]
        rw [column_sum_eight g (List.mem_range.mp hg)]
        exact Int.le_refl 8)
    rw [sumL_eq _ P _ (fun c _ => Int.one_mul _), htot] at hpk
    omega
  rcases Int.lt_or_le k 0 with hk | hk
  · have : (768 - v) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  · have hkP : ∀ c, c ∈ List.range 64 → 0 ≤ k * P c := fun c hc =>
      Int.mul_nonneg hk (by have := hP1 c hc; rw [Int.one_mul] at this; exact this)
    obtain ⟨b, hb, hbP, hbw⟩ := packing_from_signed (List.range 64) 64 inc (fun c => k * P c)
      q 8 (fun c _ g _ => by unfold inc; split <;> decide)
      column_sum_eight hq hkP
    have hfeas : PackFeasible P k b :=
      ⟨fun g hg => hb g (List.mem_range.mp hg), hbP⟩
    have h1 := hub k b hfeas
    have h2 := signed_total P k q htot hq
    have h3 : (768 - v) * k = 768 * k - v * k := by rw [Int.sub_mul]
    show _ ≤ 7 * sumL (fun g => negPart (q g)) (List.range 64)
    omega

/-- `CF <= 7 N_min` on the three-party scenario, in terms of the two optima. -/
theorem cf_le_seven_nmin (P : Nat → Int) (v w : Int)
    (htot : sumL P (List.range 64) = 6144)
    (hv : PackingOptimum P v) (hw : NminOptimum P w) : 768 - v ≤ 7 * w := by
  obtain ⟨⟨q0, hq0, hq0w⟩, _⟩ := hw
  have := cf_le_seven_negmass P v htot hv 1 q0 hq0
  rw [Int.mul_one, hq0w] at this
  exact this

theorem pstar_total : sumL pstar (List.range 64) = 6144 := by decide +kernel

theorem q58_total : sumL q58 (List.range 64) = 6144 := by decide +kernel

/-- For `p*`: `CF = 19/64 <= 7 * 25/256 = 7 N_min`, from the general bound. -/
theorem pstar_cf_le_seven_nmin (v w : Int) (hv : PackingOptimum pstar v)
    (hw : NminOptimum pstar w) : 768 - v ≤ 7 * w :=
  cf_le_seven_nmin pstar v w pstar_total hv hw

/-- For `Q_{5/8}`: `CF = 1/4 <= 7 * 1/8`, from the general bound. -/
theorem q58_cf_le_seven_nmin (v w : Int) (hv : PackingOptimum q58 v)
    (hw : NminOptimum q58 w) : 768 - v ≤ 7 * w :=
  cf_le_seven_nmin q58 v w q58_total hv hw


/-! ### Generic scenario predicates (cells and assignments indexed below `nC`, `nG`) -/

/-- Packing at scale `k` on a scenario with `nC` cells and `nG` assignments. -/
def PackFeasibleOn (nC nG : Nat) (inc : Nat → Nat → Int) (P : Nat → Int) (k : Int)
    (b : Nat → Int) : Prop :=
  (∀ g, g ∈ List.range nG → 0 ≤ b g) ∧
  ∀ c, c ∈ List.range nC → sumL (fun g => b g * inc c g) (List.range nG) ≤ k * P c

/-- Signed extension at scale `k`: the signed weights have the table, times `k`, as
marginals on every cell. -/
def SignedExtOn (nC nG : Nat) (inc : Nat → Nat → Int) (P : Nat → Int) (k : Int)
    (q : Nat → Int) : Prop :=
  ∀ c, c ∈ List.range nC → sumL (fun g => q g * inc c g) (List.range nG) = k * P c

/-- Total negative part of signed weights on `nG` assignments. -/
def negMassOn (nG : Nat) (q : Nat → Int) : Int :=
  sumL (fun g => negPart (q g)) (List.range nG)

theorem negMassOn_nonneg (nG : Nat) (q : Nat → Int) : 0 ≤ negMassOn nG q :=
  sumL_nonneg _ _ (fun g _ => negPart_nonneg (q g))

/-! ### Sparse vectors: a list of indices and a list of values -/

/-- The vector with value `vals[j]` at index `ids[j]` (summed over repeated indices). -/
def spread (ids : List Nat) (vals : List Int) (g : Nat) : Int :=
  sumL (fun j => if ids.getD j 0 = g then vals.getD j 0 else 0) (List.range ids.length)

theorem indicator_sum (h : Nat) (x : Int) (f : Nat → Int) :
    ∀ n, h < n → sumL (fun g => (if h = g then x else 0) * f g) (List.range n) = x * f h := by
  intro n
  induction n with
  | zero => intro hh; exact absurd hh (Nat.not_lt_zero h)
  | succ n ih =>
    intro hh
    rw [sumL_range_succ]
    by_cases hn : h = n
    · have h0 : sumL (fun g => (if h = g then x else 0) * f g) (List.range n) = 0 := by
        rw [sumL_eq _ (fun _ => 0) _ (fun g hg => by
          have : h ≠ g := by have := List.mem_range.mp hg; omega
          rw [if_neg this, Int.zero_mul])]
        exact sumL_zero _
      rw [h0, if_pos hn, hn, Int.zero_add]
    · rw [ih (by omega), if_neg hn, Int.zero_mul, Int.add_zero]

theorem spread_sum (ids : List Nat) (vals : List Int) (f : Nat → Int) (n : Nat)
    (hids : ∀ j, j < ids.length → ids.getD j 0 < n) :
    sumL (fun g => spread ids vals g * f g) (List.range n)
      = sumL (fun j => vals.getD j 0 * f (ids.getD j 0)) (List.range ids.length) := by
  calc sumL (fun g => spread ids vals g * f g) (List.range n)
      = sumL (fun g => sumL (fun j => (if ids.getD j 0 = g then vals.getD j 0 else 0) * f g)
          (List.range ids.length)) (List.range n) := by
        apply sumL_eq
        intro g _
        exact (sumL_mul_right _ _ _).symm
    _ = sumL (fun j => sumL (fun g => (if ids.getD j 0 = g then vals.getD j 0 else 0) * f g)
          (List.range n)) (List.range ids.length) :=
        sumL_swap (fun j g => (if ids.getD j 0 = g then vals.getD j 0 else 0) * f g) _ _
    _ = _ := by
        apply sumL_eq
        intro j hj
        exact indicator_sum _ _ f n (hids j (List.mem_range.mp hj))

theorem spread_total (ids : List Nat) (vals : List Int) (n : Nat)
    (hids : ∀ j, j < ids.length → ids.getD j 0 < n) :
    sumL (spread ids vals) (List.range n) = sumL (fun j => vals.getD j 0) (List.range ids.length) := by
  have h := spread_sum ids vals (fun _ => 1) n hids
  rw [sumL_eq _ (spread ids vals) _ (fun g _ => Int.mul_one _),
    sumL_eq (fun j => vals.getD j 0 * 1) _ _ (fun j _ => Int.mul_one _)] at h
  exact h

theorem spread_nonneg (ids : List Nat) (vals : List Int)
    (h : ∀ j, j < ids.length → 0 ≤ vals.getD j 0) (g : Nat) : 0 ≤ spread ids vals g := by
  apply sumL_nonneg
  intro j hj
  show 0 ≤ if ids.getD j 0 = g then vals.getD j 0 else 0
  split
  · exact h j (List.mem_range.mp hj)
  · exact Int.le_refl 0

theorem negPart_sumL_le (F : Nat → Int) (l : List Nat) :
    negPart (sumL F l) ≤ sumL (fun a => negPart (F a)) l := by
  induction l with
  | nil => show negPart 0 ≤ 0; decide
  | cons a l ih =>
    have := negPart_add_le (F a) (sumL F l)
    show negPart (F a + sumL F l) ≤ negPart (F a) + sumL (fun a => negPart (F a)) l
    omega

theorem spread_negMass_le (ids : List Nat) (vals : List Int) (n : Nat)
    (hids : ∀ j, j < ids.length → ids.getD j 0 < n) :
    negMassOn n (spread ids vals)
      ≤ sumL (fun j => negPart (vals.getD j 0)) (List.range ids.length) := by
  calc negMassOn n (spread ids vals)
      ≤ sumL (fun g => sumL (fun j => (if ids.getD j 0 = g then negPart (vals.getD j 0) else 0) * 1)
          (List.range ids.length)) (List.range n) := by
        apply sumL_le
        intro g _
        refine Int.le_trans (negPart_sumL_le _ _) (Int.le_of_eq ?_)
        apply sumL_eq
        intro j _
        show negPart (if ids.getD j 0 = g then vals.getD j 0 else 0)
          = (if ids.getD j 0 = g then negPart (vals.getD j 0) else 0) * 1
        rw [Int.mul_one]
        split
        · rfl
        · rfl
    _ = sumL (fun j => sumL (fun g => (if ids.getD j 0 = g then negPart (vals.getD j 0) else 0) * 1)
          (List.range n)) (List.range ids.length) :=
        sumL_swap (fun j g => (if ids.getD j 0 = g then negPart (vals.getD j 0) else 0) * 1) _ _
    _ = _ := by
        apply sumL_eq
        intro j hj
        rw [indicator_sum _ _ (fun _ => 1) n (hids j (List.mem_range.mp hj)), Int.mul_one]

/-! ### The complete five-setting table (two parties, 25 contexts, 100 cells) -/

/-- Bit `k` (from the top, 10 bits) of assignment `g`: bits 0-4 are the first party's
responses to settings 0-4, bits 5-9 the second party's. -/
def bit5 (g k : Nat) : Nat := g / 2 ^ (9 - k) % 2

/-- Incidence of cell `20 x + 4 y + 2 a + b` and assignment `g`. -/
def inc5 (c g : Nat) : Int :=
  if bit5 g (c / 20) == c / 2 % 2 && bit5 g (5 + c / 4 % 5) == c % 2 then 1 else 0

def fiveL : List Int :=
  [
  66600, 1850, 1850, 66600, 54760, 13690, 13690, 54760, 34225, 34225,
  34225, 34225, 13690, 54760, 54760, 13690, 1850, 66600, 66600, 1850,
  66785, 1665, 1665, 66785, 67081, 1369, 1369, 67081, 54760, 13690,
  13690, 54760, 34225, 34225, 34225, 34225, 14985, 53465, 53465, 14985,
  54760, 13690, 13690, 54760, 66600, 1850, 1850, 66600, 66785, 1665,
  1665, 66785, 53946, 14504, 14504, 53946, 34810, 33640, 33640, 34810,
  34810, 33640, 33640, 34810, 53946, 14504, 14504, 53946, 66785, 1665,
  1665, 66785, 66600, 1850, 1850, 66600, 54760, 13690, 13690, 54760,
  14985, 53465, 53465, 14985, 34225, 34225, 34225, 34225, 54760, 13690,
  13690, 54760, 67081, 1369, 1369, 67081, 66785, 1665, 1665, 66785
  ]

def fiveQid : List Nat :=
  [
  0, 1, 30, 35, 99, 103, 211, 231, 247, 293,
  495, 511, 512, 536, 585, 621, 729, 784, 792, 856,
  860, 877, 920, 924, 961, 988, 989, 990, 1021, 1022,
  1023
  ]

def fiveQval : List Int :=
  [
  8695, 4891, -6845, 8695, 4995, 7659, 6949, 12476, 296, 104,
  19085, 1450, 12425, 710, 6845, 104, 555, 19136, 201, 192,
  296, 347, 12032, 8406, -17871, 10272, 296, 1265, 814, 1665,
  10760
  ]

def fiveHid : List Nat :=
  [
  0, 1, 33, 35, 99, 103, 231, 239, 495, 511,
  512, 528, 784, 792, 920, 924, 988, 990, 1022, 1023
  ]

def fiveHval : List Int :=
  [
  1850, 1665, 1369, 1850, 1665, 1665, 1850, 1369, 1665, 1850,
  1850, 1665, 1369, 1850, 1665, 1665, 1850, 1369, 1665, 1850
  ]

def fiveYid : List Nat :=
  [
  1, 2, 16, 19, 21, 22, 25, 26, 45, 46,
  49, 50, 69, 70, 73, 74, 93, 94, 97, 98
  ]

def fiveYval : List Int :=
  [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

def fiveZid : List Nat :=
  [
  2, 3, 6, 19, 64, 77, 96, 98
  ]

def fiveZval : List Int :=
  [
  1, 1, -1, -1, 1, -1, -1, -1
  ]

/-- The five-setting table at scale 136900 (`= 370^2`), cell index `20 x + 4 y + 2 a + b`. -/
def five : Nat → Int := fn fiveL

theorem five_is_table : (∀ c, c ∈ List.range 100 → 0 ≤ five c) ∧
    ∀ x, x ∈ List.range 25 → sumL (fun o => five (4 * x + o)) (List.range 4) = 136900 := by
  decide +kernel

theorem fiveH_ids : ∀ j, j < fiveHid.length → fiveHid.getD j 0 < 1024 := by decide
theorem fiveQ_ids : ∀ j, j < fiveQid.length → fiveQid.getD j 0 < 1024 := by decide
theorem fiveY_ids : ∀ j, j < fiveYid.length → fiveYid.getD j 0 < 100 := by decide
theorem fiveZ_ids : ∀ j, j < fiveZid.length → fiveZid.getD j 0 < 100 := by decide

/-- The explicit packing (20 assignments) lies under the table and has total 33596. -/
theorem five_packing_feasible :
    PackFeasibleOn 100 1024 inc5 five 1 (spread fiveHid fiveHval) ∧
    sumL (spread fiveHid fiveHval) (List.range 1024) = 33596 := by
  have key : ∀ c, c ∈ List.range 100 →
      sumL (fun j => fiveHval.getD j 0 * inc5 c (fiveHid.getD j 0)) (List.range 20)
        ≤ 1 * five c := by decide +kernel
  refine ⟨⟨fun g _ => spread_nonneg _ _ (by decide) g, fun c hc => ?_⟩, ?_⟩
  · rw [spread_sum fiveHid fiveHval (fun g => inc5 c g) 1024 fiveH_ids]
    exact key c hc
  · rw [spread_total _ _ _ fiveH_ids]
    decide

/-- Lower bound on the negative mass of every rational signed extension of the
five-setting table: `24716 / 136900 = 167/925`, from an 8-cell dual. -/
theorem five_nmin_lower : ∀ k q, SignedExtOn 100 1024 inc5 five k q →
    24716 * k ≤ negMassOn 1024 q := by
  intro k q hq
  have key : ∀ g, g ∈ List.range 1024 →
      -1 ≤ sumL (fun j => fiveZval.getD j 0 * inc5 (fiveZid.getD j 0) g) (List.range 8) ∧
      sumL (fun j => fiveZval.getD j 0 * inc5 (fiveZid.getD j 0) g) (List.range 8) ≤ 0 := by
    decide +kernel
  have hval : sumL (fun c => spread fiveZid fiveZval c * five c) (List.range 100) = 24716 := by
    rw [spread_sum _ _ five 100 fiveZ_ids]
    decide
  have h := nmin_weak_duality (List.range 100) (List.range 1024) inc5 five q
    (spread fiveZid fiveZval) k 1 hq (fun g hg => by
      rw [spread_sum fiveZid fiveZval (fun c => inc5 c g) 100 fiveZ_ids]
      exact key g hg)
  rw [hval, Int.one_mul] at h
  show _ ≤ sumL (fun g => negPart (q g)) (List.range 1024)
  omega

/-- Every packing of the five-setting table, at every scale `k`, has total at most
`33596 k`, from a 20-cell cover dual. -/
theorem five_cover_bound : ∀ k b, PackFeasibleOn 100 1024 inc5 five k b →
    sumL b (List.range 1024) ≤ 33596 * k := by
  intro k b hb
  have key : ∀ g, g ∈ List.range 1024 →
      1 ≤ sumL (fun j => fiveYval.getD j 0 * inc5 (fiveYid.getD j 0) g) (List.range 20) := by
    decide +kernel
  have hval : sumL (fun c => spread fiveYid fiveYval c * five c) (List.range 100) = 33596 := by
    rw [spread_sum _ _ five 100 fiveY_ids]
    decide
  have h := packing_weak_duality (List.range 100) (List.range 1024) inc5 five b
    (spread fiveYid fiveYval) k 1 hb.1 (fun c _ => spread_nonneg _ _ (by decide) c) hb.2
    (fun g hg => by
      rw [spread_sum fiveYid fiveYval (fun c => inc5 c g) 100 fiveY_ids]
      exact key g hg)
  rw [hval, Int.one_mul] at h
  have := Int.mul_comm k 33596
  omega

/-- The explicit signed extension (31 assignments) has the table as marginals, total
136900 and negative mass exactly 24716, so it attains the minimal negative mass. -/
theorem five_extension :
    SignedExtOn 100 1024 inc5 five 1 (spread fiveQid fiveQval) ∧
    sumL (spread fiveQid fiveQval) (List.range 1024) = 136900 ∧
    negMassOn 1024 (spread fiveQid fiveQval) = 24716 := by
  have key : ∀ c, c ∈ List.range 100 →
      sumL (fun j => fiveQval.getD j 0 * inc5 c (fiveQid.getD j 0)) (List.range 31)
        = 1 * five c := by decide +kernel
  have hext : SignedExtOn 100 1024 inc5 five 1 (spread fiveQid fiveQval) := by
    intro c hc
    rw [spread_sum fiveQid fiveQval (fun g => inc5 c g) 1024 fiveQ_ids]
    exact key c hc
  have hup := spread_negMass_le fiveQid fiveQval 1024 fiveQ_ids
  have hup' : sumL (fun j => negPart (fiveQval.getD j 0)) (List.range fiveQid.length) = 24716 := by
    decide
  have hlow := five_nmin_lower 1 _ hext
  refine ⟨hext, ?_, by omega⟩
  rw [spread_total _ _ _ fiveQ_ids]
  decide

/-- Certificate form of `CF <= 7 N_min` (and of the sharper `CF <= (698/167) N_min`) on the
five-setting table: an explicit packing whose missing weight is at most 7 (resp. 698/167)
times the negative mass of every rational signed extension. The general bound gives only
the factor `m - 1 = 24` here. -/
theorem five_cf_le_seven_nmin : ∃ b, PackFeasibleOn 100 1024 inc5 five 1 b ∧
    ∀ k q, SignedExtOn 100 1024 inc5 five k q →
      (136900 - sumL b (List.range 1024)) * k ≤ 7 * negMassOn 1024 q ∧
      167 * ((136900 - sumL b (List.range 1024)) * k) ≤ 698 * negMassOn 1024 q := by
  refine ⟨_, five_packing_feasible.1, ?_⟩
  intro k q hq
  rw [five_packing_feasible.2]
  have h1 := five_nmin_lower k q hq
  have h2 := negMassOn_nonneg 1024 q
  exact ⟨by omega, by omega⟩

/-- The factor 4 fails on the five-setting table: the minimising extension has
`4 N < CF`, against every packing at every positive scale. -/
theorem five_four_fails : ∀ k b, 0 < k → PackFeasibleOn 100 1024 inc5 five k b →
    4 * negMassOn 1024 (spread fiveQid fiveQval) * k < 136900 * k - sumL b (List.range 1024) := by
  intro k b hk hb
  rw [five_extension.2.2]
  have := five_cover_bound k b hb
  omega

/-! ### The complete three-setting chained line (two parties, 9 contexts, 36 cells) -/

/-- Bit `k` of assignment `g` (6 bits): bits 0-2 the first party, 3-5 the second. -/
def bit3 (g k : Nat) : Nat := g / 2 ^ k % 2

/-- Incidence of cell `12 x + 4 y + 2 a + b` and assignment `g`. -/
def inc3 (c g : Nat) : Int :=
  if bit3 g (c / 12) == c / 2 % 2 && bit3 g (3 + c / 4 % 3) == c % 2 then 1 else 0

def chainCL : List Int :=
  [
  1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, -1,
  1, -1, -1, 1, 1, -1, -1, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 1, -1, -1, 1, 1, -1, -1, 1
  ]

def plusL : List Int :=
  [
  1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1
  ]

def minusL : List Int :=
  [
  0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0
  ]

/-- Correlation coefficient of each cell (`-1`, `0` or `1`). -/
def chainC : Nat → Int := fn chainCL

/-- Assignments with chained score `+4` and `-4`. -/
def plusF : Nat → Int := fn plusL
def minusF : Nat → Int := fn minusL

/-- The chained line at visibility `v = a / d`, scale `4 d`: cell value `d + a * c`. -/
def chainTable (a d : Int) : Nat → Int := fun c => d + a * chainC c

/-- Negative-mass dual at level 8: the chained score minus 4 on the cells of context 0. -/
def chainY (c : Nat) : Int := chainC c - (if c < 4 then 4 else 0)

/-- Cover dual: 1 on the cells with coefficient `-1`. -/
def chainCover (c : Nat) : Int := if chainC c < 0 then 1 else 0

theorem chain_facts :
    (∀ c, c ∈ List.range 36 → chainC c = -1 ∨ chainC c = 0 ∨ chainC c = 1) ∧
    (∀ c, c ∈ List.range 36 → sumL (fun g => plusF g * inc3 c g) (List.range 64) = 3 + 2 * chainC c) ∧
    (∀ c, c ∈ List.range 36 → sumL (fun g => minusF g * inc3 c g) (List.range 64) = 3 - 2 * chainC c) ∧
    sumL plusF (List.range 64) = 12 ∧
    (∀ g, g ∈ List.range 64 → (plusF g = 1 ∧ minusF g = 0) ∨ (plusF g = 0 ∧ minusF g = 1) ∨
      (plusF g = 0 ∧ minusF g = 0)) ∧
    sumL minusF (List.range 64) = 12 := by
  decide +kernel

theorem chain_duals :
    (∀ g, g ∈ List.range 64 → -8 ≤ sumL (fun c => chainY c * inc3 c g) (List.range 36) ∧
      sumL (fun c => chainY c * inc3 c g) (List.range 36) ≤ 0) ∧
    sumL chainY (List.range 36) = -16 ∧
    sumL (fun c => chainY c * chainC c) (List.range 36) = 24 ∧
    (∀ g, g ∈ List.range 64 → 1 ≤ sumL (fun c => chainCover c * inc3 c g) (List.range 36)) ∧
    sumL chainCover (List.range 36) = 12 ∧
    sumL (fun c => chainCover c * chainC c) (List.range 36) = -12 ∧
    (∀ x, x ∈ List.range 9 → sumL (fun o => chainC (4 * x + o)) (List.range 4) = 0) := by
  decide +kernel

theorem kmul2s (k x y a d : Int) : k * (x * a - y * d) = x * (k * a) - y * (k * d) := by
  rw [Int.mul_sub, Int.mul_left_comm k x a, Int.mul_left_comm k y d]

theorem pair_sum (y : Nat → Int) (l : List Nat) (a d : Int) :
    sumL (fun c => y c * chainTable a d c) l
      = d * sumL y l + a * sumL (fun c => y c * chainC c) l := by
  rw [← sumL_mul, ← sumL_mul, ← sumL_add]
  apply sumL_eq
  intro c _
  show y c * (d + a * chainC c) = d * y c + a * (y c * chainC c)
  rw [Int.mul_add, Int.mul_comm (y c) d, Int.mul_left_comm (y c) a]

/-- The chained table is normalised: each of the 9 contexts sums to `4 d`. -/
theorem chain_table_normalised (a d : Int) :
    ∀ x, x ∈ List.range 9 → sumL (fun o => chainTable a d (4 * x + o)) (List.range 4) = 4 * d := by
  intro x hx
  show sumL (fun o => d + a * chainC (4 * x + o)) (List.range 4) = 4 * d
  rw [sumL_add, sumL_mul, chain_duals.2.2.2.2.2.2 x hx]
  show d + (d + (d + (d + 0))) + a * 0 = 4 * d
  omega

/-- Lower bound on the negative mass of every rational signed extension of the chained
line at `v = a / d`: `(3 a - 2 d) k`, that is `N >= (3v - 2)/4`. No range condition on `v`. -/
theorem chain_nmin_lower (a d : Int) : ∀ k q, SignedExtOn 36 64 inc3 (chainTable a d) k q →
    k * (3 * a - 2 * d) ≤ negMassOn 64 q := by
  intro k q hq
  have h := nmin_weak_duality (List.range 36) (List.range 64) inc3 (chainTable a d) q chainY k 8
    hq chain_duals.1
  rw [pair_sum, chain_duals.2.1, chain_duals.2.2.1,
    show d * -16 + a * 24 = 24 * a - 16 * d by omega, kmul2s] at h
  rw [kmul2s]
  show _ ≤ sumL (fun g => negPart (q g)) (List.range 64)
  omega

/-- Every packing of the chained line at every scale `k` has total at most
`12 (d - a) k`. -/
theorem chain_cover_bound (a d : Int) : ∀ k b, PackFeasibleOn 36 64 inc3 (chainTable a d) k b →
    sumL b (List.range 64) ≤ 12 * (d - a) * k := by
  intro k b hb
  have h := packing_weak_duality (List.range 36) (List.range 64) inc3 (chainTable a d) b
    chainCover k 1 hb.1 (fun c _ => by unfold chainCover; split <;> decide) hb.2 chain_duals.2.2.2.1
  rw [pair_sum, chain_duals.2.2.2.2.1, chain_duals.2.2.2.2.2.1, Int.one_mul,
    show d * 12 + a * -12 = 12 * d - 12 * a by omega, kmul2s] at h
  rw [show 12 * (d - a) * k = k * (12 * d - 12 * a) by rw [Int.mul_comm]; congr 1; omega, kmul2s]
  exact h

/-- The packing `(d - a)` times the `+4` assignments is feasible for `2/3 <= v <= 1`. -/
theorem chain_packing (a d : Int) (h1 : 2 * d ≤ 3 * a) (h2 : a ≤ d) :
    PackFeasibleOn 36 64 inc3 (chainTable a d) 1 (fun g => (d - a) * plusF g) ∧
    sumL (fun g => (d - a) * plusF g) (List.range 64) = 12 * (d - a) := by
  have hp : ∀ g, g ∈ List.range 64 → 0 ≤ plusF g := by decide +kernel
  refine ⟨⟨fun g hg => Int.mul_nonneg (by omega) (hp g hg), fun c hc => ?_⟩, ?_⟩
  · rw [sumL_eq _ (fun g => (d - a) * (plusF g * inc3 c g)) _ (fun g _ => Int.mul_assoc _ _ _),
      sumL_mul, chain_facts.2.1 c hc, Int.one_mul]
    show (d - a) * (3 + 2 * chainC c) ≤ d + a * chainC c
    rcases chain_facts.1 c hc with h | h | h <;> rw [h] <;> omega
  · rw [sumL_mul, chain_facts.2.2.2.1]
    exact Int.mul_comm _ _

/-- The signed extension `(2d + 3a) plus + (2d - 3a) minus` at scale 12; for `2/3 <= v <= 1`
its negative mass is `12 (3a - 2d)`, so it attains the lower bound of `chain_nmin_lower`. -/
theorem chain_extension (a d : Int) :
    SignedExtOn 36 64 inc3 (chainTable a d) 12
      (fun g => (2 * d + 3 * a) * plusF g + (2 * d - 3 * a) * minusF g) := by
  intro c hc
  rw [sumL_eq _ (fun g => (2 * d + 3 * a) * (plusF g * inc3 c g) +
      (2 * d - 3 * a) * (minusF g * inc3 c g)) _ (fun g _ => by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]),
    sumL_add, sumL_mul, sumL_mul, chain_facts.2.1 c hc, chain_facts.2.2.1 c hc]
  show (2 * d + 3 * a) * (3 + 2 * chainC c) + (2 * d - 3 * a) * (3 - 2 * chainC c)
    = 12 * (d + a * chainC c)
  rcases chain_facts.1 c hc with h | h | h <;> rw [h] <;> omega

theorem chain_extension_negmass (a d : Int) (h1 : 2 * d ≤ 3 * a) (h2 : a ≤ d) :
    negMassOn 64 (fun g => (2 * d + 3 * a) * plusF g + (2 * d - 3 * a) * minusF g)
      = 12 * (3 * a - 2 * d) := by
  unfold negMassOn
  rw [sumL_eq _ (fun g => (3 * a - 2 * d) * minusF g) _ (fun g hg => by
        show negPart ((2 * d + 3 * a) * plusF g + (2 * d - 3 * a) * minusF g) = _
        rcases chain_facts.2.2.2.2.1 g hg with ⟨hp, hm⟩ | ⟨hp, hm⟩ | ⟨hp, hm⟩ <;>
          rw [hp, hm] <;> unfold negPart <;> split <;> omega),
    sumL_mul, chain_facts.2.2.2.2.2]
  exact Int.mul_comm _ _

/-- Certificate form of `CF <= 4 N_min` on the chained line for every rational
`2/3 <= v = a/d <= 1`: an explicit packing whose missing weight is at most 4 times the
negative mass of every rational signed extension. -/
theorem chain_cf_le_four_nmin (a d : Int) (h1 : 2 * d ≤ 3 * a) (h2 : a ≤ d) :
    ∃ b, PackFeasibleOn 36 64 inc3 (chainTable a d) 1 b ∧
      ∀ k q, SignedExtOn 36 64 inc3 (chainTable a d) k q →
        (4 * d - sumL b (List.range 64)) * k ≤ 4 * negMassOn 64 q := by
  refine ⟨_, (chain_packing a d h1 h2).1, ?_⟩
  intro k q hq
  rw [(chain_packing a d h1 h2).2]
  have h := chain_nmin_lower a d k q hq
  rw [show (4 * d - 12 * (d - a)) * k = k * (12 * a - 8 * d) by
    rw [Int.mul_comm]; congr 1; omega, kmul2s]
  rw [kmul2s] at h
  omega

/-- `CF <= 7 N_min` on the chained line, from the factor 4. -/
theorem chain_cf_le_seven_nmin (a d : Int) (h1 : 2 * d ≤ 3 * a) (h2 : a ≤ d) :
    ∃ b, PackFeasibleOn 36 64 inc3 (chainTable a d) 1 b ∧
      ∀ k q, SignedExtOn 36 64 inc3 (chainTable a d) k q →
        (4 * d - sumL b (List.range 64)) * k ≤ 7 * negMassOn 64 q := by
  obtain ⟨b, hb, hq⟩ := chain_cf_le_four_nmin a d h1 h2
  exact ⟨b, hb, fun k q h => by have := hq k q h; have := negMassOn_nonneg 64 q; omega⟩

/-- The factor 4 is exact on the chained line: both optima are attained and
`CF = 4 (d - ... ) = 4 N_min`, that is `CF = 3v - 2` and `N_min = (3v - 2)/4`. -/
theorem chain_exact (a d : Int) (h1 : 2 * d ≤ 3 * a) (h2 : a ≤ d) :
    (∃ b, PackFeasibleOn 36 64 inc3 (chainTable a d) 1 b ∧
      sumL b (List.range 64) = 12 * (d - a)) ∧
    (∀ k b, PackFeasibleOn 36 64 inc3 (chainTable a d) k b →
      sumL b (List.range 64) ≤ 12 * (d - a) * k) ∧
    (∃ q, SignedExtOn 36 64 inc3 (chainTable a d) 12 q ∧
      negMassOn 64 q = 12 * (3 * a - 2 * d)) ∧
    (∀ k q, SignedExtOn 36 64 inc3 (chainTable a d) k q →
      k * (3 * a - 2 * d) ≤ negMassOn 64 q) :=
  ⟨⟨_, chain_packing a d h1 h2⟩, chain_cover_bound a d,
    ⟨_, chain_extension a d, chain_extension_negmass a d h1 h2⟩, chain_nmin_lower a d⟩


/-! ### Contextual L1 defect: weak duality through `EmpiricalRepair.weak_duality` -/

theorem sum_split (n : Nat) (f : Nat → Int) :
    ∀ m, EmpiricalRepair.sum (n + m) f
      = EmpiricalRepair.sum n f + EmpiricalRepair.sum m (fun t => f (n + t)) := by
  intro m
  induction m with
  | zero => exact (Int.add_zero _).symm
  | succ m ih =>
    show EmpiricalRepair.sum (n + m) f + f (n + m)
      = EmpiricalRepair.sum n f + (EmpiricalRepair.sum m (fun t => f (n + t)) + f (n + m))
    rw [ih, Int.add_assoc]

theorem sum_single (F : Int) (i : Nat) :
    ∀ m, i < m → EmpiricalRepair.sum m (fun t => if t = i then F else 0) = F := by
  intro m
  induction m with
  | zero => intro h; exact absurd h (Nat.not_lt_zero i)
  | succ m ih =>
    intro h
    show EmpiricalRepair.sum m (fun t => if t = i then F else 0) + (if m = i then F else 0) = F
    by_cases hm : m = i
    · rw [if_pos hm]
      have : EmpiricalRepair.sum m (fun t => if t = i then F else 0) = 0 := by
        rw [EmpiricalRepair.sum_congr m _ (fun _ => 0) (fun t ht => if_neg (by omega))]
        exact EmpiricalRepair.sum_zero m
      rw [this, Int.zero_add]
    · rw [if_neg hm, ih (by omega), Int.add_zero]

/-- Absolute value and positive part on `Int`. -/
def absI (x : Int) : Int := if x < 0 then -x else x
def posI (x : Int) : Int := if x < 0 then 0 else x

theorem posI_nonneg (x : Int) : 0 ≤ posI x := by unfold posI; split <;> omega

theorem posI_sub (x : Int) : posI x - posI (-x) = x := by unfold posI; split <;> split <;> omega

theorem posI_add (x : Int) : posI x + posI (-x) = absI x := by
  unfold posI absI; split <;> split <;> (try split) <;> omega

/-- Marginal on cell `i` of the weights `p` on `nG` assignments, incidence `A i g`. -/
def marg (nG : Nat) (A : Nat → Nat → Int) (p : Nat → Int) (i : Nat) : Int :=
  EmpiricalRepair.sum nG (fun g => A i g * p g)

/-- L1 distance, over all `nI` cells, between the marginals of `p` and the table `e`
taken at scale `k` (both sides in units of `1 / (k S)` when `e` has scale `S` and
`sum p = k S`). -/
def l1Cost (nI nG : Nat) (A : Nat → Nat → Int) (e : Nat → Int) (k : Int)
    (p : Nat → Int) : Int :=
  EmpiricalRepair.sum nI (fun i => absI (marg nG A p i - k * e i))

/-- Standard-form encoding: variables are the weights (`j < nG`), then the excess slacks
`u_i`, then the deficit slacks `v_i`; rows are the cells (`marg - u + v = k e`) and one
normalisation row. -/
def slackA (nI nG : Nat) (A : Nat → Nat → Int) (i j : Nat) : Int :=
  if i < nI then
    (if j < nG then A i j
     else if j < nG + nI then (if j = nG + i then -1 else 0)
     else if j = nG + nI + i then 1 else 0)
  else if j < nG then 1 else 0

def slackB (nI : Nat) (e : Nat → Int) (k S : Int) (i : Nat) : Int :=
  if i < nI then k * e i else k * S

def slackC (nG : Nat) (D : Int) (j : Nat) : Int := if j < nG then 0 else D

def slackX (nI nG : Nat) (A : Nat → Nat → Int) (e : Nat → Int) (k : Int) (p : Nat → Int)
    (j : Nat) : Int :=
  if j < nG then p j
  else if j < nG + nI then posI (marg nG A p (j - nG) - k * e (j - nG))
  else posI (-(marg nG A p (j - nG - nI) - k * e (j - nG - nI)))

def slackY (nI : Nat) (y : Nat → Int) (z : Int) (i : Nat) : Int := if i < nI then y i else z

/-- Weak duality for the contextual L1 defect, as an instance of
`EmpiricalRepair.weak_duality` on the slack encoding: for weights `p >= 0` of total
`k S`, a dual `y` bounded by `D` in absolute value and an offset `z` with
`y . A_g + z <= 0` for every assignment, `k (y . e + z S) <= D * cost`. -/
theorem l1_weak_duality (nI nG : Nat) (A : Nat → Nat → Int) (e y p : Nat → Int)
    (S z D k : Int)
    (hp : ∀ g, g < nG → 0 ≤ p g)
    (hsum : EmpiricalRepair.sum nG p = k * S)
    (hy : ∀ i, i < nI → -D ≤ y i ∧ y i ≤ D)
    (hz : ∀ g, g < nG → EmpiricalRepair.sum nI (fun i => y i * A i g) + z ≤ 0) :
    k * (EmpiricalRepair.sum nI (fun i => y i * e i) + z * S) ≤ D * l1Cost nI nG A e k p := by
  have hx : ∀ j, j < nG + nI + nI → 0 ≤ slackX nI nG A e k p j := by
    intro j hj
    unfold slackX
    split
    · exact hp j (by omega)
    · split <;> exact posI_nonneg _
  have hprimal : ∀ i, i < nI + 1 →
      EmpiricalRepair.sum (nG + nI + nI) (fun j => slackA nI nG A i j * slackX nI nG A e k p j)
        = slackB nI e k S i := by
    intro i hi
    rw [sum_split, sum_split]
    by_cases hin : i < nI
    · have h1 : EmpiricalRepair.sum nG (fun j => slackA nI nG A i j * slackX nI nG A e k p j)
          = marg nG A p i := by
        apply EmpiricalRepair.sum_congr
        intro j hj
        unfold slackA slackX
        rw [if_pos hin, if_pos hj, if_pos hj]
      have h2 : EmpiricalRepair.sum nI
          (fun t => slackA nI nG A i (nG + t) * slackX nI nG A e k p (nG + t))
          = -posI (marg nG A p i - k * e i) := by
        rw [EmpiricalRepair.sum_congr nI _
          (fun t => if t = i then -posI (marg nG A p i - k * e i) else 0) (fun t ht => by
            unfold slackA slackX
            simp only [if_pos hin, if_neg (show ¬ (nG + t < nG) by omega),
              if_pos (show nG + t < nG + nI by omega), Nat.add_sub_cancel_left]
            by_cases hti : t = i
            · rw [if_pos (show nG + t = nG + i by omega), if_pos hti, hti, Int.neg_one_mul]
            · rw [if_neg (show ¬ (nG + t = nG + i) by omega), if_neg hti, Int.zero_mul])]
        exact sum_single _ i nI hin
      have h3 : EmpiricalRepair.sum nI
          (fun t => slackA nI nG A i (nG + nI + t) * slackX nI nG A e k p (nG + nI + t))
          = posI (-(marg nG A p i - k * e i)) := by
        rw [EmpiricalRepair.sum_congr nI _
          (fun t => if t = i then posI (-(marg nG A p i - k * e i)) else 0) (fun t ht => by
            unfold slackA slackX
            simp only [if_pos hin, if_neg (show ¬ (nG + nI + t < nG) by omega),
              if_neg (show ¬ (nG + nI + t < nG + nI) by omega),
              show nG + nI + t - nG - nI = t by omega]
            by_cases hti : t = i
            · rw [if_pos (show nG + nI + t = nG + nI + i by omega), if_pos hti, hti, Int.one_mul]
            · rw [if_neg (show ¬ (nG + nI + t = nG + nI + i) by omega), if_neg hti, Int.zero_mul])]
        exact sum_single _ i nI hin
      rw [h1, h2, h3]
      unfold slackB
      rw [if_pos hin]
      have := posI_sub (marg nG A p i - k * e i)
      omega
    · have hi' : i = nI := by omega
      have h1 : EmpiricalRepair.sum nG (fun j => slackA nI nG A i j * slackX nI nG A e k p j)
          = EmpiricalRepair.sum nG p := by
        apply EmpiricalRepair.sum_congr
        intro j hj
        unfold slackA slackX
        rw [if_neg hin, if_pos hj, if_pos hj, Int.one_mul]
      have h2 : ∀ (off : Nat), EmpiricalRepair.sum nI
          (fun t => slackA nI nG A i (nG + off + t) * slackX nI nG A e k p (nG + off + t)) = 0 := by
        intro off
        rw [EmpiricalRepair.sum_congr nI _ (fun _ => 0) (fun t _ => by
          unfold slackA
          rw [if_neg hin, if_neg (show ¬ (nG + off + t < nG) by omega), Int.zero_mul])]
        exact EmpiricalRepair.sum_zero nI
      have h2' := h2 0
      have h3 := h2 nI
      rw [Nat.add_zero] at h2'
      rw [h1, h2', h3, hsum]
      unfold slackB
      rw [if_neg hin]
      omega
  have hdual : ∀ j, j < nG + nI + nI →
      EmpiricalRepair.sum (nI + 1) (fun i => slackY nI y z i * slackA nI nG A i j)
        ≤ slackC nG D j := by
    intro j hj
    show EmpiricalRepair.sum nI (fun i => slackY nI y z i * slackA nI nG A i j)
      + slackY nI y z nI * slackA nI nG A nI j ≤ slackC nG D j
    have hlast : slackY nI y z nI * slackA nI nG A nI j = z * (if j < nG then 1 else 0) := by
      unfold slackY slackA
      rw [if_neg (Nat.lt_irrefl nI), if_neg (Nat.lt_irrefl nI)]
    rw [hlast]
    by_cases hjg : j < nG
    · rw [EmpiricalRepair.sum_congr nI _ (fun i => y i * A i j) (fun i hi => by
        unfold slackY slackA
        rw [if_pos hi, if_pos hi, if_pos hjg])]
      unfold slackC
      rw [if_pos hjg, if_pos hjg, Int.mul_one]
      exact hz j hjg
    · rw [if_neg hjg, Int.mul_zero, Int.add_zero]
      unfold slackC
      rw [if_neg hjg]
      by_cases hju : j < nG + nI
      · rw [EmpiricalRepair.sum_congr nI _ (fun i => if i = j - nG then -y (j - nG) else 0)
          (fun i hi => by
            unfold slackY slackA
            rw [if_pos hi, if_pos hi, if_neg hjg, if_pos hju]
            by_cases hij : i = j - nG
            · rw [if_pos (show j = nG + i by omega), if_pos hij, hij, Int.mul_neg, Int.mul_one]
            · rw [if_neg (show ¬ (j = nG + i) by omega), if_neg hij, Int.mul_zero])]
        rw [sum_single _ _ nI (by omega)]
        have := (hy (j - nG) (by omega)).1
        omega
      · rw [EmpiricalRepair.sum_congr nI _ (fun i => if i = j - nG - nI then y (j - nG - nI) else 0)
          (fun i hi => by
            unfold slackY slackA
            rw [if_pos hi, if_pos hi, if_neg hjg, if_neg hju]
            by_cases hij : i = j - nG - nI
            · rw [if_pos (show j = nG + nI + i by omega), if_pos hij, hij, Int.mul_one]
            · rw [if_neg (show ¬ (j = nG + nI + i) by omega), if_neg hij, Int.mul_zero])]
        rw [sum_single _ _ nI (by omega)]
        exact (hy (j - nG - nI) (by omega)).2
  have hwd := EmpiricalRepair.weak_duality (nI + 1) (nG + nI + nI) (slackA nI nG A)
    (slackB nI e k S) (slackC nG D) (slackX nI nG A e k p) (slackY nI y z) hx hprimal hdual
  have hl : EmpiricalRepair.sum (nI + 1) (fun i => slackY nI y z i * slackB nI e k S i)
      = k * (EmpiricalRepair.sum nI (fun i => y i * e i) + z * S) := by
    show EmpiricalRepair.sum nI (fun i => slackY nI y z i * slackB nI e k S i)
      + slackY nI y z nI * slackB nI e k S nI = _
    rw [EmpiricalRepair.sum_congr nI _ (fun i => y i * e i * k) (fun i hi => by
      unfold slackY slackB
      rw [if_pos hi, if_pos hi, Int.mul_left_comm, Int.mul_comm])]
    unfold slackY slackB
    rw [if_neg (Nat.lt_irrefl nI), if_neg (Nat.lt_irrefl nI), EmpiricalRepair.sum_mul,
      Int.mul_add, Int.mul_comm (EmpiricalRepair.sum nI _) k, Int.mul_left_comm z k S]
  have hr : EmpiricalRepair.sum (nG + nI + nI) (fun j => slackC nG D j * slackX nI nG A e k p j)
      = D * l1Cost nI nG A e k p := by
    rw [sum_split, sum_split]
    have r1 : EmpiricalRepair.sum nG (fun j => slackC nG D j * slackX nI nG A e k p j) = 0 := by
      rw [EmpiricalRepair.sum_congr nG _ (fun _ => 0) (fun j hj => by
        unfold slackC; rw [if_pos hj, Int.zero_mul])]
      exact EmpiricalRepair.sum_zero nG
    have r2 : EmpiricalRepair.sum nI
        (fun t => slackC nG D (nG + t) * slackX nI nG A e k p (nG + t))
        = EmpiricalRepair.sum nI (fun t => posI (marg nG A p t - k * e t)) * D := by
      rw [← EmpiricalRepair.sum_mul]
      apply EmpiricalRepair.sum_congr
      intro t _
      unfold slackC slackX
      simp only [if_neg (show ¬ (nG + t < nG) by omega), if_pos (show nG + t < nG + nI by omega),
        Nat.add_sub_cancel_left]
      exact Int.mul_comm _ _
    have r3 : EmpiricalRepair.sum nI
        (fun t => slackC nG D (nG + nI + t) * slackX nI nG A e k p (nG + nI + t))
        = EmpiricalRepair.sum nI (fun t => posI (-(marg nG A p t - k * e t))) * D := by
      rw [← EmpiricalRepair.sum_mul]
      apply EmpiricalRepair.sum_congr
      intro t _
      unfold slackC slackX
      simp only [if_neg (show ¬ (nG + nI + t < nG) by omega),
        if_neg (show ¬ (nG + nI + t < nG + nI) by omega),
        show nG + nI + t - nG - nI = t by omega]
      exact Int.mul_comm _ _
    rw [r1, r2, r3, Int.zero_add, ← Int.add_mul, ← EmpiricalRepair.sum_add, Int.mul_comm]
    unfold l1Cost
    rw [EmpiricalRepair.sum_congr nI _ _ (fun i _ => posI_add (marg nG A p i - k * e i))]
  rw [hl, hr] at hwd
  exact hwd

/-- `D` is the minimal L1 defect of the table `e` (scale `S`) over all rational mixtures
of the `nG` deterministic columns: attained at scale 1, and a lower bound at every scale. -/
def L1Optimum (nI nG : Nat) (A : Nat → Nat → Int) (e : Nat → Int) (S D : Int) : Prop :=
  (∃ p, (∀ g, g < nG → 0 ≤ p g) ∧ EmpiricalRepair.sum nG p = S ∧
    l1Cost nI nG A e 1 p = D) ∧
  ∀ k p, (∀ g, g < nG → 0 ≤ p g) → EmpiricalRepair.sum nG p = k * S →
    D * k ≤ l1Cost nI nG A e k p

theorem l1_optimum_of_certificate (nI nG : Nat) (A : Nat → Nat → Int) (e p0 y : Nat → Int)
    (S z D : Int)
    (hp0 : ∀ g, g < nG → 0 ≤ p0 g) (hs0 : EmpiricalRepair.sum nG p0 = S)
    (hc0 : l1Cost nI nG A e 1 p0 = D)
    (hy : ∀ i, i < nI → -1 ≤ y i ∧ y i ≤ 1)
    (hz : ∀ g, g < nG → EmpiricalRepair.sum nI (fun i => y i * A i g) + z ≤ 0)
    (hval : EmpiricalRepair.sum nI (fun i => y i * e i) + z * S = D) :
    L1Optimum nI nG A e S D := by
  refine ⟨⟨p0, hp0, hs0, hc0⟩, ?_⟩
  intro k p hp hs
  have h := l1_weak_duality nI nG A e y p S z 1 k hp hs hy hz
  rw [hval, Int.one_mul, Int.mul_comm] at h
  exact h

/-! ### CHSH and triangle L1 fixtures -/

/-- CHSH incidence: cell `8 x + 4 y + 2 a + b`, assignment `8 a0 + 4 a1 + 2 b0 + b1`. -/
def chshInc (i g : Nat) : Int :=
  if (if i / 8 = 0 then g / 8 % 2 else g / 4 % 2) = i / 2 % 2 ∧
     (if i / 4 % 2 = 0 then g / 2 % 2 else g % 2) = i % 2 then 1 else 0

/-- Triangle incidence: three binary variables (bits of `g`), contexts `{0,1}`, `{0,2}`,
`{1,2}`, cell `4 * context + 2 a + b`. -/
def triInc (i g : Nat) : Int :=
  if g / 2 ^ (2 - (if i / 4 = 2 then 1 else 0)) % 2 = i / 2 % 2 ∧
     g / 2 ^ (2 - (if i / 4 = 0 then 1 else 2)) % 2 = i % 2 then 1 else 0

def classicalE : List Int := [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1]
def classicalP : List Int := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def classicalY : List Int := [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

def prE : List Int := [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0]
def prP : List Int := [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]
/-- The CHSH sign pattern, the dual for the PR, near-Tsirelson and boundary tables. -/
def chshY : List Int := [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1]

def nearE : List Int := [17, 3, 3, 17, 17, 3, 3, 17, 17, 3, 3, 17, 3, 17, 17, 3]
def nearP : List Int := [3, 3, 0, 0, 3, 0, 11, 0, 0, 11, 0, 3, 0, 0, 3, 3]

def boundaryE : List Int :=
  [150000001, 49999999, 49999999, 150000001, 150000001, 49999999, 49999999, 150000001,
   150000001, 49999999, 49999999, 150000001, 49999999, 150000001, 150000001, 49999999]
def boundaryP : List Int :=
  [49999999, 49999999, 0, 0, 49999999, 0, 50000003, 0,
   0, 50000003, 0, 49999999, 0, 0, 49999999, 49999999]

def triE : List Int := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0]
def triP : List Int := [0, 1, 0, 0, 0, 0, 1, 0]
def triY : List Int := [-1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1]

/-- Classical CHSH mixture (scale 2): defect 0. -/
theorem chsh_classical_defect : L1Optimum 16 16 chshInc (fn classicalE) 2 0 := by
  refine l1_optimum_of_certificate 16 16 chshInc (fn classicalE) (fn classicalP) (fn classicalY)
    2 4 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- PR box (scale 2): defect 4, that is 2 in probability units. -/
theorem chsh_pr_defect : L1Optimum 16 16 chshInc (fn prE) 2 4 := by
  refine l1_optimum_of_certificate 16 16 chshInc (fn prE) (fn prP) (fn chshY)
    2 (-2) 4 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- Near-Tsirelson table `E = 7/10` (scale 40): defect 32, that is 4/5. -/
theorem chsh_near_defect : L1Optimum 16 16 chshInc (fn nearE) 40 32 := by
  refine l1_optimum_of_certificate 16 16 chshInc (fn nearE) (fn nearP) (fn chshY)
    40 (-2) 32 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- Boundary table (scale `4 * 10^8`): defect 16, that is `1/25000000`. -/
theorem chsh_boundary_defect : L1Optimum 16 16 chshInc (fn boundaryE) 400000000 16 := by
  refine l1_optimum_of_certificate 16 16 chshInc (fn boundaryE) (fn boundaryP) (fn chshY)
    400000000 (-2) 16 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- Anticorrelated triangle (scale 2, 8 assignments, 12 cells): defect 4, that is 2. -/
theorem triangle_defect : L1Optimum 12 8 triInc (fn triE) 2 4 := by
  refine l1_optimum_of_certificate 12 8 triInc (fn triE) (fn triP) (fn triY)
    2 (-1) 4 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- No rational mixture of deterministic CHSH tables reproduces the PR box. -/
theorem pr_box_not_local : ∀ k p, 0 < k → (∀ g, g < 16 → 0 ≤ p g) →
    EmpiricalRepair.sum 16 p = k * 2 → 0 < l1Cost 16 16 chshInc (fn prE) k p := by
  intro k p hk hp hs
  have := chsh_pr_defect.2 k p hp hs
  omega


/-! ### Countermodels: the hypotheses of the general statements are needed -/

theorem sumL_range_one (f : Nat → Int) : sumL f (List.range 1) = f 0 := by
  show f 0 + 0 = f 0
  exact Int.add_zero _

theorem sumL_range_two (f : Nat → Int) : sumL f (List.range 2) = f 0 + f 1 := by
  show f 0 + (f 1 + 0) = f 0 + f 1
  rw [Int.add_zero]

/-- Incidence with a negative entry: cell 0 has `-1` on both assignments, cell 1 has `1`. -/
def cmInc (c _g : Nat) : Int := if c = 0 then -1 else 1

/-- Signed weights `(1, -1)` and `(2, -1)` on two assignments. -/
def cmQ (g : Nat) : Int := if g = 0 then 1 else -1
def cmQ2 (g : Nat) : Int := if g = 0 then 2 else -1

/-- Without nonnegative incidence the packing bound fails: constant column sums `0`, the
signed weights `(1, -1)` have marginals `0`, yet no packing reaches weight `1`. -/
theorem packing_needs_nonneg_incidence :
    (∀ g, g < 2 → sumL (fun c => cmInc c g) (List.range 2) = 0) ∧
    (∀ c, c ∈ List.range 2 →
      sumL (fun g => cmQ g * cmInc c g) (List.range 2) = 0) ∧
    ¬ ∃ b : Nat → Int, (∀ g, g < 2 → 0 ≤ b g) ∧
      (∀ c, c ∈ List.range 2 → sumL (fun g => b g * cmInc c g) (List.range 2) ≤ 0) ∧
      sumL cmQ (List.range 2) - (0 - 1) * sumL (fun g => negPart (cmQ g)) (List.range 2)
        ≤ sumL b (List.range 2) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨b, _, hc, hw⟩
  have h1 := hc 1 (by decide)
  rw [sumL_range_two] at h1 hw
  rw [sumL_range_two, sumL_range_two] at hw
  have e1 : cmInc 1 0 = 1 := rfl
  have e2 : cmInc 1 1 = 1 := rfl
  have e3 : negPart 1 = 0 := by decide
  have e4 : negPart (-1) = 1 := by decide
  have e5 : cmQ 0 = 1 := rfl
  have e6 : cmQ 1 = -1 := rfl
  rw [e1, e2, Int.mul_one, Int.mul_one] at h1
  rw [e5, e6, e3, e4] at hw
  omega

/-- Without constant column sums `m` (here the true column sum is 1 and `m = 0`) the
bound fails. -/
theorem packing_needs_column_sums :
    (∀ g, g < 2 → sumL (fun c => (fun _ _ => (1 : Int)) c g) (List.range 1) ≠ 0) ∧
    (∀ c, c ∈ List.range 1 →
      sumL (fun g => cmQ2 g * (fun _ _ => (1 : Int)) c g) (List.range 2) = 1) ∧
    ¬ ∃ b : Nat → Int, (∀ g, g < 2 → 0 ≤ b g) ∧
      (∀ c, c ∈ List.range 1 →
        sumL (fun g => b g * (fun _ _ => (1 : Int)) c g) (List.range 2) ≤ 1) ∧
      sumL cmQ2 (List.range 2) - (0 - 1) * sumL (fun g => negPart (cmQ2 g)) (List.range 2)
        ≤ sumL b (List.range 2) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨b, _, hc, hw⟩
  have h1 := hc 0 (by decide)
  rw [sumL_range_two, Int.mul_one, Int.mul_one] at h1
  rw [sumL_range_two, sumL_range_two, sumL_range_two] at hw
  have e3 : negPart 2 = 0 := by decide
  have e4 : negPart (-1) = 1 := by decide
  have e5 : cmQ2 0 = 2 := rfl
  have e6 : cmQ2 1 = -1 := rfl
  rw [e5, e6, e3, e4] at hw
  omega

/-- Without a nonnegative table no packing exists. -/
theorem packing_needs_nonneg_table :
    sumL (fun _ => (-1 : Int) * 1) (List.range 1) = -1 ∧
    ¬ ∃ b : Nat → Int, (∀ g, g < 1 → 0 ≤ b g) ∧
      (∀ c, c ∈ List.range 1 → sumL (fun g => b g * 1) (List.range 1) ≤ -1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨b, hb, hc⟩
  have h1 := hc 0 (by decide)
  rw [sumL_range_one, Int.mul_one] at h1
  have := hb 0 (by decide)
  omega

/-- Without the marginal condition the bound fails: weights `q = 1` on a zero table. -/
theorem packing_needs_marginals :
    sumL (fun _ => (1 : Int) * 1) (List.range 1) ≠ 0 ∧
    ¬ ∃ b : Nat → Int, (∀ g, g < 1 → 0 ≤ b g) ∧
      (∀ c, c ∈ List.range 1 → sumL (fun g => b g * 1) (List.range 1) ≤ 0) ∧
      sumL (fun _ => 1) (List.range 1) - (1 - 1) * sumL (fun _ => negPart 1) (List.range 1)
        ≤ sumL b (List.range 1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨b, _, hc, hw⟩
  have h1 := hc 0 (by decide)
  rw [sumL_range_one, Int.mul_one] at h1
  rw [sumL_range_one, sumL_range_one, sumL_range_one] at hw
  omega

/-- The total-mass hypothesis of `cf_le_seven_negmass` is needed: the zero table has
packing optimum 0 and the zero extension, and `768 * 1 <= 7 * 0` fails. -/
theorem cf_bound_needs_total :
    PackingOptimum (fun _ => 0) 0 ∧ SignedExt (fun _ => 0) 1 (fun _ => 0) ∧
    ¬ ((768 - 0) * 1 ≤ 7 * negMass (fun _ => 0)) := by
  refine ⟨packing_optimum_of_certificate (fun _ => 0) (fun _ => 0) (fun _ => 1) 0
    ⟨fun _ _ => Int.le_refl 0, fun c _ => by
      rw [sumL_eq _ (fun _ => 0) _ (fun g _ => Int.zero_mul _), sumL_zero]
      show (0 : Int) ≤ 1 * 0
      decide⟩
    (by decide +kernel) (fun _ _ => by decide) ?_ (by decide +kernel), ?_, by decide +kernel⟩
  · intro g hg
    rw [sumL_eq _ (fun c => inc c g) _ (fun c _ => Int.one_mul _),
      column_sum_eight g (List.mem_range.mp hg)]
    decide
  · intro c _
    rw [sumL_eq _ (fun _ => 0) _ (fun g _ => Int.zero_mul _), sumL_zero]
    show (0 : Int) = 1 * 0
    decide

/-- The range `v >= 2/3` is needed for the chained packing: at `v = 1/2` it is infeasible. -/
theorem chain_packing_needs_lower :
    ¬ PackFeasibleOn 36 64 inc3 (chainTable 1 2) 1 (fun g => (2 - 1) * plusF g) := by
  unfold PackFeasibleOn
  decide +kernel

/-- The range `v <= 1` is needed for the chained packing: at `v = 2` its weights are
negative. -/
theorem chain_packing_needs_upper :
    ¬ PackFeasibleOn 36 64 inc3 (chainTable 2 1) 1 (fun g => (1 - 2) * plusF g) := by
  unfold PackFeasibleOn
  decide +kernel

/-- Nonnegative weights are needed in `l1_weak_duality`: signed weights `(2, -1)`
reproduce the table `2` exactly while the dual gives the value 1. -/
theorem l1_needs_nonneg_weights :
    ¬ (∀ g, g < 2 → 0 ≤ (fun g => if g = 0 then (2 : Int) else -1) g) ∧
    EmpiricalRepair.sum 2 (fun g => if g = 0 then (2 : Int) else -1) = 1 * 1 ∧
    (∀ i, i < 1 → -1 ≤ (1 : Int) ∧ (1 : Int) ≤ 1) ∧
    (∀ g, g < 2 → EmpiricalRepair.sum 1 (fun _ => (1 : Int) * (if g = 0 then 1 else 0)) + -1 ≤ 0) ∧
    ¬ (1 * (EmpiricalRepair.sum 1 (fun _ => (1 : Int) * 2) + -1 * 1)
        ≤ 1 * l1Cost 1 2 (fun _ g => if g = 0 then 1 else 0) (fun _ => 2) 1
          (fun g => if g = 0 then 2 else -1)) := by
  decide

/-- The normalisation `sum p = k S` is needed: the zero weights violate it and the bound. -/
theorem l1_needs_normalisation :
    EmpiricalRepair.sum 1 (fun _ => (0 : Int)) ≠ 1 * 1 ∧
    (∀ g, g < 1 → EmpiricalRepair.sum 1 (fun _ => (-1 : Int) * 1) + 1 ≤ 0) ∧
    ¬ (1 * (EmpiricalRepair.sum 1 (fun _ => (-1 : Int) * 0) + 1 * 1)
        ≤ 1 * l1Cost 1 1 (fun _ _ => 1) (fun _ => 0) 1 (fun _ => 0)) := by
  decide

/-- The bound `|y| <= D` is needed: with `D = 0` and `y = 1` the bound fails. -/
theorem l1_needs_dual_bound :
    ¬ (-0 ≤ (1 : Int) ∧ (1 : Int) ≤ 0) ∧
    EmpiricalRepair.sum 1 (fun _ => (1 : Int)) = 1 * 1 ∧
    (∀ g, g < 1 → EmpiricalRepair.sum 1 (fun _ => (1 : Int) * 1) + -1 ≤ 0) ∧
    ¬ (1 * (EmpiricalRepair.sum 1 (fun _ => (1 : Int) * 2) + -1 * 1)
        ≤ 0 * l1Cost 1 1 (fun _ _ => 1) (fun _ => 2) 1 (fun _ => 1)) := by
  decide

/-- The column condition `y . A_g + z <= 0` is needed: offset `z = 5` breaks it and the
bound. -/
theorem l1_needs_dual_columns :
    ¬ (∀ g, g < 1 → EmpiricalRepair.sum 1 (fun _ => (0 : Int) * 1) + 5 ≤ 0) ∧
    EmpiricalRepair.sum 1 (fun _ => (1 : Int)) = 1 * 1 ∧
    ¬ (1 * (EmpiricalRepair.sum 1 (fun _ => (0 : Int) * 0) + 5 * 1)
        ≤ 1 * l1Cost 1 1 (fun _ _ => 1) (fun _ => 0) 1 (fun _ => 1)) := by
  decide

/-! ### Negative fixtures -/

/-- Raising one packing weight of the five-setting certificate by one unit breaks
feasibility. -/
theorem forged_five_packing_infeasible : ¬ ∀ c, c ∈ List.range 100 →
    sumL (fun j => (fiveHval.set 0 1851).getD j 0 * inc5 c (fiveHid.getD j 0)) (List.range 20)
      ≤ 1 * five c := by
  decide +kernel

/-- Changing one entry of the five-setting negative-mass dual (1 to 2) leaves the
range `[-1, 0]`. -/
theorem forged_five_dual_fails_range : ¬ ∀ g, g ∈ List.range 1024 →
    -1 ≤ sumL (fun j => (fiveZval.set 0 2).getD j 0 * inc5 (fiveZid.getD j 0) g) (List.range 8) ∧
    sumL (fun j => (fiveZval.set 0 2).getD j 0 * inc5 (fiveZid.getD j 0) g) (List.range 8) ≤ 0 := by
  decide +kernel

/-- Dropping one cell of the five-setting cover dual leaves an assignment uncovered. -/
theorem forged_five_cover_fails : ¬ ∀ g, g ∈ List.range 1024 →
    1 ≤ sumL (fun j => (fiveYval.set 0 0).getD j 0 * inc5 (fiveYid.getD j 0) g) (List.range 20) := by
  decide +kernel

/-- Raising the PR-box offset from `-2` to `-1` breaks the dual column condition. -/
theorem forged_pr_offset_fails : ¬ ∀ g, g < 16 →
    EmpiricalRepair.sum 16 (fun i => fn chshY i * chshInc i g) + -1 ≤ 0 := by
  decide +kernel

/-- The PR box has an exact signed (quasi-probability) extension of total 2, so its
positive defect comes from nonnegativity alone. -/
theorem pr_box_signed_exact :
    EmpiricalRepair.sum 16 (fn [1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]) = 2 ∧
    l1Cost 16 16 chshInc (fn prE) 1 (fn [1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]) = 0 := by
  decide +kernel

end WitnessedDifference.ContextualFractionCertificates
