/-!
# Contextual fraction against minimal negative mass on two three-party tables

Sources.
* CW (Cognitive Warfare repository, github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
  at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, paper
  `papers/003_bell_positive_extensions_and_projection_residuals`: `lean4/Bell/Comparison.lean`
  (`cf_gt_twice_negative_mass`, `ranking_reversal`) and `code/bell_certificates.py`
  (read for what is claimed; Mathlib, `Real` and `Classical` in the legacy).
* LGGR (github.com/dbccpage/local_green_global_red_lggr) at revision
  `0b026fac77076df047bcc77f2dfd6533d9e91f11`, paper
  `papers/070_lggr_vii_projection_residuals_and_witness_composition`: `lean4/LggrVII.lean`
  (`ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`, which hard-codes the values) and
  `code/lggr_vii_core.py` (`build_pstar_behavior`).
Omega already carries the exact Python replay `scripts/check_cf_negative_mass.py` with
`docs/cf_negative_mass_fixture.json`; the tables and certificate vectors below were
generated from that script once and are stored here as literals. This module is a Lean 4.33
core-only reconstruction: the proofs are new and the optimum values are derived, not
hard-coded.

Layer: formal distinction on two declared finite tables (two exact optima each, compared).
It makes no statement about quantum realisability of either table, about any experiment, or
about real-valued extensions. It is not an operational specification and not a performed
witnessing.

The scenario. Three parties, two settings each, binary outcomes: 8 contexts (setting
triples `4x+2y+z`), 8 outcomes per context, so 64 cells with index `8*context+outcome`;
64 deterministic assignments (one bit per party-setting, 6 bits). Two tables are carried,
both multiplied by the common scale 768 so that every entry is an integer: `pstar` (the
three-party table `p*` of the legacy, the mixture 1/6 W + 1/3 l63 + 5/12 G + 1/12 Q_{5/8})
and `q58` (the Mermin point at visibility 5/8, entries `(1 + 5/8 chi (-1)^(a+b+c))/8`).
The scale is 768 and not 256: `p*` has entries with denominator 768.

Content.
* General, over arbitrary index lists and incidence: `sumL_swap` (exchange of finite
  sums), `packing_weak_duality` (nonnegative weights `b` under the table at scale `k`,
  nonnegative dual `y` covering every assignment at level `D`: `D * total b <= k * (y . p)`)
  and `nmin_weak_duality` (signed weights with the table as marginals at scale `k`, dual `y`
  with every assignment sum in `[-D, 0]`: `k * (y . p) <= D * negative mass`), with the
  per-term inequality `mul_le_neg_part`.
* Certificate-to-optimum: `packing_optimum_of_certificate`, `nmin_optimum_of_certificate`.
  `PackingOptimum P v` states that an explicit scale-1 feasible point has total `v` and that
  EVERY feasible point at EVERY scale `k` (all rational points) has total at most `v*k`.
  `NminOptimum P w` states that an explicit signed extension has negative mass `w` and
  that every signed extension at every scale `k` has negative mass at least `w*k`.
  `packing_optimum_unique`, `nmin_optimum_unique`: the optimum value is unique.
* Fixture facts decided on the 64-cell tables: `pstar_is_behaviour`, `q58_is_behaviour`
  (nonnegative, every context sums to 768, no-signalling between every pair of contexts on
  all shared variables), `pstar_packing_feasible`, `q58_packing_feasible`,
  `pstar_signed_extension`, `q58_signed_extension`.
* The four optima: `pstar_packing_optimum` (540, that is 45/64), `q58_packing_optimum` (576,
  3/4), `pstar_nmin_optimum` (75, that is 25/256), `q58_nmin_optimum` (96, 1/8). The
  contextual fraction is 1 minus the packing optimum: `pstar_cf_value` (19/64),
  `q58_cf_value` (1/4); `pstar_nmin_value`, `q58_nmin_value` restate the negative masses as
  25/256 and 1/8.
* Comparison: `pstar_cf_gt_twice_nmin` (19/64 > 2 * 25/256 = 25/128), `q58_cf_eq_twice_nmin`
  (1/4 = 2 * 1/8), `ranking_reversal` (CF(p*) > CF(Q_{5/8}) while N_min(p*) < N_min(Q_{5/8})).
  These take the optima as hypotheses and use their uniqueness, so they hold for any values
  that are optima.

Optimisation statements: TASK packing = maximise total weight of nonnegative weights on the
64 assignments under the table cell by cell; TASK negative mass = minimise the total negative
part of signed weights whose marginals reproduce the table. COMPARISON CLASS: all rational
feasible points, as Int vectors at every positive scale `k` (so all rational points), NOT all
real points; the legacy statements are over `Real` with Mathlib and the real-valued
extensions are outside what is formalised here. COST MEASURE: total weight (packing) and total
negative part (negative mass), both in units of the table scale 768. The lower bound for the
negative mass is carried by a dual certificate checked by decision, not found by search in
Lean.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Int scaling of rational data: common denominator 768 for both tables.
* Chosen carrier: assignments and cells indexed by `Nat` below 64 with bit arithmetic;
  sums over `List.range`.
* Supplied certificates: the primal vectors and dual vectors are literals generated from the
  Python replay and checked here; they are not computed in Lean.
* Kernel-evaluated decisions (`decide +kernel`) for the 64-term checks; no native evaluation.
* No-signalling only: no claim that either table is realised by a quantum state.

Restated.
* The legacy `cf_gt_twice_negative_mass` and `ranking_reversal` are over `Real` and
  Mathlib; here the optimum is over rational points (Int vectors at every positive scale).
* The legacy LggrVII statement hard-codes CF and N_min; here both optima are derived from
  explicit certificates through the general weak-duality lemmas.
* The legacy `CF <= 7 N_min` remark for `p*` is not carried.
* Scale 768 instead of the suggested 256, because `p*` needs denominator 768; in this unit
  N_min(p*) is 75 (25/256) and the packing optimum 540 (45/64).

Left out: the five-setting 5x5 table and the chained 3x3 family (other slices); the
isotropic line family `CF = max(0, 2v-1)`, `N_min = max(0, v-1/2)`; the CHSH and PR box
cases; the 78-case legacy fixture; the L1 distance.

Negative fixtures. `entry_flip_breaks_normalisation` (a changed entry breaks the
context sum), `entry_swap_breaks_no_signalling` (a normalisation-preserving swap of two
entries breaks no-signalling, so that clause is not vacuous),
`forged_packing_dual_fails_cover` (a zeroed dual entry no longer covers every assignment),
`forged_extension_fails_marginals` (a changed extension entry no longer has the table as
marginals), `forged_nmin_dual_fails_range` (dual entry 0 moved by one unit, from -2 to -3, leaves the range
`[-2, 0]`).
-/

namespace WitnessedDifference.CfNegativeMassFixtures

/-! ### Finite sums over index lists -/

/-- Sum of an integer-valued function over a list of indices. -/
def sumL (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => f a + sumL f l

theorem sumL_le (f g : Nat → Int) (l : List Nat) (h : ∀ a, a ∈ l → f a ≤ g a) :
    sumL f l ≤ sumL g l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    show f a + sumL f l ≤ g a + sumL g l
    omega

theorem sumL_eq (f g : Nat → Int) (l : List Nat) (h : ∀ a, a ∈ l → f a = g a) :
    sumL f l = sumL g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    show f a + sumL f l = g a + sumL g l
    omega

theorem sumL_mul (c : Int) (f : Nat → Int) (l : List Nat) :
    sumL (fun a => c * f a) l = c * sumL f l := by
  induction l with
  | nil => exact (Int.mul_zero c).symm
  | cons a l ih =>
    show c * f a + sumL (fun a => c * f a) l = c * (f a + sumL f l)
    rw [ih, Int.mul_add]

theorem sumL_swap (F : Nat → Nat → Int) (cs gs : List Nat) :
    sumL (fun g => sumL (fun c => F c g) cs) gs
      = sumL (fun c => sumL (fun g => F c g) gs) cs := by
  induction cs with
  | nil =>
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      show 0 + sumL (fun g => sumL (fun c => F c g) []) gs = 0
      rw [ih]
      rfl
  | cons c cs ih =>
    have key : ∀ gs : List Nat,
        sumL (fun g => F c g + sumL (fun c => F c g) cs) gs
          = sumL (fun g => F c g) gs + sumL (fun g => sumL (fun c => F c g) cs) gs := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g gs ih2 =>
        show F c g + sumL (fun c => F c g) cs + sumL (fun g => F c g + sumL (fun c => F c g) cs) gs
          = (F c g + sumL (fun g => F c g) gs)
            + (sumL (fun c => F c g) cs + sumL (fun g => sumL (fun c => F c g) cs) gs)
        rw [ih2]
        omega
    show sumL (fun g => F c g + sumL (fun c => F c g) cs) gs
      = sumL (fun g => F c g) gs + sumL (fun c => sumL (fun g => F c g) gs) cs
    rw [key, ih]


/-! ### The scenario: three parties, two settings, binary outcomes -/

/-- Variable (party `k`, setting bit) of context `c`: party `k` owns variables `2k, 2k+1`. -/
def ctxVar (c k : Nat) : Nat := 2 * k + (c / 2 ^ (2 - k)) % 2

/-- Outcome bit of party `k` in outcome index `o`. -/
def outBit (o k : Nat) : Nat := (o / 2 ^ (2 - k)) % 2

/-- Value of variable `j` in the deterministic assignment `g` (6 bits). -/
def gBit (g j : Nat) : Nat := (g / 2 ^ (5 - j)) % 2

/-- Cell `(c, o)` agrees with assignment `g` on the variables selected by `V`. -/
def agreeOn (V : Nat → Bool) (c o g : Nat) : Bool :=
  (List.range 3).all (fun k => !V (ctxVar c k) || outBit o k == gBit g (ctxVar c k))

/-- Variables of context `c2`. -/
def shared (c2 : Nat) (j : Nat) : Bool := (List.range 3).any (fun k => ctxVar c2 k == j)

/-- Incidence of cell `8 c + o` and assignment `g`: 1 when `g` is consistent with the cell. -/
def inc (cell g : Nat) : Int :=
  if agreeOn (fun _ => true) (cell / 8) (cell % 8) g then 1 else 0

/-! ### Weak duality, general form (arbitrary index lists and incidence) -/

/-- Packing weak duality. -/
theorem packing_weak_duality (cs gs : List Nat) (inc : Nat → Nat → Int)
    (p b y : Nat → Int) (k D : Int)
    (hb : ∀ g, g ∈ gs → 0 ≤ b g) (hy : ∀ c, c ∈ cs → 0 ≤ y c)
    (hfeas : ∀ c, c ∈ cs → sumL (fun g => b g * inc c g) gs ≤ k * p c)
    (hcover : ∀ g, g ∈ gs → D ≤ sumL (fun c => y c * inc c g) cs) :
    D * sumL b gs ≤ k * sumL (fun c => y c * p c) cs := by
  calc D * sumL b gs = sumL (fun g => D * b g) gs := (sumL_mul D b gs).symm
    _ ≤ sumL (fun g => b g * sumL (fun c => y c * inc c g) cs) gs := by
        apply sumL_le
        intro g hg
        have := Int.mul_le_mul_of_nonneg_left (hcover g hg) (hb g hg)
        rw [Int.mul_comm D (b g)]
        exact this
    _ = sumL (fun g => sumL (fun c => y c * (b g * inc c g)) cs) gs := by
        apply sumL_eq
        intro g _
        rw [← sumL_mul]
        apply sumL_eq
        intro c _
        rw [Int.mul_left_comm]
    _ = sumL (fun c => sumL (fun g => y c * (b g * inc c g)) gs) cs :=
        sumL_swap (fun c g => y c * (b g * inc c g)) cs gs
    _ = sumL (fun c => y c * sumL (fun g => b g * inc c g) gs) cs := by
        apply sumL_eq
        intro c _
        rw [← sumL_mul]
    _ ≤ sumL (fun c => k * (y c * p c)) cs := by
        apply sumL_le
        intro c hc
        have := Int.mul_le_mul_of_nonneg_left (hfeas c hc) (hy c hc)
        rw [Int.mul_left_comm] at this
        exact this
    _ = k * sumL (fun c => y c * p c) cs := sumL_mul k _ cs

/-- The negative part of an integer. -/
def negPart (q : Int) : Int := if q < 0 then -q else 0

theorem mul_le_neg_part (q w D : Int) (h1 : -D ≤ w) (h2 : w ≤ 0) :
    q * w ≤ D * negPart q := by
  unfold negPart
  rcases Int.lt_or_le q 0 with hq | hq
  · rw [if_pos hq]
    have h : 0 ≤ (-q) * (w + D) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_add, Int.neg_mul] at h
    have e : D * -q = -(q * D) := by rw [Int.mul_neg, Int.mul_comm]
    have e2 : -q * D = -(q * D) := Int.neg_mul q D
    omega
  · rw [if_neg (by omega)]
    have h : 0 ≤ q * (-w) := Int.mul_nonneg hq (by omega)
    rw [Int.mul_neg] at h
    omega

/-- Negative-mass weak duality over signed weights with prescribed marginals. -/
theorem nmin_weak_duality (cs gs : List Nat) (inc : Nat → Nat → Int)
    (p q y : Nat → Int) (k D : Int)
    (hext : ∀ c, c ∈ cs → sumL (fun g => q g * inc c g) gs = k * p c)
    (hdual : ∀ g, g ∈ gs → -D ≤ sumL (fun c => y c * inc c g) cs ∧
        sumL (fun c => y c * inc c g) cs ≤ 0) :
    k * sumL (fun c => y c * p c) cs ≤ D * sumL (fun g => negPart (q g)) gs := by
  calc k * sumL (fun c => y c * p c) cs = sumL (fun c => k * (y c * p c)) cs :=
        (sumL_mul k _ cs).symm
    _ = sumL (fun c => y c * sumL (fun g => q g * inc c g) gs) cs := by
        apply sumL_eq
        intro c hc
        rw [hext c hc, Int.mul_left_comm]
    _ = sumL (fun c => sumL (fun g => y c * (q g * inc c g)) gs) cs := by
        apply sumL_eq
        intro c _
        rw [← sumL_mul]
    _ = sumL (fun g => sumL (fun c => y c * (q g * inc c g)) cs) gs :=
        (sumL_swap (fun c g => y c * (q g * inc c g)) cs gs).symm
    _ = sumL (fun g => q g * sumL (fun c => y c * inc c g) cs) gs := by
        apply sumL_eq
        intro g _
        rw [← sumL_mul]
        apply sumL_eq
        intro c _
        rw [Int.mul_left_comm]
    _ ≤ sumL (fun g => D * negPart (q g)) gs := by
        apply sumL_le
        intro g hg
        exact mul_le_neg_part (q g) _ D (hdual g hg).1 (hdual g hg).2
    _ = D * sumL (fun g => negPart (q g)) gs := sumL_mul D _ gs


/-! ### Optimality from certificates (general) -/

/-- Packing feasibility at scale `k`: nonnegative weights on assignments whose total
weight on the assignments consistent with each cell is at most `k` times the cell value. -/
def PackFeasible (P : Nat → Int) (k : Int) (b : Nat → Int) : Prop :=
  (∀ g, g ∈ List.range 64 → 0 ≤ b g) ∧
  ∀ c, c ∈ List.range 64 → sumL (fun g => b g * inc c g) (List.range 64) ≤ k * P c

/-- Signed extension at scale `k`: signed weights on assignments with the table, times `k`,
as marginals. -/
def SignedExt (P : Nat → Int) (k : Int) (q : Nat → Int) : Prop :=
  ∀ c, c ∈ List.range 64 → sumL (fun g => q g * inc c g) (List.range 64) = k * P c

/-- Total negative part of a signed weight vector on the 64 assignments. -/
def negMass (q : Nat → Int) : Int := sumL (fun g => negPart (q g)) (List.range 64)

/-- `v` is the packing optimum of `P` over all rational feasible points (every positive
scale `k`, so every rational point, not every real point). -/
def PackingOptimum (P : Nat → Int) (v : Int) : Prop :=
  (∃ b, PackFeasible P 1 b ∧ sumL b (List.range 64) = v) ∧
  ∀ k b, PackFeasible P k b → sumL b (List.range 64) ≤ v * k

/-- `w` is the minimal negative mass of `P` over all rational signed extensions. -/
def NminOptimum (P : Nat → Int) (w : Int) : Prop :=
  (∃ q, SignedExt P 1 q ∧ negMass q = w) ∧
  ∀ k q, SignedExt P k q → w * k ≤ negMass q

theorem packing_optimum_of_certificate (P b0 y : Nat → Int) (v : Int)
    (hb0 : PackFeasible P 1 b0) (hv : sumL b0 (List.range 64) = v)
    (hy : ∀ c, c ∈ List.range 64 → 0 ≤ y c)
    (hcover : ∀ g, g ∈ List.range 64 → 1 ≤ sumL (fun c => y c * inc c g) (List.range 64))
    (hval : sumL (fun c => y c * P c) (List.range 64) = v) :
    PackingOptimum P v := by
  refine ⟨⟨b0, hb0, hv⟩, ?_⟩
  intro k b hfe
  have h := packing_weak_duality (List.range 64) (List.range 64) inc P b y k 1 hfe.1 hy hfe.2 hcover
  rw [hval] at h
  have hc := Int.mul_comm k v
  omega

theorem nmin_optimum_of_certificate (P q0 y : Nat → Int) (w D : Int) (hD : 0 < D)
    (hq0 : SignedExt P 1 q0) (hw : negMass q0 = w)
    (hdual : ∀ g, g ∈ List.range 64 → -D ≤ sumL (fun c => y c * inc c g) (List.range 64) ∧
        sumL (fun c => y c * inc c g) (List.range 64) ≤ 0)
    (hval : sumL (fun c => y c * P c) (List.range 64) = D * w) :
    NminOptimum P w := by
  refine ⟨⟨q0, hq0, hw⟩, ?_⟩
  intro k q hext
  have h := nmin_weak_duality (List.range 64) (List.range 64) inc P q y k D hext hdual
  rw [hval] at h
  have h2 : D * (w * k) ≤ D * negMass q := by
    rw [Int.mul_comm w k, ← Int.mul_assoc, Int.mul_comm D k, Int.mul_assoc]
    exact h
  exact Int.le_of_mul_le_mul_left h2 hD

theorem packing_optimum_unique (P : Nat → Int) (v v' : Int)
    (h : PackingOptimum P v) (h' : PackingOptimum P v') : v = v' := by
  obtain ⟨⟨b, hb, hs⟩, hub⟩ := h
  obtain ⟨⟨b', hb', hs'⟩, hub'⟩ := h'
  have h1 := hub' 1 b hb
  have h2 := hub 1 b' hb'
  omega

theorem nmin_optimum_unique (P : Nat → Int) (w w' : Int)
    (h : NminOptimum P w) (h' : NminOptimum P w') : w = w' := by
  obtain ⟨⟨q, hq, hs⟩, hub⟩ := h
  obtain ⟨⟨q', hq', hs'⟩, hub'⟩ := h'
  have h1 := hub' 1 q hq
  have h2 := hub 1 q' hq'
  omega

/-! ### Table checks -/

/-- Nonnegativity, normalisation at scale 768 per context, no-signalling. -/
def IsBehaviour (P : Nat → Int) : Prop :=
  (∀ c, c ∈ List.range 64 → 0 ≤ P c) ∧
  (∀ c, c ∈ List.range 8 → sumL (fun o => P (8 * c + o)) (List.range 8) = 768) ∧
  (∀ c1, c1 ∈ List.range 8 → ∀ c2, c2 ∈ List.range 8 → ∀ g, g ∈ List.range 64 →
    sumL (fun o => P (8 * c1 + o) *
        (if agreeOn (shared c2) c1 o g then 1 else 0)) (List.range 8)
      = sumL (fun o => P (8 * c2 + o) *
        (if agreeOn (shared c1) c2 o g then 1 else 0)) (List.range 8))

/-- The table, scaled by 768, cell index 8*context+outcome (pstar). -/
def pstarL : List Int :=
  [
  35, 93, 93, 35, 93, 35, 35, 349,
  120, 8, 8, 120, 8, 120, 120, 264,
  120, 8, 8, 120, 8, 120, 120, 264,
  125, 3, 3, 125, 3, 125, 125, 259,
  120, 8, 8, 120, 8, 120, 120, 264,
  125, 3, 3, 125, 3, 125, 125, 259,
  125, 3, 3, 125, 3, 125, 125, 259,
  120, 8, 8, 120, 8, 120, 120, 264
  ]

/-- Explicit packing weights (scale 1) attaining the packing optimum (pstar). -/
def pstarB : List Int :=
  [
  35, 0, 3, 0, 0, 0, 3, 0,
  3, 3, 0, 0, 0, 0, 0, 11,
  0, 0, 3, 0, 0, 0, 0, 8,
  3, 0, 2, 0, 0, 8, 0, 22,
  3, 3, 0, 0, 3, 0, 2, 0,
  0, 2, 0, 0, 0, 0, 0, 109,
  0, 0, 0, 0, 0, 8, 0, 33,
  0, 0, 0, 120, 0, 33, 120, 0
  ]

/-- Nonnegative dual on cells covering every assignment (pstar). -/
def pstarY : List Int :=
  [
  1, 0, 0, 1, 0, 1, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 1,
  0, 0, 1, 0, 0, 0, 0, 0,
  0, 1, 1, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0,
  0, 1, 1, 0, 1, 0, 0, 0,
  0, 1, 1, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0
  ]

/-- Explicit signed extension (scale 1) attaining the minimal negative mass (pstar). -/
def pstarExt : List Int :=
  [
  109, 0, 4, 0, 0, -72, 4, 0,
  4, 4, 0, 0, 0, 0, 0, 35,
  0, -1, 4, 0, -1, 0, 0, 81,
  4, 0, 0, 0, 0, 81, 0, 0,
  4, 4, 0, 0, 4, 71, 0, 0,
  0, 0, -1, 0, 0, 0, 0, 86,
  0, 0, 0, 0, 0, 10, 0, 35,
  0, 0, 0, 121, 0, 35, 121, 22
  ]

/-- Dual certificate for the negative-mass bound, scaled by D=2 (pstar). -/
def pstarN : List Int :=
  [
  -2, -1, -2, -2, -2, -2, -4, -3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 2, 2,
  0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 2, 1,
  0, 0, 0, 1, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 1, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0
  ]

/-- The table, scaled by 768, cell index 8*context+outcome (q58). -/
def q58L : List Int :=
  [
  36, 156, 156, 36, 156, 36, 36, 156,
  96, 96, 96, 96, 96, 96, 96, 96,
  96, 96, 96, 96, 96, 96, 96, 96,
  156, 36, 36, 156, 36, 156, 156, 36,
  96, 96, 96, 96, 96, 96, 96, 96,
  156, 36, 36, 156, 36, 156, 156, 36,
  156, 36, 36, 156, 36, 156, 156, 36,
  96, 96, 96, 96, 96, 96, 96, 96
  ]

/-- Explicit packing weights (scale 1) attaining the packing optimum (q58). -/
def q58B : List Int :=
  [
  24, 0, 36, 0, 0, 0, 0, 36,
  12, 24, 0, 0, 0, 36, 0, 0,
  0, 0, 12, 12, 0, 12, 0, 36,
  12, 0, 36, 0, 36, 12, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 24, 0,
  0, 24, 0, 36, 24, 36, 0, 0,
  0, 0, 36, 24, 36, 0, 0, 0
  ]

/-- Nonnegative dual on cells covering every assignment (q58). -/
def q58Y : List Int :=
  [
  1, 0, 0, 1, 0, 1, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 0, 1, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 0, 1, 0, 0, 1,
  0, 1, 1, 0, 1, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0
  ]

/-- Explicit signed extension (scale 1) attaining the minimal negative mass (q58). -/
def q58Ext : List Int :=
  [
  72, -96, 24, 0, 0, 0, 0, 48,
  0, 84, 0, 0, 0, 0, 0, 12,
  0, 0, 0, 48, 0, 60, 0, 36,
  36, 0, 24, 0, 36, 0, 0, 0,
  0, 84, 0, 0, 36, 0, 24, 0,
  0, 12, 0, 12, 0, 0, 36, 36,
  0, 0, 0, 12, 36, 0, 0, 0,
  0, 0, 36, 36, 24, 0, 0, 0
  ]

/-- Dual certificate for the negative-mass bound, scaled by D=1 (q58). -/
def q58N : List Int :=
  [
  -3, -2, -2, -2, -2, -2, -3, -2,
  0, 1, 0, 0, 0, 0, 1, 0,
  0, 0, 1, 0, 0, 0, 1, 0,
  1, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 1, 1, 1, 1,
  1, 0, 0, 1, 0, 0, 0, 0,
  1, 0, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
  ]



/-- A list read as a function of the index, zero beyond its length. -/
def fn (L : List Int) : Nat → Int := fun i => L.getD i 0

/-- The three-party table `p*` (scale 768) as a function of the cell index. -/
def pstar : Nat → Int := fn pstarL

/-- The Mermin point at visibility 5/8 (scale 768) as a function of the cell index. -/
def q58 : Nat → Int := fn q58L

/-! ### Fixture facts, by decision -/

theorem pstar_is_behaviour : IsBehaviour pstar := by
  unfold IsBehaviour; decide +kernel

theorem q58_is_behaviour : IsBehaviour q58 := by
  unfold IsBehaviour; decide +kernel

theorem pstar_packing_feasible : PackFeasible pstar 1 (fn pstarB) := by
  unfold PackFeasible; decide +kernel

theorem q58_packing_feasible : PackFeasible q58 1 (fn q58B) := by
  unfold PackFeasible; decide +kernel

theorem pstar_packing_optimum : PackingOptimum pstar 540 := by
  refine packing_optimum_of_certificate pstar (fn pstarB) (fn pstarY) 540
    pstar_packing_feasible ?_ ?_ ?_ ?_ <;> decide +kernel

theorem q58_packing_optimum : PackingOptimum q58 576 := by
  refine packing_optimum_of_certificate q58 (fn q58B) (fn q58Y) 576
    q58_packing_feasible ?_ ?_ ?_ ?_ <;> decide +kernel

theorem pstar_signed_extension : SignedExt pstar 1 (fn pstarExt) := by
  unfold SignedExt; decide +kernel

theorem q58_signed_extension : SignedExt q58 1 (fn q58Ext) := by
  unfold SignedExt; decide +kernel

theorem pstar_nmin_optimum : NminOptimum pstar 75 := by
  refine nmin_optimum_of_certificate pstar (fn pstarExt) (fn pstarN) 75 2 (by decide)
    pstar_signed_extension ?_ ?_ ?_ <;> decide +kernel

theorem q58_nmin_optimum : NminOptimum q58 96 := by
  refine nmin_optimum_of_certificate q58 (fn q58Ext) (fn q58N) 96 1 (by decide)
    q58_signed_extension ?_ ?_ ?_ <;> decide +kernel

/-! ### Exact values and the comparison -/

theorem pstar_cf_value (v : Int) (h : PackingOptimum pstar v) : (768 - v) * 64 = 19 * 768 := by
  have := packing_optimum_unique pstar v 540 h pstar_packing_optimum
  omega

theorem q58_cf_value (v : Int) (h : PackingOptimum q58 v) : (768 - v) * 4 = 1 * 768 := by
  have := packing_optimum_unique q58 v 576 h q58_packing_optimum
  omega

theorem pstar_nmin_value (w : Int) (h : NminOptimum pstar w) : w * 256 = 25 * 768 := by
  have := nmin_optimum_unique pstar w 75 h pstar_nmin_optimum
  omega

theorem q58_nmin_value (w : Int) (h : NminOptimum q58 w) : w * 8 = 1 * 768 := by
  have := nmin_optimum_unique q58 w 96 h q58_nmin_optimum
  omega

theorem pstar_cf_gt_twice_nmin (v w : Int) (hv : PackingOptimum pstar v)
    (hw : NminOptimum pstar w) : 2 * w < 768 - v := by
  have h1 := packing_optimum_unique pstar v 540 hv pstar_packing_optimum
  have h2 := nmin_optimum_unique pstar w 75 hw pstar_nmin_optimum
  omega

theorem q58_cf_eq_twice_nmin (v w : Int) (hv : PackingOptimum q58 v)
    (hw : NminOptimum q58 w) : 768 - v = 2 * w := by
  have h1 := packing_optimum_unique q58 v 576 hv q58_packing_optimum
  have h2 := nmin_optimum_unique q58 w 96 hw q58_nmin_optimum
  omega

theorem ranking_reversal (v1 w1 v2 w2 : Int)
    (hv1 : PackingOptimum pstar v1) (hw1 : NminOptimum pstar w1)
    (hv2 : PackingOptimum q58 v2) (hw2 : NminOptimum q58 w2) :
    768 - v2 < 768 - v1 ∧ w1 < w2 := by
  have h1 := packing_optimum_unique pstar v1 540 hv1 pstar_packing_optimum
  have h2 := nmin_optimum_unique pstar w1 75 hw1 pstar_nmin_optimum
  have h3 := packing_optimum_unique q58 v2 576 hv2 q58_packing_optimum
  have h4 := nmin_optimum_unique q58 w2 96 hw2 q58_nmin_optimum
  exact ⟨by omega, by omega⟩

/-! ### Negative fixtures -/

theorem entry_flip_breaks_normalisation : ¬ IsBehaviour (fn (pstarL.set 0 36)) := by
  unfold IsBehaviour; decide +kernel

theorem entry_swap_breaks_no_signalling : ¬ IsBehaviour (fn ((pstarL.set 0 36).set 1 92)) := by
  unfold IsBehaviour; decide +kernel

theorem forged_packing_dual_fails_cover :
    ¬ (∀ g, g ∈ List.range 64 →
        1 ≤ sumL (fun c => fn (pstarY.set 0 0) c * inc c g) (List.range 64)) := by
  decide +kernel

theorem forged_extension_fails_marginals : ¬ SignedExt pstar 1 (fn (pstarExt.set 0 0)) := by
  unfold SignedExt; decide +kernel

theorem forged_nmin_dual_fails_range :
    ¬ (∀ g, g ∈ List.range 64 → -2 ≤ sumL (fun c => fn (pstarN.set 0 (-3)) c * inc c g) (List.range 64) ∧
        sumL (fun c => fn (pstarN.set 0 (-3)) c * inc c g) (List.range 64) ≤ 0) := by
  decide +kernel

end WitnessedDifference.CfNegativeMassFixtures
