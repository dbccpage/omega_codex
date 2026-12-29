import WitnessedDifference.Obstruction

/-!
# Complementary slackness forces the sign of an L1 dual witness

Source: LGGR (local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, paths
`papers/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/Xi.lean`
(declarations `term`, `slack`, `linfOk`, `mass`, `sumSq`, `dotp`, `term_nonneg`,
`slack_nonneg`, `forced_sign`, `dual_mass_at_least_one`, `cauchy_gap_nonneg`, `cross_nonneg`,
`expand_gap`, `cross_id`, `weights_sum_to_one`, `weight_sign_cross`, `weight_scale_cross`,
`mass_neg`, `mass_scale`) and
`papers/120_operator_lifts_trace_metrics_and_representation_limits/lean4/Lifts.lean`
(declarations `subL`, `addL`, `sumSq_sub`, `sumSq_add`, `trace_gap_identity`,
`mass_scale_int`). Both files were read in full. This module is a Lean 4.33 core-only
reconstruction, not a copy: the main legacy proofs (`term_nonneg`, `slack_nonneg`,
`forced_sign`, `dual_mass_at_least_one`, `cauchy_gap_nonneg`, `trace_gap_identity`) depend on
`Classical.choice`, several through `grind`, others through `simp` / `omega`; here
every theorem depends on `propext` and `Quot.sound` at most.

Layer: formal distinction (the slack decomposition and the forced sign) and structural
obstruction (the lower bound on the dual mass). No physical reading.

Setting. An edge list `es : List E` and integer cochains `E -> Int`; sums are
`Obstruction.sumOver` and absolute values `Obstruction.qabs`, imported from main. A dual
witness is written in cleared-denominator form: an integer cochain `P` with a common
denominator `q`, so that the rational witness is `phi = P / q`, and the sup-norm bound
`|phi e| <= 1` reads `qabs (P e) <= q`. The integer case of the legacy is `q = 1`. The
slack of `P` against a residual `h` is
`slack q P h = sum_e (q |h e| - P e h e) = q ||h||_1 - <P, h>` (`slack_eq`), that is
`q` times `||h||_1 - <phi, h>`.

Content.
- `term_nonneg`, `slack_nonneg`: every slack term is nonnegative under the bound; the
  summed form is obtained from `Obstruction.dual_certificate_lower_bound` with weight `q`
  and the zero coboundary, so weak duality on main gives `<P, h> <= q ||h||_1`.
- `term_zero_of_slack_zero`: zero slack forces every term to vanish (complementary
  slackness), that is `P e * h e = q |h e|` for every listed `e`.
- `forced_sign_term`: a vanishing term `q |x| = p x` with `x <> 0` forces `p = q * sgn x`
  (no bound needed for one term). `forced_sign`: under the bound, zero slack forces
  `P e = q * sgn (h e)` on the support of `h`, that is `phi e = sgn (h e)`; the bound is
  what makes zero total slack vanish termwise.
- `support_le_l1`: under the bound and zero slack, `q * |supp h| <= ||P||_1`, the support
  counted along `es` with multiplicity.
- `dual_mass_at_least_one`: zero slack and one listed `e` with `h e <> 0` give
  `q <= ||P||_1`, that is `||phi||_1 >= 1` when `q > 0` (for `q <= 0` the statement is
  trivial). The sup-norm bound is not a hypothesis, so this holds also for zero-slack
  witnesses outside the unit ball: the proof uses `q ||h||_1 = <P, h> <= ||P||_1 ||h||_1`.
- `cauchy_gap_nonneg`: for integer cochains,
  `0 <= ||a||^2 ||b||^2 - <a, b>^2` (Cauchy gap), by induction along `es`.
- `trace_gap_identity`: if `||a||^2 = ||b||^2` then
  `||a - b||^2 ||a + b||^2 = 4 (||a||^2 ||b||^2 - <a, b>^2)`. Read with the Cauchy gap,
  the product on the left is four times the Cauchy gap of two vectors of equal norm.
- `l1_neg`, `l1_scale`, `weight_sign_cross`, `weight_scale_cross`: the L1 mass is
  invariant under negation and scales by `|c|`, so the normalised weights `|v e| / ||v||_1`
  are invariant under negation and nonzero integer scaling (cross-multiplied);
  `scale_increases_mass`: scaling by `|c| > 1` strictly increases a nonzero mass.

Negative fixtures (all by `decide`): without the bound a slack term is negative
(`unbounded_term_negative`), zero slack does not force the sign (`unbounded_sign_not_forced`)
and the support exceeds the mass (`unbounded_support_exceeds_l1`); off the support the sign
is free (`zero_entry_sign_free`); with positive slack the sign is free and the mass is zero
(`positive_slack_sign_free`, `positive_slack_mass_zero`); with `h = 0` the mass is zero
(`zero_residual_mass_zero`); with unequal norms the trace gap identity fails
(`unequal_norm_trace_gap_fails`).

Positive fixtures (by `decide`): a rational witness `phi = (1, 1/2)` within the bound with
zero slack against `(3, 0)` (`rational_witness_fixture`); both lower bounds attained, with
`q = ||P||_1` for `P = h = (1)` (`mass_bound_attained`) and `q |supp h| = ||P||_1` for
`P = q sgn h` on the support (`support_bound_attained`).

Minima and lower bounds. `dual_mass_at_least_one` and `support_le_l1` are lower bounds.
For `support_le_l1`: TASK: certify the L1 residual `||h||_1` by a dual witness `phi` with
`|phi e| <= 1` and `<phi, h> = ||h||_1` (zero slack). COMPARISON CLASS: all such witnesses
`phi = P / q` with integer `P` and positive integer `q`, on the fixed edge list `es`.
COST MEASURE: the L1 mass `||phi||_1 = ||P||_1 / q`. For `dual_mass_at_least_one`: TASK:
satisfy `<phi, h> = ||h||_1` with `h <> 0`; COMPARISON CLASS: all `phi = P / q` with integer
`P` and positive integer `q`, including witnesses outside the unit ball (which then do not
certify `||h||_1`); COST MEASURE: the same L1 mass. Both bounds are attained
(`mass_bound_attained`, `support_bound_attained`); no minimum over a wider class is claimed.

Admissions: `S0_lean_core_host`; chosen carriers (an arbitrary edge type `E` with a list
`es`; fixtures on `Nat`); integer data with cleared denominators (rational data only, never
real-valued); the cleared-denominator encoding `phi = P / q` with one common denominator; the
sign convention `sgn x = -1` for `x < 0` and `1` otherwise (read only on the support, `x <> 0`);
`DecidableEq Int` for the support indicator and the fixtures.

Differences from the legacy. (1) Carrier: the legacy uses two `List Int` of equal length and
an explicit length hypothesis; here cochains are functions on one edge list, so the length
hypothesis disappears, and sums are the `sumOver` of `Obstruction`. (2) The legacy has
integer `phi` only (`q = 1`, so `phi e` is `-1`, `0` or `1`); here the denominator `q` is
carried, which covers rational witnesses with a common denominator. A rational residual `h`
is covered by clearing its denominator, which keeps signs, support and zero slack; this
reading is not a theorem. (3) `dual_mass_at_least_one` drops the legacy hypothesis
`linfOk phi`: deleting it does not break the statement (over integers any nonzero `phi`
already has mass at least one, and for rational `phi` the bound follows from
`<phi, h> <= ||phi||_1 ||h||_1`). The bound is needed for `support_le_l1`, which the legacy
does not state. (4) The legacy `mass` is a `Nat` sum of `natAbs`; here it is the `Int` sum
of `qabs`. (5) Cauchy and trace gap are stated for integer cochains; rational data is
covered after clearing denominators (both sides are homogeneous), not as a theorem; the
square-root trace metric is not carried. `CertifiedPreservers.cauchy_schwarz` on main is
the Cauchy-Schwarz inequality for a positive definite compatible form over exact rationals;
it is cited, not imported: its carrier is a complex structure with a Hermitian form, not an
integer edge cochain, and the integer gap is derived here directly. Not carried: the legacy
`weightSum` over `Rat` and `weights_sum_to_one` (over integers `sum_e |v e| = ||v||_1` is the
definition of the mass, so the cleared form restates it), `xiIfZero` and
`zero_mass_convention` (a definitional convention), the `admissible` / `admits` /
`compareGates` lexicographic gates of both files with their accept and reject lemmas
(operational specification of a search order, not part of this module).
`scale_increases_mass` is carried in the strict form `1 < |c|`, `0 < ||v||_1`.
-/

namespace WitnessedDifference.ForcedSignSlackness

open WitnessedDifference.Obstruction

/-! ## Sums and absolute values -/

theorem qabs_nonneg (x : Int) : 0 ≤ qabs x := by
  unfold qabs
  split <;> omega

theorem le_qabs (x : Int) : x ≤ qabs x := by
  unfold qabs
  split <;> omega

theorem qabs_eq_natAbs (x : Int) : qabs x = (x.natAbs : Int) := by
  unfold qabs
  split
  · next h => exact (Int.ofNat_natAbs_of_nonpos (by omega)).symm
  · next h => exact (Int.natAbs_of_nonneg (by omega)).symm

theorem qabs_mul (a b : Int) : qabs (a * b) = qabs a * qabs b := by
  rw [qabs_eq_natAbs, qabs_eq_natAbs, qabs_eq_natAbs, Int.natAbs_mul, Int.natCast_mul]

theorem qabs_neg (x : Int) : qabs (-x) = qabs x := by
  unfold qabs
  split <;> split <;> omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h
    exact h

theorem sumOver_mul_left {E : Type} (es : List E) (c : Int) (g : E → Int) :
    sumOver es (fun e => c * g e) = c * sumOver es g := by
  induction es with
  | nil => simp only [sumOver_nil]; omega
  | cons e es ih =>
      simp only [sumOver_cons, ih, Int.mul_add]

theorem sumOver_nonneg {E : Type} (es : List E) (g : E → Int)
    (hg : ∀ e ∈ es, 0 ≤ g e) : 0 ≤ sumOver es g := by
  have h := sumOver_le es (fun _ => 0) g hg
  have hz : sumOver es (fun _ => (0 : Int)) = 0 := by
    have := sumOver_mul_left es 0 (fun _ => 0)
    simp only [Int.zero_mul] at this
    exact this
  omega

theorem le_sumOver_of_mem {E : Type} (es : List E) (g : E → Int)
    (hg : ∀ e ∈ es, 0 ≤ g e) {e : E} (he : e ∈ es) : g e ≤ sumOver es g := by
  induction es with
  | nil => cases he
  | cons a es ih =>
      simp only [sumOver_cons]
      have htail := sumOver_nonneg es g (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      rcases List.mem_cons.mp he with rfl | hmem
      · omega
      · have hh := hg a List.mem_cons_self
        have := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hmem
        omega

theorem eq_zero_of_sumOver_eq_zero {E : Type} (es : List E) (g : E → Int)
    (hg : ∀ e ∈ es, 0 ≤ g e) (hs : sumOver es g = 0) : ∀ e ∈ es, g e = 0 := by
  intro e he
  have h1 := le_sumOver_of_mem es g hg he
  have h2 := hg e he
  omega

/-! ## Slack of a dual witness in cleared-denominator form -/

/-- Sign on the support: `-1` below zero, `1` otherwise. -/
def sgn (x : Int) : Int := if x < 0 then -1 else 1

/-- One slack term `q |x| - p x` of the witness `p / q` against the residual entry `x`. -/
def term (q p x : Int) : Int := q * qabs x - p * x

/-- The slack `sum_e (q |h e| - P e h e)`. -/
def slack {E : Type} (es : List E) (q : Int) (P h : E → Int) : Int :=
  sumOver es (fun e => term q (P e) (h e))

/-- L1 mass along `es`. -/
def l1 {E : Type} (es : List E) (v : E → Int) : Int :=
  sumOver es (fun e => qabs (v e))

/-- Pairing `<P, h>` along `es`. -/
def pair {E : Type} (es : List E) (P h : E → Int) : Int :=
  sumOver es (fun e => P e * h e)

/-- Support of `h` counted along `es` (with multiplicity). -/
def suppCount {E : Type} (es : List E) (h : E → Int) : Int :=
  sumOver es (fun e => if h e = 0 then 0 else 1)

theorem slack_eq {E : Type} (es : List E) (q : Int) (P h : E → Int) :
    slack es q P h = q * l1 es h - pair es P h := by
  induction es with
  | nil => simp only [slack, l1, pair, sumOver_nil]; omega
  | cons e es ih =>
      simp only [slack, l1, pair, sumOver_cons, term, Int.mul_add] at ih ⊢
      omega

theorem term_nonneg (q p x : Int) (hp : qabs p ≤ q) : 0 ≤ term q p x := by
  have h1 : p * x ≤ qabs (p * x) := le_qabs _
  have h2 : qabs p * qabs x ≤ q * qabs x :=
    Int.mul_le_mul_of_nonneg_right hp (qabs_nonneg x)
  rw [qabs_mul] at h1
  unfold term
  omega

theorem bound_split (q p : Int) (hp : qabs p ≤ q) : -q ≤ p ∧ p ≤ q := by
  unfold qabs at hp
  split at hp
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- Weak duality from main: with weight `q` and the zero coboundary,
`Obstruction.dual_certificate_lower_bound` gives `<P, h> <= q ||h||_1`, so the slack is
nonnegative. -/
theorem slack_nonneg {E : Type} (es : List E) (q : Int) (P h : E → Int)
    (bounded : ∀ e ∈ es, qabs (P e) ≤ q) : 0 ≤ slack es q P h := by
  have hann : ∀ f : Unit, sumOver es (fun e => P e * (fun (_ : Unit) (_ : E) => (0 : Int)) f e)
      = 0 := by
    intro _
    have := sumOver_mul_left es 0 (fun _ => 0)
    simp only [Int.mul_zero, Int.zero_mul] at this ⊢
    exact this
  have hw := dual_certificate_lower_bound es P (fun _ => q) h
    (fun (_ : Unit) (_ : E) => (0 : Int)) hann
    (fun e he => bound_split q (P e) (bounded e he)) ()
  simp only [Int.sub_zero] at hw
  rw [sumOver_mul_left] at hw
  rw [slack_eq]
  unfold l1 pair
  omega

theorem term_zero_of_slack_zero {E : Type} (es : List E) (q : Int) (P h : E → Int)
    (bounded : ∀ e ∈ es, qabs (P e) ≤ q) (hs : slack es q P h = 0) :
    ∀ e ∈ es, P e * h e = q * qabs (h e) := by
  intro e he
  have hz := eq_zero_of_sumOver_eq_zero es (fun e => term q (P e) (h e))
    (fun x hx => term_nonneg q (P x) (h x) (bounded x hx)) hs e he
  simp only [term] at hz
  omega

theorem forced_sign_term (q p x : Int) (ht : term q p x = 0)
    (hx : x ≠ 0) : p = q * sgn x := by
  unfold term at ht
  unfold sgn
  split
  · next hneg =>
      have ha : qabs x = -x := by unfold qabs; simp only [hneg, if_true]
      rw [ha, Int.mul_neg] at ht
      have hm : (q + p) * x = 0 * x := by
        rw [Int.add_mul, Int.zero_mul]
        omega
      have := Int.eq_of_mul_eq_mul_right hx hm
      rw [Int.mul_neg, Int.mul_one]
      omega
  · next hnn =>
      have ha : qabs x = x := by unfold qabs; simp only [hnn, if_false]
      rw [ha] at ht
      have hm : q * x = p * x := by omega
      have := Int.eq_of_mul_eq_mul_right hx hm
      rw [Int.mul_one]
      omega

/-- Zero slack forces `phi e = sgn (h e)` on the support of `h`. -/
theorem forced_sign {E : Type} (es : List E) (q : Int) (P h : E → Int)
    (bounded : ∀ e ∈ es, qabs (P e) ≤ q) (hs : slack es q P h = 0) :
    ∀ e ∈ es, h e ≠ 0 → P e = q * sgn (h e) := by
  intro e he hne
  have hz := eq_zero_of_sumOver_eq_zero es (fun e => term q (P e) (h e))
    (fun x hx => term_nonneg q (P x) (h x) (bounded x hx)) hs e he
  exact forced_sign_term q (P e) (h e) hz hne

theorem qabs_mul_sgn (q x : Int) (hq : 0 ≤ q) : qabs (q * sgn x) = q := by
  unfold sgn
  split
  · rw [Int.mul_neg, Int.mul_one, qabs_neg]
    unfold qabs; split <;> omega
  · rw [Int.mul_one]
    unfold qabs; split <;> omega

/-- Under the bound and zero slack, `q * |supp h| <= ||P||_1`. -/
theorem support_le_l1 {E : Type} (es : List E) (q : Int) (P h : E → Int)
    (bounded : ∀ e ∈ es, qabs (P e) ≤ q) (hs : slack es q P h = 0) :
    q * suppCount es h ≤ l1 es P := by
  unfold suppCount l1
  rw [← sumOver_mul_left]
  apply sumOver_le
  intro e he
  have hq : 0 ≤ q := Int.le_trans (qabs_nonneg _) (bounded e he)
  split
  · rw [Int.mul_zero]
    exact qabs_nonneg _
  · next hne =>
      rw [forced_sign es q P h bounded hs e he hne, qabs_mul_sgn q _ hq, Int.mul_one]
      exact Int.le_refl q

/-- Zero slack and a nonzero listed entry of `h` give `q <= ||P||_1`, that is
`||phi||_1 >= 1` for `q > 0`; no sup-norm bound is assumed. -/
theorem dual_mass_at_least_one {E : Type} (es : List E) (q : Int) (P h : E → Int)
    (hs : slack es q P h = 0) (hne : ∃ e ∈ es, h e ≠ 0) : q ≤ l1 es P := by
  obtain ⟨e0, he0, hx0⟩ := hne
  rw [slack_eq] at hs
  have hL : 0 < l1 es h := by
    have h1 := le_sumOver_of_mem es (fun e => qabs (h e)) (fun x _ => qabs_nonneg _) he0
    have h2 : qabs (h e0) ≠ 0 := by
      unfold qabs; split <;> omega
    have h3 := qabs_nonneg (h e0)
    unfold l1
    omega
  have hpair : pair es P h ≤ sumOver es (fun e => qabs (P e) * qabs (h e)) := by
    apply sumOver_le
    intro e _
    rw [← qabs_mul]
    exact le_qabs _
  have hhold : sumOver es (fun e => qabs (P e) * qabs (h e)) ≤
      sumOver es (fun e => qabs (P e) * l1 es h) := by
    apply sumOver_le
    intro e he
    exact Int.mul_le_mul_of_nonneg_left
      (le_sumOver_of_mem es (fun e => qabs (h e)) (fun x _ => qabs_nonneg _) he)
      (qabs_nonneg _)
  have hfac : sumOver es (fun e => qabs (P e) * l1 es h) = l1 es P * l1 es h := by
    have := sumOver_mul_left es (l1 es h) (fun e => qabs (P e))
    simp only [Int.mul_comm (l1 es h)] at this
    rw [this]
    rfl
  have hle : q * l1 es h ≤ l1 es P * l1 es h := by omega
  exact Int.le_of_mul_le_mul_right hle hL

/-! ## Cauchy gap and equal-norm trace gap over integer cochains -/

/-- Commutative-ring normal form followed by `omega` on the monomials. -/
macro "fs_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

def sumSq {E : Type} (es : List E) (a : E → Int) : Int :=
  sumOver es (fun e => a e * a e)

theorem gap_step (x y s t d : Int) :
    (x * x + s) * (y * y + t) - (x * y + d) * (x * y + d)
      = (s * t - d * d) + (x * x * t - (x * y * d + x * y * d) + s * (y * y)) := by
  fs_ring

theorem gap_cross (x y s t d : Int) :
    t * (x * x * t - (x * y * d + x * y * d) + s * (y * y))
      = (x * t - y * d) * (x * t - y * d) + y * y * (s * t - d * d) := by
  fs_ring

theorem cross_nonneg (x y s t d : Int) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hcs : 0 ≤ s * t - d * d) :
    0 ≤ (x * x + s) * (y * y + t) - (x * y + d) * (x * y + d) := by
  rw [gap_step]
  have hcross : 0 ≤ x * x * t - (x * y * d + x * y * d) + s * (y * y) := by
    by_cases ht0 : t = 0
    · subst ht0
      have hd := sq_nonneg d
      rw [Int.mul_zero] at hcs
      have hdd : d * d = 0 := by omega
      have hd0 : d = 0 := by
        rcases Int.mul_eq_zero.mp hdd with h | h <;> exact h
      subst hd0
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero]
      exact Int.mul_nonneg hs (sq_nonneg y)
    · have htpos : 0 < t := by omega
      have hm : 0 ≤ t * (x * x * t - (x * y * d + x * y * d) + s * (y * y)) := by
        rw [gap_cross]
        exact Int.add_nonneg (sq_nonneg _) (Int.mul_nonneg (sq_nonneg y) hcs)
      exact Int.nonneg_of_mul_nonneg_right hm htpos
  exact Int.add_nonneg hcs hcross

theorem sumSq_nonneg {E : Type} (es : List E) (a : E → Int) : 0 ≤ sumSq es a :=
  sumOver_nonneg es _ (fun e _ => sq_nonneg (a e))

/-- Integer Cauchy gap: `0 <= ||a||^2 ||b||^2 - <a, b>^2`. -/
theorem cauchy_gap_nonneg {E : Type} (es : List E) (a b : E → Int) :
    0 ≤ sumSq es a * sumSq es b - pair es a b * pair es a b := by
  induction es with
  | nil => simp only [sumSq, pair, sumOver_nil]; omega
  | cons e es ih =>
      simp only [sumSq, pair, sumOver_cons] at ih ⊢
      exact cross_nonneg (a e) (b e) _ _ _
        (sumSq_nonneg es a) (sumSq_nonneg es b) ih

theorem sumSq_sub {E : Type} (es : List E) (a b : E → Int) :
    sumSq es (fun e => a e - b e)
      = sumSq es a + sumSq es b - (pair es a b + pair es a b) := by
  induction es with
  | nil => simp only [sumSq, pair, sumOver_nil]; omega
  | cons e es ih =>
      simp only [sumSq, pair, sumOver_cons] at ih ⊢
      have hsq : (a e - b e) * (a e - b e)
          = a e * a e + b e * b e - (a e * b e + a e * b e) := by fs_ring
      rw [hsq, ih]
      omega

theorem sumSq_add {E : Type} (es : List E) (a b : E → Int) :
    sumSq es (fun e => a e + b e)
      = sumSq es a + sumSq es b + (pair es a b + pair es a b) := by
  induction es with
  | nil => simp only [sumSq, pair, sumOver_nil]; omega
  | cons e es ih =>
      simp only [sumSq, pair, sumOver_cons] at ih ⊢
      have hsq : (a e + b e) * (a e + b e)
          = a e * a e + b e * b e + (a e * b e + a e * b e) := by fs_ring
      rw [hsq, ih]
      omega

theorem equal_norm_product (n d : Int) :
    (n + n - (d + d)) * (n + n + (d + d)) = 4 * (n * n - d * d) := by
  have h : (n + n - (d + d)) * (n + n + (d + d))
      = (n * n - d * d) + (n * n - d * d) + (n * n - d * d) + (n * n - d * d) := by
    fs_ring
  omega

/-- Equal-norm trace gap identity:
`||a - b||^2 ||a + b||^2 = 4 (||a||^2 ||b||^2 - <a, b>^2)` when `||a||^2 = ||b||^2`. -/
theorem trace_gap_identity {E : Type} (es : List E) (a b : E → Int)
    (hq : sumSq es a = sumSq es b) :
    sumSq es (fun e => a e - b e) * sumSq es (fun e => a e + b e)
      = 4 * (sumSq es a * sumSq es b - pair es a b * pair es a b) := by
  rw [sumSq_sub, sumSq_add, hq]
  exact equal_norm_product _ _

/-! ## Invariance of the normalised weights (cross-multiplied) -/

theorem l1_neg {E : Type} (es : List E) (v : E → Int) :
    l1 es (fun e => -v e) = l1 es v := by
  unfold l1
  simp only [qabs_neg]

theorem l1_scale {E : Type} (es : List E) (c : Int) (v : E → Int) :
    l1 es (fun e => c * v e) = qabs c * l1 es v := by
  unfold l1
  simp only [qabs_mul]
  exact sumOver_mul_left es (qabs c) (fun e => qabs (v e))

theorem weight_sign_cross {E : Type} (es : List E) (v : E → Int) (x : E) :
    qabs (-v x) * l1 es v = qabs (v x) * l1 es (fun e => -v e) := by
  rw [l1_neg, qabs_neg]

theorem weight_scale_cross {E : Type} (es : List E) (c : Int) (v : E → Int) (x : E) :
    qabs (c * v x) * l1 es v = qabs (v x) * l1 es (fun e => c * v e) := by
  rw [l1_scale, qabs_mul, Int.mul_assoc, Int.mul_left_comm]

/-- Scaling by `|c| > 1` strictly increases a nonzero L1 mass. -/
theorem scale_increases_mass {E : Type} (es : List E) (c : Int) (v : E → Int)
    (hc : 1 < qabs c) (hv : 0 < l1 es v) : l1 es v < l1 es (fun e => c * v e) := by
  rw [l1_scale]
  have h := Int.mul_lt_mul_of_pos_right hc hv
  rw [Int.one_mul] at h
  exact h

/-! ## Negative fixtures -/

/-- Without the bound a slack term is negative. -/
theorem unbounded_term_negative : term 1 2 1 < 0 ∧ qabs 2 = 2 := by decide

def hTwo : Nat → Int := fun _ => 1
def pTwoZero : Nat → Int := fun e => if e = 0 then 2 else 0

/-- Without the bound, zero slack does not force the sign. -/
theorem unbounded_sign_not_forced :
    slack [0, 1] 1 pTwoZero hTwo = 0 ∧ pTwoZero 0 ≠ 1 * sgn (hTwo 0) := by decide

def hTwoOneOne : Nat → Int := fun e => if e = 0 then 2 else 1

/-- Without the bound, zero slack and `q = 1`, the support count 3 exceeds the mass 2. -/
theorem unbounded_support_exceeds_l1 :
    slack [0, 1, 2] 1 pTwoZero hTwoOneOne = 0 ∧ suppCount [0, 1, 2] hTwoOneOne = 3
      ∧ l1 [0, 1, 2] pTwoZero = 2 := by decide

/-- Off the support the sign is not forced. -/
theorem zero_entry_sign_free :
    slack [0] 1 (fun _ => 0) (fun _ => 0) = 0 ∧ (0 : Int) ≠ 1 * sgn 0 := by decide

/-- With positive slack the sign is not forced. -/
theorem positive_slack_sign_free :
    slack [0] 1 (fun _ => 0) (fun _ => 1) = 1 ∧ (0 : Int) ≠ 1 * sgn 1 := by decide

/-- With positive slack the mass can be zero. -/
theorem positive_slack_mass_zero :
    slack [0] 1 (fun _ => 0) (fun _ => 1) = 1 ∧ l1 [0] (fun _ => (0 : Int)) = 0 := by decide

/-- With a zero residual the mass can be zero. -/
theorem zero_residual_mass_zero :
    slack [0] 1 (fun _ => 0) (fun _ => 0) = 0 ∧ l1 [0] (fun _ => (0 : Int)) = 0 := by decide

def aOne : Nat → Int := fun _ => 1
def bZero : Nat → Int := fun _ => 0

/-- With unequal norms the trace gap identity fails. -/
theorem unequal_norm_trace_gap_fails :
    sumSq [0] aOne = 1 ∧ sumSq [0] bZero = 0
      ∧ sumSq [0] (fun e => aOne e - bZero e) * sumSq [0] (fun e => aOne e + bZero e) = 1
      ∧ 4 * (sumSq [0] aOne * sumSq [0] bZero - pair [0] aOne bZero * pair [0] aOne bZero)
          = 0 := by decide

/-- A rational witness `phi = (1, 1/2)` (`P = (2, 1)`, `q = 2`), outside the integer case,
has zero slack against `h = (3, 0)`: `phi` is `sgn` on the support and fractional off it,
with mass `3/2`. -/
theorem rational_witness_fixture :
    (∀ e ∈ [0, 1], qabs ((fun e => if e = 0 then (2 : Int) else 1) e) ≤ 2)
      ∧ slack [0, 1] 2 (fun e => if e = 0 then 2 else 1) (fun e => if e = 0 then 3 else 0) = 0
      ∧ l1 [0, 1] (fun e => if e = 0 then (2 : Int) else 1) = 3 := by decide

/-! ## Attained lower bounds -/

/-- `dual_mass_at_least_one` is attained: `q = 1`, `P = h = (1)`, `||P||_1 = q`. -/
theorem mass_bound_attained :
    slack [0] 1 (fun _ => 1) (fun _ => 1) = 0 ∧ l1 [0] (fun _ => (1 : Int)) = 1 := by decide

def hSupp : Nat → Int := fun e => if e = 0 then 2 else if e = 1 then -1 else 0
def pSupp : Nat → Int := fun e => if e = 0 then 2 else if e = 1 then -2 else 0

/-- `support_le_l1` is attained: `q = 2`, `P = q sgn h` on the support, zero off it. -/
theorem support_bound_attained :
    (∀ e ∈ [0, 1, 2], qabs (pSupp e) ≤ 2) ∧ slack [0, 1, 2] 2 pSupp hSupp = 0
      ∧ 2 * suppCount [0, 1, 2] hSupp = 4 ∧ l1 [0, 1, 2] pSupp = 4 := by decide

end WitnessedDifference.ForcedSignSlackness
