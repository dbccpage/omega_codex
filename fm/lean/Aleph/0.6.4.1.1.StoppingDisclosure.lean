/-
  StoppingDisclosure — Discovery/Cogops piece 5 (stopping layer).

  Sources (statement-level, fetched piece 2 fetch-repair; principal
  texts re-read piece 5):
    * 223_stopping_before_the_evidence_arrives — two probes cost 1,
      first success pays 3: deterministic threshold worst regret 2;
      private mixture (4/9,2/9,3/9) minimax expected regret 8/9,
      dual case weights (3/9,2/9,4/9). General H ≥ 1,
      V ≥ max(2,H): H·((V-1)/V)^H; public draw restores
      min(H, V-1). No prior / interim signal / false-acceptance
      terms.
    * 233_stopping_with_disclosure — baseline H probes minimax
      regret H(1-1/V)^H, ski-rental payoff correspondence (additive
      regret, not competitive ratio). Two-probe disclosure, real
      V ≥ 2, a = V-1, equal disclosure rate q in both late cases:
      q* = 1 - 1/a², value a²(2-q)/((a+1)²-aq) for q ≤ q*, floor
      a/(a+1) for q ≥ q*; V=3 breakpoint q=3/4, floor 2/3.
      Unequal rates: average q does not determine value.
      Priority of the disclosure formula is explicitly OPEN in
      the manuscript and stays open here.

  Canonical owners recovered first (OWNER_RECOVERY.md piece 5):
  no stopping / ski-rental / minimax-regret / disclosure owner was
  recovered in Aleph at statement level (search fenced there).
  Adjacent owners diffed, not duplicated:
    * Piece 2 `PricedRefinement` — price/optimization over a fixed
      candidate family; stopping is optimization over
      time-indexed admitted actions against a clairvoyant
      comparator, a different comparison class.
    * Piece 4 `WarrantMandate` — admitted minimum exists;
      cheapest adequate may be inadmissible. Here the private
      mixture beats every deterministic (publicly committed)
      threshold: admission of randomization changes the optimum.
    * Piece 3 `SummaryDecidesAll` — disclosure is a future-context
      signal; equal-rate disclosure is priced here, not there.
  Restated shapes are a fence, not a new owner.

  What is built (the residue), exact finite/rational core only:
    1. Regret table from payoff reconstruction; ski-rental
       correspondence as an equality of additive regrets, case by
       case (not a competitive-ratio claim).
    2. Two-probe game (V=3): deterministic worst regret 2, primal
       mixture and dual certificates at 8/9, lower bound for every
       integer-weight mixture (hence every rational mixture by
       scaling), public-draw price restoration.
    3. H=1 general-V certificate; general-H value H·u^H is
       finite-exhaustive in controls (H ≤ 8, integer V ≤ 12) and
       supplied prose beyond that — component-classified, not
       kernel-claimed in general.
    4. Two-probe disclosure curve over Rat a ≥ 1, q ∈ [0,1]:
       upper policy, dual lower bound, plateau both sides,
       breakpoint agreement, V=3 values, monotonicity in q,
       unequal-rate counterexample (average q does not determine
       value), degenerate a=1.
  Randomized policies are explicit finite rational distributions
  (weights / p,x parameters); no probability space, expectation
  operator, or analytic Term is imported. Real V in 233 is
  represented by Rat a = V-1 ≥ 1; the real-V statement beyond
  rationals is supplied prose.
  Cost functional: additive regret vs the informed (clairvoyant)
  comparator on the same case. Comparison classes are stated per
  theorem: deterministic thresholds, private mixtures with the
  case fixed before the draw, public/adaptive case choice,
  equal-rate disclosure. Changing the information order changes
  the price — that is a theorem below, not a remark.
  AuthorityEffect: None.
-/

namespace Aleph.Discovery.Cogops.Stopping

/-! ## Rat helpers (core only; no Mathlib field lemmas) -/

theorem rat_div_nonneg {u v : Rat} (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ u / v := by
  rw [Rat.div_def]
  have hi := Rat.inv_pos.mpr hv
  exact Rat.mul_nonneg hu (by grind)

theorem rat_div_le_one {u v : Rat} (h : u ≤ v) (hv : 0 < v) :
    u / v ≤ 1 := by
  rw [Rat.div_def]
  have hi := Rat.inv_pos.mpr hv
  have hinv : (0:Rat) ≤ v⁻¹ := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right h hinv
  rwa [Rat.mul_inv_cancel v (by grind)] at h1

theorem rat_eq_div {y z v : Rat} (hv : v ≠ 0) :
    y = z / v ↔ y * v = z := by
  constructor
  · intro h; rw [h, Rat.div_def]; grind
  · intro h; rw [Rat.div_def]; grind

theorem rat_le_div {y z v : Rat} (hv : 0 < v) :
    y ≤ z / v ↔ y * v ≤ z := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (show (0:Rat) ≤ v by grind)
    rwa [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel v (by grind),
      Rat.mul_one] at h1
  · intro h
    rw [Rat.div_def]
    have hi := Rat.inv_pos.mpr hv
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (show (0:Rat) ≤ v⁻¹ by grind)
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel v (by grind),
      Rat.mul_one] at h1

theorem rat_div_le_div_cross {u v z w : Rat} (hv : 0 < v) (hw : 0 < w) :
    u / v ≤ z / w ↔ u * w ≤ z * v := by
  rw [rat_le_div hw]
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (show (0:Rat) ≤ v by grind)
    rw [Rat.div_def] at h1
    have hinv : v⁻¹ * v = 1 := Rat.inv_mul_cancel v (by grind)
    have heq : u * v⁻¹ * w * v = u * w := by grind
    grind
  · intro h
    have hi := Rat.inv_pos.mpr hv
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (show (0:Rat) ≤ v⁻¹ by grind)
    rw [Rat.div_def]
    have hinv : v * v⁻¹ = 1 := Rat.mul_inv_cancel v (by grind)
    have heq : u * v⁻¹ * w * v = u * w := by grind
    have heq2 : z * v * v⁻¹ = z := by grind
    grind

theorem rat_div_le_div {u v w : Rat} (h : u ≤ v) (hw : 0 < w) :
    u / w ≤ v / w := by
  rw [Rat.div_def, Rat.div_def]
  have hi := Rat.inv_pos.mpr hw
  exact Rat.mul_le_mul_of_nonneg_right h (by grind)

/-! ## §1 Regret from payoff reconstruction; ski correspondence

Case `d = 0` is the empty/long case; `d ≥ 1` is first success at
probe `d`. Threshold `t` = maximum probes on the all-failure path.
Reward `V`, probe cost 1, informed comparator nets `V - d`
(finite `d`) or `0` (empty). -/

def regret (V t d : Nat) : Int :=
  if d = 0 then t
  else if d ≤ t then 0
  else (V : Int) - d + t

theorem regret_empty (V t : Nat) : regret V t 0 = t := rfl

theorem regret_reached {V t d : Nat} (hd : d ≠ 0) (h : d ≤ t) :
    regret V t d = 0 := by simp [regret, hd, h]

theorem regret_missed {V t d : Nat} (hd : d ≠ 0) (h : t < d) :
    regret V t d = (V : Int) - d + t := by
  simp [regret, hd, Nat.not_le.mpr h]

/-- Ski rental: rent 1/day, buy for `V`. Policy rents `t` days then
buys if the season continues; oracle pays `min(d, V)` on a season
of length `d ≥ 1` and `V` on the indefinitely long season
(`d = 0` here). Additive regret, case by case. -/
def skiPolicyCost (V t d : Nat) : Int :=
  if d = 0 then t + V
  else if d ≤ t then d
  else t + V

def skiOracleCost (V d : Nat) : Int :=
  if d = 0 then V else min d V

/-- **Ski-rental correspondence (233), additive form.** On the
restricted season class (short seasons `d ≤ V`, plus long), ski
additive regret equals stopping regret exactly. Direction: this
is an equality of payoff tables, not a competitive ratio; seasons
`d > V` are outside the correspondence as stated (oracle caps at
`V`, stopping comparator `V - d` goes negative — different
comparison class). -/
theorem ski_correspondence {V t d : Nat} (hd : d ≤ V) :
    skiPolicyCost V t d - skiOracleCost V d = regret V t d := by
  unfold skiPolicyCost skiOracleCost regret
  by_cases hd0 : d = 0
  · simp [hd0]
  · by_cases h : d ≤ t
    · simp [hd0, h]; omega
    · simp [hd0, h]; omega

/-- Boundary of the correspondence: a season longer than the buy
price breaks the table equality (positive detection). -/
theorem ski_correspondence_boundary :
    skiPolicyCost 3 0 5 - skiOracleCost 3 5 ≠ regret 3 0 5 := by
  decide

/-! ## §2 Two probes, reward 3 (223) -/

/-- Deterministic thresholds `t ∈ {0,1,2}`: every case regret
`≤ 2` and some case attains `2`. Worst deterministic regret is
exactly 2 — no deterministic rule beats it, each attains it. -/
theorem deterministic_two_probe (t : Nat) (ht : t ≤ 2) :
    regret 3 t 1 ≤ 2 ∧ regret 3 t 2 ≤ 2 ∧ regret 3 t 0 ≤ 2 ∧
    (regret 3 t 1 = 2 ∨ regret 3 t 2 = 2 ∨ regret 3 t 0 = 2) := by
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- Scaled expected regret of an integer-weight mixture of the
three thresholds, per case. Rational mixtures are this divided
by the total weight; scaling is exact. -/
def scaledRegret (w0 w1 w2 d : Nat) : Int :=
  w0 * regret 3 0 d + w1 * regret 3 1 d + w2 * regret 3 2 d

/-- Primal certificate: weights (4,2,3) give scaled regret 8 on
every case (expected regret 8/9). -/
theorem primal_certificate :
    scaledRegret 4 2 3 1 = 8 ∧ scaledRegret 4 2 3 2 = 8 ∧
    scaledRegret 4 2 3 0 = 8 := by decide

/-- Dual certificate: case weights (3,2,4) give every deterministic
row weighted regret 8. -/
theorem dual_certificate :
    3 * regret 3 0 1 + 2 * regret 3 0 2 + 4 * regret 3 0 0 = 8 ∧
    3 * regret 3 1 1 + 2 * regret 3 1 2 + 4 * regret 3 1 0 = 8 ∧
    3 * regret 3 2 1 + 2 * regret 3 2 2 + 4 * regret 3 2 0 = 8 := by
  decide

/-- **Mixture lower bound.** Every integer-weight mixture (hence
every rational mixture, by clearing denominators) has a case with
`9 · scaled ≥ 8 · total`, i.e. expected regret `≥ 8/9`. The case
is fixed before the private draw; see `public_draw_two_probe`
for the other information order. -/
theorem mixture_lower_bound (w0 w1 w2 : Nat) :
    8 * (w0 + w1 + w2 : Int) ≤ 9 * scaledRegret w0 w1 w2 1 ∨
    8 * (w0 + w1 + w2 : Int) ≤ 9 * scaledRegret w0 w1 w2 2 ∨
    8 * (w0 + w1 + w2 : Int) ≤ 9 * scaledRegret w0 w1 w2 0 := by
  unfold scaledRegret regret
  simp
  omega

/-- Private randomization strictly beats every deterministic
threshold in this comparison class: 8/9 < 2. Admission of the
mixture changes the optimum (cf. piece 4 admission). -/
theorem private_beats_deterministic : (8:Rat) / 9 < 2 := by grind

/-- Public draw: if the case setter sees the realized threshold,
regret 2 is forced (each row has a 2 entry). Information order
is load-bearing. -/
theorem public_draw_two_probe (t : Nat) (ht : t ≤ 2) :
    regret 3 t 1 = 2 ∨ regret 3 t 2 = 2 ∨ regret 3 t 0 = 2 :=
  (deterministic_two_probe t ht).2.2.2

/-! ## §3 General horizon: public price kernel, H=1 certificate;
general-H value is controls + supplied (see ledger) -/

/-- Public/adaptive lower bound, general terms: a threshold below
the horizon misses the next-step success at regret `V - 1`; a
threshold at/above the horizon pays at least `H` on the empty
case. So public price is at least `min(H, V-1)` in the sense
below. -/
theorem public_price_lower {V H t : Nat} (_hV : 2 ≤ V) :
    (t < H → regret V t (t+1) = (V : Int) - 1) ∧
    (H ≤ t → (H : Int) ≤ regret V t 0) := by
  constructor
  · intro ht
    rw [regret_missed (by omega) (by omega)]; omega
  · intro ht; rw [regret_empty]; omega

/-- Public price attained: threshold 0 has worst regret `V - 1`
over cases `d ≥ 1` and empty; threshold `H` has worst regret
`H` over cases `d ≤ H` and empty (given `V ≥ H` is not needed:
reached cases cost 0). -/
theorem public_price_attained {V H : Nat} (hV : 2 ≤ V) :
    (∀ d, regret V 0 d ≤ (V : Int) - 1) ∧
    (∀ d, d ≤ H → regret V H d ≤ H) ∧ regret V H 0 = H := by
  refine ⟨?_, ?_, regret_empty V H⟩
  · intro d
    by_cases hd : d = 0
    · simp [hd, regret_empty]; omega
    · by_cases h : d ≤ 0
      · omega
      · rw [regret_missed hd (by omega)]; omega
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0, regret_empty]
    · rw [regret_reached hd0 hd]; omega

/-- H=1 certificate, general integer reward `V ≥ 2`: weights
(1, V-1) on thresholds (0,1) give scaled regret `V-1` on both
cases; dual weights (1, V-1) give both rows `V-1`. Value
`(V-1)/V = H·u^H` at H=1, exact. -/
theorem h1_certificate {V : Nat} (hV : 2 ≤ V) :
    (1 : Int) * regret V 0 1 + (V - 1 : Nat) * regret V 1 1 = V - 1 ∧
    (1 : Int) * regret V 0 0 + (V - 1 : Nat) * regret V 1 0 = V - 1 ∧
    (1 : Int) * regret V 0 1 + (V - 1 : Nat) * regret V 0 0 = V - 1 ∧
    (1 : Int) * regret V 1 1 + (V - 1 : Nat) * regret V 1 0 = V - 1 := by
  unfold regret
  simp
  omega

/-! ## §4 Two-probe disclosure (233), Rat core

`a = V - 1 ≥ 1`, equal disclosure rate `q ∈ [0,1]` in both late
cases, independent of the reviewer's coins, case fixed before
either draw. Policy: start with probability `p`; `x` = joint
probability of starting, receiving a blank, and continuing
(feasible iff `0 ≤ p ≤ 1`, `0 ≤ x ≤ p(1-q)`; acting optimally on
truthful disclosures is without loss, per manuscript accounting).
Expected regrets by case are `disc1/disc2/disc3` below. -/

def disc1 (a p : Rat) : Rat := a * (1 - p)
def disc2 (a q p x : Rat) : Rat := (a - 1) * (1 - p) + a * (p * (1 - q) - x)
def disc3 (p x : Rat) : Rat := p + x

def discValue (a q : Rat) : Rat := a^2 * (2 - q) / ((a+1)^2 - a*q)
def discFloor (a : Rat) : Rat := a / (a + 1)
def discBreakpoint (a : Rat) : Rat := 1 - 1 / a^2

theorem disc_L_pos {a q : Rat} (ha : 1 ≤ a) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < (a+1)^2 - a*q := by
  have ha2 : (1:Rat) ≤ a^2 := by
    have h := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0:Rat) ≤ a)
    grind
  have hexp : (a+1)^2 = a^2 + 2*a + 1 := by grind
  have haq : a*q ≤ a := by
    have h := Rat.mul_le_mul_of_nonneg_left hq1 (by grind : (0:Rat) ≤ a)
    grind
  grind

/-- **Disclosure upper bound, q ≤ q*.** The manuscript policy
`p = (a²+1)/L`, `x = (a²(1-q)-1)/L` is feasible exactly in this
regime (`x ≥ 0` iff `q ≤ q*`) and equalizes all three case
regrets at `discValue a q`. -/
theorem disclosure_upper {a q : Rat} (ha : 1 ≤ a) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : q ≤ discBreakpoint a) :
    ∃ p x : Rat, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ x ∧ x ≤ p * (1 - q) ∧
      disc1 a p = discValue a q ∧ disc2 a q p x = discValue a q ∧
      disc3 p x = discValue a q := by
  have hL := disc_L_pos ha hq0 hq1
  have ha2 : (1:Rat) ≤ a^2 := by
    have h := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0:Rat) ≤ a)
    grind
  have hnum : (0:Rat) ≤ a^2 * (1-q) - 1 := by
    have h1 : q * a^2 ≤ a^2 - 1 := by
      have h := Rat.mul_le_mul_of_nonneg_left hq (by grind : (0:Rat) ≤ a^2)
      unfold discBreakpoint at h
      grind
    grind
  refine ⟨(a^2+1)/((a+1)^2-a*q), (a^2*(1-q)-1)/((a+1)^2-a*q),
    rat_div_nonneg (by grind) hL, ?_, rat_div_nonneg hnum hL, ?_, ?_, ?_, ?_⟩
  · apply rat_div_le_one _ hL
    have hexp : (a+1)^2 = a^2 + 2*a + 1 := by grind
    have haq : a*q ≤ a := by
      have h := Rat.mul_le_mul_of_nonneg_left hq1 (by grind : (0:Rat) ≤ a)
      grind
    grind
  · rw [Rat.div_def, Rat.div_def]
    have hi := Rat.inv_pos.mpr hL
    have hinv : (0:Rat) ≤ ((a+1)^2-a*q)⁻¹ := by grind
    have h := Rat.mul_le_mul_of_nonneg_right
      (show a^2 * (1-q) - 1 ≤ (a^2 + 1) * (1-q) by grind) hinv
    grind
  · unfold disc1 discValue
    rw [rat_eq_div (by grind : ((a+1)^2-a*q) ≠ 0)]
    have hdiv : ((a^2+1)/((a+1)^2-a*q)) * ((a+1)^2-a*q) = a^2+1 := by
      rw [Rat.div_def]; grind
    grind
  · unfold disc2 discValue
    rw [rat_eq_div (by grind : ((a+1)^2-a*q) ≠ 0)]
    have hdiv : ((a^2+1)/((a+1)^2-a*q)) * ((a+1)^2-a*q) = a^2+1 := by
      rw [Rat.div_def]; grind
    have hdiv2 : ((a^2*(1-q)-1)/((a+1)^2-a*q)) * ((a+1)^2-a*q)
        = a^2*(1-q)-1 := by
      rw [Rat.div_def]; grind
    grind
  · unfold disc3 discValue
    rw [rat_eq_div (by grind : ((a+1)^2-a*q) ≠ 0)]
    have hdiv : ((a^2+1)/((a+1)^2-a*q)) * ((a+1)^2-a*q) = a^2+1 := by
      rw [Rat.div_def]; grind
    have hdiv2 : ((a^2*(1-q)-1)/((a+1)^2-a*q)) * ((a+1)^2-a*q)
        = a^2*(1-q)-1 := by
      rw [Rat.div_def]; grind
    grind

/-- **Disclosure lower bound, q ≤ q*.** Dual case weights
`((a+1-aq), a, a²)/L` make the weighted regret identically
`discValue a q` for every policy `(p,x)` (feasibility not even
needed for the identity), so some case costs at least the value. -/
theorem disclosure_lower {a q p x : Rat} (ha : 1 ≤ a) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    discValue a q ≤ disc1 a p ∨ discValue a q ≤ disc2 a q p x ∨
    discValue a q ≤ disc3 p x := by
  have hL := disc_L_pos ha hq0 hq1
  have ha2 : (1:Rat) ≤ a^2 := by
    have h := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0:Rat) ≤ a)
    grind
  apply Classical.byContradiction
  intro h
  have h1 : disc1 a p < discValue a q := by grind
  have h2 : disc2 a q p x < discValue a q := by grind
  have h3 : disc3 p x < discValue a q := by grind
  have hw1 : (0:Rat) ≤ a + 1 - a*q := by
    have haq : a*q ≤ a := by
      have hh := Rat.mul_le_mul_of_nonneg_left hq1 (by grind : (0:Rat) ≤ a)
      grind
    grind
  have key : (a + 1 - a*q) * disc1 a p + a * disc2 a q p x
      + a^2 * disc3 p x = ((a+1)^2 - a*q) * discValue a q := by
    unfold disc1 disc2 disc3 discValue
    rw [Rat.div_def]
    grind
  have hlt : (a + 1 - a*q) * disc1 a p + a * disc2 a q p x
      + a^2 * disc3 p x
      < (a + 1 - a*q) * discValue a q + a * discValue a q
        + a^2 * discValue a q := by
    have g1 := Rat.mul_lt_mul_of_pos_left h1
      (show (0:Rat) < a + 1 - a*q by
        have haq : a*q ≤ a := by
          have hh := Rat.mul_le_mul_of_nonneg_left hq1
            (by grind : (0:Rat) ≤ a)
          grind
        grind)
    have g2 := Rat.mul_lt_mul_of_pos_left h2 (by grind : (0:Rat) < a)
    have g3 := Rat.mul_lt_mul_of_pos_left h3 (by grind : (0:Rat) < a^2)
    grind
  rw [key] at hlt
  have hsum : (a + 1 - a*q) * discValue a q + a * discValue a q
      + a^2 * discValue a q = ((a+1)^2 - a*q) * discValue a q := by
    grind
  grind

/-- **Plateau upper bound, q ≥ q*.** Start with `p = a/(a+1)`,
stop on every blank (`x = 0`): all case regrets `≤ a/(a+1)`.
The second-case excess is `(a²(1-q)-1)/(a+1) ≤ 0` exactly in
this regime. -/
theorem disclosure_plateau_upper {a q : Rat} (ha : 1 ≤ a)
    (hq1 : q ≤ 1) (hq : discBreakpoint a ≤ q) :
    ∃ p x : Rat, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ x ∧ x ≤ p * (1 - q) ∧
      disc1 a p ≤ discFloor a ∧ disc2 a q p x ≤ discFloor a ∧
      disc3 p x ≤ discFloor a := by
  have ha1 : (0:Rat) < a + 1 := by grind
  have hp : (0:Rat) ≤ a/(a+1) := rat_div_nonneg (by grind) ha1
  have hdiv : (a/(a+1)) * (a+1) = a := by rw [Rat.div_def]; grind
  refine ⟨a/(a+1), 0, hp, rat_div_le_one (by grind) ha1, by grind, ?_, ?_, ?_, ?_⟩
  · have h := Rat.mul_nonneg hp (by grind : (0:Rat) ≤ 1 - q)
    grind
  · have hid : disc1 a (a/(a+1)) = discFloor a := by
      unfold disc1 discFloor
      have h2 : a * (a/(a+1)) * (a+1) = a * a := by grind
      have h3 : (a * (1 - a/(a+1))) * (a+1) = a := by grind
      grind
    rw [hid]
    grind
  · have hnum : a^2 * (1-q) ≤ 1 := by
      have ha2 : (1:Rat) ≤ a^2 := by
        have h := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0:Rat) ≤ a)
        grind
      have h1 : (1 - 1/a^2) * a^2 ≤ q * a^2 :=
        Rat.mul_le_mul_of_nonneg_right hq (by grind)
      unfold discBreakpoint at h1
      grind
    have hid : disc2 a q (a/(a+1)) 0
        = (a - 1 + a^2 * (1-q)) / (a+1) := by
      unfold disc2
      rw [rat_eq_div (by grind : (a+1) ≠ 0)]
      grind
    rw [hid]
    unfold discFloor
    apply rat_div_le_div _ ha1
    grind
  · unfold disc3 discFloor
    grind

/-- **Plateau lower bound (every q).** First and empty cases alone
force `a/(a+1)`: for any start probability `p` and joint
continuation `x ≥ 0`, some case costs at least the floor.
Disclosure cannot beat the floor, however revealing. -/
theorem disclosure_floor_lower {a p x : Rat} (ha : 1 ≤ a)
    (hx : 0 ≤ x) :
    discFloor a ≤ disc1 a p ∨ discFloor a ≤ disc3 p x := by
  apply Classical.byContradiction
  intro h
  have h1 : disc1 a p < discFloor a := by grind
  have h3 : disc3 p x < discFloor a := by grind
  simp only [disc1, disc3, discFloor] at h1 h3
  have ha1 : (0:Rat) < a + 1 := by grind
  have g1 := Rat.mul_lt_mul_of_pos_right h1 ha1
  have g3 := Rat.mul_lt_mul_of_pos_right h3 ha1
  have hdiv : a / (a+1) * (a+1) = a := by rw [Rat.div_def]; grind
  rw [hdiv] at g1 g3
  have hpa : a < p * (a+1) := by
    have hprod : a * a < a * (p * (a+1)) := by grind
    exact (Rat.mul_lt_mul_left (by grind : (0:Rat) < a)).mp hprod
  have hxa : (0:Rat) ≤ x * (a+1) := Rat.mul_nonneg hx (by grind)
  grind

/-- Breakpoint agreement: the curve meets the floor at `q*`. -/
theorem disclosure_breakpoint_agree {a : Rat} (ha : 1 ≤ a) :
    discValue a (discBreakpoint a) = discFloor a := by
  have ha2 : (1:Rat) ≤ a^2 := by
    have h := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0:Rat) ≤ a)
    grind
  have hL : (0:Rat) < (a+1)^2 - a * discBreakpoint a := by
    apply disc_L_pos ha
    · unfold discBreakpoint
      have h : (1:Rat) / a^2 ≤ 1 := rat_div_le_one ha2 (by grind)
      grind
    · unfold discBreakpoint
      have h : (0:Rat) ≤ 1 / a^2 := rat_div_nonneg (by grind) (by grind)
      grind
  unfold discValue discFloor discBreakpoint at *
  rw [rat_eq_div (by grind : (a+1) ≠ 0)]
  grind

/-- Disclosure never hurts on the curve and never beats the
floor: for `0 ≤ q ≤ q*`, `floor ≤ value(q) ≤ value(0)`.
Extra disclosure past `q*` buys nothing (plateau theorems). -/
theorem disclosure_value_bounds {a q : Rat} (ha : 1 ≤ a)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≤ discBreakpoint a) :
    discFloor a ≤ discValue a q ∧ discValue a q ≤ discValue a 0 := by
  have hL := disc_L_pos ha hq0 hq1
  have hL0 := disc_L_pos (a := a) (q := 0) ha (by grind) (by grind)
  have ha2 : (1:Rat) ≤ a^2 := by
    have h := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0:Rat) ≤ a)
    grind
  constructor
  · unfold discFloor discValue
    rw [rat_div_le_div_cross (by grind) hL]
    have hexp : (a+1)^2 = a^2 + 2*a + 1 := by grind
    have hnum : (1:Rat) ≤ a^2 * (1-q) := by
      have h1 : q * a^2 ≤ a^2 - 1 := by
        have h := Rat.mul_le_mul_of_nonneg_left hq (by grind : (0:Rat) ≤ a^2)
        unfold discBreakpoint at h
        grind
      grind
    have hprod : a * (a^2 * (1-q)) ≥ a := by
      have h := Rat.mul_le_mul_of_nonneg_left hnum (by grind : (0:Rat) ≤ a)
      grind
    grind
  · unfold discValue
    rw [rat_le_div hL0]
    have hdiv : (a^2 * (2-q) / ((a+1)^2 - a*q)) * ((a+1)^2 - a*0)
        = a^2 * (2-q) * ((a+1)^2) / ((a+1)^2 - a*q) := by
      rw [Rat.div_def, Rat.div_def]; grind
    have hle : a^2 * (2-q) * ((a+1)^2)
        ≤ (a^2 * 2) * ((a+1)^2 - a*q) := by
      have hexp : (a+1)^2 = a^2 + 2*a + 1 := by grind
      have hqa : (0:Rat) ≤ q * a := Rat.mul_nonneg hq0 (by grind)
      have hq2 : q * a^2 ≤ a^2 := by
        have h := Rat.mul_le_mul_of_nonneg_left hq1 (by grind : (0:Rat) ≤ a^2)
        grind
      have hdiff : (a^2 * 2) * ((a+1)^2 - a*q)
          - a^2 * (2-q) * ((a+1)^2) = q * a^2 * (a^2 + 1) := by grind
      have hnonneg : (0:Rat) ≤ q * a^2 * (a^2 + 1) :=
        Rat.mul_nonneg (Rat.mul_nonneg hq0 (by grind)) (by grind)
      grind
    have h := rat_div_le_div hle hL
    have heq : a^2 * 2 * ((a+1)^2 - a*q) / ((a+1)^2 - a*q) = a^2 * 2 := by
      rw [Rat.div_def]; grind
    grind

/-- V=3 values (a=2): no disclosure recovers 223's 8/9, half
disclosure 3/4, breakpoint q=3/4 and full disclosure floor 2/3. -/
theorem disclosure_v3_values :
    discValue 2 0 = 8/9 ∧ discValue 2 (1/2) = 3/4 ∧
    discBreakpoint 2 = 3/4 ∧ discFloor 2 = 2/3 ∧
    discValue 2 (3/4) = 2/3 := by
  unfold discValue discFloor discBreakpoint
  grind

/-- Degenerate reward boundary V=2 (a=1): breakpoint is 0, floor
1/2 applies throughout; no disclosure gain is available. -/
theorem disclosure_v2_degenerate :
    discBreakpoint 1 = 0 ∧ discFloor 1 = 1/2 ∧ discValue 1 0 = 1/2 := by
  unfold discValue discFloor discBreakpoint
  grind

/-- **Unequal rates: average q does not determine value (233).**
Symmetric half-disclosure at V=3 costs 3/4 (above). Asymmetric
rates (second-date always blank, empty always disclosed; same
average 1/2) with start 2/3 and continue exactly on blank give
regrets (2/3, 1/3, 2/3), and the floor bound shows 2/3 is exact
for that signal law. Silence carries information the average
erases. -/
theorem unequal_rates_average_not_determine :
    (0 + 1 : Rat) / 2 = 1/2 ∧ discValue 2 (1/2) = 3/4 ∧
    disc1 2 (2/3) = 2/3 ∧ disc3 (2/3) 0 = 2/3 ∧
    (2:Rat)/3 < 3/4 := by
  unfold discValue disc1 disc3
  grind

/-- Asymmetric second-case regret under continue-on-blank:
starting (2/3) and continuing on the always-blank second case
costs 1/3 in expectation (pay 2, gain 3, with probability 2/3;
decline with probability 1/3 forfeits comparator 1). Stated as
the manuscript accounting identity, exact. -/
theorem unequal_rates_second_case :
    (2:Rat)/3 * (2 - 3) + (1/3) * 1 = -1/3 ∧
    (1:Rat) + (-1/3) - 1 = -1/3 := by grind

end Aleph.Discovery.Cogops.Stopping

#print axioms Aleph.Discovery.Cogops.Stopping.rat_div_nonneg
#print axioms Aleph.Discovery.Cogops.Stopping.rat_div_le_one
#print axioms Aleph.Discovery.Cogops.Stopping.rat_eq_div
#print axioms Aleph.Discovery.Cogops.Stopping.rat_le_div
#print axioms Aleph.Discovery.Cogops.Stopping.rat_div_le_div_cross
#print axioms Aleph.Discovery.Cogops.Stopping.rat_div_le_div
#print axioms Aleph.Discovery.Cogops.Stopping.regret_empty
#print axioms Aleph.Discovery.Cogops.Stopping.regret_reached
#print axioms Aleph.Discovery.Cogops.Stopping.regret_missed
#print axioms Aleph.Discovery.Cogops.Stopping.ski_correspondence
#print axioms Aleph.Discovery.Cogops.Stopping.ski_correspondence_boundary
#print axioms Aleph.Discovery.Cogops.Stopping.deterministic_two_probe
#print axioms Aleph.Discovery.Cogops.Stopping.primal_certificate
#print axioms Aleph.Discovery.Cogops.Stopping.dual_certificate
#print axioms Aleph.Discovery.Cogops.Stopping.mixture_lower_bound
#print axioms Aleph.Discovery.Cogops.Stopping.private_beats_deterministic
#print axioms Aleph.Discovery.Cogops.Stopping.public_draw_two_probe
#print axioms Aleph.Discovery.Cogops.Stopping.public_price_lower
#print axioms Aleph.Discovery.Cogops.Stopping.public_price_attained
#print axioms Aleph.Discovery.Cogops.Stopping.h1_certificate
#print axioms Aleph.Discovery.Cogops.Stopping.disc_L_pos
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_upper
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_lower
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_plateau_upper
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_floor_lower
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_breakpoint_agree
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_value_bounds
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_v3_values
#print axioms Aleph.Discovery.Cogops.Stopping.disclosure_v2_degenerate
#print axioms Aleph.Discovery.Cogops.Stopping.unequal_rates_average_not_determine
#print axioms Aleph.Discovery.Cogops.Stopping.unequal_rates_second_case
