import Init.Data.List.OfFn
import Init.Data.Rat.Lemmas

namespace WeightedProfileDefect

def RationalDefect {P : Type} (cost : P → Rat) : List P → Rat
  | [] => 0
  | p :: rest => cost p + RationalDefect cost rest

theorem rational_defect_mono {P : Type} (lower cost : P → Rat) (required : List P)
    (bounded : ∀ p ∈ required, lower p ≤ cost p) :
    RationalDefect lower required ≤ RationalDefect cost required := by
  induction required with
  | nil => exact Rat.le_refl
  | cons p rest ih =>
    have first := bounded p List.mem_cons_self
    have tail := ih (fun q member => bounded q (List.mem_cons_of_mem p member))
    exact Rat.le_trans (Rat.add_le_add_right.mpr first) (Rat.add_le_add_left.mpr tail)

theorem rational_defect_nonneg {P : Type} (cost : P → Rat) (required : List P)
    (nonneg : ∀ p ∈ required, 0 ≤ cost p) : 0 ≤ RationalDefect cost required := by
  induction required with
  | nil => exact Rat.le_refl
  | cons p rest ih =>
    exact Rat.add_nonneg (nonneg p List.mem_cons_self)
      (ih (fun q member => nonneg q (List.mem_cons_of_mem p member)))

theorem rational_defect_zero_iff {P : Type} (cost : P → Rat) (required : List P)
    (nonneg : ∀ p ∈ required, 0 ≤ cost p) :
    RationalDefect cost required = 0 ↔ ∀ p ∈ required, cost p = 0 := by
  induction required with
  | nil => simp [RationalDefect]
  | cons p rest ih =>
    have restNonneg (q) (member : q ∈ rest) := nonneg q (List.mem_cons_of_mem p member)
    rw [RationalDefect]
    constructor
    · intro zero
      have headLe : cost p ≤ cost p + RationalDefect cost rest := by
        simpa only [Rat.add_zero] using Rat.add_le_add_left.mpr
          (rational_defect_nonneg cost rest restNonneg)
      rw [zero] at headLe
      have headZero := Rat.le_antisymm headLe (nonneg p List.mem_cons_self)
      have tailZero : RationalDefect cost rest = 0 := by simpa [headZero, Rat.zero_add] using zero
      intro q member
      rcases List.mem_cons.mp member with rfl | later
      · exact headZero
      · exact (ih restNonneg).mp tailZero q later
    · intro zero
      rw [zero p List.mem_cons_self, (ih restNonneg).mpr (fun q member =>
        zero q (List.mem_cons_of_mem p member)), Rat.zero_add]

def ProfileL1 {d : Nat} (a b : Fin d → Rat) : Rat :=
  RationalDefect (fun i => (a i - b i).abs) (List.ofFn (fun i => i))

theorem profile_l1_nonneg {d : Nat} (a b : Fin d → Rat) : 0 ≤ ProfileL1 a b :=
  rational_defect_nonneg _ _ (fun _ _ => Rat.abs_nonneg)

theorem profile_l1_zero_iff {d : Nat} (a b : Fin d → Rat) : ProfileL1 a b = 0 ↔ a = b := by
  rw [ProfileL1, rational_defect_zero_iff _ _ (fun _ _ => Rat.abs_nonneg)]
  constructor
  · intro zero
    funext i
    have gap := Rat.abs_eq_zero_iff.mp (zero i (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have same := congrArg (fun v => v + b i) gap
    simpa only [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] using same
  · intro same i _
    rw [same, Rat.sub_eq_add_neg, Rat.add_neg_cancel, Rat.abs_zero]

theorem weighted_profile_defect_zero {P : Type} {d : Nat} (weight : P → Rat)
    (before after : P → Fin d → Rat) (required : List P)
    (nonneg : ∀ p ∈ required, 0 ≤ weight p) :
    RationalDefect (fun p => weight p * ProfileL1 (before p) (after p)) required = 0 ↔
      ∀ p ∈ required, weight p = 0 ∨ before p = after p := by
  rw [rational_defect_zero_iff _ _ (fun p member =>
    Rat.mul_nonneg (nonneg p member) (profile_l1_nonneg _ _))]
  simp only [Rat.mul_eq_zero, profile_l1_zero_iff]

theorem weighted_indicator_defect_zero {P : Type} (weight : P → Rat) (bad : P → Bool)
    (required : List P) (nonneg : ∀ p ∈ required, 0 ≤ weight p) :
    RationalDefect (fun p => if bad p then weight p else 0) required = 0 ↔
      ∀ p ∈ required, weight p = 0 ∨ bad p = false := by
  rw [rational_defect_zero_iff _ _ (fun p member => by
    cases bad p <;> simp [nonneg p member])]
  apply forall_congr'
  intro p
  cases bad p <;> simp

theorem profile_l1_symm {d : Nat} (a b : Fin d → Rat) : ProfileL1 a b = ProfileL1 b a := by
  unfold ProfileL1
  congr 1
  funext i
  rw [← Rat.neg_sub (a i) (b i), Rat.abs_neg]

theorem two_profiles_fixed_mismatch_cost {d : Nat} (a b : Fin d → Rat) (x y : Bool) :
    ProfileL1 (if x then b else a) (if y then b else a) =
      if x = y then 0 else ProfileL1 a b := by
  cases x <;> cases y
  · exact (profile_l1_zero_iff a a).mpr rfl
  · rfl
  · exact profile_l1_symm b a
  · exact (profile_l1_zero_iff b b).mpr rfl

#print axioms rational_defect_mono
#print axioms rational_defect_nonneg
#print axioms rational_defect_zero_iff
#print axioms profile_l1_nonneg
#print axioms profile_l1_zero_iff
#print axioms weighted_profile_defect_zero
#print axioms weighted_indicator_defect_zero
#print axioms profile_l1_symm
#print axioms two_profiles_fixed_mismatch_cost

end WeightedProfileDefect

namespace ProbabilisticGluing

open WeightedProfileDefect

def Normalized {A : Type} (assignments : List A) (q : A → Rat) : Prop :=
  (∀ a ∈ assignments, 0 ≤ q a) ∧ RationalDefect q assignments = 1

def marginal {A C : Type} (assignments : List A) (matrix : C → A → Rat)
    (q : A → Rat) (cell : C) : Rat :=
  RationalDefect (fun a => matrix cell a * q a) assignments

def repair {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat) (q : A → Rat) : Rat :=
  RationalDefect (fun c => (marginal assignments matrix q c - target c).abs) cells

def PositiveExtension {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat) : Prop :=
  ∃ q, Normalized assignments q ∧ ∀ c ∈ cells, marginal assignments matrix q c = target c

theorem repair_nonnegative {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat) (q : A → Rat) :
    0 ≤ repair assignments cells matrix target q :=
  rational_defect_nonneg _ _ (fun _ _ => Rat.abs_nonneg)

theorem repair_zero_iff_marginals_match {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat) (q : A → Rat) :
    repair assignments cells matrix target q = 0 ↔
      ∀ c ∈ cells, marginal assignments matrix q c = target c := by
  unfold repair
  rw [rational_defect_zero_iff _ _ (fun _ _ => Rat.abs_nonneg)]
  constructor
  · intro h c present
    have zero := Rat.abs_eq_zero_iff.mp (h c present)
    grind
  · intro h c present
    rw [h c present]
    simp [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

theorem attained_minimum_zero_iff_extension {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat)
    (q : A → Rat) (feasible : Normalized assignments q)
    (optimum : ∀ p, Normalized assignments p →
      repair assignments cells matrix target q ≤ repair assignments cells matrix target p) :
    repair assignments cells matrix target q = 0 ↔ PositiveExtension assignments cells matrix target := by
  constructor
  · intro zero
    exact ⟨q, feasible, (repair_zero_iff_marginals_match _ _ _ _ _).mp zero⟩
  · rintro ⟨p, normalized, law⟩
    have zero := (repair_zero_iff_marginals_match _ _ _ _ _).mpr law
    have upper := optimum p normalized
    exact Rat.le_antisymm (zero ▸ upper) (repair_nonnegative _ _ _ _ _)

theorem absolute_rows_iff {error bound : Rat} :
    (∃ upper lower : Rat, 0 ≤ upper ∧ 0 ≤ lower ∧
      error - bound + upper = 0 ∧ -error - bound + lower = 0) ↔ error.abs ≤ bound := by
  constructor
  · rintro ⟨upper, lower, upperPos, lowerPos, first, second⟩
    rcases (Rat.le_total : 0 ≤ error ∨ error ≤ 0) with pos | neg
    · rw [Rat.abs_of_nonneg pos]
      grind
    · rw [Rat.abs_of_nonpos neg]
      grind
  · intro bounds
    have one : error ≤ bound := by
      rcases (Rat.le_total : 0 ≤ error ∨ error ≤ 0) with pos | neg
      · rwa [Rat.abs_of_nonneg pos] at bounds
      · rw [Rat.abs_of_nonpos neg] at bounds
        grind
    have two : -error ≤ bound := by
      rcases (Rat.le_total : 0 ≤ error ∨ error ≤ 0) with pos | neg
      · rw [Rat.abs_of_nonneg pos] at bounds
        grind
      · rwa [Rat.abs_of_nonpos neg] at bounds
    refine ⟨bound - error, bound + error, ?_, ?_, ?_, ?_⟩ <;> grind

def SlackRows {C : Type} (cells : List C) (error t u v : C → Rat) (budget : Rat) : Prop :=
  RationalDefect t cells = budget ∧
    ∀ c ∈ cells, 0 ≤ t c ∧ 0 ≤ u c ∧ 0 ≤ v c ∧
      error c - t c + u c = 0 ∧ -error c - t c + v c = 0

theorem feasible_rows_bound_repair {C : Type} (cells : List C) (error t u v : C → Rat)
    (budget : Rat) (rows : SlackRows cells error t u v budget) :
    RationalDefect (fun c => (error c).abs) cells ≤ budget := by
  have bound := rational_defect_mono (fun c => (error c).abs) t cells (fun c present => by
    obtain ⟨_, up, down, first, second⟩ := rows.2 c present
    exact absolute_rows_iff.mp ⟨u c, v c, up, down, first, second⟩)
  exact rows.1 ▸ bound

theorem absolute_rows_attain_repair {C : Type} (cells : List C) (error : C → Rat) :
    ∃ t u v, SlackRows cells error t u v (RationalDefect (fun c => (error c).abs) cells) := by
  refine ⟨fun c => (error c).abs, fun c => (error c).abs - error c,
    fun c => (error c).abs + error c, rfl, fun c _ => ?_⟩
  dsimp only
  rcases (Rat.le_total : 0 ≤ error c ∨ error c ≤ 0) with positive | negative
  · rw [Rat.abs_of_nonneg positive]
    exact ⟨positive, by grind, by grind, by grind, by grind⟩
  · rw [Rat.abs_of_nonpos negative]
    exact ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem least_feasible_budget_equals_repair {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat) (q : A → Rat) (budget : Rat)
    (law : Normalized assignments q) (t u v : C → Rat)
    (rows : SlackRows cells (fun c => marginal assignments matrix q c - target c) t u v budget)
    (minimum : ∀ p, Normalized assignments p →
      ∀ t' u' v' cost, SlackRows cells (fun c => marginal assignments matrix p c - target c) t' u' v' cost →
        budget ≤ cost) :
    budget = repair assignments cells matrix target q ∧
      ∀ p, Normalized assignments p → budget ≤ repair assignments cells matrix target p := by
  have lower := feasible_rows_bound_repair _ _ _ _ _ _ rows
  have all (p) (normalized : Normalized assignments p) :
      budget ≤ repair assignments cells matrix target p := by
    obtain ⟨t', u', v', bestRows⟩ :=
      absolute_rows_attain_repair cells (fun c => marginal assignments matrix p c - target c)
    exact minimum p normalized t' u' v' _ bestRows
  exact ⟨Rat.le_antisymm (all q law) lower, all⟩

theorem optimal_budget_zero_iff_extension {A C : Type} (assignments : List A) (cells : List C)
    (matrix : C → A → Rat) (target : C → Rat) (q : A → Rat) (budget : Rat)
    (law : Normalized assignments q) (t u v : C → Rat)
    (rows : SlackRows cells (fun c => marginal assignments matrix q c - target c) t u v budget)
    (minimum : ∀ p, Normalized assignments p →
      ∀ t' u' v' cost, SlackRows cells (fun c => marginal assignments matrix p c - target c) t' u' v' cost →
        budget ≤ cost) :
    budget = 0 ↔ PositiveExtension assignments cells matrix target := by
  obtain ⟨same, optimal⟩ := least_feasible_budget_equals_repair _ _ _ _ _ _ law t u v rows minimum
  rw [same] at optimal ⊢
  exact attained_minimum_zero_iff_extension _ _ _ _ _ law optimal

theorem normalized_has_positive_mass {A : Type} (assignments : List A) (q : A → Rat)
    (law : Normalized assignments q) : ∃ a ∈ assignments, 0 < q a := by
  apply Classical.byContradiction
  intro noPositive
  have allZero : ∀ a ∈ assignments, q a = 0 := by
    intro a present
    have pos := law.1 a present
    have notStrict : ¬ 0 < q a := fun strict => noPositive ⟨a, present, strict⟩
    grind
  have sumZero := (rational_defect_zero_iff _ _ law.1).mpr allZero
  rw [law.2] at sumZero
  exact (by decide : (1 : Rat) ≠ 0) sumZero

private theorem term_le_nonnegative_sum {A : Type} (rows : List A) (weights : A → Rat) (a : A)
    (member : a ∈ rows) (nonnegative : ∀ a ∈ rows, 0 ≤ weights a) :
    weights a ≤ RationalDefect weights rows := by
  induction rows with
  | nil => contradiction
  | cons b bs ih =>
    have tail (x) (present : x ∈ bs) := nonnegative x (List.mem_cons_of_mem b present)
    have head := nonnegative b List.mem_cons_self
    have tailSum := rational_defect_nonneg weights bs tail
    rw [RationalDefect]
    rcases List.mem_cons.mp member with rfl | later
    · grind
    · have bound := ih later tail
      grind

theorem extension_gives_global_support {A C K : Type}
    (assignments : List A) (cells : List C) (contexts : List K)
    (matrix : C → A → Rat) (target : C → Rat) (restrict : A → K → C)
    (extension : PositiveExtension assignments cells matrix target)
    (nonnegative : ∀ c ∈ cells, ∀ a ∈ assignments, 0 ≤ matrix c a)
    (restriction : ∀ a ∈ assignments, ∀ k ∈ contexts,
      restrict a k ∈ cells ∧ matrix (restrict a k) a = 1) :
    ∃ a ∈ assignments, ∀ k ∈ contexts, 0 < target (restrict a k) := by
  obtain ⟨q, law, matchesCell⟩ := extension
  obtain ⟨a, present, live⟩ := normalized_has_positive_mass assignments q law
  refine ⟨a, present, fun k context => ?_⟩
  obtain ⟨cell, one⟩ := restriction a present k context
  have le := term_le_nonnegative_sum assignments (fun b => matrix (restrict a k) b * q b) a present
    (fun b member => Rat.mul_nonneg (nonnegative _ cell b member) (law.1 b member))
  change matrix (restrict a k) a * q a ≤ marginal assignments matrix q (restrict a k) at le
  rw [one, Rat.one_mul, matchesCell (restrict a k) cell] at le
  grind

#print axioms repair_nonnegative
#print axioms repair_zero_iff_marginals_match
#print axioms attained_minimum_zero_iff_extension
#print axioms absolute_rows_iff
#print axioms feasible_rows_bound_repair
#print axioms absolute_rows_attain_repair
#print axioms least_feasible_budget_equals_repair
#print axioms optimal_budget_zero_iff_extension
#print axioms normalized_has_positive_mass
#print axioms extension_gives_global_support

end ProbabilisticGluing

namespace ProbJoin

open WeightedProfileDefect

abbrev Law (A : Type) := List (A × Rat)

def expectation {A : Type} (law : Law A) (f : A → Rat) : Rat :=
  RationalDefect (fun a => a.2 * f a.1) law

def Valid {A : Type} (law : Law A) : Prop :=
  (∀ a ∈ law, 0 ≤ a.2) ∧ expectation law (fun _ => 1) = 1

def fiber {A S : Type} [DecidableEq S] (law : Law A) (key : A → S) (s : S) : Rat :=
  RationalDefect (fun a => if key a.1 = s then a.2 else 0) law

private theorem sum_scale {A : Type} (law : List A) (f : A → Rat) (a : Rat) :
    RationalDefect (fun x => a * f x) law = a * RationalDefect f law := by
  induction law with
  | nil => simp [RationalDefect, Rat.mul_zero]
  | cons x xs ih => simp only [RationalDefect, ih, Rat.mul_add]

private theorem sum_congr {A : Type} {law : List A} {f g : A → Rat}
    (same : ∀ a ∈ law, f a = g a) : RationalDefect f law = RationalDefect g law := by
  induction law with
  | nil => rfl
  | cons a as ih =>
    rw [RationalDefect, RationalDefect, same a List.mem_cons_self,
      ih (fun b member => same b (List.mem_cons_of_mem a member))]

private theorem sum_add {A : Type} (law : List A) (f g : A → Rat) :
    RationalDefect (fun x => f x + g x) law = RationalDefect f law + RationalDefect g law := by
  induction law with
  | nil => simp [RationalDefect, Rat.zero_add]
  | cons x xs ih => simp only [RationalDefect, ih, Rat.add_assoc, Rat.add_left_comm]

private theorem sum_swap {A B : Type} (as : List A) (bs : List B) (f : A → B → Rat) :
    RationalDefect (fun a => RationalDefect (f a) bs) as =
      RationalDefect (fun b => RationalDefect (fun a => f a b) as) bs := by
  induction as with
  | nil => simpa only [RationalDefect, Rat.zero_mul] using
      (sum_scale bs (fun _ => 0) 0).symm
  | cons a rest ih =>
    simpa only [RationalDefect, ih] using (sum_add bs (f a)
      (fun b => RationalDefect (fun x => f x b) rest)).symm

private theorem sum_map {A B : Type} (xs : List A) (f : A → B) (g : B → Rat) :
    RationalDefect g (xs.map f) = RationalDefect (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, RationalDefect, ih]

private theorem sum_append {A : Type} (xs ys : List A) (f : A → Rat) :
    RationalDefect f (xs ++ ys) = RationalDefect f xs + RationalDefect f ys := by
  induction xs with
  | nil => simp [RationalDefect, Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append, RationalDefect, ih, Rat.add_assoc]

variable {A B S : Type} [DecidableEq S]

theorem zero_fiber_weight (law : Law A) (key : A → S) (a : A × Rat)
    (nonnegative : ∀ x ∈ law, 0 ≤ x.2) (present : a ∈ law)
    (zero : fiber law key (key a.1) = 0) : a.2 = 0 := by
  have vanishes := (rational_defect_zero_iff _ _ (fun x member => by
    by_cases h : key x.1 = key a.1
    · simpa [h] using nonnegative x member
    · simp [h])).mp zero a present
  simpa using vanishes

def pairWeight (mass : S → Rat) (l : A → S) (r : B → S) (a : A × Rat) (b : B × Rat) : Rat :=
  if l a.1 = r b.1 then (a.2 * b.2) / mass (l a.1) else 0

def couple (left : Law A) (right : Law B) (l : A → S) (r : B → S) : Law (A × B) :=
  left.flatMap fun a => right.map fun b => ((a.1, b.1), pairWeight (fiber left l) l r a b)

private theorem weighted_fiber (rows : Law A) (key : A → S) (s : S) (w : Rat) :
    RationalDefect (fun a => if key a.1 = s then w * a.2 else 0) rows =
      w * fiber rows key s := by
  rw [fiber, ← sum_scale]
  exact sum_congr fun a _ => by split <;> simp_all [Rat.mul_zero]

private theorem weight_on_left (left : Law A) (right : Law B) (l : A → S) (r : B → S)
    (a : A × Rat) (member : a ∈ left) (positive : ∀ x ∈ left, 0 ≤ x.2)
    (compatible : ∀ s, fiber left l s = fiber right r s) :
    RationalDefect (pairWeight (fiber left l) l r a) right = a.2 := by
  calc
    _ = (a.2 / fiber left l (l a.1)) * fiber right r (l a.1) := by
      rw [← weighted_fiber]
      apply sum_congr
      intro b _
      by_cases h : l a.1 = r b.1
      · simp only [pairWeight, h, ite_true, Rat.div_def, Rat.mul_assoc, Rat.mul_comm]
        rw [← Rat.mul_assoc, Rat.mul_comm a.2 b.2, Rat.mul_assoc]
      · simp [pairWeight, h, Ne.symm h]
    _ = a.2 := by
      rw [← compatible]
      by_cases zero : fiber left l (l a.1) = 0
      · rw [zero, Rat.mul_zero, zero_fiber_weight left l a positive member zero]
      · exact Rat.div_mul_cancel zero

private theorem weight_on_right (left : Law A) (right : Law B) (l : A → S) (r : B → S)
    (b : B × Rat) (member : b ∈ right) (positive : ∀ x ∈ right, 0 ≤ x.2)
    (compatible : ∀ s, fiber left l s = fiber right r s) :
    RationalDefect (fun a => pairWeight (fiber left l) l r a b) left = b.2 := by
  calc
    _ = (b.2 / fiber left l (r b.1)) * fiber left l (r b.1) := by
      rw [← weighted_fiber]
      apply sum_congr
      intro a _
      by_cases h : l a.1 = r b.1
      · simp only [pairWeight, h, ite_true, Rat.div_def, Rat.mul_assoc, Rat.mul_comm]
        rw [← Rat.mul_assoc, Rat.mul_comm b.2 a.2, Rat.mul_assoc]
      · simp [pairWeight, h]
    _ = b.2 := by
      rw [compatible]
      by_cases zero : fiber right r (r b.1) = 0
      · rw [zero, Rat.mul_zero, zero_fiber_weight right r b positive member zero]
      · exact Rat.div_mul_cancel zero

private theorem couple_expect (left : Law A) (right : Law B) (l : A → S) (r : B → S)
    (f : A × B → Rat) :
    expectation (couple left right l r) f =
      RationalDefect (fun a => RationalDefect
        (fun b => pairWeight (fiber left l) l r a b * f (a.1, b.1)) right) left := by
  -- The separator mass is fixed throughout the nested sum.
  have flatten (xs : Law A) (mass : S → Rat) :
      expectation (xs.flatMap fun a => right.map fun b =>
        ((a.1, b.1), pairWeight mass l r a b)) f =
        RationalDefect (fun a => RationalDefect
          (fun b => pairWeight mass l r a b * f (a.1, b.1)) right) xs := by
    induction xs with
    | nil => rfl
    | cons x more step =>
      simp only [List.flatMap_cons, expectation, sum_append, sum_map, RationalDefect] at *
      rw [step]
  exact flatten _ _

theorem couple_projects (left : Law A) (right : Law B) (l : A → S) (r : B → S)
    (lp : ∀ a ∈ left, 0 ≤ a.2) (rp : ∀ b ∈ right, 0 ≤ b.2)
    (compatible : ∀ s, fiber left l s = fiber right r s) :
    (∀ f : A → Rat, expectation (couple left right l r) (fun ab => f ab.1) =
      expectation left f) ∧
    (∀ f : B → Rat, expectation (couple left right l r) (fun ab => f ab.2) =
      expectation right f) := by
  constructor
  · intro f
    rw [couple_expect]
    apply sum_congr
    intro a member
    change RationalDefect (fun b => pairWeight (fiber left l) l r a b * f a.1) right =
      a.2 * f a.1
    have pull := sum_scale right (pairWeight (fiber left l) l r a) (f a.1)
    calc
      _ = _ := sum_congr (fun _ _ => Rat.mul_comm ..)
      _ = _ := pull
      _ = _ := by rw [weight_on_left left right l r a member lp compatible, Rat.mul_comm]
  · intro f
    rw [couple_expect, sum_swap]
    apply sum_congr
    intro b member
    change RationalDefect (fun a => pairWeight (fiber left l) l r a b * f b.1) left =
      b.2 * f b.1
    have pull := sum_scale left (fun a => pairWeight (fiber left l) l r a b) (f b.1)
    calc
      _ = _ := sum_congr (fun _ _ => Rat.mul_comm ..)
      _ = _ := pull
      _ = _ := by rw [weight_on_right left right l r b member rp compatible, Rat.mul_comm]

theorem couple_valid (left : Law A) (right : Law B) (l : A → S) (r : B → S)
    (lp : Valid left) (rp : Valid right) (compatible : ∀ s, fiber left l s = fiber right r s) :
    Valid (couple left right l r) := by
  constructor
  · intro atom present
    obtain ⟨a, ha, mapped⟩ := List.mem_flatMap.mp present
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mapped
    change 0 ≤ pairWeight (fiber left l) l r a b
    unfold pairWeight
    split
    · have massNonneg : 0 ≤ fiber left l (l a.1) :=
        rational_defect_nonneg _ _ (fun x member => by
          by_cases h : l x.1 = l a.1
          · simpa [h] using lp.1 x member
          · simp [h])
      by_cases zero : fiber left l (l a.1) = 0
      · simp [zero, Rat.div_def, Rat.mul_zero]
      · have pos : 0 < fiber left l (l a.1) := by grind
        apply Rat.le_of_mul_le_mul_right _ pos
        rw [Rat.zero_mul, Rat.div_mul_cancel zero]
        exact Rat.mul_nonneg (lp.1 a ha) (rp.1 b hb)
    · exact Rat.le_refl
  · exact ((couple_projects left right l r lp.1 rp.1 compatible).1 (fun _ => 1)).trans lp.2

section Scopes

variable {M O : Type} [DecidableEq M]

def mask (default : O) (scope : List M) (word : M → O) : M → O :=
  fun x => if x ∈ scope then word x else default

def SameOn (default : O) (scope : List M) (left right : Law (M → O)) : Prop :=
  ∀ f : (M → O) → Rat,
    expectation left (fun w => f (mask default scope w)) =
    expectation right (fun w => f (mask default scope w))

structure Context (M O : Type) where
  scope : List M
  law : Law (M → O)

def Fits (default : O) (law : Law (M → O)) (contexts : List (Context M O)) : Prop :=
  ∀ c ∈ contexts, SameOn default c.scope law c.law

def separator (parent child : Context M O) : List M :=
  child.scope.filter fun x => decide (x ∈ parent.scope)

def Covered (earlier : List (Context M O)) (x : M) : Prop :=
  ∃ c ∈ earlier, x ∈ c.scope

theorem restrict_marginal (default : O) {small large : List M} {l r : Law (M → O)}
    (inside : ∀ x ∈ small, x ∈ large) (same : SameOn default large l r) :
    SameOn default small l r := by
  intro f
  have twice (w : M → O) : mask default small (mask default large w) = mask default small w := by
    funext x
    by_cases h : x ∈ small
    · simp [mask, h, inside x h]
    · simp [mask, h]
  simpa only [twice] using same (fun w => f (mask default small w))

theorem edge_necessary (default : O) {global : Law (M → O)} {parent child : Context M O}
    (hp : SameOn default parent.scope global parent.law)
    (hc : SameOn default child.scope global child.law) :
    SameOn default (separator parent child) parent.law child.law := by
  intro f
  exact (restrict_marginal default (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) hp f).symm.trans
    (restrict_marginal default (fun _ hx => (List.mem_filter.mp hx).1) hc f)

private theorem fiber_observes {K V : Type} [DecidableEq V] (law : Law K) (key : K → V) (s : V) :
    fiber law key s = expectation law (fun a => if key a = s then 1 else 0) := by
  apply sum_congr
  intro a _
  by_cases h : key a.1 = s
  · simp only [h, ite_true, Rat.mul_one]
  · simp only [h, ite_false, Rat.mul_zero]

private theorem distinct_keys {V : Type} [DecidableEq V] (xs : List V) :
    ∃ keys : List V, keys.Nodup ∧ ∀ a ∈ xs, a ∈ keys := by
  induction xs with
  | nil => exact ⟨[], List.nodup_nil, fun _ h => nomatch h⟩
  | cons x rest ih =>
    obtain ⟨keys, nodup, contains⟩ := ih
    by_cases member : x ∈ keys
    · exact ⟨keys, nodup, fun a ha => (List.mem_cons.mp ha).elim
        (fun same => same ▸ member) (contains a)⟩
    · exact ⟨x :: keys, List.nodup_cons.mpr ⟨member, nodup⟩, fun a ha =>
        (List.mem_cons.mp ha).elim (fun same => List.mem_cons.mpr (Or.inl same))
          (fun later => List.mem_cons_of_mem x (contains a later))⟩

private theorem sum_one_cell {V : Type} [DecidableEq V] (keys : List V) (s : V) (w : Rat)
    (nodup : keys.Nodup) (present : s ∈ keys) :
    RationalDefect (fun x => if s = x then w else 0) keys = w := by
  induction keys with
  | nil => contradiction
  | cons x rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nodup
    by_cases same : s = x
    · subst x
      have vanishes (x) (h : x ∈ rest) : (if s = x then w else 0) = 0 := by
        have different : s ≠ x := fun eq => absent (eq ▸ h)
        simp only [different, ite_false]
      have zero : RationalDefect (fun x => if s = x then w else 0) rest = 0 :=
        (rational_defect_zero_iff _ _ (fun x h => by simpa only [vanishes x h] using
          (Rat.le_refl : (0 : Rat) ≤ 0))).mpr vanishes
      simp only [RationalDefect, ↓reduceIte, zero, Rat.add_zero]
    · have tail := (List.mem_cons.mp present).resolve_left same
      simp only [RationalDefect, same, ite_false, ih unique tail, Rat.zero_add]

private theorem split_over_cells {K V : Type} [DecidableEq V] (law : Law K) (key : K → V)
    (f : V → Rat) (keys : List V) (nodup : keys.Nodup)
    (present : ∀ a ∈ law, key a.1 ∈ keys) :
    expectation law (fun a => f (key a)) =
      RationalDefect (fun s => f s * fiber law key s) keys := by
  calc
    _ = RationalDefect (fun a => RationalDefect
          (fun s => if key a.1 = s then a.2 * f s else 0) keys) law := by
      apply sum_congr
      intro a ha
      symm
      calc
        _ = RationalDefect (fun s => if key a.1 = s then a.2 * f (key a.1) else 0) keys :=
          sum_congr fun s _ => by by_cases eq : key a.1 = s <;> simp [eq]
        _ = _ := sum_one_cell keys _ _ nodup (present a ha)
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro s _
      rw [← weighted_fiber]
      exact sum_congr (fun a _ => by by_cases eq : key a.1 = s <;> simp [eq, Rat.mul_comm])

theorem marginal_cells_iff {K V : Type} [DecidableEq V] (key : K → V) (l r : Law K) :
    (∀ f : V → Rat, expectation l (fun a => f (key a)) = expectation r (fun a => f (key a))) ↔
      ∀ word, fiber l key word = fiber r key word := by
  constructor
  · intro same word
    simp only [fiber_observes]
    exact same (fun w => if w = word then 1 else 0)
  · intro cells f
    obtain ⟨keys, unique, contains⟩ := distinct_keys (l.map (key ∘ Prod.fst) ++ r.map (key ∘ Prod.fst))
    rw [split_over_cells l key f keys unique (fun a ha => contains _ (List.mem_append_left _
      (List.mem_map_of_mem ha))),
      split_over_cells r key f keys unique (fun a ha => contains _ (List.mem_append_right _
      (List.mem_map_of_mem ha)))]
    exact sum_congr fun s _ => congrArg (f s * ·) (cells s)

private theorem expect_map {K V : Type} (law : Law K) (transform : K → V) (f : V → Rat) :
    expectation (law.map fun a => (transform a.1, a.2)) f =
      expectation law (fun a => f (transform a)) :=
  sum_map law _ _

theorem extend_prefix (default : O) {global : Law (M → O)}
    {earlier : List (Context M O)} {child : Context M O} {shared : List M}
    (valid : Valid global) (old : Fits default global earlier) (childValid : Valid child.law)
    (separates : ∀ x ∈ child.scope, Covered earlier x → x ∈ shared)
    (compatible : SameOn default shared global child.law) :
    ∃ law, Valid law ∧ Fits default law (child :: earlier) := by
  classical
  let key := mask default shared
  let joint := couple global child.law key key
  let overlay (ab : (M → O) × (M → O)) : M → O :=
    fun x => if x ∈ child.scope then ab.2 x else ab.1 x
  have sameFiber := (marginal_cells_iff key global child.law).mp compatible
  have projections := couple_projects global child.law key key valid.1 childValid.1 sameFiber
  have jointValid := couple_valid global child.law key key valid childValid sameFiber
  let law := joint.map fun a => (overlay a.1, a.2)
  refine ⟨law, ⟨?_, (expect_map joint overlay (fun _ => 1)).trans jointValid.2⟩, ?_⟩
  · intro a ha
    obtain ⟨ab, member, rfl⟩ := List.mem_map.mp ha
    exact jointValid.1 ab member
  · intro c member f
    rw [expect_map joint overlay]
    rcases List.mem_cons.mp member with rfl | prior
    · have onChild (ab : (M → O) × (M → O)) :
          mask default c.scope (overlay ab) = mask default c.scope ab.2 := by
        funext x
        by_cases h : x ∈ c.scope <;> simp [mask, overlay, h]
      simpa only [onChild] using projections.2 (fun w => f (mask default c.scope w))
    · have preserve : expectation joint (fun ab => f (mask default c.scope (overlay ab))) =
          expectation joint (fun ab => f (mask default c.scope ab.1)) := by
        apply sum_congr
        intro ab present
        obtain ⟨a, ha, mapped⟩ := List.mem_flatMap.mp present
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mapped
        by_cases eq : key a.1 = key b.1
        · have onEarlier : mask default c.scope (overlay (a.1, b.1)) = mask default c.scope a.1 := by
            funext x
            by_cases hc : x ∈ c.scope
            · by_cases childHas : x ∈ child.scope
              · have sharedHas := separates x childHas ⟨c, prior, hc⟩
                have values := congrFun eq x
                simp only [key, mask, sharedHas, ite_true] at values
                simp [mask, overlay, hc, childHas, values]
              · simp [mask, overlay, hc, childHas]
            · simp [mask, hc]
          simp only [onEarlier]
        · simp [pairWeight, eq, Rat.zero_mul]
      exact preserve.trans ((projections.1 _).trans (old c prior f))

/-- The list is stored newest first. Each root is disjoint from earlier scopes. -/
inductive JoinReady (default : O) : List (Context M O) → Prop where
  | empty : JoinReady default []
  | root {earlier child} : JoinReady default earlier → Valid child.law →
      (∀ x ∈ child.scope, ¬ Covered earlier x) → JoinReady default (child :: earlier)
  | attach {earlier parent child} : JoinReady default earlier → parent ∈ earlier → Valid child.law →
      (∀ x ∈ child.scope, Covered earlier x → x ∈ parent.scope) →
      SameOn default (separator parent child) parent.law child.law →
      JoinReady default (child :: earlier)

private theorem empty_scope (default : O) {l r : Law (M → O)} (hl : Valid l) (hr : Valid r) :
    SameOn default [] l r := by
  intro f
  have total (law : Law (M → O)) (ok : Valid law) :
      expectation law (fun w => f (mask default [] w)) = f (fun _ => default) := by
    change expectation law (fun _ => f (fun _ => default)) = f (fun _ => default)
    let value := f (fun _ => default)
    calc
      _ = RationalDefect (fun a : (M → O) × Rat => value * (a.2 * 1)) law :=
        sum_congr fun _ _ => by rw [Rat.mul_one, Rat.mul_comm]
      _ = _ := by
        rw [sum_scale]
        change value * expectation law (fun _ => 1) = value
        rw [ok.2, Rat.mul_one]
  exact (total l hl).trans (total r hr).symm

theorem forest_extension (default : O) {contexts : List (Context M O)}
    (ready : JoinReady default contexts) : ∃ law, Valid law ∧ Fits default law contexts := by
  induction ready with
  | empty =>
    refine ⟨[(fun _ => default, 1)], ⟨?_, ?_⟩, fun _ h => nomatch h⟩
    · intro _ h
      obtain rfl := List.mem_singleton.mp h
      change (0 : Rat) ≤ 1
      decide
    · change (1 : Rat) * 1 + 0 = 1
      simp only [Rat.mul_one, Rat.add_zero]
  | root _ childValid disjoint ih =>
    obtain ⟨law, valid, fits⟩ := ih
    exact extend_prefix default valid fits childValid
      (fun x hx covered => (disjoint x hx covered).elim) (empty_scope default valid childValid)
  | @attach earlier parent child _ member childValid separates compatible ih =>
    obtain ⟨law, valid, fits⟩ := ih
    have parentMarginal : SameOn default (separator parent child) law parent.law :=
      restrict_marginal default (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) (fits _ member)
    apply extend_prefix default valid fits childValid
    · intro x hx covered
      exact List.mem_filter.mpr ⟨hx, decide_eq_true (separates x hx covered)⟩
    · exact fun f => (parentMarginal f).trans (compatible f)

#print axioms zero_fiber_weight
#print axioms couple_projects
#print axioms couple_valid
#print axioms restrict_marginal
#print axioms edge_necessary
#print axioms marginal_cells_iff
#print axioms extend_prefix
#print axioms forest_extension

end Scopes

end ProbJoin

namespace BiasedCycle

abbrev Table := Bool → Bool → Rat

def Nonnegative (t : Table) : Prop := ∀ a b, 0 ≤ t a b
def row (t : Table) (a : Bool) : Rat := t a false + t a true
def col (t : Table) (b : Bool) : Rat := t false b + t true b

def RowCapacity (t : Table) (m x : Rat) : Prop :=
  0 ≤ x ∧ x ≤ m ∧ x ≤ row t true ∧ m - x ≤ row t false

def Subflow (t f : Table) (m x y : Rat) : Prop :=
  (∀ a b, 0 ≤ f a b ∧ f a b ≤ t a b) ∧
    row f false = m - x ∧ row f true = x ∧ col f true = y

def Within (lo hi x : Rat) : Prop := lo ≤ x ∧ x ≤ hi

def lower (t : Table) (m lo hi : Rat) : Rat :=
  max (max 0 (m - col t false)) (max (m - hi - t false false) (lo - t true false))

def upper (t : Table) (m lo hi : Rat) : Rat :=
  min (min m (col t true)) (min (hi + t false true) (m - lo + t true true))

def predecessor (t : Table) (m lo y : Rat) : Rat :=
  max lo (max (m - t false false - y) (y - t false true))

private theorem max_le {a b c : Rat} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  rw [Rat.max_def]
  split <;> grind

private theorem le_min {a b c : Rat} : a ≤ min b c ↔ a ≤ b ∧ a ≤ c := by
  rw [Rat.min_def]
  split <;> grind

private theorem le_max_left (a b : Rat) : a ≤ max a b :=
  (max_le.mp (Rat.le_refl (a := max a b))).1

private theorem le_max_right (a b : Rat) : b ≤ max a b :=
  (max_le.mp (Rat.le_refl (a := max a b))).2

private theorem min_le_left (a b : Rat) : min a b ≤ a :=
  (le_min.mp (Rat.le_refl (a := min a b))).1

private theorem min_le_right (a b : Rat) : min a b ≤ b :=
  (le_min.mp (Rat.le_refl (a := min a b))).2

private theorem lower_sum (a b z : Rat) :
    max 0 a + max 0 b ≤ z ↔ 0 ≤ z ∧ a ≤ z ∧ b ≤ z ∧ a + b ≤ z := by
  rw [Rat.max_def, Rat.max_def]
  split <;> split <;> grind

private theorem upper_sum (a b c d z : Rat) :
    z ≤ min a b + min c d ↔ z ≤ a + c ∧ z ≤ a + d ∧ z ≤ b + c ∧ z ≤ b + d := by
  rw [Rat.min_def, Rat.min_def]
  split <;> split <;> grind

private theorem row_intervals (t : Table) (m x y : Rat) :
    Within (lower t m x x) (upper t m x x) y ↔
      Within (max 0 (m - x - t false false) + max 0 (x - t true false))
             (min (m - x) (t false true) + min x (t true true)) y := by
  unfold Within lower upper col
  simp only [max_le, le_min, lower_sum, upper_sum]
  grind

def flow (t : Table) (m x y : Rat) : Table :=
  let first := max (max 0 (m - x - t false false)) (y - min x (t true true))
  fun a b => if a then (if b then y - first else x - (y - first))
    else (if b then first else m - x - first)

theorem flow_exact (t : Table) (m x y : Rat) (positive : Nonnegative t)
    (capacity : RowCapacity t m x) :
    Within (lower t m x x) (upper t m x x) y ↔ Subflow t (flow t m x y) m x y := by
  rw [row_intervals]
  let a := max 0 (m - x - t false false)
  let b := min (m - x) (t false true)
  let c := max 0 (x - t true false)
  let d := min x (t true true)
  change Within (a + c) (b + d) y ↔ _
  have zeroA : 0 ≤ a := le_max_left _ _
  have zeroC : 0 ≤ c := le_max_left _ _
  have aLow : m - x - t false false ≤ a := le_max_right _ _
  have cLow : x - t true false ≤ c := le_max_right _ _
  have b₀ : b ≤ m - x := min_le_left _ _
  have b₁ : b ≤ t false true := min_le_right _ _
  have d₀ : d ≤ x := min_le_left _ _
  have d₁ : d ≤ t true true := min_le_right _ _
  obtain ⟨xPos, xMass, cap1, cap0⟩ := capacity
  have ab : a ≤ b := by
    dsimp [a, b]
    simp only [max_le, le_min, row] at cap0 ⊢
    have h0 := positive false false
    have h1 := positive false true
    grind
  have cd : c ≤ d := by
    dsimp [c, d]
    simp only [max_le, le_min, row] at cap1 ⊢
    have h0 := positive true false
    have h1 := positive true true
    grind
  let f := max a (y - d)
  constructor
  · rintro ⟨lo, hi⟩
    have fa : a ≤ f := le_max_left _ _
    have fy : y - d ≤ f := le_max_right _ _
    have fb : f ≤ b := max_le.mpr ⟨ab, by grind⟩
    have fc : f ≤ y - c := max_le.mpr ⟨by grind, by grind⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v
      cases u <;> cases v
      · change 0 ≤ m - x - f ∧ m - x - f ≤ t false false
        grind
      · change 0 ≤ f ∧ f ≤ t false true
        grind
      · change 0 ≤ x - (y - f) ∧ x - (y - f) ≤ t true false
        grind
      · change 0 ≤ y - f ∧ y - f ≤ t true true
        grind
    · change (m - x - f) + f = m - x
      grind
    · change (x - (y - f)) + (y - f) = x
      grind
    · change f + (y - f) = y
      grind
  · rintro ⟨cells, _, _, _⟩
    have ff : 0 ≤ m - x - f ∧ m - x - f ≤ t false false := cells false false
    have ft : 0 ≤ f ∧ f ≤ t false true := cells false true
    have tf : 0 ≤ x - (y - f) ∧ x - (y - f) ≤ t true false := cells true false
    have tt : 0 ≤ y - f ∧ y - f ≤ t true true := cells true true
    have p : a ≤ f := max_le.mpr ⟨ft.1, by grind⟩
    have q : f ≤ b := le_min.mpr ⟨by grind, ft.2⟩
    have r : c ≤ y - f := max_le.mpr ⟨tt.1, by grind⟩
    have s : y - f ≤ d := le_min.mpr ⟨by grind, tt.2⟩
    exact ⟨by grind, by grind⟩

theorem any_subflow_bounds (t f : Table) (m x y : Rat) (sub : Subflow t f m x y) :
    Within (lower t m x x) (upper t m x x) y := by
  rw [row_intervals]
  have ff := sub.1 false false
  have ft := sub.1 false true
  have tf := sub.1 true false
  have tt := sub.1 true true
  obtain ⟨_, r0, r1, c1⟩ := sub
  unfold row at r0 r1
  unfold col at c1
  have a : max 0 (m - x - t false false) ≤ f false true := max_le.mpr ⟨ft.1, by grind⟩
  have b : max 0 (x - t true false) ≤ f true true := max_le.mpr ⟨tt.1, by grind⟩
  have c : f false true ≤ min (m - x) (t false true) := le_min.mpr ⟨by grind, ft.2⟩
  have d : f true true ≤ min x (t true true) := le_min.mpr ⟨by grind, tt.2⟩
  exact ⟨by grind, by grind⟩

theorem predecessor_fits (t : Table) (m lo hi y : Rat) (positive : Nonnegative t)
    (ordered : lo ≤ hi) (admit : Within (lower t m lo hi) (upper t m lo hi) y) :
    Within lo hi (predecessor t m lo y) ∧
      Within (lower t m (predecessor t m lo y) (predecessor t m lo y))
             (upper t m (predecessor t m lo y) (predecessor t m lo y)) y := by
  simp only [Within, lower, upper, max_le, le_min, col] at admit ⊢
  obtain ⟨⟨⟨yPos, yFloor⟩, fromHi, fromLo⟩, ⟨yMass, yCap⟩, toHi, toLo⟩ := admit
  let x := predecessor t m lo y
  have xLo : lo ≤ x := le_max_left _ _
  have xA : m - t false false - y ≤ x :=
    Rat.le_trans (le_max_left _ _) (le_max_right _ _)
  have xB : y - t false true ≤ x :=
    Rat.le_trans (le_max_right _ _) (le_max_right _ _)
  have ff := positive false false
  have ft := positive false true
  have tf := positive true false
  have tt := positive true true
  have xHi : x ≤ hi := max_le.mpr ⟨ordered, max_le.mpr ⟨by grind, by grind⟩⟩
  have xC : x ≤ y + t true false := max_le.mpr ⟨by grind, max_le.mpr ⟨by grind, by grind⟩⟩
  have xD : x ≤ m + t true true - y := max_le.mpr ⟨by grind, max_le.mpr ⟨by grind, by grind⟩⟩
  exact ⟨⟨xLo, xHi⟩, ⟨⟨yPos, yFloor⟩, by grind, by grind⟩, ⟨yMass, yCap⟩, by grind, by grind⟩

theorem projected_interval (t : Table) (m lo hi y : Rat) (positive : Nonnegative t)
    (ordered : lo ≤ hi) :
    Within (lower t m lo hi) (upper t m lo hi) y ↔
      ∃ x, Within lo hi x ∧ Within (lower t m x x) (upper t m x x) y := by
  constructor
  · intro admit
    exact ⟨_, predecessor_fits t m lo hi y positive ordered admit⟩
  · rintro ⟨x, ⟨xl, xh⟩, bound⟩
    simp only [Within, lower, upper, max_le, le_min] at bound ⊢
    obtain ⟨⟨⟨yp, yf⟩, ya, yb⟩, ⟨ym, yc⟩, yd, ye⟩ := bound
    exact ⟨⟨⟨yp, yf⟩, by grind, by grind⟩, ⟨ym, yc⟩, by grind, by grind⟩

def Bernoulli (p : Rat) (bit : Bool) : Rat := if bit then p else 1 - p
def Unit (p : Rat) : Prop := 0 ≤ p ∧ p ≤ 1

def PathData (t : Nat → Table) (p : Nat → Rat) (n : Nat) : Prop :=
  Unit (p 0) ∧ ∀ i < n, Nonnegative (t i) ∧
    (∀ a, row (t i) a = Bernoulli (p i) a) ∧
    (∀ b, col (t i) b = Bernoulli (p (i + 1)) b)

inductive Reach (t : Nat → Table) (m : Rat) : Nat → Rat → Prop where
  | start : Reach t m 0 m
  | step {i x y f} : Reach t m i x → Subflow (t i) f m x y → Reach t m (i + 1) y

def intervals (t : Nat → Table) (m : Rat) : Nat → Rat × Rat
  | 0 => (m, m)
  | i + 1 => let (lo, hi) := intervals t m i
             (lower (t i) m lo hi, upper (t i) m lo hi)

private theorem prefix_data {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) {i : Nat} (bound : i ≤ n) : PathData t p i :=
  ⟨data.1, fun j hj => data.2 j (by omega)⟩

private theorem reach_capacity {t : Nat → Table} {p : Nat → Rat} {n i : Nat}
    (data : PathData t p n) (inside : i < n) {x : Rat} (reached : Reach t (p 0) i x) :
    RowCapacity (t i) (p 0) x := by
  cases reached with
  | start =>
    have left := (data.2 0 inside).2.1 false
    have right := (data.2 0 inside).2.1 true
    simp only [Bernoulli, ite_true, ite_false, Bool.false_eq_true] at left right
    exact ⟨data.1.1, Rat.le_refl, by rw [right]; exact Rat.le_refl,
      by rw [left]; grind [data.1.2]⟩
  | @step previous x y f _ sub =>
    obtain ⟨cell, f0, f1, fc⟩ := sub
    have row0 := (data.2 (previous + 1) inside).2.1 false
    have row1 := (data.2 (previous + 1) inside).2.1 true
    rw [← (data.2 previous (by omega)).2.2 false] at row0
    rw [← (data.2 previous (by omega)).2.2 true] at row1
    have ff := cell false false
    have ft := cell false true
    have tf := cell true false
    have tt := cell true true
    unfold RowCapacity
    unfold row col at *
    exact ⟨by grind, by grind, by grind, by grind⟩

private theorem capacity_extends (t : Table) (m x : Rat) (positive : Nonnegative t)
    (capacity : RowCapacity t m x) : ∃ y f, Subflow t f m x y := by
  let supply (a : Bool) := if a then x else m - x
  let f (a b : Bool) := if b then min (supply a) (t a true)
    else supply a - min (supply a) (t a true)
  refine ⟨col f true, f, ?_, ?_, ?_, rfl⟩
  · intro a b
    have avail : 0 ≤ supply a ∧ supply a ≤ row t a := by
      cases a
      · exact ⟨(Rat.le_iff_sub_nonneg _ _).mp capacity.2.1, capacity.2.2.2⟩
      · exact ⟨capacity.1, capacity.2.2.1⟩
    have th := positive a true
    have low : 0 ≤ min (supply a) (t a true) := le_min.mpr ⟨avail.1, th⟩
    have hi0 := min_le_left (supply a) (t a true)
    have hi1 := min_le_right (supply a) (t a true)
    cases b
    · have lim : supply a - t a false ≤ min (supply a) (t a true) := by
        have ph := positive a false
        have cap := avail.2
        unfold row at cap
        exact le_min.mpr ⟨by grind, by grind⟩
      change 0 ≤ supply a - min (supply a) (t a true) ∧
        supply a - min (supply a) (t a true) ≤ t a false
      grind
    · exact ⟨low, hi1⟩
  · change m - x - min (m - x) (t false true) + min (m - x) (t false true) = m - x
    grind
  · change x - min x (t true true) + min x (t true true) = x
    grind

private theorem reach_some {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) : ∃ y, Reach t (p 0) n y := by
  induction n with
  | zero => exact ⟨p 0, .start⟩
  | succ n ih =>
    obtain ⟨x, old⟩ := ih (prefix_data data (by omega))
    obtain ⟨y, f, sub⟩ := capacity_extends (t n) (p 0) x (data.2 n (by omega)).1
      (reach_capacity data (by omega) old)
    exact ⟨y, Reach.step old sub⟩

theorem intervals_exact {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) (y : Rat) :
    Reach t (p 0) n y ↔ Within (intervals t (p 0) n).1 (intervals t (p 0) n).2 y := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      cases h
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    · intro h
      have eq : y = p 0 := Rat.le_antisymm h.2 h.1
      subst y
      exact .start
  | succ n ih =>
    have earlier := prefix_data data (Nat.le_succ n)
    let lo := (intervals t (p 0) n).1
    let hi := (intervals t (p 0) n).2
    obtain ⟨x, reachable⟩ := reach_some earlier
    have wit := (ih earlier x).mp reachable
    have order : lo ≤ hi := Rat.le_trans wit.1 wit.2
    have positive := (data.2 n (by omega)).1
    change Reach t (p 0) (n + 1) y ↔ Within (lower (t n) (p 0) lo hi) (upper (t n) (p 0) lo hi) y
    rw [projected_interval _ _ _ _ _ positive order]
    constructor
    · intro reach
      cases reach with
      | step old sub => exact ⟨_, (ih earlier _).mp old, any_subflow_bounds _ _ _ _ _ sub⟩
    · rintro ⟨x, ok, next⟩
      have old := (ih earlier x).mpr ok
      have sub := (flow_exact _ _ _ _ positive (reach_capacity data (by omega) old)).mp next
      exact .step old sub

open ProbJoin (Law Valid fiber expectation couple pairWeight)
open WeightedProfileDefect (RationalDefect)

abbrev Word := Nat → Bool
abbrev Triple := Bool × Bool × Bool

def event {A : Type} (law : Law A) (test : A → Bool) : Rat :=
  expectation law (fun w => if test w then 1 else 0)

private theorem event_sum {A : Type} (law : Law A) (test : A → Bool) :
    event law test = RationalDefect (fun w => if test w.1 then w.2 else 0) law := by
  apply ProbJoin.sum_congr
  intro a _
  cases h : test a.1 <;> simp [h, Rat.mul_one, Rat.mul_zero]

private theorem event_split {A : Type} (law : Law A) (base bit : A → Bool) :
    event law (fun w => base w && !bit w) + event law (fun w => base w && bit w) =
      event law base := by
  simp only [event_sum, ← ProbJoin.sum_add]
  apply ProbJoin.sum_congr
  intro a _
  cases base a.1 <;> cases bit a.1 <;> simp [Rat.zero_add, Rat.add_zero]

private theorem event_nonnegative {A : Type} (law : Law A) (valid : Valid law) (f : A → Bool) :
    0 ≤ event law f := by
  rw [event_sum]
  apply WeightedProfileDefect.rational_defect_nonneg
  intro a inside
  cases h : f a.1
  · simp
  · simpa [h] using valid.1 a inside

private theorem event_mono {A : Type} (law : Law A) (valid : Valid law) (f g : A → Bool)
    (includes : ∀ a, f a = true → g a = true) : event law f ≤ event law g := by
  simp only [event_sum]
  apply WeightedProfileDefect.rational_defect_mono
  intro a inside
  cases h : f a.1
  · cases g a.1
    · exact Rat.le_refl
    · exact valid.1 a inside
  · simp only [includes _ h, ite_true]
    exact Rat.le_refl

private theorem pair_event {A : Type} (law : Law A) (key : A → Bool × Bool) (a b : Bool) :
    fiber law key (a, b) = event law (fun w => (key w).1 == a && (key w).2 == b) := by
  rw [event_sum]
  apply ProbJoin.sum_congr
  intro v _
  by_cases eq : key v.1 = (a,b)
  · simp [eq]
  · have no : ¬ ((key v.1).1 == a && (key v.1).2 == b) = true := by
      intro yes
      simp only [Bool.and_eq_true, beq_iff_eq] at yes
      exact eq (Prod.ext yes.1 yes.2)
    simp [eq, no]

def pairMass (law : Law Word) (i j : Nat) (a b : Bool) : Rat :=
  event law (fun w => w i == a && w j == b)

def anchorCell (p m x : Rat) (a b : Bool) : Rat :=
  if a then (if b then x else m - x)
  else if b then p - x else 1 - p - (m - x)

def FitsPath (law : Law Word) (t : Nat → Table) (i : Nat) : Prop :=
  ∀ j < i, ∀ a b, pairMass law j (j + 1) a b = t j a b

def tripleCell (t f : Table) (s a b : Bool) : Rat := if s then f a b else t a b - f a b

def tripleLaw (t f : Table) : Law Triple :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)].map
    fun w => (w, tripleCell t f w.1 w.2.1 w.2.2)

private theorem triple_law (t f : Table) (m x y p q : Rat) (sub : Subflow t f m x y)
    (rows : ∀ a, row t a = Bernoulli p a) (cols : ∀ b, col t b = Bernoulli q b) :
    Valid (tripleLaw t f) ∧
      (∀ s a, fiber (tripleLaw t f) (fun w => (w.1,w.2.1)) (s,a) = anchorCell p m x s a) ∧
      (∀ s b, event (tripleLaw t f) (fun w => w.1 == s && w.2.2 == b) = anchorCell q m y s b) ∧
      (∀ a b, event (tripleLaw t f) (fun w => w.2.1 == a && w.2.2 == b) = t a b) := by
  obtain ⟨cell, f0, f1, fc⟩ := sub
  have total : t false false + t false true + (t true false + t true true) = 1 := by
    have hw := rows false
    have hu := rows true
    simp only [row, Bernoulli, ite_true, Bool.false_eq_true, ite_false] at hw hu
    grind
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v present
    obtain ⟨⟨s,a,b⟩, _, rfl⟩ := List.mem_map.mp present
    cases s
    · exact (Rat.le_iff_sub_nonneg _ _).mp (cell a b).2
    · exact (cell a b).1
  · simp [expectation, tripleLaw, tripleCell, RationalDefect, Rat.mul_one, Rat.add_zero]
    grind
  · intro s a
    rw [pair_event]
    have t0 := rows false
    have t1 := rows true
    simp only [row, Bernoulli, ite_true, Bool.false_eq_true, ite_false] at t0 t1
    unfold row at f0 f1
    cases s <;> cases a <;>
      simp [event_sum, tripleLaw, tripleCell, RationalDefect, anchorCell, Rat.add_zero, Rat.zero_add] <;> grind
  · intro s b
    have t0 := cols false
    have t1 := cols true
    simp only [col, Bernoulli, ite_true, Bool.false_eq_true, ite_false] at t0 t1
    unfold row at f0 f1
    unfold col at fc
    cases s <;> cases b <;>
      simp [event_sum, tripleLaw, tripleCell, RationalDefect, anchorCell, Rat.add_zero, Rat.zero_add] <;> grind
  · intro a b
    cases a <;> cases b <;>
      simp [event_sum, tripleLaw, tripleCell, RationalDefect, Rat.add_zero, Rat.zero_add] <;> grind

private theorem matching_event {A B S : Type} [DecidableEq S]
    (left : Law A) (right : Law B) (l : A → S) (r : B → S) (f g : A × B → Bool)
    (agree : ∀ a b, l a = r b → f (a,b) = g (a,b)) :
    event (couple left right l r) f = event (couple left right l r) g := by
  apply ProbJoin.sum_congr
  intro v member
  obtain ⟨a, _, mapped⟩ := List.mem_flatMap.mp member
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mapped
  by_cases eq : l a.1 = r b.1
  · change pairWeight (fiber left l) l r a b * (if f (a.1,b.1) then 1 else 0) =
      pairWeight (fiber left l) l r a b * (if g (a.1,b.1) then 1 else 0)
    rw [agree _ _ eq]
  · simp [pairWeight, eq, Rat.zero_mul]

theorem path_law {t : Nat → Table} {p : Nat → Rat} {n : Nat} (data : PathData t p n)
    {y : Rat} (reached : Reach t (p 0) n y) :
    ∃ law, Valid law ∧ FitsPath law t n ∧
      ∀ a b, pairMass law 0 n a b = anchorCell (p n) (p 0) y a b := by
  induction reached with
  | start =>
    let law : Law Word := [(fun _ => false, 1 - p 0), (fun _ => true, p 0)]
    refine ⟨law, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v present
      simp only [law, List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact (Rat.le_iff_sub_nonneg _ _).mp data.1.2
      · exact data.1.1
    · simp [law, expectation, RationalDefect, Rat.mul_one, Rat.add_zero]
      grind
    · intro j hj
      omega
    · intro a b
      cases a <;> cases b <;>
        simp [law, pairMass, event_sum, RationalDefect, anchorCell, Rat.add_zero, Rat.zero_add] <;> grind
  | @step i x y f _ sub ih =>
    obtain ⟨old, valid, fits, frontier⟩ := ih (prefix_data data (by omega))
    obtain ⟨_, rows, cols⟩ := data.2 i (by omega)
    let right := tripleLaw (t i) f
    let l (w : Word) := (w 0, w i)
    let r (w : Triple) := (w.1,w.2.1)
    obtain ⟨normalized, same, new, edge⟩ := triple_law (t i) f (p 0) x y _ _ sub rows cols
    have compatibility (s : Bool × Bool) : fiber old l s = fiber right r s := by
      obtain ⟨a,b⟩ := s
      rw [pair_event]
      exact (frontier a b).trans (same a b).symm
    let joint := couple old right l r
    have cj := ProbJoin.couple_valid old right l r valid normalized compatibility
    have proj := ProbJoin.couple_projects old right l r valid.1 normalized.1 compatibility
    let extend (w : Word × Triple) : Word := fun j => if j = i+1 then w.2.2.2 else w.1 j
    let law := joint.map fun w => (extend w.1, w.2)
    have pushed (test : Word → Bool) : event law test = event joint (fun w => test (extend w)) :=
      ProbJoin.expect_map joint extend _
    have norm : Valid law := by
      refine ⟨?_, (ProbJoin.expect_map joint extend (fun _ => 1)).trans cj.2⟩
      intro a member
      obtain ⟨v, inside, rfl⟩ := List.mem_map.mp member
      exact cj.1 v inside
    refine ⟨law, norm, ?_, ?_⟩
    · intro j inside a b
      unfold pairMass
      rw [pushed]
      by_cases last : j = i
      · subst j
        have eq := matching_event old right l r
          (fun w => extend w i == a && extend w (i+1) == b)
          (fun w => w.2.2.1 == a && w.2.2.2 == b) (fun u v agrees => by
            have sameI := congrArg Prod.snd agrees
            simp only [l, r] at sameI
            simp [extend, sameI])
        exact eq.trans ((proj.2 _).trans (edge a b))
      · have j0 : j ≠ i+1 := by omega
        have j1 : j+1 ≠ i+1 := by omega
        simp only [extend, j0, j1, ite_false]
        exact (proj.1 (fun w => if w j == a && w (j+1) == b then 1 else 0)).trans
          (fits j (by omega) a b)
    · intro a b
      unfold pairMass
      rw [pushed]
      have eq := matching_event old right l r
        (fun w => extend w 0 == a && extend w (i+1) == b)
        (fun w => w.2.1 == a && w.2.2.2 == b) (fun u v agrees => by
          have same0 := congrArg Prod.fst agrees
          simp only [l, r] at same0
          simp [extend, same0])
      exact eq.trans ((proj.2 _).trans (new a b))

private theorem event_congr {A : Type} (law : Law A) {f g : A → Bool}
    (equal : ∀ w, f w = g w) : event law f = event law g := by
  apply ProbJoin.sum_congr
  intro a _
  change a.2 * (if f a.1 then 1 else 0) = a.2 * (if g a.1 then 1 else 0)
  rw [equal]

private theorem event_partition {A : Type} (law : Law A) (f b : A → Bool) :
    event law (fun w => f w && (b w == false)) + event law (fun w => f w && (b w == true)) =
      event law f := by
  have low : event law (fun w => f w && (b w == false)) = event law (fun w => f w && !b w) :=
    event_congr law (fun w => by cases b w <;> rfl)
  have high : event law (fun w => f w && (b w == true)) = event law (fun w => f w && b w) :=
    event_congr law (fun w => by cases b w <;> rfl)
  rw [low, high]
  exact event_split law f b

theorem path_reaches (law : Law Word) (t : Nat → Table) (n : Nat) (m : Rat)
    (valid : Valid law) (first : event law (fun w => w 0) = m)
    (fits : FitsPath law t n) : Reach t m n (pairMass law 0 n true true) := by
  induction n with
  | zero =>
    have eq : pairMass law 0 0 true true = event law (fun w => w 0) :=
      event_congr law (fun w => by cases w 0 <;> rfl)
    rw [eq, first]
    exact .start
  | succ i ih =>
    let f (a b : Bool) := event law (fun w => w 0 && ((w i == a) && (w (i+1) == b)))
    have r (a : Bool) : row f a = pairMass law 0 i true a := by
      unfold row f
      simp only [← Bool.and_assoc]
      rw [event_partition law (fun w => w 0 && (w i == a)) (fun w => w (i+1))]
      exact event_congr law (fun w => by cases w 0 <;> rfl)
    have c (b : Bool) : col f b = pairMass law 0 (i+1) true b := by
      unfold col f
      have flip (a : Bool) : event law (fun w => w 0 && (w i == a && w (i+1) == b)) =
          event law (fun w => (w 0 && (w (i+1) == b)) && (w i == a)) :=
        event_congr law (fun w => by
          cases w 0 <;> cases w i <;> cases w (i+1) <;> cases a <;> cases b <;> rfl)
      rw [flip, flip, event_partition law (fun w => w 0 && (w (i+1) == b)) (fun w => w i)]
      exact event_congr law (fun w => by cases w 0 <;> rfl)
    have combined : pairMass law 0 i true false + pairMass law 0 i true true = m := by
      unfold pairMass
      rw [event_partition, event_congr law (g := fun w => w 0) (fun w => by cases w 0 <;> rfl),
        first]
    apply Reach.step (ih (fun j hj => fits j (by omega))) (f := f)
    refine ⟨?_, ?_, r true, c true⟩
    · intro a b
      refine ⟨event_nonnegative law valid _, ?_⟩
      rw [← fits i (by omega) a b]
      exact event_mono law valid _ _ (fun w h => by
        simp only [Bool.and_eq_true] at h
        simp only [Bool.and_eq_true]
        exact h.2)
    · rw [r]
      grind

def FitsCycle (law : Law Word) (t : Nat → Table) (n : Nat) : Prop :=
  ∀ i < n, ∀ a b, pairMass law i (if i+1 = n then 0 else i+1) a b = t i a b

theorem cycle_closes {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (positive : 0 < n) (data : PathData t p n) (last : p n = p 0) :
    (∃ law, Valid law ∧ FitsCycle law t n) ↔ Reach t (p 0) n (p 0) := by
  constructor
  · rintro ⟨law, valid, fits⟩
    let openWord (w : Word) : Word := fun i => if i = n then w 0 else w i
    let path := law.map fun a => (openWord a.1, a.2)
    have projected (test : Word → Bool) : event path test = event law (fun w => test (openWord w)) :=
      ProbJoin.expect_map law openWord _
    have pathValid : Valid path := by
      refine ⟨?_, (ProbJoin.expect_map law openWord (fun _ => 1)).trans valid.2⟩
      intro a member
      obtain ⟨w, inside, rfl⟩ := List.mem_map.mp member
      exact valid.1 w inside
    have pathFits : FitsPath path t n := by
      intro i inside a b
      unfold pairMass
      rw [projected]
      by_cases final : i+1 = n
      · simpa only [openWord, pairMass, show i ≠ n by omega, final, ite_false, ite_true]
          using fits i inside a b
      · simpa only [openWord, pairMass, show i ≠ n by omega, final, ite_false] using fits i inside a b
    have one := (data.2 0 positive).2.1 true
    have m : event path (fun w => w 0) = p 0 := by
      have s := event_partition path (fun w => w 0 == true) (fun w => w 1)
      change pairMass path 0 1 true false + pairMass path 0 1 true true = _ at s
      rw [pathFits 0 positive true false, pathFits 0 positive true true] at s
      exact (event_congr path (fun w => by cases w 0 <;> rfl)).trans
        (s.symm.trans one)
    have endMass : pairMass path 0 n true true = p 0 := by
      unfold pairMass
      rw [projected, ← m, projected]
      exact event_congr law (fun w => by
        simp only [openWord, show 0 ≠ n by omega, ite_false, ite_true]
        cases w 0 <;> rfl)
    have flow := path_reaches path t n (p 0) pathValid m pathFits
    rwa [endMass] at flow
  · intro closed
    obtain ⟨law, valid, fit, frontier⟩ := path_law data closed
    have wrong (a b : Bool) (unequal : a ≠ b) :
        fiber law (fun w => (w 0,w n)) (a,b) = 0 := by
      rw [pair_event]
      change pairMass law 0 n a b = 0
      rw [frontier a b, last]
      cases a <;> cases b <;> simp [anchorCell] at * <;> grind
    refine ⟨law, valid, ?_⟩
    intro i hi a b
    by_cases final : i+1 = n
    · simp only [final, ite_true]
      calc
        _ = pairMass law i (i+1) a b := by
          unfold pairMass
          rw [final, event_sum, event_sum]
          apply ProbJoin.sum_congr
          intro atom member
          change (if atom.1 i == a && atom.1 0 == b then atom.2 else 0) =
            (if atom.1 i == a && atom.1 n == b then atom.2 else 0)
          by_cases same : atom.1 0 = atom.1 n
          · rw [same]
          · simp [ProbJoin.zero_fiber_weight law _ atom valid.1 member (wrong _ _ same)]
        _ = _ := fit i hi a b
    · simp only [final, ite_false]
      exact fit i hi a b

theorem biased_cycle_feasible {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (positive : 0 < n) (data : PathData t p n) (last : p n = p 0) :
    (∃ law, Valid law ∧ FitsCycle law t n) ↔ Within
      (intervals t (p 0) n).1 (intervals t (p 0) n).2 (p 0) :=
  (cycle_closes positive data last).trans (intervals_exact data (p 0))

#print axioms flow_exact
#print axioms any_subflow_bounds
#print axioms projected_interval
#print axioms predecessor_fits
#print axioms intervals_exact
#print axioms path_law
#print axioms path_reaches
#print axioms cycle_closes
#print axioms biased_cycle_feasible

def disagreement (t : Table) : Rat := t false true + t true false

def frechetLo (m p : Rat) : Rat := max (m - p) (p - m)
def frechetHi (m p : Rat) : Rat := min (m + p) (2 - m - p)

def parityLo (lo hi b : Rat) : Rat := max 0 (max (lo - b) (b - hi))
def parityHi (lo hi b : Rat) : Rat := min 1 (min (hi + b) (2 - lo - b))

def parityIntervals (t : Nat → Table) : Nat → Rat × Rat
  | 0 => (0, 0)
  | i + 1 =>
    let (lo, hi) := parityIntervals t i
    (parityLo lo hi (disagreement (t i)), parityHi lo hi (disagreement (t i)))

private theorem max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a :=
  Rat.le_antisymm (max_le.mpr ⟨Rat.le_refl, h⟩) (le_max_left _ _)

private theorem max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b :=
  Rat.le_antisymm (max_le.mpr ⟨h, Rat.le_refl⟩) (le_max_right _ _)

private theorem min_eq_left {a b : Rat} (h : a ≤ b) : min a b = a :=
  Rat.le_antisymm (min_le_left _ _) (le_min.mpr ⟨Rat.le_refl, h⟩)

private theorem min_eq_right {a b : Rat} (h : b ≤ a) : min a b = b :=
  Rat.le_antisymm (min_le_right _ _) (le_min.mpr ⟨h, Rat.le_refl⟩)

private theorem max_swap (a b : Rat) : max a b = max b a :=
  Rat.le_antisymm (max_le.mpr ⟨le_max_right _ _, le_max_left _ _⟩)
    (max_le.mpr ⟨le_max_right _ _, le_max_left _ _⟩)

private theorem min_swap (a b : Rat) : min a b = min b a :=
  Rat.le_antisymm (le_min.mpr ⟨min_le_right _ _, min_le_left _ _⟩)
    (le_min.mpr ⟨min_le_right _ _, min_le_left _ _⟩)

private theorem frechet_lo_nonnegative (m p : Rat) : 0 ≤ frechetLo m p := by
  unfold frechetLo
  rw [Rat.max_def]
  split <;> grind

private theorem frechet_hi_le_one (m p : Rat) : frechetHi m p ≤ 1 := by
  unfold frechetHi
  rw [Rat.min_def]
  split <;> grind

private theorem turn_min (k a b : Rat) :
    k - 2 * min a b = max (k - 2*a) (k - 2*b) := by
  rcases (Rat.le_total : a ≤ b ∨ b ≤ a) with h | h
  · rw [min_eq_left h, max_eq_left (by grind)]
  · rw [min_eq_right h, max_eq_right (by grind)]

private theorem turn_max (k a b : Rat) :
    k - 2 * max a b = min (k - 2*a) (k - 2*b) := by
  rcases (Rat.le_total : a ≤ b ∨ b ≤ a) with h | h
  · rw [max_eq_right h, min_eq_right (by grind)]
  · rw [max_eq_left h, min_eq_left (by grind)]

theorem cells_from_disagreement (t : Table) (p q : Rat)
    (left : ∀ a, row t a = Bernoulli p a) (right : ∀ b, col t b = Bernoulli q b) :
    2 * t false false = 2 - p - q - disagreement t ∧
    2 * t false true = q - p + disagreement t ∧
    2 * t true false = p - q + disagreement t ∧
    2 * t true true = p + q - disagreement t := by
  have l0 := left false
  have l1 := left true
  have r1 := right true
  simp only [row, col, Bernoulli, Bool.false_eq_true, ite_false, ite_true] at l0 l1 r1
  unfold disagreement
  grind

theorem reflect_interval_step (t : Table) (m p q lo hi : Rat)
    (left : ∀ a, row t a = Bernoulli p a) (right : ∀ b, col t b = Bernoulli q b) :
    m + q - 2 * upper t m lo hi =
      max (frechetLo m q) (max (m+p-2*hi-disagreement t) (disagreement t-(m+p-2*lo))) ∧
    m + q - 2 * lower t m lo hi =
      min (frechetHi m q) (min (m+p-2*lo+disagreement t) (2-(m+p-2*hi)-disagreement t)) := by
  obtain ⟨ff, ft, tf, tt⟩ := cells_from_disagreement t p q left right
  have r0 := right false
  have r1 := right true
  simp only [Bernoulli, Bool.false_eq_true, ite_false, ite_true] at r0 r1
  have ar : m+q-2*m = q-m := by grind
  have br : m+q-2*col t true = m-q := by grind
  have cr : m+q-2*(hi+t false true) = m+p-2*hi-disagreement t := by grind
  have dr : m+q-2*(m-lo+t true true) = disagreement t-(m+p-2*lo) := by grind
  have al : m+q-2*0 = m+q := by grind
  have bl : m+q-2*(m-col t false) = 2-m-q := by grind
  have cl : m+q-2*(m-hi-t false false) = 2-(m+p-2*hi)-disagreement t := by grind
  have dl : m+q-2*(lo-t true false) = m+p-2*lo+disagreement t := by grind
  constructor
  · simp only [upper, turn_min, ar, br, cr, dr, frechetLo]
    rw [max_swap (q - m) (m - q)]
  · simp only [lower, turn_max, al, bl, cl, dl, frechetHi]
    rw [min_swap (2 - (m + p - 2 * hi) - disagreement t) (m + p - 2 * lo + disagreement t)]

private theorem lo_intersection (m p q b lo hi : Rat)
    (qp : q-p ≤ b) (pq : p-q ≤ b) (ab : b ≤ p+q) (co : b ≤ 2-p-q) :
    max (frechetLo m q) (max (max (frechetLo m p) lo - b) (b - min (frechetHi m p) hi)) =
      max (frechetLo m q) (parityLo lo hi b) := by
  have source (x : Rat) :
      max (frechetLo m q) (max (max (frechetLo m p) lo - b) (b - min (frechetHi m p) hi)) ≤ x ↔
      (m-q ≤ x ∧ q-m ≤ x) ∧ lo-b ≤ x ∧ b-hi ≤ x := by
    simp only [max_le]
    rw [show max (frechetLo m p) lo - b ≤ x ↔ max (frechetLo m p) lo ≤ x+b by grind, max_le,
      show b-min (frechetHi m p) hi ≤ x ↔ b-x ≤ min (frechetHi m p) hi by grind, le_min]
    simp only [frechetLo, frechetHi, max_le, le_min]
    grind
  have target (x : Rat) :
      max (frechetLo m q) (parityLo lo hi b) ≤ x ↔
      (m-q ≤ x ∧ q-m ≤ x) ∧ lo-b ≤ x ∧ b-hi ≤ x := by
    simp only [frechetLo, parityLo, max_le]
    grind
  exact Rat.le_antisymm ((source _).mpr ((target _).mp Rat.le_refl))
    ((target _).mpr ((source _).mp Rat.le_refl))

private theorem hi_intersection (m p q b lo hi : Rat)
    (qp : q-p ≤ b) (pq : p-q ≤ b) (ab : b ≤ p+q) (co : b ≤ 2-p-q) :
    min (frechetHi m q) (min (min (frechetHi m p) hi + b) (2 - max (frechetLo m p) lo - b)) =
      min (frechetHi m q) (parityHi lo hi b) := by
  have source (x : Rat) :
      x ≤ min (frechetHi m q) (min (min (frechetHi m p) hi + b) (2 - max (frechetLo m p) lo - b)) ↔
      (x ≤ m+q ∧ x ≤ 2-m-q) ∧ x ≤ hi+b ∧ x ≤ 2-lo-b := by
    simp only [le_min]
    rw [show x ≤ min (frechetHi m p) hi + b ↔ x-b ≤ min (frechetHi m p) hi by grind, le_min,
      show x ≤ 2-max (frechetLo m p) lo-b ↔ max (frechetLo m p) lo ≤ 2-b-x by grind, max_le]
    simp only [frechetLo, frechetHi, max_le, le_min]
    grind
  have target (x : Rat) :
      x ≤ min (frechetHi m q) (parityHi lo hi b) ↔
      (x ≤ m+q ∧ x ≤ 2-m-q) ∧ x ≤ hi+b ∧ x ≤ 2-lo-b := by
    simp only [frechetHi, parityHi, le_min]
    grind
  exact Rat.le_antisymm ((target _).mpr ((source _).mp Rat.le_refl))
    ((source _).mpr ((target _).mp Rat.le_refl))

theorem frechet_does_not_accumulate (t : Table) (m p q lo hi : Rat)
    (positive : Nonnegative t)
    (left : ∀ a, row t a = Bernoulli p a) (right : ∀ b, col t b = Bernoulli q b) :
    max (frechetLo m q)
        (max (max (frechetLo m p) lo - disagreement t) (disagreement t - min (frechetHi m p) hi)) =
      max (frechetLo m q) (parityLo lo hi (disagreement t)) ∧
    min (frechetHi m q)
        (min (min (frechetHi m p) hi + disagreement t) (2 - max (frechetLo m p) lo - disagreement t)) =
      min (frechetHi m q) (parityHi lo hi (disagreement t)) := by
  obtain ⟨ff, ft, tf, tt⟩ := cells_from_disagreement t p q left right
  have a := positive false false
  have b := positive false true
  have c := positive true false
  have d := positive true true
  have qp : q-p ≤ disagreement t := by grind
  have pq : p-q ≤ disagreement t := by grind
  have ab : disagreement t ≤ p+q := by grind
  have co : disagreement t ≤ 2-p-q := by grind
  exact ⟨lo_intersection _ _ _ _ _ _ qp pq ab co, hi_intersection _ _ _ _ _ _ qp pq ab co⟩

private theorem disagreement_unit (t : Table) (p : Rat) (positive : Nonnegative t)
    (left : ∀ a, row t a = Bernoulli p a) : Unit (disagreement t) := by
  have a := left false
  have b := left true
  have ff := positive false false
  have tt := positive true true
  have ft := positive false true
  have tf := positive true false
  simp only [row, Bernoulli, Bool.false_eq_true, ite_false, ite_true] at a b
  unfold Unit disagreement
  grind

private theorem parity_bounded {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) : Unit (parityIntervals t n).1 ∧ Unit (parityIntervals t n).2 := by
  induction n with
  | zero =>
    have unit : Unit 0 := ⟨Rat.le_refl, by decide⟩
    exact ⟨unit, unit⟩
  | succ n ih =>
    obtain ⟨⟨loPos, loUnit⟩, ⟨hiPos, hiUnit⟩⟩ := ih (prefix_data data (by omega))
    let lo := (parityIntervals t n).1
    let hi := (parityIntervals t n).2
    obtain ⟨positive, rows, _⟩ := data.2 n (by omega)
    obtain ⟨bp, bu⟩ := disagreement_unit (t n) (p n) positive rows
    change Unit (parityLo lo hi (disagreement (t n))) ∧ Unit (parityHi lo hi (disagreement (t n)))
    refine ⟨⟨le_max_left _ _, ?_⟩, ⟨?_, min_le_left _ _⟩⟩
    · simp only [parityLo, max_le]
      exact ⟨by decide, by grind, by grind⟩
    · simp only [parityHi, le_min]
      exact ⟨by decide, by grind, by grind⟩

private theorem parallel_lo (m : Rat) : frechetLo m m = 0 := by
  unfold frechetLo
  rw [Rat.sub_self, max_eq_left Rat.le_refl]

theorem disagreement_interval {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) :
    p 0 + p n - 2 * (intervals t (p 0) n).2 = max (frechetLo (p 0) (p n)) (parityIntervals t n).1 ∧
    p 0 + p n - 2 * (intervals t (p 0) n).1 = min (frechetHi (p 0) (p n)) (parityIntervals t n).2 := by
  induction n with
  | zero =>
    let m := p 0
    have reflected : m + m - 2*m = 0 := by grind
    have left : max (frechetLo m m) 0 = 0 := by rw [parallel_lo, max_eq_left Rat.le_refl]
    have hh : 0 ≤ frechetHi m m := by
      have pos := data.1.1
      have high := data.1.2
      simp only [frechetHi, le_min]
      exact ⟨by grind, by grind⟩
    exact ⟨reflected.trans left.symm, reflected.trans (min_eq_right hh).symm⟩
  | succ n ih =>
    let lo := (intervals t (p 0) n).1
    let hi := (intervals t (p 0) n).2
    let low := (parityIntervals t n).1
    let high := (parityIntervals t n).2
    have old := ih (prefix_data data (by omega))
    obtain ⟨pos, left, right⟩ := data.2 n (by omega)
    obtain ⟨nextLo, nextHi⟩ := reflect_interval_step (t n) (p 0) (p n) (p (n+1)) lo hi left right
    obtain ⟨clipLo, clipHi⟩ := frechet_does_not_accumulate (t n) (p 0) (p n) (p (n+1))
      low high pos left right
    change p 0 + p (n+1) - 2 * upper (t n) (p 0) lo hi =
        max (frechetLo (p 0) (p (n+1))) (parityLo low high (disagreement (t n))) ∧
      p 0 + p (n+1) - 2 * lower (t n) (p 0) lo hi =
        min (frechetHi (p 0) (p (n+1))) (parityHi low high (disagreement (t n)))
    change p 0 + p n - 2 * hi = max (frechetLo (p 0) (p n)) low ∧
      p 0 + p n - 2 * lo = min (frechetHi (p 0) (p n)) high at old
    rw [old.1, old.2] at nextLo nextHi
    exact ⟨nextLo.trans clipLo, nextHi.trans clipHi⟩

theorem closing_disagreement {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) (last : p n = p 0) :
    2 * (p 0 - (intervals t (p 0) n).2) = (parityIntervals t n).1 := by
  have q := (disagreement_interval data).1
  have pos := (parity_bounded data).1.1
  rw [last, parallel_lo, max_eq_right pos] at q
  grind

theorem least_closing_disagreement {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (data : PathData t p n) (last : p n = p 0) :
    (∃ x, Reach t (p 0) n x ∧ 2 * (p 0 - x) = (parityIntervals t n).1) ∧
      ∀ x, Reach t (p 0) n x → (parityIntervals t n).1 ≤ 2 * (p 0 - x) := by
  have eq := closing_disagreement data last
  obtain ⟨x, reachable⟩ := reach_some data
  have between := (intervals_exact data x).mp reachable
  have order := Rat.le_trans between.1 between.2
  refine ⟨⟨_, (intervals_exact data _).mpr ⟨order, Rat.le_refl⟩, eq⟩, ?_⟩
  intro x found
  have upper := ((intervals_exact data x).mp found).2
  grind

theorem parity_closing_criterion {t : Nat → Table} {p : Nat → Rat} {n : Nat}
    (positive : 0 < n) (data : PathData t p n) (last : p n = p 0) :
    (∃ law, Valid law ∧ FitsCycle law t n) ↔ (parityIntervals t n).1 = 0 := by
  rw [biased_cycle_feasible positive data last]
  have eq := closing_disagreement data last
  have pos := (parity_bounded data).1.1
  constructor
  · intro fits
    have above := fits.2
    grind
  · intro zero
    have hi : (intervals t (p 0) n).2 = p 0 := by grind
    obtain ⟨x, existsX⟩ := reach_some data
    have between := (intervals_exact data x).mp existsX
    rw [hi] at between
    exact ⟨Rat.le_trans between.1 between.2, by rw [hi]; exact Rat.le_refl⟩

private theorem parity_congr (t s : Nat → Table) (n : Nat)
    (agree : ∀ i < n, disagreement (t i) = disagreement (s i)) :
    parityIntervals t n = parityIntervals s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parityIntervals, parityIntervals, ih (fun i hi => agree i (by omega)), agree n (by omega)]

theorem same_disagreement_feasibility {t s : Nat → Table} {p q : Nat → Rat} {n : Nat}
    (positive : 0 < n) (tData : PathData t p n) (sData : PathData s q n)
    (tLast : p n = p 0) (sLast : q n = q 0)
    (agree : ∀ i < n, disagreement (t i) = disagreement (s i)) :
    (∃ law, Valid law ∧ FitsCycle law t n) ↔ (∃ law, Valid law ∧ FitsCycle law s n) := by
  rw [parity_closing_criterion positive tData tLast, parity_closing_criterion positive sData sLast,
    parity_congr t s n agree]

#print axioms cells_from_disagreement
#print axioms reflect_interval_step
#print axioms frechet_does_not_accumulate
#print axioms disagreement_interval
#print axioms closing_disagreement
#print axioms least_closing_disagreement
#print axioms parity_closing_criterion
#print axioms same_disagreement_feasibility

end BiasedCycle

namespace ComponentRepair

open WeightedProfileDefect (RationalDefect)
open ProbJoin (Law Valid expectation)

structure Problem (A C : Type) where
  cells : List C
  readout : C → A → Rat
  target : C → Rat

def cost {A C : Type} (problem : Problem A C) (law : Law A) : Rat :=
  RationalDefect (fun c => (expectation law (problem.readout c) - problem.target c).abs)
    problem.cells

def combine {A B C D : Type} (left : Problem A C) (right : Problem B D) :
    Problem (A × B) (C ⊕ D) where
  cells := left.cells.map Sum.inl ++ right.cells.map Sum.inr
  readout
    | .inl c, ab => left.readout c ab.1
    | .inr d, ab => right.readout d ab.2
  target
    | .inl c => left.target c
    | .inr d => right.target d

def project {A B : Type} (law : Law A) (f : A → B) : Law B :=
  law.map fun a => (f a.1, a.2)

theorem project_valid {A B : Type} (law : Law A) (f : A → B) (valid : Valid law) :
    Valid (project law f) := by
  refine ⟨?_, (ProbJoin.expect_map law f (fun _ => 1)).trans valid.2⟩
  intro a member
  obtain ⟨v, present, rfl⟩ := List.mem_map.mp member
  exact valid.1 v present

theorem cost_projects {A B C D : Type} (left : Problem A C) (right : Problem B D)
    (law : Law (A × B)) :
    cost (combine left right) law =
      cost left (project law Prod.fst) + cost right (project law Prod.snd) := by
  unfold cost
  simp only [combine, project, ProbJoin.sum_append, ProbJoin.sum_map, ProbJoin.expect_map]

def product {A B : Type} (left : Law A) (right : Law B) : Law (A × B) :=
  left.flatMap fun a => right.map fun b => ((a.1, b.1), a.2 * b.2)

private theorem one_fiber {A : Type} (law : Law A) (valid : Valid law) (u : Unit) :
    ProbJoin.fiber law (fun _ => ()) u = 1 := by
  cases u
  rw [ProbJoin.fiber_observes]
  exact valid.2

private theorem product_coupling {A B : Type} (left : Law A) (right : Law B) (valid : Valid left) :
    product left right = ProbJoin.couple left right (fun _ => ()) (fun _ => ()) := by
  have divide (x : Rat) : x / 1 = x := by
    simpa only [Rat.mul_one] using Rat.div_mul_cancel (a := x) (by decide : (1 : Rat) ≠ 0)
  simp only [product, ProbJoin.couple, ProbJoin.pairWeight, one_fiber left valid, ite_true, divide]

theorem product_valid {A B : Type} (left : Law A) (right : Law B)
    (lv : Valid left) (rv : Valid right) : Valid (product left right) := by
  rw [product_coupling left right lv]
  exact ProbJoin.couple_valid left right (fun _ => ()) (fun _ => ()) lv rv
    (fun u => (one_fiber left lv u).trans (one_fiber right rv u).symm)

theorem product_cost {A B C D : Type} (left : Problem A C) (right : Problem B D)
    (l : Law A) (r : Law B) (lv : Valid l) (rv : Valid r) :
    cost (combine left right) (product l r) = cost left l + cost right r := by
  rw [cost_projects, product_coupling l r lv]
  have both := ProbJoin.couple_projects l r (fun _ => ()) (fun _ => ()) lv.1 rv.1
    (fun u => (one_fiber l lv u).trans (one_fiber r rv u).symm)
  unfold cost
  simp only [project, ProbJoin.expect_map, both.1, both.2]

def Optimal {A C : Type} (problem : Problem A C) (law : Law A) : Prop :=
  Valid law ∧ ∀ candidate, Valid candidate → cost problem law ≤ cost problem candidate

theorem product_optimal {A B C D : Type} (left : Problem A C) (right : Problem B D)
    (l : Law A) (r : Law B) (lBest : Optimal left l) (rBest : Optimal right r) :
    Optimal (combine left right) (product l r) := by
  refine ⟨product_valid l r lBest.1 rBest.1, ?_⟩
  intro joint valid
  rw [product_cost left right l r lBest.1 rBest.1, cost_projects]
  have leL := lBest.2 _ (project_valid joint Prod.fst valid)
  have leR := rBest.2 _ (project_valid joint Prod.snd valid)
  exact Rat.le_trans (Rat.add_le_add_right.mpr leL) (Rat.add_le_add_left.mpr leR)

theorem optimum_iff_projections {A B C D : Type} (left : Problem A C) (right : Problem B D)
    (law : Law (A × B)) (valid : Valid law) :
    Optimal (combine left right) law ↔
      Optimal left (project law Prod.fst) ∧ Optimal right (project law Prod.snd) := by
  let l := project law Prod.fst
  let r := project law Prod.snd
  have lv := project_valid law Prod.fst valid
  have rv := project_valid law Prod.snd valid
  constructor
  · intro optimum
    refine ⟨⟨lv, ?_⟩, ⟨rv, ?_⟩⟩
    · intro alternative legal
      have h := optimum.2 _ (product_valid alternative r legal rv)
      rw [cost_projects, product_cost left right alternative r legal rv] at h
      exact Rat.add_le_add_right.mp h
    · intro alternative legal
      have h := optimum.2 _ (product_valid l alternative lv legal)
      rw [cost_projects, product_cost left right l alternative lv legal] at h
      exact Rat.add_le_add_left.mp h
  · rintro ⟨leftBest, rightBest⟩
    have optimal := product_optimal left right l r leftBest rightBest
    refine ⟨valid, ?_⟩
    intro candidate admissible
    rw [cost_projects, ← product_cost left right l r lv rv]
    exact optimal.2 candidate admissible

inductive Partition : Type → Type → Type 1 where
  | component {A C : Type} (problem : Problem A C) (law : Law A) :
      Optimal problem law → Partition A C
  | join {A B C D : Type} : Partition A C → Partition B D → Partition (A × B) (C ⊕ D)

def partitionProblem {A C : Type} : Partition A C → Problem A C
  | .component problem _ _ => problem
  | .join left right => combine (partitionProblem left) (partitionProblem right)

def partitionLaw {A C : Type} : Partition A C → Law A
  | .component _ law _ => law
  | .join left right => product (partitionLaw left) (partitionLaw right)

def sumOptima {A C : Type} : Partition A C → Rat
  | .component problem law _ => cost problem law
  | .join left right => sumOptima left + sumOptima right

theorem partition_optimal {A C : Type} (partition : Partition A C) :
    Optimal (partitionProblem partition) (partitionLaw partition) := by
  induction partition with
  | component _ _ optimum => exact optimum
  | join _ _ left right => exact product_optimal _ _ _ _ left right

theorem partition_cost {A C : Type} (partition : Partition A C) :
    cost (partitionProblem partition) (partitionLaw partition) = sumOptima partition := by
  induction partition with
  | component => rfl
  | join l r left right =>
    change cost (combine (partitionProblem l) (partitionProblem r))
      (product (partitionLaw l) (partitionLaw r)) = _
    rw [product_cost _ _ _ _ (partition_optimal l).1 (partition_optimal r).1, left, right]
    rfl

#print axioms project_valid
#print axioms cost_projects
#print axioms product_valid
#print axioms product_cost
#print axioms product_optimal
#print axioms optimum_iff_projections
#print axioms partition_optimal
#print axioms partition_cost

end ComponentRepair

namespace ProbSeparatorRepair

open WeightedProfileDefect (RationalDefect rational_defect_mono rational_defect_nonneg
  rational_defect_zero_iff)

def distance {A : Type} (rows : List A) (p q : A → Rat) : Rat :=
  RationalDefect (fun a => (p a - q a).abs) rows

def tableDistance {S A : Type} (keys : List S) (rows : List A) (p q : S → A → Rat) : Rat :=
  RationalDefect (fun s => distance rows (p s) (q s)) keys

def masses {S A : Type} (rows : List A) (p : S → A → Rat) (s : S) : Rat :=
  RationalDefect (p s) rows

private theorem le_abs (x : Rat) : x ≤ x.abs := by
  by_cases h : 0 ≤ x
  · exact (Rat.abs_of_nonneg h).symm ▸ Rat.le_refl
  · exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp h)) Rat.abs_nonneg

private theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  by_cases h : 0 ≤ x + y
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (le_abs x)) (Rat.add_le_add_left.mpr (le_abs y))
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h)), Rat.neg_add]
    have hx : -x ≤ x.abs := by simpa only [Rat.abs_neg] using le_abs (-x)
    have hy : -y ≤ y.abs := by simpa only [Rat.abs_neg] using le_abs (-y)
    exact Rat.le_trans (Rat.add_le_add_right.mpr hx) (Rat.add_le_add_left.mpr hy)

private theorem abs_sum_le {A : Type} (rows : List A) (f : A → Rat) :
    (RationalDefect f rows).abs ≤ RationalDefect (fun a => (f a).abs) rows := by
  induction rows with
  | nil => simp [RationalDefect]
  | cons a rest ih =>
    simpa only [RationalDefect] using
      Rat.le_trans (abs_add_le (f a) (RationalDefect f rest)) (Rat.add_le_add_left.mpr ih)

private theorem sum_sub {A : Type} (rows : List A) (p q : A → Rat) :
    RationalDefect (fun a => p a - q a) rows = RationalDefect p rows - RationalDefect q rows := by
  induction rows with
  | nil => simp [RationalDefect, Rat.sub_eq_add_neg, Rat.add_zero]
  | cons a rest ih =>
    simp only [RationalDefect, ih]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl

theorem marginal_contracts {S A : Type} (keys : List S) (rows : List A) (p q : S → A → Rat) :
    distance keys (masses rows p) (masses rows q) ≤ tableDistance keys rows p q := by
  apply rational_defect_mono
  intro s _
  simpa only [masses, distance, sum_sub] using abs_sum_le rows (fun a => p s a - q s a)

private theorem distance_triangle {A : Type} (rows : List A) (p q r : A → Rat) :
    distance rows p r ≤ distance rows p q + distance rows q r := by
  unfold distance
  rw [← ProbJoin.sum_add]
  apply rational_defect_mono
  intro a _
  have split : p a - r a = (p a - q a) + (q a - r a) := by
    simp only [Rat.sub_eq_add_neg]
    rw [Rat.add_assoc, ← Rat.add_assoc (-q a), Rat.neg_add_cancel, Rat.zero_add]
  rw [split]
  exact abs_add_le _ _

theorem separator_lower_bound {S A B : Type} (keys : List S) (xs : List A) (ys : List B)
    (p u : S → A → Rat) (q v : S → B → Rat) (agrees : masses xs u = masses ys v) :
    distance keys (masses xs p) (masses ys q) ≤
      tableDistance keys xs p u + tableDistance keys ys v q := by
  refine Rat.le_trans (distance_triangle keys _ (masses xs u) _) ?_
  rw [agrees]
  refine Rat.le_trans (Rat.add_le_add_right.mpr ?_) (Rat.add_le_add_left.mpr
    (marginal_contracts keys ys v q))
  rw [← agrees]
  exact marginal_contracts keys xs p u

def conditional {B : Type} [DecidableEq B] (ys : List B) (first : B) (q : B → Rat)
    (b : B) : Rat :=
  if RationalDefect q ys = 0 then (if first = b then 1 else 0) else q b / RationalDefect q ys

private theorem conditional_sum {B : Type} [DecidableEq B] (ys : List B) (first : B)
    (q : B → Rat) (unique : ys.Nodup) (present : first ∈ ys) :
    RationalDefect (conditional ys first q) ys = 1 := by
  by_cases h : RationalDefect q ys = 0
  · rw [show conditional ys first q = (fun b => if first = b then 1 else 0) from
      funext fun b => by simp only [conditional, h, ite_true]]
    exact ProbJoin.sum_one_cell ys first 1 unique present
  · calc
      _ = RationalDefect (fun b => (RationalDefect q ys)⁻¹ * q b) ys := by
        exact ProbJoin.sum_congr fun b _ => by simp only [conditional, h, ite_false,
          Rat.div_def, Rat.mul_comm (q b)]
      _ = _ := by
        rw [ProbJoin.sum_scale]
        simpa only [Rat.div_def, Rat.one_mul] using Rat.div_mul_cancel (a := 1) h

private theorem conditional_nonneg {B : Type} [DecidableEq B] (ys : List B) (first : B)
    (q : B → Rat) (nonneg : ∀ b ∈ ys, 0 ≤ q b) (b : B) (member : b ∈ ys) :
    0 ≤ conditional ys first q b := by
  unfold conditional
  split
  · split <;> decide
  · rename_i nz
    have pos := Rat.lt_of_le_of_ne (rational_defect_nonneg q ys nonneg) (Ne.symm nz)
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.zero_mul, Rat.div_mul_cancel nz]
    exact nonneg b member

private theorem conditional_factor {B : Type} [DecidableEq B] (ys : List B) (first : B)
    (q : B → Rat) (nonneg : ∀ b ∈ ys, 0 ≤ q b) (b : B) (member : b ∈ ys) :
    RationalDefect q ys * conditional ys first q b = q b := by
  unfold conditional
  split
  · rename_i zero
    rw [zero, Rat.zero_mul, (rational_defect_zero_iff q ys nonneg).mp zero b member]
  · rename_i nz
    rw [Rat.mul_comm, Rat.div_mul_cancel nz]

private theorem abs_mul_nonneg (x k : Rat) (hk : 0 ≤ k) : (x * k).abs = x.abs * k := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg h hk), Rat.abs_of_nonneg h]
  · have hx := Rat.le_of_lt (Rat.not_le.mp h)
    have hm : x * k ≤ 0 := by
      simpa only [Rat.zero_mul] using Rat.mul_le_mul_of_nonneg_right hx hk
    rw [Rat.abs_of_nonpos hm, Rat.abs_of_nonpos hx, Rat.neg_mul]

def lift {S B : Type} [DecidableEq B] (ys : List B) (first : B) (q : S → B → Rat)
    (target : S → Rat) (s : S) (b : B) : Rat :=
  target s * conditional ys first (q s) b

theorem lift_preserves_requested_mass {S B : Type} [DecidableEq B] (ys : List B) (first : B)
    (q : S → B → Rat) (target : S → Rat) (unique : ys.Nodup) (present : first ∈ ys) :
    masses ys (lift ys first q target) = target := by
  funext s
  change RationalDefect (fun b => target s * conditional ys first (q s) b) ys = target s
  rw [ProbJoin.sum_scale, conditional_sum ys first (q s) unique present, Rat.mul_one]

theorem lift_distance {S B : Type} [DecidableEq B] (keys : List S) (ys : List B) (first : B)
    (q : S → B → Rat) (target : S → Rat) (unique : ys.Nodup) (present : first ∈ ys)
    (nonneg : ∀ s ∈ keys, ∀ b ∈ ys, 0 ≤ q s b) :
    tableDistance keys ys (lift ys first q target) q = distance keys target (masses ys q) := by
  apply ProbJoin.sum_congr
  intro s member
  unfold distance
  calc
    _ = RationalDefect
        (fun b => (target s - masses ys q s).abs * conditional ys first (q s) b) ys := by
      apply ProbJoin.sum_congr
      intro b hb
      rw [lift, ← conditional_factor ys first (q s) (nonneg s member) b hb]
      change (target s * conditional ys first (q s) b -
        masses ys q s * conditional ys first (q s) b).abs = _
      have distribute (x y k : Rat) : x * k - y * k = (x - y) * k := by
        simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
      rw [distribute, abs_mul_nonneg _ _ (conditional_nonneg ys first (q s) (nonneg s member) b hb)]
    _ = _ := by rw [ProbJoin.sum_scale, conditional_sum ys first (q s) unique present, Rat.mul_one]

def leftProjection {S A B : Type} (ys : List B) (law : S → A → B → Rat) (s : S) (a : A) : Rat :=
  RationalDefect (law s a) ys

def rightProjection {S A B : Type} (xs : List A) (law : S → A → B → Rat) (s : S) (b : B) : Rat :=
  RationalDefect (fun a => law s a b) xs

theorem joint_projection_agrees {S A B : Type} (xs : List A) (ys : List B)
    (law : S → A → B → Rat) : masses xs (leftProjection ys law) = masses ys (rightProjection xs law) := by
  funext s
  exact ProbJoin.sum_swap xs ys (law s)

theorem exact_two_context_repair {S A B : Type} [DecidableEq B]
    (keys : List S) (xs : List A) (ys : List B) (first : B) (p : S → A → Rat) (q : S → B → Rat)
    (unique : ys.Nodup) (present : first ∈ ys)
    (pNonneg : ∀ s ∈ keys, ∀ a ∈ xs, 0 ≤ p s a)
    (pTotal : RationalDefect (masses xs p) keys = 1)
    (qNonneg : ∀ s ∈ keys, ∀ b ∈ ys, 0 ≤ q s b) :
    ∃ joint : S → A → B → Rat,
      (∀ s ∈ keys, ∀ a ∈ xs, ∀ b ∈ ys, 0 ≤ joint s a b) ∧
      RationalDefect (masses xs (leftProjection ys joint)) keys = 1 ∧
      leftProjection ys joint = p ∧
      rightProjection xs joint = lift ys first q (masses xs p) ∧
      tableDistance keys ys (rightProjection xs joint) q =
        distance keys (masses xs p) (masses ys q) ∧
      ∀ candidate : S → A → B → Rat,
        distance keys (masses xs p) (masses ys q) ≤
          tableDistance keys xs p (leftProjection ys candidate) +
            tableDistance keys ys (rightProjection xs candidate) q := by
  let joint (s : S) (a : A) (b : B) := p s a * conditional ys first (q s) b
  have left : leftProjection ys joint = p := by
    funext s a
    simp only [leftProjection, joint, ProbJoin.sum_scale,
      conditional_sum ys first (q s) unique present, Rat.mul_one]
  have right : rightProjection xs joint = lift ys first q (masses xs p) := by
    funext s b
    change RationalDefect (fun a => p s a * conditional ys first (q s) b) xs =
      RationalDefect (p s) xs * conditional ys first (q s) b
    calc
      _ = RationalDefect (fun a => conditional ys first (q s) b * p s a) xs :=
        ProbJoin.sum_congr fun _ _ => Rat.mul_comm ..
      _ = _ := by rw [ProbJoin.sum_scale, Rat.mul_comm]
  refine ⟨joint, ?_, by rw [left, pTotal], left, right, ?_, ?_⟩
  · exact fun s hs a ha b hb => Rat.mul_nonneg (pNonneg s hs a ha)
      (conditional_nonneg ys first (q s) (qNonneg s hs) b hb)
  · rw [right]
    exact lift_distance keys ys first q (masses xs p) unique present qNonneg
  · exact fun candidate => separator_lower_bound keys xs ys p _ q _
      (joint_projection_agrees xs ys candidate)

#print axioms marginal_contracts
#print axioms separator_lower_bound
#print axioms lift_preserves_requested_mass
#print axioms lift_distance
#print axioms joint_projection_agrees
#print axioms exact_two_context_repair

end ProbSeparatorRepair

namespace ProbSeparatorPacking

open WeightedProfileDefect (RationalDefect rational_defect_mono)
open ProbSeparatorRepair (distance tableDistance masses leftProjection rightProjection)

structure Edge (V : Type) where
  left : V
  right : V
  weight : Rat
  gap : Rat

def load {V : Type} [DecidableEq V] (edges : List (Edge V)) (v : V) : Rat :=
  RationalDefect (fun e =>
    (if e.left = v then e.weight else 0) + (if e.right = v then e.weight else 0)) edges

def value {V : Type} (edges : List (Edge V)) : Rat :=
  RationalDefect (fun e => e.weight * e.gap) edges

theorem incidence_sum {V : Type} [DecidableEq V] (vertices : List V) (edges : List (Edge V))
    (cost : V → Rat) (unique : vertices.Nodup)
    (endpoints : ∀ e ∈ edges, e.left ∈ vertices ∧ e.right ∈ vertices) :
    RationalDefect (fun v => load edges v * cost v) vertices =
      RationalDefect (fun e => e.weight * (cost e.left + cost e.right)) edges := by
  calc
    _ = RationalDefect (fun v => RationalDefect (fun e =>
        ((if e.left = v then e.weight else 0) + (if e.right = v then e.weight else 0)) * cost v)
        edges) vertices := by
      apply ProbJoin.sum_congr
      intro v _
      unfold load
      rw [Rat.mul_comm, ← ProbJoin.sum_scale]
      exact ProbJoin.sum_congr fun _ _ => Rat.mul_comm ..
    _ = _ := by
      rw [ProbJoin.sum_swap]
      apply ProbJoin.sum_congr
      intro e he
      have single (w : V) (member : w ∈ vertices) :
          RationalDefect (fun v => (if w = v then e.weight else 0) * cost v) vertices =
            e.weight * cost w := by
        calc
          _ = RationalDefect (fun v => if w = v then e.weight * cost w else 0) vertices := by
            apply ProbJoin.sum_congr
            intro v _
            by_cases h : w = v <;> simp [h, Rat.zero_mul]
          _ = _ := ProbJoin.sum_one_cell _ _ _ unique member
      simp only [Rat.add_mul, ProbJoin.sum_add, single e.left (endpoints e he).1,
        single e.right (endpoints e he).2, Rat.mul_add]

theorem weighted_packing_bound {V : Type} [DecidableEq V] (vertices : List V)
    (edges : List (Edge V)) (capacity cost : V → Rat) (unique : vertices.Nodup)
    (endpoints : ∀ e ∈ edges, e.left ∈ vertices ∧ e.right ∈ vertices)
    (weights : ∀ e ∈ edges, 0 ≤ e.weight)
    (fits : ∀ v ∈ vertices, load edges v ≤ capacity v)
    (nonneg : ∀ v ∈ vertices, 0 ≤ cost v)
    (edgeBound : ∀ e ∈ edges, e.gap ≤ cost e.left + cost e.right) :
    value edges ≤ RationalDefect (fun v => capacity v * cost v) vertices := by
  have localBound : value edges ≤
      RationalDefect (fun e => e.weight * (cost e.left + cost e.right)) edges :=
    rational_defect_mono _ _ _ fun e he => Rat.mul_le_mul_of_nonneg_left
      (edgeBound e he) (weights e he)
  rw [← incidence_sum vertices edges cost unique endpoints] at localBound
  exact Rat.le_trans localBound (rational_defect_mono _ _ _
    fun v hv => Rat.mul_le_mul_of_nonneg_right (fits v hv) (nonneg v hv))

structure PairProjection where
  Shared : Type
  Left : Type
  Right : Type
  keys : List Shared
  xs : List Left
  ys : List Right
  p : Shared → Left → Rat
  q : Shared → Right → Rat
  candidate : Shared → Left → Right → Rat

def PairProjection.gap (t : PairProjection) : Rat :=
  distance t.keys (masses t.xs t.p) (masses t.ys t.q)

def PairProjection.leftCost (t : PairProjection) : Rat :=
  tableDistance t.keys t.xs t.p (leftProjection t.ys t.candidate)

def PairProjection.rightCost (t : PairProjection) : Rat :=
  tableDistance t.keys t.ys (rightProjection t.xs t.candidate) t.q

theorem probabilistic_packing_bound {V : Type} [DecidableEq V] (vertices : List V)
    (edges : List (Edge V)) (capacity cost : V → Rat) (tables : Edge V → PairProjection)
    (unique : vertices.Nodup)
    (endpoints : ∀ e ∈ edges, e.left ∈ vertices ∧ e.right ∈ vertices)
    (weights : ∀ e ∈ edges, 0 ≤ e.weight)
    (fits : ∀ v ∈ vertices, load edges v ≤ capacity v)
    (nonneg : ∀ v ∈ vertices, 0 ≤ cost v)
    (cells : ∀ e ∈ edges, e.gap = (tables e).gap ∧
      cost e.left = (tables e).leftCost ∧ cost e.right = (tables e).rightCost) :
    value edges ≤ RationalDefect (fun v => capacity v * cost v) vertices := by
  refine weighted_packing_bound vertices edges capacity cost unique endpoints weights fits nonneg ?_
  intro e he
  obtain ⟨gap, left, right⟩ := cells e he
  rw [gap, left, right]
  let t := tables e
  exact ProbSeparatorRepair.separator_lower_bound t.keys t.xs t.ys t.p _ t.q _
    (ProbSeparatorRepair.joint_projection_agrees t.xs t.ys t.candidate)

theorem covering_prices_bound_packing {V : Type} [DecidableEq V] (vertices : List V)
    (edges : List (Edge V)) (capacity price : V → Rat) (unique : vertices.Nodup)
    (endpoints : ∀ e ∈ edges, e.left ∈ vertices ∧ e.right ∈ vertices)
    (weights : ∀ e ∈ edges, 0 ≤ e.weight)
    (fits : ∀ v ∈ vertices, load edges v ≤ capacity v)
    (nonneg : ∀ v ∈ vertices, 0 ≤ price v)
    (covers : ∀ e ∈ edges, e.gap ≤ price e.left + price e.right) :
    value edges ≤ RationalDefect (fun v => capacity v * price v) vertices :=
  weighted_packing_bound vertices edges capacity price unique endpoints weights fits nonneg covers

#print axioms incidence_sum
#print axioms weighted_packing_bound
#print axioms probabilistic_packing_bound
#print axioms covering_prices_bound_packing

end ProbSeparatorPacking

namespace ProbCommonSeparator

open WeightedProfileDefect (RationalDefect)
open ProbSeparatorRepair (distance tableDistance masses leftProjection rightProjection)

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.typeDecidableEq A

structure Petal (S B : Type) where
  rows : List B
  first : B
  observed : S → B → Rat
  weight : Rat
  unique : rows.Nodup
  present : first ∈ rows
  nonneg : ∀ s b, b ∈ rows → 0 ≤ observed s b
  weightNonneg : 0 ≤ weight

inductive Cover (S : Type) : Type → Type 1 where
  | empty : Cover S Unit
  | add {B A : Type} : Petal S B → Cover S A → Cover S (B × A)

def words {S A : Type} : Cover S A → List A
  | .empty => [()]
  | .add p rest => p.rows.flatMap fun b => (words rest).map fun a => (b, a)

def kernel {S A : Type} : Cover S A → S → A → Rat
  | .empty, _, _ => 1
  | .add p rest, s, ba =>
    ProbSeparatorRepair.conditional p.rows p.first (p.observed s) ba.1 * kernel rest s ba.2

def witnessTable {S A : Type} (cover : Cover S A) (target : S → Rat) (s : S) (a : A) : Rat :=
  target s * kernel cover s a

def objective {S A : Type} (keys : List S) : Cover S A → (S → Rat) → Rat
  | .empty, _ => 0
  | .add p rest, target =>
    p.weight * distance keys target (masses p.rows p.observed) + objective keys rest target

def repairCost {S A : Type} (keys : List S) : Cover S A → (S → A → Rat) → Rat
  | .empty, _ => 0
  | .add p rest, candidate =>
    p.weight * tableDistance keys p.rows (leftProjection (words rest)
      (fun s b a => candidate s (b, a))) p.observed +
      repairCost keys rest (rightProjection p.rows (fun s b a => candidate s (b, a)))

private theorem product_sum {A B : Type} (xs : List A) (ys : List B) (f : A × B → Rat) :
    RationalDefect f (xs.flatMap fun a => ys.map (fun b => (a, b))) =
      RationalDefect (fun a => RationalDefect (fun b => f (a, b)) ys) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, ProbJoin.sum_append, ProbJoin.sum_map, RationalDefect, ih]

private theorem kernel_total {S A : Type} (cover : Cover S A) (s : S) :
    RationalDefect (kernel cover s) (words cover) = 1 := by
  induction cover with
  | empty => simp [kernel, words, RationalDefect, Rat.add_zero]
  | add p rest ih =>
    simp only [words, product_sum, kernel, ProbJoin.sum_scale, ih, Rat.mul_one]
    exact ProbSeparatorRepair.conditional_sum p.rows p.first (p.observed s) p.unique p.present

private theorem kernel_nonneg {S A : Type} (cover : Cover S A) (s : S) :
    ∀ a ∈ words cover, 0 ≤ kernel cover s a := by
  induction cover with
  | empty => intro a _; change (0 : Rat) ≤ 1; decide
  | add p rest ih =>
    intro ba hb
    obtain ⟨b, bMem, mapped⟩ := List.mem_flatMap.mp hb
    obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp mapped
    exact Rat.mul_nonneg
      (ProbSeparatorRepair.conditional_nonneg p.rows p.first (p.observed s) (p.nonneg s) b bMem)
      (ih a aMem)

theorem witness_masses {S A : Type} (cover : Cover S A) (target : S → Rat) :
    masses (words cover) (witnessTable cover target) = target := by
  funext s
  change RationalDefect (fun a => target s * kernel cover s a) (words cover) = target s
  rw [ProbJoin.sum_scale, kernel_total, Rat.mul_one]

theorem witness_valid {S A : Type} (keys : List S) (cover : Cover S A) (target : S → Rat)
    (nonneg : ∀ s ∈ keys, 0 ≤ target s) (total : RationalDefect target keys = 1) :
    (∀ s ∈ keys, ∀ a ∈ words cover, 0 ≤ witnessTable cover target s a) ∧
      RationalDefect (masses (words cover) (witnessTable cover target)) keys = 1 := by
  exact ⟨fun s hs a ha => Rat.mul_nonneg (nonneg s hs) (kernel_nonneg cover s a ha),
    (congrArg (fun f => RationalDefect f keys) (witness_masses cover target)).trans total⟩

theorem repair_lower_bound {S A : Type} (keys : List S) (cover : Cover S A)
    (candidate : S → A → Rat) :
    objective keys cover (masses (words cover) candidate) ≤ repairCost keys cover candidate := by
  induction cover with
  | empty => exact Rat.le_refl
  | @add B R p rest ih =>
    let tab (s : S) (b : B) (a : R) := candidate s (b, a)
    have leftMass : masses (words (.add p rest)) candidate =
        masses p.rows (leftProjection (words rest) tab) := by
      funext s
      exact product_sum p.rows (words rest) (candidate s)
    have rightMass := leftMass.trans (ProbSeparatorRepair.joint_projection_agrees p.rows _ tab)
    unfold objective repairCost
    have head := Rat.mul_le_mul_of_nonneg_left (ProbSeparatorRepair.marginal_contracts keys p.rows
      (leftProjection (words rest) tab) p.observed) p.weightNonneg
    have tail := ih (rightProjection p.rows tab)
    exact Rat.le_trans (Rat.add_le_add_right.mpr (leftMass ▸ head : _ ≤ _))
      (Rat.add_le_add_left.mpr (rightMass ▸ tail : _ ≤ _))

theorem witness_cost {S A : Type} (keys : List S) (cover : Cover S A) (target : S → Rat) :
    repairCost keys cover (witnessTable cover target) = objective keys cover target := by
  induction cover with
  | empty => rfl
  | @add B R p rest ih =>
    let tab (s : S) (b : B) (a : R) := witnessTable (.add p rest) target s (b, a)
    have leftEq : leftProjection (words rest) tab =
        ProbSeparatorRepair.lift p.rows p.first p.observed target := by
      funext s b
      change RationalDefect (fun a => target s *
        (ProbSeparatorRepair.conditional p.rows p.first (p.observed s) b * kernel rest s a))
        (words rest) = _
      simp only [← Rat.mul_assoc, ProbJoin.sum_scale, kernel_total, Rat.mul_one]
      rfl
    have rightEq : rightProjection p.rows tab = witnessTable rest target := by
      funext s a
      change RationalDefect (fun b => target s *
        (ProbSeparatorRepair.conditional p.rows p.first (p.observed s) b * kernel rest s a))
        p.rows = target s * kernel rest s a
      simp only [Rat.mul_comm (ProbSeparatorRepair.conditional _ _ _ _) (kernel rest s a),
        ← Rat.mul_assoc, ProbJoin.sum_scale,
        ProbSeparatorRepair.conditional_sum p.rows p.first (p.observed s) p.unique p.present,
        Rat.mul_one]
    change p.weight * tableDistance keys p.rows (leftProjection (words rest) tab) p.observed +
      repairCost keys rest (rightProjection p.rows tab) = _
    rw [leftEq, rightEq, ih, ProbSeparatorRepair.lift_distance _ _ _ _ _ p.unique p.present
      (fun s _ b hb => p.nonneg s b hb)]
    rfl

def Normalized {S : Type} (keys : List S) (target : S → Rat) : Prop :=
  (∀ s ∈ keys, 0 ≤ target s) ∧ RationalDefect target keys = 1

def cellObjective {S A : Type} : Cover S A → S → Rat → Rat
  | .empty, _, _ => 0
  | .add p rest, s, x =>
    p.weight * (x - masses p.rows p.observed s).abs + cellObjective rest s x

theorem objective_separates {S A : Type} (keys : List S) (cover : Cover S A) (target : S → Rat) :
    objective keys cover target = RationalDefect (fun s => cellObjective cover s (target s)) keys := by
  induction cover with
  | empty =>
    change 0 = RationalDefect (fun _ => 0) keys
    simpa only [Rat.zero_mul] using (ProbJoin.sum_scale keys (fun _ => 0) 0).symm
  | add p rest ih =>
    simp only [objective, cellObjective, ProbJoin.sum_add, ProbJoin.sum_scale, distance, ih]

private theorem normalized_cell_le_one {S : Type} (keys : List S) (target : S → Rat)
    (valid : Normalized keys target) (s : S) (member : s ∈ keys) : target s ≤ 1 := by
  have bound (rows : List S) (nonneg : ∀ t ∈ rows, 0 ≤ target t)
      (present : s ∈ rows) : target s ≤ RationalDefect target rows := by
    induction rows with
    | nil => contradiction
    | cons x rest ih =>
      have localNonneg := fun t ht => nonneg t (List.mem_cons_of_mem x ht)
      rcases List.mem_cons.mp present with same | tail
      · subst x
        simpa only [RationalDefect, Rat.add_zero] using Rat.add_le_add_left.mpr
          (WeightedProfileDefect.rational_defect_nonneg _ _ localNonneg)
      · exact Rat.le_trans (ih localNonneg tail) (by
          simpa only [RationalDefect, Rat.zero_add] using Rat.add_le_add_right.mpr
            (nonneg x List.mem_cons_self))
  simpa only [valid.2] using bound keys valid.1 member

theorem supporting_slope_minimizes {S A : Type} (keys : List S) (cover : Cover S A)
    (target : S → Rat) (slope : Rat) (valid : Normalized keys target)
    (support : ∀ s ∈ keys, ∀ x : Rat, 0 ≤ x → x ≤ 1 →
      cellObjective cover s (target s) + slope * (x - target s) ≤ cellObjective cover s x)
    (candidate : S → Rat) (candidateValid : Normalized keys candidate) :
    objective keys cover target ≤ objective keys cover candidate := by
  have le := WeightedProfileDefect.rational_defect_mono _ _ keys (fun s hs => support s hs
    (candidate s) (candidateValid.1 s hs) (normalized_cell_le_one keys candidate candidateValid s hs))
  rw [ProbJoin.sum_add, ProbJoin.sum_scale, ProbSeparatorRepair.sum_sub, valid.2, candidateValid.2] at le
  have zero : (1 : Rat) - 1 = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
  simpa only [objective_separates, zero, Rat.mul_zero, Rat.add_zero] using le

def takesPositiveSlope (fromRight : Bool) (x observed : Rat) : Prop :=
  if fromRight then observed ≤ x else observed < x

private instance (fromRight : Bool) (x observed : Rat) :
    Decidable (takesPositiveSlope fromRight x observed) := by
  cases fromRight
  · change Decidable (observed < x)
    infer_instance
  · change Decidable (observed ≤ x)
    infer_instance

def endpointSlope {S A : Type} : Cover S A → Bool → S → Rat → Rat
  | .empty, _, _, _ => 0
  | .add p rest, fromRight, s, x =>
    (if takesPositiveSlope fromRight x (masses p.rows p.observed s) then p.weight else -p.weight) +
      endpointSlope rest fromRight s x

private theorem sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  rw [Rat.sub_eq_add_neg, ← Rat.add_neg_cancel a]
  exact Rat.add_le_add_right.mpr h

theorem endpoint_slope_supports {S A : Type} (cover : Cover S A) (fromRight : Bool)
    (s : S) (x y : Rat) :
    cellObjective cover s x + endpointSlope cover fromRight s x * (y - x) ≤
      cellObjective cover s y := by
  induction cover with
  | empty => simp only [cellObjective, endpointSlope, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
  | add p rest ih =>
    let observed := masses p.rows p.observed s
    have combine : (x - observed) + (y - x) = y - observed := by
      simp only [Rat.sub_eq_add_neg]
      calc
        _ = y + -observed + (x + -x) := by ac_rfl
        _ = _ := by rw [Rat.add_neg_cancel, Rat.add_zero]
    have head :
        p.weight * (x - observed).abs +
          (if takesPositiveSlope fromRight x observed then p.weight else -p.weight) * (y - x) ≤
          p.weight * (y - observed).abs := by
      by_cases positive : takesPositiveSlope fromRight x observed
      · have le : observed ≤ x := by cases fromRight <;> simp_all [takesPositiveSlope, Rat.le_of_lt]
        rw [ite_eq_left positive, Rat.abs_of_nonneg (sub_nonneg_of_le le), ← Rat.mul_add, combine]
        exact Rat.mul_le_mul_of_nonneg_left (ProbSeparatorRepair.le_abs _) p.weightNonneg
      · have le : x ≤ observed := by
          cases fromRight
          · exact Rat.not_lt.mp positive
          · exact Rat.le_of_lt (Rat.not_le.mp positive)
        have neg : x - observed ≤ 0 := by
          simpa only [Rat.neg_zero, Rat.neg_sub] using Rat.neg_le_neg (sub_nonneg_of_le le)
        rw [ite_eq_right positive, Rat.abs_of_nonpos neg, Rat.neg_mul, ← Rat.mul_neg,
          ← Rat.mul_add, ← Rat.neg_add, combine]
        apply Rat.mul_le_mul_of_nonneg_left _ p.weightNonneg
        simpa only [Rat.abs_neg] using ProbSeparatorRepair.le_abs (-(y - observed))
    simp only [cellObjective, endpointSlope, Rat.add_mul]
    calc
      _ = (p.weight * (x - observed).abs +
          (if takesPositiveSlope fromRight x observed then p.weight else -p.weight) * (y - x)) +
          (cellObjective rest s x + endpointSlope rest fromRight s x * (y - x)) := by
        unfold observed
        ac_rfl
      _ ≤ _ := Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr ih)

theorem verified_slopes_minimize {S A : Type} (keys : List S) (cover : Cover S A)
    (target : S → Rat) (slope : Rat) (valid : Normalized keys target)
    (left : ∀ s ∈ keys, 0 < target s → endpointSlope cover false s (target s) ≤ slope)
    (right : ∀ s ∈ keys, target s < 1 → slope ≤ endpointSlope cover true s (target s))
    (candidate : S → Rat) (candidateValid : Normalized keys candidate) :
    objective keys cover target ≤ objective keys cover candidate := by
  apply supporting_slope_minimizes keys cover target slope valid _ candidate candidateValid
  intro s hs y nonnegative atMostOne
  by_cases same : y = target s
  · have zero : target s - target s = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    rw [same, zero, Rat.mul_zero, Rat.add_zero]
    exact Rat.le_refl
  by_cases greater : target s ≤ y
  · have lt := Rat.lt_of_le_of_ne greater (Ne.symm same)
    have below : target s < 1 := Rat.not_le.mp fun above =>
      Rat.not_le.mpr lt (Rat.le_trans atMostOne above)
    have price := right s hs below
    exact Rat.le_trans (Rat.add_le_add_left.mpr
      (Rat.mul_le_mul_of_nonneg_right price (sub_nonneg_of_le greater)))
        (endpoint_slope_supports cover true s _ _)
  · have lt := Rat.not_le.mp greater
    have above : 0 < target s := Rat.not_le.mp fun below =>
      Rat.not_le.mpr lt (Rat.le_trans below nonnegative)
    have price := left s hs above
    have mult := Rat.mul_le_mul_of_nonneg_right price (sub_nonneg_of_le (Rat.le_of_lt lt))
    have order := Rat.neg_le_neg mult
    rw [← Rat.mul_neg, ← Rat.mul_neg, Rat.neg_sub] at order
    exact Rat.le_trans (Rat.add_le_add_left.mpr order) (endpoint_slope_supports cover false s _ _)

theorem separator_optimum_lifts {S A : Type} (keys : List S) (cover : Cover S A)
    (target : S → Rat) (valid : Normalized keys target)
    (minimum : ∀ other, Normalized keys other → objective keys cover target ≤ objective keys cover other) :
    (∀ s ∈ keys, ∀ a ∈ words cover, 0 ≤ witnessTable cover target s a) ∧
      RationalDefect (masses (words cover) (witnessTable cover target)) keys = 1 ∧
      repairCost keys cover (witnessTable cover target) = objective keys cover target ∧
      ∀ candidate : S → A → Rat,
        (∀ s ∈ keys, ∀ a ∈ words cover, 0 ≤ candidate s a) →
        RationalDefect (masses (words cover) candidate) keys = 1 →
        objective keys cover target ≤ repairCost keys cover candidate := by
  obtain ⟨nonneg, total⟩ := witness_valid keys cover target valid.1 valid.2
  refine ⟨nonneg, total, witness_cost keys cover target, ?_⟩
  intro candidate nonnegative totalMass
  have marginalValid : Normalized keys (masses (words cover) candidate) :=
    ⟨fun s hs => WeightedProfileDefect.rational_defect_nonneg _ _ (nonnegative s hs), totalMass⟩
  exact Rat.le_trans (minimum _ marginalValid) (repair_lower_bound keys cover candidate)

#print axioms witness_masses
#print axioms witness_valid
#print axioms repair_lower_bound
#print axioms witness_cost
#print axioms objective_separates
#print axioms supporting_slope_minimizes
#print axioms endpoint_slope_supports
#print axioms verified_slopes_minimize
#print axioms separator_optimum_lifts

end

end ProbCommonSeparator

namespace ProbForestRepair

open WeightedProfileDefect (RationalDefect)
open ProbJoin (Law Context Valid Fits SameOn JoinReady fiber mask)

structure Target (M O : Type) where
  scope : List M
  cells : List (M → O)
  observed : Law (M → O)
  weight : Rat

inductive Plan {M O : Type} : List (Target M O) → Type where
  | empty : Plan []
  | root {earlier child} : Plan earlier →
      (∀ x ∈ child.scope, ∀ t ∈ earlier, x ∉ t.scope) → Plan (child :: earlier)
  | attach {earlier child parent} : Plan earlier → parent ∈ earlier →
      (∀ x ∈ child.scope, (∃ t ∈ earlier, x ∈ t.scope) → x ∈ parent.scope) →
      Plan (child :: earlier)

variable {M O : Type} [DecidableEq M]

def asContext (locals : Target M O → Law (M → O)) (target : Target M O) : Context M O :=
  ⟨target.scope, locals target⟩

def Compatible (default : O) (locals : Target M O → Law (M → O)) :
    {targets : List (Target M O)} → Plan targets → Prop
  | _, .empty => True
  | _, @Plan.root _ _ _ child prior _ =>
    Compatible default locals prior ∧ Valid (locals child)
  | _, @Plan.attach _ _ _ child parent prior _ _ =>
    Compatible default locals prior ∧ Valid (locals child) ∧
      SameOn default (ProbJoin.separator (asContext locals parent) (asContext locals child))
        (locals parent) (locals child)

theorem global_induces_compatible (default : O) {targets : List (Target M O)} (plan : Plan targets)
    (joint : Law (M → O)) (valid : Valid joint) :
    Compatible default (fun _ => joint) plan := by
  induction plan with
  | empty => trivial
  | root _ _ ih => exact ⟨ih, valid⟩
  | attach _ _ _ ih => exact ⟨ih, valid, fun _ => rfl⟩

theorem compatible_gives_join_ready (default : O) {targets : List (Target M O)}
    (plan : Plan targets) (locals : Target M O → Law (M → O))
    (feasible : Compatible default locals plan) :
    JoinReady default (targets.map (asContext locals)) := by
  induction plan with
  | empty => exact .empty
  | @root earlier child prior disjoint ih =>
    obtain ⟨previous, valid⟩ := feasible
    apply JoinReady.root (ih previous) valid
    intro x inChild covered
    obtain ⟨c, member, atEarlier⟩ := covered
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp member
    exact disjoint x inChild t ht atEarlier
  | @attach earlier child parent prior member separates ih =>
    obtain ⟨previous, valid, agreement⟩ := feasible
    apply JoinReady.attach (ih previous) (List.mem_map_of_mem member) valid _ agreement
    intro x inChild covered
    obtain ⟨c, hc, atEarlier⟩ := covered
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact separates x inChild ⟨t, ht, atEarlier⟩

noncomputable def localCost (default : O) (t : Target M O) (law : Law (M → O)) : Rat := by
  classical
  exact t.weight * RationalDefect (fun cell =>
    (fiber law (mask default t.scope) cell - fiber t.observed (mask default t.scope) cell).abs)
    t.cells

noncomputable def repairCost (default : O) (targets : List (Target M O))
    (locals : Target M O → Law (M → O)) : Rat :=
  RationalDefect (fun t => localCost default t (locals t)) targets

theorem fitting_replays_cost (default : O) (targets : List (Target M O))
    (locals : Target M O → Law (M → O)) (joint : Law (M → O))
    (fits : Fits default joint (targets.map (asContext locals))) :
    repairCost default targets (fun _ => joint) = repairCost default targets locals := by
  classical
  apply ProbJoin.sum_congr
  intro t ht
  have same := fits (asContext locals t) (List.mem_map_of_mem ht)
  have exactCells : ∀ cell, fiber joint (mask default t.scope) cell =
      fiber (locals t) (mask default t.scope) cell :=
    (ProbJoin.marginal_cells_iff _ _ _).mp same
  unfold localCost
  congr 1
  apply ProbJoin.sum_congr
  intro cell _
  rw [exactCells cell]

theorem compatible_cost_attains (default : O) {targets : List (Target M O)} (plan : Plan targets)
    (locals : Target M O → Law (M → O)) (feasible : Compatible default locals plan) :
    ∃ joint, Valid joint ∧
      repairCost default targets (fun _ => joint) = repairCost default targets locals := by
  obtain ⟨joint, valid, fits⟩ := ProbJoin.forest_extension default
    (compatible_gives_join_ready default plan locals feasible)
  exact ⟨joint, valid, fitting_replays_cost default targets locals joint fits⟩

theorem local_budget_iff_joint_budget (default : O) {targets : List (Target M O)}
    (plan : Plan targets) (budget : Rat) :
    (∃ locals, Compatible default locals plan ∧ repairCost default targets locals ≤ budget) ↔
    ∃ joint, Valid joint ∧ repairCost default targets (fun _ => joint) ≤ budget := by
  constructor
  · rintro ⟨locals, compatible, bound⟩
    obtain ⟨joint, valid, equal⟩ := compatible_cost_attains default plan locals compatible
    exact ⟨joint, valid, equal ▸ bound⟩
  · rintro ⟨joint, valid, bound⟩
    exact ⟨fun _ => joint, global_induces_compatible default plan joint valid, bound⟩

theorem last_separator_cell_agrees {K : Type} (earlier : List K) (last : K) (p q : K → Rat)
    (leftTotal : RationalDefect p (earlier ++ [last]) = 1)
    (rightTotal : RationalDefect q (earlier ++ [last]) = 1)
    (prefixAgrees : ∀ k ∈ earlier, p k = q k) : p last = q last := by
  have same := leftTotal.trans rightTotal.symm
  simp only [ProbJoin.sum_append, RationalDefect, Rat.add_zero] at same
  rw [ProbJoin.sum_congr prefixAgrees] at same
  exact Rat.add_left_cancel _ same

structure Assigned (bags : List (Target M O)) where
  target : Target M O
  host : Target M O
  present : host ∈ bags
  within : ∀ x ∈ target.scope, x ∈ host.scope

noncomputable def assignedCost (default : O) {bags : List (Target M O)}
    (scores : List (Assigned bags)) (locals : Target M O → Law (M → O)) : Rat :=
  RationalDefect (fun entry => localCost default entry.target (locals entry.host)) scores

theorem host_fit_restricts (default : O) {bags : List (Target M O)}
    (entry : Assigned bags) (locals : Target M O → Law (M → O)) (joint : Law (M → O))
    (fits : Fits default joint (bags.map (asContext locals))) :
    SameOn default entry.target.scope joint (locals entry.host) :=
  ProbJoin.restrict_marginal default entry.within
    (fits (asContext locals entry.host) (List.mem_map_of_mem entry.present))

theorem fitting_replays_assigned_cost (default : O) {bags : List (Target M O)}
    (scores : List (Assigned bags)) (locals : Target M O → Law (M → O))
    (joint : Law (M → O)) (fits : Fits default joint (bags.map (asContext locals))) :
    assignedCost default scores (fun _ => joint) = assignedCost default scores locals := by
  classical
  apply ProbJoin.sum_congr
  intro entry _
  have cells : ∀ cell, fiber joint (mask default entry.target.scope) cell =
      fiber (locals entry.host) (mask default entry.target.scope) cell :=
    (ProbJoin.marginal_cells_iff _ _ _).mp (host_fit_restricts default entry locals joint fits)
  unfold localCost
  congr 1
  apply ProbJoin.sum_congr
  intro cell _
  rw [cells cell]

theorem assigned_cost_attains (default : O) {bags : List (Target M O)} (plan : Plan bags)
    (scores : List (Assigned bags)) (locals : Target M O → Law (M → O))
    (feasible : Compatible default locals plan) :
    ∃ joint, Valid joint ∧
      assignedCost default scores (fun _ => joint) = assignedCost default scores locals := by
  obtain ⟨joint, valid, fits⟩ := ProbJoin.forest_extension default
    (compatible_gives_join_ready default plan locals feasible)
  exact ⟨joint, valid, fitting_replays_assigned_cost default scores locals joint fits⟩

theorem assigned_budget_iff_joint_budget (default : O) {bags : List (Target M O)}
    (plan : Plan bags) (scores : List (Assigned bags)) (budget : Rat) :
    (∃ locals, Compatible default locals plan ∧ assignedCost default scores locals ≤ budget) ↔
    ∃ joint, Valid joint ∧ assignedCost default scores (fun _ => joint) ≤ budget := by
  constructor
  · rintro ⟨locals, compatible, bound⟩
    obtain ⟨joint, valid, equal⟩ := assigned_cost_attains default plan scores locals compatible
    exact ⟨joint, valid, equal ▸ bound⟩
  · rintro ⟨joint, valid, bound⟩
    exact ⟨fun _ => joint, global_induces_compatible default plan joint valid, bound⟩

#print axioms global_induces_compatible
#print axioms compatible_gives_join_ready
#print axioms fitting_replays_cost
#print axioms compatible_cost_attains
#print axioms local_budget_iff_joint_budget
#print axioms last_separator_cell_agrees
#print axioms host_fit_restricts
#print axioms fitting_replays_assigned_cost
#print axioms assigned_cost_attains
#print axioms assigned_budget_iff_joint_budget

end ProbForestRepair

namespace ProbElimination

open ProbForestRepair (Target Plan Assigned)

abbrev Graph := Nat → Nat → Prop

/-- Vertices are numbered by their elimination ranks. Earlier edges can be
    retained here since bags only query remaining vertices. -/
def filled (initial : Graph) : Nat → Graph
  | 0 => initial
  | stage + 1 => fun a b =>
    filled initial stage a b ∨
      (stage < a ∧ stage < b ∧ filled initial stage stage a ∧ filled initial stage stage b)

theorem fill_persists (initial : Graph) {earlier later a b : Nat}
    (order : earlier ≤ later) (edge : filled initial earlier a b) : filled initial later a b := by
  induction order with
  | refl => exact edge
  | step _ previous => exact Or.inl previous

noncomputable def bag {O : Type} (initial : Graph) (n stage : Nat) : Target Nat O := by
  classical
  exact ⟨(List.range n).filter fun m => decide
    (m = stage ∨ (stage < m ∧ filled initial stage stage m)), [], [], 0⟩

private theorem mem_bag {O : Type} {initial : Graph} {n stage m : Nat} :
    m ∈ (bag (O := O) initial n stage).scope ↔
      m < n ∧ (m = stage ∨ (stage < m ∧ filled initial stage stage m)) := by
  classical
  simp [bag, List.mem_filter, List.mem_range]

theorem least_later_host_contains {O : Type} (initial : Graph) {n stage host member : Nat}
    (inBag : member ∈ (bag (O := O) initial n stage).scope)
    (later : stage < member)
    (hostLater : stage < host)
    (hostEdge : filled initial stage stage host)
    (least : ∀ k < n, stage < k ∧ filled initial stage stage k → host ≤ k) :
    member ∈ (bag (O := O) initial n host).scope := by
  obtain ⟨bound, equal | ⟨_, edge⟩⟩ := mem_bag.mp inBag
  · omega
  apply mem_bag.mpr
  refine ⟨bound, ?_⟩
  have min := least member bound ⟨later, edge⟩
  by_cases same : member = host
  · exact Or.inl same
  · refine Or.inr ⟨by omega, ?_⟩
    exact fill_persists initial (by omega : stage + 1 ≤ host)
      (Or.inr ⟨hostLater, later, hostEdge, edge⟩)

private theorem finite_min (p : Nat → Prop) (n : Nat)
    (existsBelow : ∃ k < n, p k) :
    ∃ k < n, p k ∧ ∀ j < n, p j → k ≤ j := by
  induction n with
  | zero => obtain ⟨k, impossible, _⟩ := existsBelow; omega
  | succ n ih =>
    by_cases earlier : ∃ k < n, p k
    · obtain ⟨k, lt, pk, min⟩ := ih earlier
      refine ⟨k, by omega, pk, ?_⟩
      intro j hj pj
      by_cases lt' : j < n
      · exact min j lt' pj
      · omega
    · obtain ⟨k, lt, pk⟩ := existsBelow
      have ge : ¬ k < n := fun h => earlier ⟨k, h, pk⟩
      have same : k = n := by omega
      subst k
      refine ⟨n, by omega, pk, ?_⟩
      intro j _ pj
      have ge' : ¬ j < n := fun h => earlier ⟨j, h, pj⟩
      omega

def ranked {A : Type} (make : Nat → A) (start : Nat) : Nat → List A
  | 0 => []
  | count + 1 => make start :: ranked make (start + 1) count

private theorem mem_ranked {A : Type} (make : Nat → A) (start count : Nat) (a : A) :
    a ∈ ranked make start count ↔ ∃ i, start ≤ i ∧ i < start + count ∧ a = make i := by
  induction count generalizing start with
  | zero =>
    constructor
    · intro impossible
      simp [ranked] at impossible
    · rintro ⟨i, lower, upper, _⟩
      omega
  | succ count ih =>
    rw [ranked, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, lo, hi, eq⟩)
      · exact ⟨start, by omega, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, eq⟩
    · rintro ⟨i, lo, hi, eq⟩
      by_cases same : i = start
      · exact Or.inl (same ▸ eq)
      · exact Or.inr ⟨i, by omega, by omega, eq⟩

theorem elimination_plan {O : Type} (initial : Graph) (n start count : Nat)
    (suffix : start + count = n) : Nonempty (Plan (ranked (bag (O := O) initial n) start count)) := by
  induction count generalizing start with
  | zero => exact ⟨.empty⟩
  | succ count ih =>
    obtain ⟨rest⟩ := ih (start + 1) (by omega)
    have future {x : Nat} {t : Target Nat O}
        (ht : t ∈ ranked (bag initial n) (start + 1) count) (hx : x ∈ t.scope) : start < x := by
      obtain ⟨j, before, _, rfl⟩ := (mem_ranked _ _ _ _).mp ht
      rcases (mem_bag.mp hx).2 with same | ⟨lt, _⟩ <;> omega
    change Nonempty (Plan (bag initial n start :: ranked (bag initial n) (start + 1) count))
    by_cases hasNeighbor : ∃ k < n, start < k ∧ filled initial start start k
    · obtain ⟨p, upper, ⟨later, edge⟩, least⟩ := finite_min _ _ hasNeighbor
      have parent : bag (O := O) initial n p ∈ ranked (bag initial n) (start + 1) count :=
        (mem_ranked _ _ _ _).mpr ⟨p, by omega, by omega, rfl⟩
      exact ⟨.attach rest parent fun _ hx ⟨_, ht, member⟩ =>
        least_later_host_contains initial hx (future ht member) later edge least⟩
    · refine ⟨.root rest fun x hx t ht member => ?_⟩
      have later := future ht member
      obtain ⟨small, same | edge⟩ := mem_bag.mp hx
      · omega
      · exact hasNeighbor ⟨x, small, edge⟩

theorem first_observed_vertex_hosts {O : Type} (initial : Graph) (n : Nat)
    (scope : List Nat) (nonempty : scope ≠ [])
    (bound : ∀ m ∈ scope, m < n)
    (clique : ∀ a ∈ scope, ∀ b ∈ scope, a ≠ b → initial a b) :
    ∃ host < n, host ∈ scope ∧ (∀ m ∈ scope, host ≤ m) ∧
      ∀ m ∈ scope, m ∈ (bag (O := O) initial n host).scope := by
  have some : ∃ k < n, k ∈ scope := by
    cases scope with
    | nil => contradiction
    | cons head tail => exact ⟨head, bound head List.mem_cons_self, List.mem_cons_self⟩
  obtain ⟨host, small, member, least⟩ := finite_min _ _ some
  refine ⟨host, small, member, fun m hm => least m (bound m hm) hm, ?_⟩
  intro m hm
  apply mem_bag.mpr
  refine ⟨bound m hm, ?_⟩
  by_cases same : m = host
  · exact Or.inl same
  · have le := least m (bound m hm) hm
    exact Or.inr ⟨by omega, fill_persists initial (Nat.zero_le _) (clique host member m hm (Ne.symm same))⟩

theorem observed_scope_is_assignable {O : Type} (initial : Graph) (n : Nat) (positive : 0 < n)
    (target : Target Nat O) (bound : ∀ m ∈ target.scope, m < n)
    (clique : ∀ a ∈ target.scope, ∀ b ∈ target.scope, a ≠ b → initial a b) :
    ∃ entry : Assigned (ranked (bag (O := O) initial n) 0 n), entry.target = target := by
  by_cases empty : target.scope = []
  · refine ⟨⟨target, bag initial n 0, (mem_ranked _ _ _ _).mpr
        ⟨0, Nat.le_refl _, by omega, rfl⟩, ?_⟩, rfl⟩
    simp [empty]
  · obtain ⟨host, small, _, _, contains⟩ :=
      first_observed_vertex_hosts (O := O) initial n target.scope empty bound clique
    exact ⟨⟨target, bag initial n host, (mem_ranked _ _ _ _).mpr
      ⟨host, Nat.zero_le _, by omega, rfl⟩, contains⟩, rfl⟩

def observationGraph {O : Type} (observed : List (Target Nat O)) : Graph :=
  fun a b => ∃ t ∈ observed, a ∈ t.scope ∧ b ∈ t.scope ∧ a ≠ b

private theorem assign_all {O : Type} {bags : List (Target Nat O)}
    (observed : List (Target Nat O))
    (assign : ∀ t ∈ observed, ∃ entry : Assigned bags, entry.target = t) :
    ∃ scores : List (Assigned bags), scores.map Assigned.target = observed := by
  induction observed with
  | nil => exact ⟨[], rfl⟩
  | cons t rest ih =>
    obtain ⟨entry, chosen⟩ := assign t List.mem_cons_self
    obtain ⟨later, kept⟩ := ih (fun u hu => assign u (List.mem_cons_of_mem _ hu))
    exact ⟨entry :: later, by simp [chosen, kept]⟩

theorem elimination_covers_observations {O : Type} (observed : List (Target Nat O))
    (n : Nat) (positive : 0 < n) (inRange : ∀ t ∈ observed, ∀ m ∈ t.scope, m < n) :
    let bags := ranked (bag (O := O) (observationGraph observed) n) 0 n
    Nonempty (Plan bags) ∧ ∃ scores : List (Assigned bags), scores.map Assigned.target = observed := by
  refine ⟨elimination_plan _ _ _ _ (Nat.zero_add n), ?_⟩
  apply assign_all
  intro t member
  exact observed_scope_is_assignable (observationGraph observed) n positive t (inRange t member)
    (fun a ha b hb different => ⟨t, member, ha, hb, different⟩)

def emptyBag {O : Type} : Target Nat O := ⟨[], [], [], 0⟩

theorem empty_observations_have_host {O : Type} (observed : List (Target Nat O))
    (allEmpty : ∀ t ∈ observed, t.scope = []) :
    Nonempty (Plan [emptyBag (O := O)]) ∧
      ∃ scores : List (Assigned [emptyBag (O := O)]), scores.map Assigned.target = observed := by
  refine ⟨⟨.root .empty (fun _ hx => nomatch hx)⟩, assign_all observed ?_⟩
  intro t member
  exact ⟨⟨t, emptyBag, List.mem_cons_self, by simp [allEmpty t member]⟩, rfl⟩

#print axioms fill_persists
#print axioms least_later_host_contains
#print axioms elimination_plan
#print axioms first_observed_vertex_hosts
#print axioms observed_scope_is_assignable
#print axioms elimination_covers_observations
#print axioms empty_observations_have_host

end ProbElimination

namespace ProbPerfectElimination

def Simplicial {V : Type} (edge : V → V → Prop) (v : V) (remaining : List V) : Prop :=
  ∀ a ∈ remaining, ∀ b ∈ remaining, a ≠ v → b ≠ v → a ≠ b →
    edge v a → edge v b → edge a b

def Perfect {V : Type} (edge : V → V → Prop) : List V → Prop
  | [] => True
  | v :: later => Simplicial edge v later ∧ Perfect edge later

def Admits {V : Type} (edge : V → V → Prop) (vertices : List V) : Prop :=
  ∃ order, order.Nodup ∧ (∀ v, v ∈ order ↔ v ∈ vertices) ∧ Perfect edge order

theorem perfect_restricts {V : Type} (edge : V → V → Prop) (keep : V → Bool)
    (order : List V) (perfect : Perfect edge order) : Perfect edge (order.filter keep) := by
  induction order with
  | nil => trivial
  | cons v later ih =>
    obtain ⟨first, tail⟩ := perfect
    cases selected : keep v
    · simpa only [List.filter_cons, selected, Bool.false_eq_true, ite_false] using ih tail
    · simp only [List.filter_cons, selected, ite_true]
      exact ⟨fun a ha b hb => first a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
        ih tail⟩

theorem induced_admits_perfect {V : Type} [DecidableEq V] (edge : V → V → Prop)
    (vertices remaining : List V) (subset : remaining ⊆ vertices)
    (admits : Admits edge vertices) : Admits edge remaining := by
  obtain ⟨order, unique, same, perfect⟩ := admits
  let keep := fun v => decide (v ∈ remaining)
  refine ⟨order.filter keep, List.filter_sublist.nodup unique, ?_, perfect_restricts edge keep order perfect⟩
  intro v
  simp only [List.mem_filter, keep, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨(same v).mpr (subset h), h⟩⟩

theorem nonempty_admits_simplicial {V : Type} (edge : V → V → Prop) (vertices : List V)
    (nonempty : vertices ≠ []) (admits : Admits edge vertices) :
    ∃ v ∈ vertices, Simplicial edge v vertices := by
  obtain ⟨order, _, same, perfect⟩ := admits
  cases order with
  | nil =>
    have empty : ∀ v, v ∉ vertices := fun v hv => by simpa using (same v).mpr hv
    cases vertices with
    | nil => contradiction
    | cons v rest => exact (empty v List.mem_cons_self).elim
  | cons v later =>
    refine ⟨v, (same v).mp List.mem_cons_self, ?_⟩
    intro a ha b hb differentA differentB
    have aTail := (List.mem_cons.mp ((same a).mpr ha)).resolve_left differentA
    have bTail := (List.mem_cons.mp ((same b).mpr hb)).resolve_left differentB
    exact perfect.1 a aTail b bTail differentA differentB

theorem simplicial_choice_starts_order {V : Type} [DecidableEq V] (edge : V → V → Prop)
    (vertices : List V) (v : V) (member : v ∈ vertices)
    (simple : Simplicial edge v vertices) (admits : Admits edge vertices) :
    ∃ later, (v :: later).Nodup ∧ (∀ w, w ∈ v :: later ↔ w ∈ vertices) ∧ Perfect edge (v :: later) := by
  let remaining := vertices.filter fun w => decide (w ≠ v)
  have subset : remaining ⊆ vertices := fun _ h => (List.mem_filter.mp h).1
  obtain ⟨later, unique, same, perfect⟩ := induced_admits_perfect edge vertices remaining subset admits
  have inVertices {w : V} (h : w ∈ later) : w ∈ vertices := subset ((same w).mp h)
  refine ⟨later, List.nodup_cons.mpr ⟨?_, unique⟩, ?_, ?_⟩
  · intro hv
    have disagree := (List.mem_filter.mp ((same v).mp hv)).2
    exact of_decide_eq_true disagree rfl
  · intro w
    rw [List.mem_cons]
    constructor
    · rintro (rfl | rest)
      · exact member
      · exact inVertices rest
    · intro hw
      by_cases equal : w = v
      · exact Or.inl equal
      · exact Or.inr ((same w).mpr (List.mem_filter.mpr ⟨hw, decide_eq_true equal⟩))
  · exact ⟨fun a ha b hb => simple a (inVertices ha) b (inVertices hb), perfect⟩

theorem stuck_induced_rules_out_perfect {V : Type} [DecidableEq V] (edge : V → V → Prop)
    (vertices remaining : List V) (subset : remaining ⊆ vertices) (nonempty : remaining ≠ [])
    (stuck : ∀ v ∈ remaining, ¬Simplicial edge v remaining) : ¬ Admits edge vertices := by
  intro admits
  obtain ⟨v, hv, simple⟩ := nonempty_admits_simplicial edge remaining nonempty
    (induced_admits_perfect edge vertices remaining subset admits)
  exact stuck v hv simple

theorem simplicial_bag_clique {V : Type} (edge : V → V → Prop)
    (symmetric : ∀ a b, edge a b → edge b a) (v : V) (later bag : List V)
    (simple : Simplicial edge v later)
    (members : ∀ w ∈ bag, w = v ∨ (w ∈ later ∧ edge v w)) :
    ∀ a ∈ bag, ∀ b ∈ bag, a ≠ b → edge a b := by
  intro a ha b hb different
  rcases members a ha with rfl | ⟨aLater, aEdge⟩
  · rcases members b hb with rfl | ⟨_, bEdge⟩
    · exact (different rfl).elim
    · exact bEdge
  · rcases members b hb with rfl | ⟨bLater, bEdge⟩
    · exact symmetric _ _ aEdge
    · by_cases aIsV : a = v
      · exact aIsV.symm ▸ bEdge
      · by_cases bIsV : b = v
        · exact bIsV.symm ▸ symmetric _ _ aEdge
        · exact simple a aLater b bLater aIsV bIsV different aEdge bEdge

theorem clique_bounds_elimination {O : Type} (graph : ProbElimination.Graph) (n : Nat)
    (clique : List Nat) (nonempty : clique ≠ []) (unique : clique.Nodup)
    (bound : ∀ m ∈ clique, m < n)
    (edges : ∀ a ∈ clique, ∀ b ∈ clique, a ≠ b → graph a b) :
    ∃ i < n, clique.length ≤ (ProbElimination.bag (O := O) graph n i).scope.length := by
  obtain ⟨host, valid, _, _, contains⟩ :=
    ProbElimination.first_observed_vertex_hosts (O := O) graph n clique nonempty bound edges
  exact ⟨host, valid, unique.length_le_of_subset (fun _ => contains _)⟩

theorem simplicial_bag_bounds_other_order {V O : Type} (edge : V → V → Prop)
    (symmetric : ∀ a b, edge a b → edge b a) (v : V) (later candidates : List V)
    (simple : Simplicial edge v later)
    (members : ∀ w ∈ candidates, w = v ∨ (w ∈ later ∧ edge v w))
    (rank : V → Nat) (graph : ProbElimination.Graph) (n : Nat)
    (nonempty : candidates ≠ []) (unique : (candidates.map rank).Nodup)
    (bound : ∀ w ∈ candidates, rank w < n)
    (carried : ∀ a ∈ candidates, ∀ b ∈ candidates, edge a b → graph (rank a) (rank b)) :
    ∃ i < n, candidates.length ≤ (ProbElimination.bag (O := O) graph n i).scope.length := by
  have nonemptyImage : candidates.map rank ≠ [] := by
    cases candidates with
    | nil => contradiction
    | cons a rest => simp
  have bounds : ∀ w ∈ candidates.map rank, w < n := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact bound a ha
  have edges : ∀ a ∈ candidates.map rank, ∀ b ∈ candidates.map rank, a ≠ b → graph a b := by
    intro a ha b hb distinct
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact carried x hx y hy (simplicial_bag_clique edge symmetric v later candidates simple members
      x hx y hy (fun h => distinct (congrArg rank h)))
  obtain ⟨i, hi, size⟩ := clique_bounds_elimination (O := O) graph n _ nonemptyImage unique bounds edges
  exact ⟨i, hi, by simpa only [List.length_map] using size⟩

#print axioms perfect_restricts
#print axioms induced_admits_perfect
#print axioms nonempty_admits_simplicial
#print axioms simplicial_choice_starts_order
#print axioms stuck_induced_rules_out_perfect
#print axioms simplicial_bag_clique
#print axioms clique_bounds_elimination
#print axioms simplicial_bag_bounds_other_order

end ProbPerfectElimination
