import Gln.GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Poles
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet JetCount Fintype Real
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

variable {p m l n B i D θ M r : ℕ} {K ι σ : Type} [Field K] [Fintype ι]

namespace WittJet

variable (D θ M) in
def poleOrder (e : ι → ℤ) : ℤ := if e = 0 then 0 else D - ∑ j, min (θ * e j) (M * e j)

theorem poleOrder_le (e : ι → ℤ) : poleOrder D θ M e ≤ D - ∑ j, min (θ * e j) (M * e j) := by
  by_cases zero : e = 0 <;> simp [poleOrder, zero]

theorem natAbs_poleOrder_le (le : θ ≤ M) {e : ι → ℤ} (he : ∀ j, (e j).natAbs ≤ r) :
    (poleOrder D θ M e).natAbs ≤ D + r * (card ι * M) := by
  have each (j) : (min (θ * e j) (M * e j)).natAbs ≤ M * r := by
    grw [← he j]
    obtain eq | eq := min_choice (θ * e j) (M * e j) <;>
      simp [eq, Int.natAbs_mul, Nat.mul_le_mul_right, le]
  unfold poleOrder
  split_ifs
  · simp
  grw [Int.natAbs_sub_le, Int.natAbs_sum_le, each, mul_comm r]
  simp [mul_assoc]

variable [Fact p.Prime]

variable (p M r) in
structure IsAuxiliary (ψ : σ → ι → MvPolynomial ι (WittVector p K)) (a : σ → (ι → ℤ) → ℤ)
    (Q : JetRing K fun _ : ι ↦ m + 1) : Prop where
  ne_zero : Q ≠ 0
  degree_le : ∀ α ∈ Q.support, ∀ j, multidegree p α j ≤ M * p ^ m
  pole : ∀ s e, (∀ j, (e j).natAbs ≤ r) →
    HasPoleOrderLE p (a s e) e (pullback (fun _ ↦ m + 1) _ (ψ s) Q)

end WittJet

variable (hm : m = 2 ^ l) (hB : 0 < B) (margin : B ≤ 2 * i)
include hB

local notation "β" => log 2 / B
local notation "N" => card ι

namespace JetCount

theorem exp_mul_eq (n : ℕ) : exp (β * (n * B : ℕ)) = 2 ^ n := by
  rw [← exp_log (x := 2 ^ n) (by positivity), log_pow, Nat.cast_mul]
  field_simp

include hm in
theorem mul_exp_neg_eq {c : ℕ} (hc : c = (l + n) * B) : ofReal (m * exp (-β * c)) = 1 / 2 ^ n := by
  have real_eq : m * exp (-β * c) = 1 / 2 ^ n := by
    rw [neg_mul, exp_neg, hc, exp_mul_eq hB, hm]
    push_cast
    field
  rw [real_eq]
  simp [ENNReal.ofReal_inv_of_pos]

include hm in
theorem gibbsMean_sub_add_le [Fact p.Prime] {c c' y : ℕ} (hc : (l + n) * B ≤ c)
    (le : c + 2 ^ n * y ≤ c') :
    gibbsMean p m β (fun g ↦ (c - g : ℕ)) + ((2 ^ n - 1) * y : ℕ) ≤
      gibbsMean p m β fun g ↦ (c' - g : ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  have hβ : 0 < β := by positivity
  let large (g : ℕ) : ℝ≥0∞ := if (l + n) * B ≤ g then 1 else 0
  have tail : gibbsMean p m β large ≤ 1 / 2 ^ n := by
    simpa only [Nat.cast_le, Int.cast_natCast, mul_exp_neg_eq hm hB rfl] using
      gibbsMean_tail_le_mul_exp_neg (m := m) hp hβ (by simp [hm]) ((l + n) * B : ℕ)
  set x := (2 ^ n - 1) * y
  have add_eq : x + y = y * 2 ^ n := by grind [Nat.sub_add_cancel n.one_le_two_pow]
  have pointwise (g : ℕ) : (c - g : ℕ) + (x + y) ≤ (c' - g : ℕ) + y * 2 ^ n * large g := by
    unfold large
    exact mod_cast by grind
  refine ENNReal.le_of_add_le_add_right (a := y) (by simp) ?_
  grw [add_assoc, ← gibbsMean_const (m := m) hp hβ (_ + y), ← gibbsMean_add, pointwise,
    gibbsMean_add, gibbsMean_const_mul, tail, mul_assoc, ENNReal.mul_div_le, mul_one]

def weightExcess (c c' d : ℕ) (e : ℤ) : ℤ := d * e - min (c * e) (c' * e)

variable (B i) in
def poleFactor (c c' : ℕ) (e : ℤ) : ℝ≥0∞ :=
  ∑' d : Set.Ioo (c + i) (c' - i), ofReal (exp (-β * weightExcess c c' d e))

variable {c c' : ℕ}

theorem poleFactor_le {e : ℤ} {k : ℕ} (he : e.natAbs = k + 1) :
    poleFactor B i c c' e ≤ ofReal (β⁻¹ * (exp (-β * i) ^ (k + 1) / (k + 1))) := by
  obtain ⟨s, injective, excess_eq⟩ : ∃ s : Set.Ioo (c + i) (c' - i) → ℕ,
      s.Injective ∧ ∀ d, weightExcess c c' d.1 e = (k + 1) * (i + 1 + s d) := by
    obtain rfl | rfl := Int.natAbs_eq_iff.1 he
    · refine ⟨fun d ↦ d - c - i - 1, fun _ _ ↦ by grind, fun ⟨d, lower, upper⟩ ↦ ?_⟩
      have distance : (i + 1 + (d - c - i - 1 : ℕ) : ℤ) = d - c := by omega
      rw [weightExcess, min_eq_left (by gcongr; omega), distance, Nat.cast_succ]
      ring
    · refine ⟨fun d ↦ c' - d - i - 1, fun _ _ ↦ by grind, fun ⟨d, lower, upper⟩ ↦ ?_⟩
      have distance : (i + 1 + (c' - d - i - 1 : ℕ) : ℤ) = c' - d := by omega
      rw [weightExcess, min_eq_right (mul_le_mul_of_nonpos_right (by omega) (by omega)), distance,
        Nat.cast_succ]
      ring
  let t := β * (k + 1)
  have ht : 0 < t := by positivity
  let z := exp (-t)
  have z_le : z * (t + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have z_lt : z < 1 := by simpa [z]
  have term_eq (d) : exp (-β * weightExcess c c' d.1 e) = exp (-β * i) ^ (k + 1) * z * z ^ s d := by
    simp only [excess_eq, z, t, ← exp_nat_mul, ← exp_add]
    exact congrArg exp (by push_cast; ring)
  calc _ ≤ ∑' n : ℕ, ofReal (exp (-β * i) ^ (k + 1) * z * z ^ n) := by
        simp only [poleFactor, term_eq]
        exact ENNReal.tsum_comp_le_tsum_of_injective injective fun n : ℕ ↦ ofReal (_ * z ^ n)
    _ = ofReal (exp (-β * i) ^ (k + 1) * z * (1 - z)⁻¹) :=
        ((hasSum_geometric_of_lt_one (exp_nonneg _) z_lt).mul_left _).tsum_ofReal_eq
          fun _ ↦ by positivity
    _ ≤ _ := by
        have ratio_le : z * (1 - z)⁻¹ ≤ t⁻¹ := by
          field_simp [sub_pos.2 z_lt]
          linarith
        grw [mul_assoc, ratio_le]
        exact le_of_eq (congrArg _ (by simp only [t, mul_inv]; ring))

include margin in
theorem tsum_poleFactor_le :
    ∑' e : ℤ, (if e = 0 then 0 else poleFactor B i c c' e) ≤ 4 * B := by
  have le_three_quarterKernelsImages : exp (-β * i) ≤ 3 / 4 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    calc exp (-β * i) ^ 2 = exp (-(β * (2 * i : ℕ))) := by
          rw [← exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ exp (-(β * B)) := by gcongr
      _ ≤ _ := by norm_num [hB.ne', exp_neg, exp_log]
  have one_sign {e : ℕ → ℤ} (he : ∀ k : ℕ, (e k).natAbs = k + 1) :
      ∑' k : ℕ, poleFactor B i c c' (e k) ≤ 2 * B :=
    calc _ ≤ ∑' k : ℕ, ofReal (β⁻¹ * ((3 / 4) ^ (k + 1) / (k + 1))) :=
          ENNReal.tsum_le_tsum fun k : ℕ ↦ by grw [poleFactor_le hB (he k), le_three_quarterKernelsImages]
      _ = ofReal (β⁻¹ * -log (1 - 3 / 4)) :=
          ((hasSum_pow_div_log_of_abs_lt_one (by norm_num [abs_lt])).mul_left _).tsum_ofReal_eq
            fun _ ↦ by positivity
      _ = ofReal (2 * B) := by
          rw [show (1 - 3 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]
          exact congrArg _ (by field)
      _ = _ := by simp
  rw [tsum_of_add_one_of_neg_add_one ENNReal.summable ENNReal.summable]
  simp only [neg_eq_zero, Nat.cast_add_one_ne_zero, ite_true, ite_false, add_zero]
  grw [one_sign (by omega), one_sign (by omega)]
  exact le_of_eq (by ring)

variable [DecidableEq ι]

omit hB in
theorem prod_ite_eq_mul_pow (j : ι) (a c : ℝ≥0∞) :
    ∏ k, (if k = j then a else c) = a * c ^ (N - 1) := by
  simp [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']

include margin in
theorem tsum_prod_poleFactor_le {S : Set (ι → ℤ)} {j : ι} (ne : ∀ e ∈ S, e j ≠ 0) :
    ∑' e : S, ∏ k, poleFactor B i c c' (e.1 k) ≤ 4 * B * (4 * B + c') ^ (N - 1) := by
  let factor (k : ι) (e : ℤ) := if k = j ∧ e = 0 then 0 else poleFactor B i c c' e
  have zero_le : poleFactor B i c c' 0 ≤ c' := by
    simpa [poleFactor, weightExcess, -ENNReal.natCast_sub] using by omega
  have nonzero_le : ∑' e, factor j e ≤ 4 * B := by simpa [factor] using tsum_poleFactor_le hB margin
  have sum_le (k) : ∑' e, factor k e ≤ if k = j then (4 * B : ℝ≥0∞) else 4 * B + c' := by
    split_ifs with eq
    · rwa [eq]
    · grw [← nonzero_le, ← zero_le, ENNReal.tsum_eq_add_tsum_ite 0]
      simp [factor, eq, add_comm]
  calc _ = ∑' e : S, ∏ k, factor k (e.1 k) := by
        have nonzero (e : S) (k) : ¬ (k = j ∧ e.1 k = 0) := by grind
        simp only [factor, nonzero, ite_false]
    _ ≤ ∑' e : ι → ℤ, ∏ k, factor k (e k) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun e : ι → ℤ ↦ ∏ k, factor k (e k)
    _ ≤ _ := by grw [ENNReal.tsum_pi_prod, sum_le, prod_ite_eq_mul_pow]

end JetCount

namespace WittJet

variable [Fact p.Prime] [CharP K p] [DecidableEq ι] (hr : r < p)

local notation "E" c:max => gibbsMean p m β fun g ↦ Nat.cast (c - g)

include hm hr

section Centre

variable (hD : D * p ^ m = (l + n) * B)
include hD

theorem cost_few_conditions_hasPoleOrderLE_poleOrder {e : ι → ℤ} {j : ι} (he : ∀ k, (e k).natAbs ≤ r)
    (ne : e j ≠ 0) :
    ExpectedConditionCountLECost (levelWeight p _) β (fun F : JetRing K fun _ : ι ↦ m + 1 ↦
      (∀ α ∈ F.support, ∀ k, multidegree p α k ∈ Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)) →
        HasPoleOrderLE p (poleOrder D θ M e) e F)
      (1 / 2 ^ n * ∏ k, poleFactor B i (θ * p ^ m) (M * p ^ m) (e k)) := by
  set W := Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)
  let degree (d : ι → W) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (d ·)
  let excess (d : ι → W) (k) := weightExcess (θ * p ^ m) (M * p ^ m) (d k) (e k)
  have each (d : ι → W) : ExpectedConditionCountLECost (levelWeight p _) β (fun F : JetRing K fun _ : ι ↦ m + 1 ↦
      HasPoleOrderLE p (poleOrder D θ M e) e (multidegreeComponent p (degree d) F))
      (1 / 2 ^ n * ∏ k, ofReal (exp (-β * excess d k))) := by
    refine (cost_few_conditions_hasPoleOrderLE (by simp [hm]) hr he ne (by positivity)).mono
      (fun _ ↦ id) (le_of_eq ?_)
    have weight_eq : poleOrder D θ M e * p ^ m + (degree d).weight e =
        (D * p ^ m : ℕ) + ∑ k, excess d k := by
      have e_ne : e ≠ 0 := Function.ne_iff.2 ⟨j, ne⟩
      simp [degree, excess, poleOrder, e_ne, weightExcess, Finsupp.weight_eq_sum, sub_mul,
        Finset.sum_mul, min_mul_of_nonneg, mul_right_comm]
      ring
    rw [← mul_exp_neg_eq hm hB hD, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ exp_nonneg _,
      ← ENNReal.ofReal_mul (by positivity), weight_eq]
    simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast, mul_add, Finset.mul_sum, exp_add,
      exp_sum, mul_assoc]
  refine (ExpectedConditionCountLECost.forall each).mono (fun F pole mem ↦ ?suffice) ?total
  case total =>
    simp only [poleFactor, ← ENNReal.tsum_pi_prod, ENNReal.tsum_mul_left]
    rfl
  case suffice =>
    refine .of_multidegreeComponent fun α hα ↦ ?_
    let d (k) : W := ⟨multidegree p α k, mem α hα k⟩
    rw [show multidegree p α = degree d by simp [degree, d]]
    exact pole d

include margin

theorem cost_few_conditions_forall_hasPoleOrderLE :
    ExpectedConditionCountLECost (levelWeight p _) β (fun F : JetRing K fun _ : ι ↦ m + 1 ↦
      (∀ α ∈ F.support, ∀ j, multidegree p α j + i < M * p ^ m) →
        ∀ e, (∀ j, (e j).natAbs ≤ r) → HasPoleOrderLE p (poleOrder D θ M e) e F)
      (N * ((E (θ * p ^ m + i + 1) + 4 * B / 2 ^ n) * (4 * B + M * p ^ m) ^ (N - 1))) := by
  let low (j) := {α : WittIndex (fun _ : ι ↦ m + 1) →₀ ℕ |
    ∀ k, multidegree p α k < if k = j then θ * p ^ m + i + 1 else M * p ^ m}
  have low_le (j) : expectedCard (levelWeight p _) β (low j) ≤
      E (θ * p ^ m + i + 1) * (4 * B + M * p ^ m) ^ (N - 1) := by
    rw [expectedCard_multidegree_lt, ← prod_ite_eq_mul_pow j]
    gcongr with k
    split_ifs
    · rfl
    · grw [Nat.sub_le, gibbsMean_const (Fact.out : p.Prime).two_le (by positivity)]
      simp
  let S (j) := {e : ι → ℤ | (∀ k, (e k).natAbs ≤ r) ∧ e j ≠ 0}
  have poles_le (j) : ∑' e : S j, ∏ k, poleFactor B i (θ * p ^ m) (M * p ^ m) (e.1 k) ≤
      4 * B * (4 * B + (M * p ^ m : ℕ)) ^ (N - 1) :=
    tsum_prod_poleFactor_le hB margin fun _ ↦ And.right
  refine (ExpectedConditionCountLECost.forall fun j ↦ (cost_few_conditions_support_notMem (low j)).and <| .forall fun e : S j ↦
    cost_few_conditions_hasPoleOrderLE_poleOrder (i := i) (θ := θ) (M := M) hm hB hr hD e.2.1 e.2.2).mono
    ?suffice ?total
  case total =>
    simp only [ENNReal.tsum_mul_left]
    grw [low_le, poles_le]
    simp [ENNReal.div_eq_inv_mul, add_mul, mul_add, mul_assoc]
  case suffice =>
    intro F conditions upper e he
    obtain rfl | ne := eq_or_ne e 0
    · simpa [poleOrder] using hasPoleOrderLE_zero
    · obtain ⟨j, ne⟩ : ∃ j, e j ≠ 0 := Function.ne_iff.1 ne
      have lower (α) (hα : α ∈ F.support) (k) : θ * p ^ m + i < multidegree p α k :=
        not_le.1 fun le ↦ (conditions k).1 α hα fun l ↦ by grind [upper α hα l]
      exact (conditions j).2 ⟨e, he, ne⟩ fun α hα k ↦
        ⟨lower α hα k, Nat.lt_sub_of_add_lt (upper α hα k)⟩

end Centre

include margin

theorem exists_isAuxiliary {ψ : σ → ι → MvPolynomial ι (WittVector p K)} {D M' n : σ → ℕ}
    (hD : ∀ s, D s * p ^ m = (l + n s) * B) {c : ℕ} (hc : c ≤ M * p ^ m)
    (degree_lt : ∀ Q : JetRing K fun _ ↦ m + 1, (∀ α ∈ Q.support, ∀ j, multidegree p α j < c) →
      ∀ s, ∀ α ∈ (pullback (fun _ ↦ m + 1) _ (ψ s) Q).support, ∀ j,
        multidegree p α j + i < M' s * p ^ m)
    (few : ∑' s, N * ((E (θ * p ^ m + i + 1) + 4 * B / 2 ^ n s) *
      (4 * B + M' s * p ^ m) ^ (N - 1)) < E c ^ N) :
    ∃ Q : JetRing K fun _ ↦ m + 1, IsAuxiliary p M r ψ (fun s ↦ poleOrder (D s) θ (M' s)) Q := by
  have cost := ExpectedConditionCountLECost.forall fun s ↦
    (cost_few_conditions_forall_hasPoleOrderLE (θ := θ) (M := M' s) hm hB margin hr (hD s)).comp
      (Φ := (pullback _ _ (ψ s)).toLinearMap) fun _ _ ↦ pullback_mem_weightLE_levelWeight _
  have unknowns : expectedCard (levelWeight p fun _ ↦ m + 1) β
      {α | ∀ j : ι, multidegree p α j < c} = E c ^ N := by
    rw [expectedCard_multidegree_lt, Finset.prod_const, Finset.card_univ]
  obtain ⟨Q, mem, ne_zero, poles⟩ :=
    cost.exists_ne_zero_of_lt_expectedCard (by positivity) (few.trans_eq unknowns.symm)
  exact ⟨Q, ne_zero, fun α hα j ↦ (mem hα j).le.trans hc, fun s ↦ poles s (degree_lt Q mem s)⟩

end WittJet
