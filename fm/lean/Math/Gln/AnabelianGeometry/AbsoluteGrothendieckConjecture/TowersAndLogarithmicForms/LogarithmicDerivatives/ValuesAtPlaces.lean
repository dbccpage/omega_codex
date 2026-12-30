import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicDerivatives.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure

namespace AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {k : Type} [NormedField k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

def vl (Q : Place k M) (z : M) : k := Classical.epsilon fun c : k => congruentToConstant Q.1 z c
abbrev pl (M : Type) [Field M] [Algebra (RatFunc k) M] (q : k[X]) : M :=
  algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) q)

theorem congruentToConstant_vl (Q : Place k M) {z : M} (hz : z ∈ Q.1) : congruentToConstant Q.1 z (vl Q z) :=
  Classical.epsilon_spec (exists_value_thm Q hz)

theorem co_add {Q : Place k M} {x y : M} {c d : k} (hx : congruentToConstant Q.1 x c) (hy : congruentToConstant Q.1 y d) :
    congruentToConstant Q.1 (x + y) (c + d) := by
  unfold congruentToConstant at *
  have : x + y - algebraMap k M (c + d) = (x - algebraMap k M c) + (y - algebraMap k M d) := by
    rw [map_add]; ring
  rw [this]
  exact Valuation.map_add_lt _ hx hy

theorem co_cst (Q : Place k M) (c : k) : congruentToConstant Q.1 (algebraMap k M c) c := by
  unfold congruentToConstant; rw [sub_self, map_zero]; exact zero_lt_one

theorem co_uniq {Q : Place k M} {x : M} {c d : k} (hc : congruentToConstant Q.1 x c) (hd : congruentToConstant Q.1 x d) : c = d := by
  refine eq_of_congruentToConstant_algebraMap Q.2.1 (O := Q.1) ?_
  unfold congruentToConstant at *
  have : algebraMap k M c - algebraMap k M d = (x - algebraMap k M d) - (x - algebraMap k M c) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ hd hc

theorem co_sum {ι : Type} {Q : Place k M} (s : Finset ι) {x : ι → M} {c : ι → k} (h : ∀ i ∈ s, congruentToConstant Q.1 (x i) (c i)) :
    congruentToConstant Q.1 (∑ i ∈ s, x i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using co_cst Q 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact co_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pl_C_eq_algebraMap (c : k) : pl M (C c) = algebraMap k M c := by
  unfold pl
  rw [algebraMap_C_eq_algebraMap_ratFunc, ← IsScalarTower.algebraMap_apply]

theorem co_over {Q : Place k M} {α : k} : LiesOver Q (X - C α) ↔ congruentToConstant Q.1 (pl M (X : k[X])) α := by
  unfold LiesOver congruentToConstant pl
  rw [algebraMap_X_sub_C_eq, RatFunc.algebraMap_X]

theorem congruentToConstant_pl_eval_of_liesOver {Q : Place k M} {α : k} (h : LiesOver Q (X - C α)) (q : k[X]) : congruentToConstant Q.1 (pl M q) (q.eval α) := by
  induction q using Polynomial.induction_on with
  | C c => rw [pl_C_eq_algebraMap, eval_C]; exact co_cst Q c
  | add a b ha hb => unfold pl; rw [map_add, map_add, eval_add]; exact co_add ha hb
  | monomial n c ih =>
    unfold pl at *
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, eval_mul, eval_X]
    exact congruentToConstant_mul Q.2.1 ih (co_over.1 h)

def al (Q : Place k M) : k := vl Q (pl M (X : k[X]))

theorem liesOver_X_sub_C_al_of_not_liesOverInfty {Q : Place k M} (h : ¬ LiesOverInfty Q) : LiesOver Q (X - C (al Q)) :=
  co_over.2 (congruentToConstant_vl Q (algebraMap_polynomial_mem_of_not_liesOverInfty h X))

theorem al_eq_of_liesOver_X_sub_C {Q : Place k M} {α : k} (h : LiesOver Q (X - C α)) : al Q = α :=
  co_uniq (co_over.1 (liesOver_X_sub_C_al_of_not_liesOverInfty (not_liesOverInfty_of_liesOver h))) (co_over.1 h)

theorem exists_norm_eval_le_mul_max_pow (q : k[X]) : ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ α : k, ‖q.eval α‖ ≤ K * max 1 ‖α‖ ^ m := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖, q.natDegree, by positivity, fun α => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

theorem exists_uniform_constants_of_monotone_finite {ι : Type} (s : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (hm : ∀ i K K' m m', 0 ≤ K → K ≤ K' → m ≤ m' → P i K m → P i K' m') (h : ∀ i, ∃ K m, 0 ≤ K ∧ P i K m) :
    ∃ K m, 0 ≤ K ∧ ∀ i ∈ s, P i K m := by
  choose K m h0 h1 using h
  exact ⟨∑ i ∈ s, K i, ∑ i ∈ s, m i, Finset.sum_nonneg fun i _ => h0 i, fun i hi =>
    hm i _ _ _ _ (h0 i) (Finset.single_le_sum (fun j _ => h0 j) hi)
      (Finset.single_le_sum (fun j _ => Nat.zero_le _) hi) (h1 i)⟩

theorem co_mono {K K' r x : ℝ} {m m' : ℕ} (h0 : 0 ≤ K) (h1 : K ≤ K') (h2 : m ≤ m') (h : x ≤ K * max 1 r ^ m) :
    x ≤ K' * max 1 r ^ m' :=
  h.trans (mul_le_mul h1 (pow_le_pow_right₀ (le_max_left _ _) h2) (by positivity) (h0.trans h1))

theorem exists_norm_vl_le_mul_max_pow {e : M} (he : e ∈ RegularOffInfinity k M) : ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
    ∀ Q : Place k M, ¬ LiesOverInfty Q → ‖vl Q e‖ ≤ K * max 1 ‖al Q‖ ^ m := by
  obtain ⟨P, hP, h0⟩ := (mem_regularOffInfinity_iff_isIntegralElem e).1 he
  obtain ⟨K, m, hK, hB⟩ := exists_uniform_constants_of_monotone_finite (Finset.range P.natDegree)
    (fun i K m => ∀ α : k, ‖(P.coeff i).eval α‖ ≤ K * max 1 ‖α‖ ^ m)
    (fun i K K' m m' a b c h α => co_mono a b c (h α)) fun i => exists_norm_eval_le_mul_max_pow _
  refine ⟨1 + P.natDegree * K, m, by positivity, fun Q hQ => ?_⟩
  set r := vl Q e
  set B := max 1 ‖al Q‖ ^ m
  have hB1 : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  have h1 : r ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (P.coeff i).eval (al Q) * r ^ i = 0 := by
    have h2 : e ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, pl M (P.coeff i) * e ^ i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, add_comm] at h0
      exact h0
    have h3 := co_add (congruentToConstant_pow Q.2.1 (congruentToConstant_vl Q (he Q hQ)) P.natDegree) (co_sum (Finset.range P.natDegree)
      fun i _ => congruentToConstant_mul Q.2.1 (congruentToConstant_pl_eval_of_liesOver (liesOver_X_sub_C_al_of_not_liesOverInfty hQ) (P.coeff i)) (congruentToConstant_pow Q.2.1 (congruentToConstant_vl Q (he Q hQ)) i))
    rw [h2] at h3
    exact co_uniq h3 (by simpa using co_cst Q 0)
  by_cases hr : ‖r‖ ≤ 1
  · have : 0 ≤ P.natDegree * K * B := by positivity
    nlinarith
  push Not at hr
  obtain h | ⟨d, hd⟩ := P.natDegree.eq_zero_or_eq_succ_pred.imp id fun h => (⟨_, h⟩ : ∃ d, P.natDegree = d + 1)
  · simp [h] at h1
  have h4 : ‖r‖ ^ (d + 1) ≤ (d + 1 : ℕ) * (K * B * ‖r‖ ^ d) := by
    rw [← norm_pow, ← hd, eq_neg_of_add_eq_zero_left h1, norm_neg]
    refine (norm_sum_le_of_le _ fun i hi => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hB i hi _) (pow_le_pow_right₀ hr.le (by have := Finset.mem_range.1 hi; omega))
      (by positivity) (by positivity)
  have h5 : 0 < ‖r‖ ^ d := by positivity
  rw [pow_succ', ← mul_assoc, ← hd] at h4
  have h6 := le_of_mul_le_mul_right h4 h5
  nlinarith

theorem exists_div_X_pow_mem_of_liesOverInfty (e : M) : ∃ m : ℕ, ∀ m', m ≤ m' → ∀ Q : Place k M, LiesOverInfty Q →
    e / algebraMap (RatFunc k) M RatFunc.X ^ m' ∈ Q.1 := by
  classical
  refine ⟨∑ Q ∈ (finite_liesOverInfty_thm (k := k) (F := M)).toFinset, (ord Q e).natAbs, fun m' hm Q hQ => ?_⟩
  by_cases he : e = 0
  · simp [he]
  have hx : algebraMap (RatFunc k) M RatFunc.X ≠ 0 := by simp [RatFunc.X_ne_zero]
  have h1 : ord Q (algebraMap (RatFunc k) M RatFunc.X) < 0 := by
    rw [← not_le, ← mem_iff_ord, ← Q.1.valuation_le_one_iff, not_le]
    exact hQ
  have h2 : (ord Q e).natAbs ≤ m' := (Finset.single_le_sum (f := fun Q => (ord Q e).natAbs)
    (fun _ _ => Nat.zero_le _) (by simpa using hQ)).trans hm
  rw [mem_iff_ord, ord_div Q he (pow_ne_zero _ hx), ord_pow]
  have h3 : -(m' : ℤ) ≤ ord Q e := by omega
  nlinarith

end
end AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
