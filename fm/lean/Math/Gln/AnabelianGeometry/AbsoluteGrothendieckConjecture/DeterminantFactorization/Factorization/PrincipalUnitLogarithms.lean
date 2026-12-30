import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem push_add_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f g : padicIntMvPowerSeries p j) :
    push p y (f + g) = push p y f + push p y g := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, ← hR, map_add]
theorem push_sub_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f g : padicIntMvPowerSeries p j) :
    push p y (f - g) = push p y f - push p y g := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, ← hR, map_sub]
theorem push_mul_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f g : padicIntMvPowerSeries p j) :
    push p y (f * g) = push p y f * push p y g := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, ← hR, map_mul]
theorem push_smul_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (r : ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    push p y (r • f) = r • push p y f := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, map_smul]
theorem push_apply_one_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) : push p y 1 = 1 := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, map_one]
theorem push_sum_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) {ι : Type} (s : Finset ι)
    (f : ι → padicIntMvPowerSeries p j) : push p y (∑ i ∈ s, f i) = ∑ i ∈ s, push p y (f i) := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, map_sum]
  exact Finset.sum_congr rfl fun i _ => hR _
theorem constantCoeff_push_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    constantCoeff (push p y f) = constantCoeff f := ((hPU.2 j h y).2.2.2 f).1
theorem lin_push_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    lin p (push p y f) = ∑ i, lin p f i • y i := by
  have := ((hPU.2 j h y).2.2.2 f).2
  refine this.trans ?_
  funext k
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
theorem push_push_eq_push_sum_smul (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (z : Fin j → ℤ_[p]) (f : padicIntMvPowerSeries p 1) :
    push p y (push p ![z] f) = push p ![∑ i, z i • y i] f := by
  have := (hPU.2 j h y).2.2.1 1 (Matrix.of ![z]) f
  refine this.trans ?_
  congr 1
  funext a k
  show ∑ x, (![z] : Fin 1 → Fin j → ℤ_[p]) a x * y x k = _
  fin_cases a
  simp [Finset.sum_apply]
theorem push_push_tw_of_mul_eq_smul (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p])
    (σ : padicInertiaSubgroup p) (hA : y * A = inertiaCyclotomicCharVal p σ • y) (f : padicIntMvPowerSeries p j) :
    push p y (push p (tw p j σ) f) = push p A (push p y f) := by
  rw [(hPU.2 j h y).2.2.1, (hPU.2 h h A).2.2.1, hA, tw, Matrix.smul_mul, Matrix.one_mul]
theorem lin_map_add {h : ℕ} (f g : padicIntMvPowerSeries p h) : lin p (f + g) = lin p f + lin p g := by
  funext i; simp [lin]
theorem lin_map_sub {h : ℕ} (f g : padicIntMvPowerSeries p h) : lin p (f - g) = lin p f - lin p g := by
  funext i; simp [lin]
theorem lin_map_smul {h : ℕ} (r : ℤ_[p]) (f : padicIntMvPowerSeries p h) : lin p (r • f) = r • lin p f := by
  funext i; simp [lin]
theorem lin_map_sum {h : ℕ} {ι : Type} (s : Finset ι) (f : ι → padicIntMvPowerSeries p h) :
    lin p (∑ i ∈ s, f i) = ∑ i ∈ s, lin p (f i) := by
  funext i; simp [lin, Finset.sum_apply]
theorem lin_map_one {h : ℕ} : lin p (1 : padicIntMvPowerSeries p h) = 0 := by
  funext i; simp [lin, MvPowerSeries.coeff_one]
theorem two_le_order_sub_one_iff (hGR : GroupElementLinearTermRules p) {h : ℕ} {f : padicIntMvPowerSeries p h} :
    2 ≤ (f - 1).order ↔ constantCoeff f = 1 ∧ lin p f = 0 := by
  rw [(hGR h).2.2.2.2.2, lin_map_sub, lin_map_one, sub_zero, map_sub, map_one, sub_eq_zero]
def isOrderTwoUnitLog {h : ℕ} (c ν : padicIntMvPowerSeries p h) : Prop := constantCoeff c = 1 ∧ lin p c = 0 ∧ IsIntegralLogarithm p c ν
theorem isOrderTwoUnitLog_mul (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hL : IntegralLogarithmRules p) {h : ℕ} {c ν c' ν' : padicIntMvPowerSeries p h}
    (h1 : isOrderTwoUnitLog c ν) (h2 : isOrderTwoUnitLog c' ν') : isOrderTwoUnitLog (c * c') (ν + ν') :=
  ⟨by rw [map_mul, h1.1, h2.1, mul_one], by rw [(hGR h).2.2.2.2.1, h1.2.1, h2.2.1]; simp,
    (hL hp h).2.2.1 _ _ _ _ h1.1 h2.1 h1.2.2 h2.2.2⟩
theorem isOrderTwoUnitLog_one (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hL : IntegralLogarithmRules p) {h : ℕ} : isOrderTwoUnitLog (1 : padicIntMvPowerSeries p h) 0 :=
  ⟨map_one _, lin_map_one, by have := (hL hp h).2.2.2.1 0; rwa [(hGR h).1] at this⟩
theorem isOrderTwoUnitLog_prod (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hL : IntegralLogarithmRules p) {h : ℕ} {ι : Type} (s : Finset ι)
    (c ν : ι → padicIntMvPowerSeries p h) (hc : ∀ i ∈ s, isOrderTwoUnitLog (c i) (ν i)) : isOrderTwoUnitLog (∏ i ∈ s, c i) (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOrderTwoUnitLog_one hp hGR hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isOrderTwoUnitLog_mul hp hGR hL (hc a (Finset.mem_insert_self _ _))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))
theorem isOrderTwoUnitLog_push (hp : p ≠ 2) (hPU : GroupRingSubstitutionRules p) (hL : IntegralLogarithmRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p])
    {c ν : padicIntMvPowerSeries p j} (h1 : isOrderTwoUnitLog c ν) : isOrderTwoUnitLog (push p y c) (push p y ν) :=
  ⟨by rw [constantCoeff_push_of_rules hPU, h1.1], by rw [lin_push_of_rules hPU, h1.2.1]; simp, (hL hp h).2.2.2.2.1 j y c ν h1.1 h1.2.2⟩
theorem isOrderTwoUnitLog_inj (hp : p ≠ 2) (hL : IntegralLogarithmRules p) {h : ℕ} {c c' ν ν' : padicIntMvPowerSeries p h} (h1 : isOrderTwoUnitLog c ν) (h2 : isOrderTwoUnitLog c' ν')
    (e : ν = ν') : c = c' :=
  (hL hp h).2.2.2.2.2.2.1 c c' ν h1.1 h2.1 (h1.2.1.trans h2.2.1.symm) h1.2.2 (e ▸ h2.2.2)
theorem push_pair_three_term_sum (hPU : GroupRingSubstitutionRules p) {h : ℕ} (u v : Fin h → ℤ_[p]) (ν : padicIntMvPowerSeries p 1) :
    push p ![u, v] (push p ![![1, 0]] ν + push p ![![0, 1]] ν + push p ![![-1, -1]] ν) =
      push p ![u] ν + push p ![v] ν + push p ![-(u + v)] ν := by
  rw [push_add_of_rules hPU, push_add_of_rules hPU, push_push_eq_push_sum_smul hPU, push_push_eq_push_sum_smul hPU, push_push_eq_push_sum_smul hPU]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero,
    zero_add, neg_smul, neg_add]
theorem push_add_push_neg_one (hPU : GroupRingSubstitutionRules p) {h : ℕ} (u : Fin h → ℤ_[p]) (ν : padicIntMvPowerSeries p 1) :
    push p ![u] (ν + push p ![![-1]] ν) = push p ![u] ν + push p ![-u] ν := by
  rw [push_add_of_rules hPU, push_push_eq_push_sum_smul hPU]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, neg_smul]

end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
