import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.TelescopingSum
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem tor_pow {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) : Tor p (ξ ^ p) := by
  obtain ⟨n, hn⟩ := hξ
  exact ⟨n, fun i => by rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩
theorem ev_add_of_tor (hE : GroupRingEvaluationRules p) {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) (f g : padicIntMvPowerSeries p h) :
    ev p ξ (f + g) = ev p ξ f + ev p ξ g := by
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨E, hE, -⟩ := ((hE h).2.2 n ξ hn).1
  rw [← hE, ← hE, ← hE, map_add]
theorem ev_sub_of_tor (hE : GroupRingEvaluationRules p) {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) (f g : padicIntMvPowerSeries p h) :
    ev p ξ (f - g) = ev p ξ f - ev p ξ g := by
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨E, hE, -⟩ := ((hE h).2.2 n ξ hn).1
  rw [← hE, ← hE, ← hE, map_sub]
theorem isAugmentationAddCocycle_add (hPU : GroupRingSubstitutionRules p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {ν ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (h1 : IsAugmentationAddCocycle p H a ν) (h2 : IsAugmentationAddCocycle p H a ν') : IsAugmentationAddCocycle p H a fun σ => ν σ + ν' σ := by
  refine ⟨fun I => ?_, fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩
  · simp only [map_add]
    exact (h1.1 I).add (h2.1 I)
  · rw [map_add, h1.2.1 σ hσ, h2.2.1 σ hσ, add_zero]
  · beta_reduce
    rw [h1.2.2 σ hσ τ hτ, h2.2.2 σ hσ τ hτ, push_add_of_rules hPU]
    abel
theorem isAugmentationAddCocycle_sub (hPU : GroupRingSubstitutionRules p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {ν ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (h1 : IsAugmentationAddCocycle p H a ν) (h2 : IsAugmentationAddCocycle p H a ν') : IsAugmentationAddCocycle p H a fun σ => ν σ - ν' σ := by
  refine ⟨fun I => ?_, fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩
  · simp only [map_sub]
    exact (h1.1 I).sub (h2.1 I)
  · rw [map_sub, h1.2.1 σ hσ, h2.2.1 σ hσ, sub_zero]
  · beta_reduce
    rw [h1.2.2 σ hσ τ hτ, h2.2.2 σ hσ τ hτ, push_sub_of_rules hPU]
    abel
theorem hasCocycleWeights_add (hp : p ≠ 2) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) {h : ℕ} {ν ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    {γ γ' : (Fin h → ℂ_[p]) → ℂ_[p]} (h1 : HasCocycleWeights p ν γ) (h2 : HasCocycleWeights p ν' γ') :
    HasCocycleWeights p (fun σ => ν σ + ν' σ) fun ξ => γ ξ + γ' ξ := by
  refine ⟨by simp only [h1.1, h2.1, add_zero], fun ξ hξ => ?_⟩
  have := ((hS hp).2.2.2.1 _ _ _ _ (h1.2 ξ hξ) (h2.2 ξ hξ)).1
  simp only [ev_add_of_tor hE hξ]
  convert this using 1
  ring
theorem hasCocycleWeights_sub (hp : p ≠ 2) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) {h : ℕ} {ν ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    {γ γ' : (Fin h → ℂ_[p]) → ℂ_[p]} (h1 : HasCocycleWeights p ν γ) (h2 : HasCocycleWeights p ν' γ') :
    HasCocycleWeights p (fun σ => ν σ - ν' σ) fun ξ => γ ξ - γ' ξ := by
  refine ⟨by simp only [h1.1, h2.1, sub_zero], fun ξ hξ => ?_⟩
  have := ((hS hp).2.2.2.1 _ _ _ _ (h1.2 ξ hξ) (h2.2 ξ hξ)).2
  simp only [ev_sub_of_tor hE hξ]
  convert this using 1
  ring
theorem isAugmentationAddCocycle_zero (hPU : GroupRingSubstitutionRules p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} : IsAugmentationAddCocycle p H a fun _ => 0 := by
  refine ⟨fun I => continuousOn_const, fun σ _ => map_zero _, fun σ _ τ _ => ?_⟩
  have := push_sub_of_rules hPU (a σ) 0 0
  rw [sub_self, sub_self] at this
  rw [this, add_zero]
theorem hasCocycleWeights_zero (hp : p ≠ 2) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) {h : ℕ} :
    HasCocycleWeights p (fun _ => (0 : padicIntMvPowerSeries p h)) fun _ => 0 := by
  refine ⟨rfl, fun ξ hξ => ?_⟩
  have := ev_sub_of_tor hE hξ 0 0
  rw [sub_self, sub_self] at this
  simp only [this, zero_div, sub_zero]
  exact (hS hp).2.1
theorem isAugmentationAddCocycle_and_hasCocycleWeights_nsmul (hp : p ≠ 2) (hPU : GroupRingSubstitutionRules p) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} {γ : (Fin h → ℂ_[p]) → ℂ_[p]}
    (h1 : IsAugmentationAddCocycle p H a ν) (h2 : HasCocycleWeights p ν γ) (k : ℕ) :
    IsAugmentationAddCocycle p H a (fun σ => k • ν σ) ∧ HasCocycleWeights p (fun σ => k • ν σ) fun ξ => k * γ ξ := by
  induction k with
  | zero => simpa using ⟨isAugmentationAddCocycle_zero hPU, hasCocycleWeights_zero hp hE hS⟩
  | succ k ih =>
    simp only [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact ⟨isAugmentationAddCocycle_add hPU ih.1 h1, hasCocycleWeights_add hp hE hS ih.2 h2⟩
theorem act_tw_of_isOpen (j : ℕ) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) : Act p H (tw p j) := by
  refine ⟨hH, by simp [tw, inertiaCyclotomicCharVal], fun σ _ τ _ => ?_, fun i k => ?_⟩
  · simp [tw, inertiaCyclotomicCharVal, smul_smul, mul_comm]
  · simp only [tw, Matrix.smul_apply, smul_eq_mul]
    exact (inertiaCyclotomicChar_cont.mul continuous_const).continuousOn
theorem isAugmentationAddCocycle_push (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) {j h : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    (y : Matrix (Fin j) (Fin h) ℤ_[p]) {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p j} (h1 : IsAugmentationAddCocycle p H (tw p j) ν) :
    IsAugmentationAddCocycle p H (tw p h) fun σ => push p y (ν σ) := by
  refine ⟨(hPC _ (H : Set (padicInertiaSubgroup p)) j h).1 (fun _ => y) ν (fun _ _ => continuousOn_const) h1.1,
    fun σ hσ => (constantCoeff_push_of_rules hPU _ _).trans (h1.2.1 σ hσ), fun σ hσ τ hτ => ?_⟩
  beta_reduce
  rw [h1.2.2 σ hσ τ hτ, push_add_of_rules hPU, push_push_tw_of_mul_eq_smul hPU y (tw p h σ) σ (by simp [tw])]
theorem tor_grp (hE : GroupRingEvaluationRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) :
    Tor p fun i => ev p ξ (grp p (y i)) := by
  obtain ⟨n, hn⟩ := hξ
  refine ⟨n, fun i => ?_⟩
  beta_reduce
  rw [((hE h).2.2 n ξ hn).2.1, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]
theorem hasCocycleWeights_push (hGR : GroupElementLinearTermRules p) (hE : GroupRingEvaluationRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p])
    {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p j} {γ : (Fin j → ℂ_[p]) → ℂ_[p]} (h2 : HasCocycleWeights p ν γ) :
    HasCocycleWeights p (fun σ => push p y (ν σ)) fun ξ => γ fun i => ev p ξ (grp p (y i)) := by
  refine ⟨?_, fun ξ hξ => ?_⟩
  · have : (fun i => ev p 1 (grp p (y i))) = 1 := funext fun i => by
      rw [(hE h).1, ((hGR h).2.2.1 _).1]
      exact map_one (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι
    simp only [this, h2.1]
  · have h3 := h2.2 _ (tor_grp hE y hξ)
    obtain ⟨n, hn⟩ := hξ
    have hn' : ∀ i, (ξ ^ p) i ^ p ^ n = 1 := fun i => by
      rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hn, one_pow]
    have e : (fun i => ev p (ξ ^ p) (grp p (y i))) = (fun i => ev p ξ (grp p (y i))) ^ p := funext fun i => by
      rw [Pi.pow_apply, ((hE h).2.2 n ξ hn).2.1, ((hE h).2.2 n _ hn').2.1, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun k _ => by rw [Pi.pow_apply, ← pow_mul, ← pow_mul, mul_comm]
    have e2 : ∀ f, ev p ξ (push p y f) = ev p (fun i => ev p ξ (grp p (y i))) f :=
      ((hE h).2.2 n ξ hn).2.2.1 j y
    simp only [e, e2]
    exact h3

end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
