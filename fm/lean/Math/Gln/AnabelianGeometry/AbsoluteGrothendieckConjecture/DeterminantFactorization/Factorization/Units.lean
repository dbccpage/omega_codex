import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.CocyclePushforward
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_isIntegralWeightUnitCocycle (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hPU : GroupRingSubstitutionRules p) (hL : IntegralLogarithmRules p) (hWc : WeightDetermination p) {j : ℕ}
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {η : padicInertiaSubgroup p → padicIntMvPowerSeries p j}
    {γ : (Fin j → ℂ_[p]) → ℂ_[p]} (h1 : IsAugmentationAddCocycle p H (tw p j) η) (h2 : ∀ σ ∈ H, lin p (η σ) = 0)
    (h3 : HasCocycleWeights p η γ) (h4 : IsIntegralOnTorsionPoints p γ) : ∃ J : padicInertiaSubgroup p → padicIntMvPowerSeries p j, IsIntegralWeightUnitCocycle p H J ∧ ∀ σ ∈ H, isOrderTwoUnitLog (J σ) (η σ) := by
  have ex : ∀ σ : padicInertiaSubgroup p, ∃ c : padicIntMvPowerSeries p j, σ ∈ H → isOrderTwoUnitLog c (η σ) := fun σ => by
    by_cases hσ : σ ∈ H
    · obtain ⟨c, hc, hc'⟩ := (hL hp j).2.2.2.2.2.1 (η σ) ((hGR j).2.2.2.2.2 _ |>.2 ⟨h1.2.1 σ hσ, h2 σ hσ⟩)
      exact ⟨c, fun _ => ⟨((two_le_order_sub_one_iff hGR).1 hc).1, ((two_le_order_sub_one_iff hGR).1 hc).2, hc'⟩⟩
    · exact ⟨1, fun h => absurd h hσ⟩
  choose J hJ using ex
  have hM : IsOneUnitMulCocycle p H (tw p j) J := by
    refine ⟨((hL hp j).2.2.2.2.2.2.2.2 _ (H : Set (padicInertiaSubgroup p)) J η (fun σ hσ => (hJ σ hσ).1)
      (fun σ hσ => (hJ σ hσ).2.2)).2 (fun σ hσ => (hJ σ hσ).2.1) h1.1, fun σ hσ => (hJ σ hσ).1,
      fun σ hσ τ hτ => ?_⟩
    exact isOrderTwoUnitLog_inj hp hL (hJ _ (H.mul_mem hσ hτ))
      (isOrderTwoUnitLog_mul hp hGR hL (hJ σ hσ) (isOrderTwoUnitLog_push hp hPU hL _ (hJ τ hτ))) (h1.2.2 σ hσ τ hτ)
  exact ⟨J, ⟨hM, fun σ hσ => (two_le_order_sub_one_iff hGR).2 ⟨(hJ σ hσ).1, (hJ σ hσ).2.1⟩, γ,
    ((hWc hp j H _ J η (act_tw_of_isOpen j hH) hM fun σ hσ => (hJ σ hσ).2.2).2.2 γ).2 h3, h4⟩, hJ⟩

theorem coboundary_cocycle_and_hasCocycleWeights_zero (hp : p ≠ 2) (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) {j : ℕ}
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (t : padicIntMvPowerSeries p j) :
    IsAugmentationAddCocycle p H (tw p j) (fun σ => push p (tw p j σ) t - t) ∧
      HasCocycleWeights p (fun σ => push p (tw p j σ) t - t) fun _ => 0 := by
  have hA := act_tw_of_isOpen (p := p) j hH
  refine ⟨⟨fun I => ?_, fun σ _ => ?_, fun σ hσ τ hτ => ?_⟩, rfl, fun ξ hξ => ?_⟩
  · simp only [map_sub]
    exact ((hPC _ (H : Set (padicInertiaSubgroup p)) j j).1 (tw p j) (fun _ => t) hA.2.2.2
      (fun _ => continuousOn_const) I).sub continuousOn_const
  · beta_reduce
    rw [map_sub, constantCoeff_push_of_rules hPU, sub_self]
  · beta_reduce
    rw [push_sub_of_rules hPU, (hPU.2 j j (tw p j σ)).2.2.1, hA.2.2.1 σ hσ τ hτ]
    abel
  · obtain ⟨n, hn⟩ := hξ
    obtain ⟨H', hH', h'⟩ := (hS hp).2.2.2.2.2.2.1 n 0
    simp only [zero_div, sub_zero]
    refine (hS hp).2.2.1 _ _ _ H' hH' (fun σ hσ => ?_) (hS hp).2.1
    beta_reduce
    rw [ev_sub_of_tor hE ⟨n, hn⟩, ((hE j).2.2 n ξ hn).2.2.1]
    have : (fun i => ev p ξ (grp p (tw p j σ i))) = ξ := funext fun i => by
      rw [((hE j).2.2 n ξ hn).2.1, Finset.prod_eq_single i]
      · have e : PadicInt.toZModPow n (tw p j σ i i) = ((1 : ℕ) : ZMod (p ^ n)) := by
          obtain ⟨u, hu⟩ := (h' σ hσ).1
          have : tw p j σ i i = 1 + (p : ℤ_[p]) ^ n * u := by
            simp only [tw, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
            rw [← hu]; ring
          rw [this, map_add, map_one, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
          simp
        rw [e, ZMod.val_natCast, ← pow_eq_pow_mod 1 (hn i), pow_one]
      · intro k _ hk
        simp [tw, Matrix.one_apply_ne hk.symm]
      · simp
    rw [this, sub_self]

theorem ev_grp_single (hGR : GroupElementLinearTermRules p) (hE : GroupRingEvaluationRules p) {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) (i : Fin h) :
    ev p ξ (grp p (Pi.single i 1)) = ξ i := by
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨E, hE1, -, hE3⟩ := ((hE h).2.2 n ξ hn).1
  rw [(hGR h).2.2.2.1, ← hE1, map_add, map_one, hE3]
  ring
theorem ev_grp_add (hGR : GroupElementLinearTermRules p) (hE : GroupRingEvaluationRules p) {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ)
    (z z' : Fin h → ℤ_[p]) : ev p ξ (grp p (z + z')) = ev p ξ (grp p z) * ev p ξ (grp p z') := by
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨E, hE1, -, -⟩ := ((hE h).2.2 n ξ hn).1
  rw [(hGR h).2.1, ← hE1, ← hE1, ← hE1, map_mul]
theorem ev_grp_neg (hGR : GroupElementLinearTermRules p) (hE : GroupRingEvaluationRules p) {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ)
    (z : Fin h → ℤ_[p]) : ev p ξ (grp p (-z)) = (ev p ξ (grp p z))⁻¹ := by
  have h1 := ev_grp_add hGR hE hξ (-z) z
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨E, hE1, -, -⟩ := ((hE h).2.2 n ξ hn).1
  rw [neg_add_cancel, (hGR h).1, ← hE1, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm
theorem isIntegralLogarithm_pow (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hL : IntegralLogarithmRules p) {h : ℕ} {c ν : padicIntMvPowerSeries p h}
    (hc : constantCoeff c = 1) (hν : IsIntegralLogarithm p c ν) (k : ℕ) : IsIntegralLogarithm p (c ^ k) (k • ν) := by
  induction k with
  | zero => simpa using (isOrderTwoUnitLog_one hp hGR hL (h := h)).2.2
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact (hL hp h).2.2.1 _ _ _ _ (by rw [map_pow, hc, one_pow]) hc ih hν

end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
