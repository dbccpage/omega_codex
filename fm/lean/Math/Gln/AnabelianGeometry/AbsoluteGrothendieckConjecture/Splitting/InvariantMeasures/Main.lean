import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.MovedBallMassZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.MultiplicativeCocycle
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem isClosed_pPowDvd {h : ℕ} (M : ℕ) (g : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (hg : Continuous g) :
    IsClosed {y | AllCoordsDvdPow M (g y)} := by
  simp only [AllCoordsDvdPow, Set.setOf_forall, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp hg).norm continuous_const

theorem ballMass_eq_zero_of_no_fixedPoint (hp2 : p ≠ 2) {h : ℕ} (f : padicIntMvPowerSeries p h) {ι : Type} (A : ι → Matrix (Fin h) (Fin h) ℤ_[p])
    (t : ι → Fin h → ℤ_[p]) (hA : ∀ s, IsOneModPrime (A s)) (hI : ∀ s, PreservesBallMasses f fun y => y ᵥ* A s - t s) (m : ℕ)
    (c : Fin h → ℤ_[p]) (hc : ∀ y, reductionModPrimePow m y = reductionModPrimePow m c → ¬ ∀ s, y ᵥ* A s - t s = y) :
    levelCoeff₂ m f (reductionModPrimePow m c) = 0 := by
  let K : ℕ → Set (Fin h → ℤ_[p]) := fun M => {y | AllCoordsDvdPow m (y - c)} ∩ ⋂ s, {y | AllCoordsDvdPow M (y ᵥ* A s - t s - y)}
  have hcl : ∀ M, IsClosed (K M) := fun M =>
    (isClosed_pPowDvd m _ (by fun_prop)).inter (isClosed_iInter fun s => isClosed_pPowDvd M _
      (((continuous_id.matrix_vecMul continuous_const).sub continuous_const).sub continuous_id))
  have hem : ∃ M, ¬ (K M).Nonempty := by
    by_contra hne
    push Not at hne
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun M y hy => ⟨hy.1, Set.mem_iInter.2 fun s => pPowDvd_of_le (Nat.le_succ M) (Set.mem_iInter.1 hy.2 s)⟩)
      hne (hcl 0).isCompact hcl
    refine hc y ((reduceVec_eq_iff _ _ _).2 (Set.mem_iInter.1 hy 0).1) fun s => funext fun i =>
      PadicInt.ext_of_toZModPow.1 fun M => ?_
    exact congrFun ((reduceVec_eq_iff M _ _).2 (Set.mem_iInter.1 (Set.mem_iInter.1 hy M).2 s)) i
  obtain ⟨M, hM⟩ := hem
  refine ballMass_eq_zero_of_forall_isMovedBySymmetry hp2 f M m c fun y hy => ?_
  have : ∃ s, ¬ AllCoordsDvdPow M (y ᵥ* A s - t s - y) := by
    by_contra hne
    push Not at hne
    exact hM ⟨y, (reduceVec_eq_iff _ _ _).1 hy, Set.mem_iInter.2 hne⟩
  obtain ⟨s, hs⟩ := this
  obtain ⟨v, hv, hE⟩ := exists_hasExactValuation_lt hs
  refine ⟨fun y => y ᵥ* A s - t s, A s, v, by omega, fun y w => ?_, hA s, hI s, hE⟩
  simp only [Matrix.add_vecMul]
  abel

theorem invariant_measure_eq_point_mass : Mea_Cut p := by
  intro hp2 h H a κ f hA _ hf0 hf hfix
  have hle : levelCongruenceSubgroup hA 1 ≤ H := fun σ hσ => ((mem_congruenceSubgroup_iff_isTrivialModPow hA 1 σ).1 hσ).1
  have key := ballMass_eq_zero_of_no_fixedPoint hp2 f (ι := levelCongruenceSubgroup hA 1) (fun s => a s) (fun s => κ s)
    (fun s => congrOneModP_of_dvd _ fun i j => by simpa using ((mem_congruenceSubgroup_iff_isTrivialModPow hA 1 s).1 s.2).2.2 i j)
    (fun s m z => by
      have hs := hle s.2
      refine ballMass_vecMul_sub_eq (B := a (s : padicInertiaSubgroup p)⁻¹) ?_ ?_ (hf s hs) m z
      · rw [← hA.2.2.1 _ (H.inv_mem hs) _ hs, inv_mul_cancel, hA.2.1]
      · rw [← hA.2.2.1 _ hs _ (H.inv_mem hs), mul_inv_cancel, hA.2.1])
  by_cases hex : ∃ y : Fin h → ℤ_[p], ∀ s : levelCongruenceSubgroup hA 1, y ᵥ* a s - κ s = y
  · obtain ⟨y, hy⟩ := hex
    obtain ⟨c, hc⟩ := exists_eq_C_mul_grp_of_ballMass_eq_zero hp2 f y fun m b hb => by
      obtain ⟨c, rfl⟩ := reduceVec_surjective₂ m b
      refine key m c fun y' e hy' => hb ?_
      have e0 : y' - y = 0 := hfix _ _ (isOpen_congruenceSubgroup_level hA 1) hle fun σ hσ => by
        rw [Matrix.sub_vecMul, sub_eq_iff_eq_add.1 (hy ⟨σ, hσ⟩), sub_eq_iff_eq_add.1 (hy' ⟨σ, hσ⟩)]
        abel
      rw [← e, sub_eq_zero.1 e0]
    exact ⟨c, y, hc⟩
  · refine absurd (zero_of_co hp2 (w64_EV p) f fun m b => ?_) hf0
    obtain ⟨c, rfl⟩ := reduceVec_surjective₂ m b
    exact key m c fun y _ hy => hex ⟨y, hy⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
