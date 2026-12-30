import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Compactness
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

def seriesOfCoeffs {h : ℕ} (F : (Fin h →₀ ℕ) → ℤ_[p]) : padicIntMvPowerSeries p h := F

theorem co_contT (hEV : GroupRingEvaluationRules p) {h : ℕ} {T : Type} [TopologicalSpace T] (S : Set T)
    (f : T → padicIntMvPowerSeries p h) (hf : ∀ I, ContinuousOn (fun t => coeff I (f t)) S) (m : ℕ)
    (b : Fin h → ZMod (p ^ m)) : ContinuousOn (fun t => levelCoeff₂ m (f t) b) S := by
  rw [isInducing_padicIntToComplexPadic.continuousOn_iff]
  have e1 : (padicIntToComplexPadic p ∘ fun t => levelCoeff₂ m (f t) b) =
      fun t => discreteFourierCoeff (primePowPrimitiveRoot p m) (levelTorsionValues m (primePowPrimitiveRoot p m) (f t)) b :=
    funext fun t => torsionValueCoeff_spec (z_prim m) _ b
  rw [e1]
  simp only [discreteFourierCoeff]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
    ContinuousOn.mul ?_ continuousOn_const)
  have hc := ((hEV h).2.2 m (fun i => rootOfUnityChar (primePowPrimitiveRoot p m) (k i))
    (fun i => rootOfUnityChar_pow_N (z_prim m) (k i))).2.2.2.2.2 T S f hf
  exact hc.congr fun t _ => (ev_rootOfUnityChar_eq_levelTorsionValues (z_prim m) k (f t)).symm

theorem levelCoeff_eq_zero_off_lines_of_succ {h n m : ℕ} {x : Fin n → Fin h → ℤ_[p]} (f : padicIntMvPowerSeries p h)
    (hf : ∀ y, ¬ liesOnVectorLines (m + 1) x y → levelCoeff₂ (m + 1) f y = 0) :
    ∀ y, ¬ liesOnVectorLines m x y → levelCoeff₂ m f y = 0 := fun y hy => by
  rw [levelCoeff_eq_sum_fiber_succ]
  refine Finset.sum_eq_zero fun b' hb' => hf b' fun hL => hy ?_
  rw [← (Finset.mem_filter.1 hb').2]
  exact onLines_levelReduction hL

theorem exists_levelCoeff_sub_coboundary_eq_zero (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) (hSW : SenWeightRules p) (hWa : HomWeightExistsUnique p) (hPU : GroupRingSubstitutionRules p)
    (hPC : SubstitutionJointContinuity p) {h n : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {x : Fin n → Fin h → ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} {φ : Fin n → ℂ_[p] → ℂ_[p]}
    (hA : Act p H a) (hx : Cusps p H a x) (hν : IsAugmentationAddCocycle p H a ν) (hW : HasCocycleWeights p ν (cuspWeightSum p x φ)) :
    ∃ μ : padicIntMvPowerSeries p h, constantCoeff μ = 0 ∧ ∀ m, ∀ σ ∈ H, ∀ y, ¬ liesOnVectorLines m x y →
      levelCoeff₂ m (ν σ - (push p (a σ) μ - μ)) y = 0 := by
  let K : ℕ → Set ((Fin h →₀ ℕ) → ℤ_[p]) := fun m => {F | F 0 = 0} ∩
    {F | ∀ σ ∈ H, ∀ y, ¬ liesOnVectorLines m x y → levelCoeff₂ m (ν σ - (push p (a σ) (seriesOfCoeffs F) - seriesOfCoeffs F)) y = 0}
  have hcl : ∀ m, IsClosed (K m) := fun m => by
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun σ => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    refine continuousOn_univ.1 (co_contT hEV Set.univ _ (fun I => ?_) m y)
    simp only [map_sub]
    have hid : ∀ I, ContinuousOn (fun F : (Fin h →₀ ℕ) → ℤ_[p] => coeff I (seriesOfCoeffs F)) Set.univ :=
      fun I => (continuous_apply I).continuousOn
    exact continuousOn_const.sub
      (((hPC _ Set.univ h h).1 (fun _ => a σ) seriesOfCoeffs (fun _ _ => continuousOn_const) hid I).sub (hid I))
  have hne : ∀ m, (K m).Nonempty := fun m => by
    obtain ⟨μ, hμ0, hμ⟩ := shapiro_exists_levelCoeff_sub_coboundary_eq_zero_off_lines hp2 hEV hSW hWa hPU hA hx hν hW m
    exact ⟨μ, by rw [← hμ0]; rfl, hμ⟩
  have hanti : ∀ m, K (m + 1) ⊆ K m := fun m F hF =>
    ⟨hF.1, fun σ hσ => levelCoeff_eq_zero_off_lines_of_succ _ (hF.2 σ hσ)⟩
  obtain ⟨F, hF⟩ := exists_mem_of_antitone_isClosed K hanti hne hcl
  exact ⟨seriesOfCoeffs F, (hF 0).1, fun m => (hF m).2⟩

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
