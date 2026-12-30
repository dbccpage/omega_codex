import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Compactness
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem levelCoeff_zero (hEV : GroupRingEvaluationRules p) {h m : ℕ} : levelCoeff₂ m (0 : padicIntMvPowerSeries p h) = 0 :=
  levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 m ξ hξ).1
    rw [← hE, map_zero]
    simp

theorem continuous_coeff_sum_push_seriesOfCoeffs (hPC : SubstitutionJointContinuity p) {h n : ℕ} (x : Fin n → Fin h → ℤ_[p]) (I : Fin h →₀ ℕ) :
    Continuous (fun G : Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p]) =>
      coeff I (∑ c, push p ![x c] (seriesOfCoeffs (G c)))) := by
  simp only [map_sum]
  refine continuous_finsetSum _ fun c _ => ?_
  exact continuousOn_univ.1 ((hPC (Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p])) Set.univ 1 h).1 (fun _ => ![x c])
    (fun G : Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p]) => seriesOfCoeffs (G c))
    (fun _ _ => continuousOn_const)
    (fun J => ((continuous_apply J).comp (continuous_apply c)).continuousOn) I)

theorem isClosed_constant_coeffs_eq_zero {n : ℕ} :
    IsClosed {G : Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p]) | ∀ c, G c 0 = 0} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c =>
    isClosed_eq ((continuous_apply 0).comp (continuous_apply c)) continuous_const

theorem exists_line_decomposition (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) {h n : ℕ}
    {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n) (f : padicIntMvPowerSeries p h)
    (hf0 : constantCoeff f = 0) (hf : ∀ m y, ¬ liesOnVectorLines m x y → levelCoeff₂ m f y = 0) :
    ∃ G : Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p]), (∀ c, G c 0 = 0) ∧
      f = ∑ c, push p ![x c] (seriesOfCoeffs (G c)) := by
  let K : ℕ → Set (Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p])) := fun m =>
    {G | ∀ c, G c 0 = 0} ∩ {G | ∀ b, levelCoeff₂ m (f - ∑ c, push p ![x c] (seriesOfCoeffs (G c))) b = 0}
  have hcl : ∀ m, IsClosed (K m) := fun m => by
    refine isClosed_constant_coeffs_eq_zero.inter ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun b => isClosed_eq ?_ continuous_const
    refine continuousOn_univ.1 (co_contT hEV Set.univ _ (fun I => ?_) m b)
    simp only [map_sub]
    exact continuousOn_const.sub (continuous_coeff_sum_push_seriesOfCoeffs hPC x I).continuousOn
  have hne : ∀ m, (K m).Nonempty := fun m => by
    obtain ⟨g, hg0, hg⟩ := exists_line_decomposition_at_level hEV hPU hS hn f hf0 m (hf m)
    exact ⟨fun c => g c, fun c => by rw [← hg0 c]; rfl, hg⟩
  have hanti : ∀ m, K (m + 1) ⊆ K m := fun m G hG =>
    ⟨hG.1, fun b => by
      rw [levelCoeff_eq_sum_fiber_succ]
      exact Finset.sum_eq_zero fun b' _ => hG.2 b'⟩
  obtain ⟨G, hG⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hanti hne
    (hcl 0).isCompact hcl
  have hG' := Set.mem_iInter.1 hG
  refine ⟨G, (hG' 0).1, ?_⟩
  exact sub_eq_zero.1 (zero_of_co hp2 hEV _ fun m b => (hG' m).2 b)

theorem exists_cont_line_decomposition (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) {h n : ℕ}
    {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n) {H : Subgroup (padicInertiaSubgroup p)}
    (ν' : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (hc : Cont p H ν') (h0 : ∀ σ ∈ H, constantCoeff (ν' σ) = 0)
    (hL : ∀ σ ∈ H, ∀ m y, ¬ liesOnVectorLines m x y → levelCoeff₂ m (ν' σ) y = 0) :
    ∃ νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1, (∀ c, Cont p H (νc c)) ∧
      (∀ c, ∀ σ ∈ H, constantCoeff (νc c σ) = 0) ∧ ∀ σ ∈ H, ν' σ = ∑ c, push p ![x c] (νc c σ) := by
  classical
  let Z := {G : Fin n → ((Fin 1 →₀ ℕ) → ℤ_[p]) | ∀ c, G c 0 = 0}
  have : CompactSpace Z := isCompact_iff_compactSpace.1 isClosed_constant_coeffs_eq_zero.isCompact
  have hex : ∀ σ, ∃ G : Z, σ ∈ H → ν' σ = ∑ c, push p ![x c] (seriesOfCoeffs (G.1 c)) := fun σ => by
    by_cases hσ : σ ∈ H
    · obtain ⟨G, hG0, hG⟩ := exists_line_decomposition hp2 hEV hPU hPC hS hn (ν' σ) (h0 σ hσ) (hL σ hσ)
      exact ⟨⟨G, hG0⟩, fun _ => hG⟩
    · exact ⟨⟨0, fun c => rfl⟩, fun h => absurd h hσ⟩
  choose G hG using hex
  let Φ : Z → ((Fin h →₀ ℕ) → ℤ_[p]) := fun G I => coeff I (∑ c, push p ![x c] (seriesOfCoeffs (G.1 c)))
  have hΦc : Continuous Φ :=
    continuous_pi fun I => (continuous_coeff_sum_push_seriesOfCoeffs hPC x I).comp continuous_subtype_val
  have hΦi : Function.Injective Φ := by
    intro G1 G2 e
    have e1 : ∑ c, push p ![x c] (seriesOfCoeffs (G1.1 c) - seriesOfCoeffs (G2.1 c)) = 0 := by
      simp only [AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_sub_of_rules hPU, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (funext fun I => congrFun e I)
    have e2 := dec_unique hp2 hEV hS hn (fun c => seriesOfCoeffs (G1.1 c) - seriesOfCoeffs (G2.1 c))
      (fun c => by
        rw [map_sub, sub_eq_zero]
        exact (G1.2 c).trans (G2.2 c).symm)
      (fun m b => by rw [e1, levelCoeff_zero hEV]; rfl)
    apply Subtype.ext
    funext c
    exact sub_eq_zero.1 (congrFun e2 c)
  have hemb := hΦc.isClosedEmbedding hΦi
  have hgc : ContinuousOn G H := by
    rw [hemb.toIsEmbedding.isInducing.continuousOn_iff]
    refine (continuousOn_pi.2 (fun I => hc I) :
      ContinuousOn (fun σ (I : Fin h →₀ ℕ) => coeff I (ν' σ)) H).congr fun σ hσ => ?_
    funext I
    show coeff I (∑ c, push p ![x c] (seriesOfCoeffs ((G σ).1 c))) = coeff I (ν' σ)
    rw [← hG σ hσ]
  refine ⟨fun c σ => seriesOfCoeffs ((G σ).1 c), fun c I => ?_, fun c σ _ => (G σ).2 c, fun σ hσ => hG σ hσ⟩
  exact ((continuous_apply I).comp ((continuous_apply c).comp continuous_subtype_val)).comp_continuousOn hgc

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
