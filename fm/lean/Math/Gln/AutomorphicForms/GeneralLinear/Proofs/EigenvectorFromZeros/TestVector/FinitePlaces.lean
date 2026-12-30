import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.CoefficientFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm bound act_cont moderateGrowth_act avg_sum co_cont)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → WhittakerRays.St_cut → TranslateSumsKeepGrowth → PrescribedWeightFiniteData := by
  intro K hC hL hcut _ k _ _ _ _ m c S a M Θ₁ Θβ ai ε Ms hc hS hMs V
  have hM₀ : IsModulus₂ S (M * Ms) := by
    refine ⟨by rw [Units.val_mul, map_mul, V.md.1, hMs.1, mul_one], fun v => ?_, fun v hv => ?_⟩
    · rw [Units.val_mul, map_mul, norm_mul]
      exact mul_le_one₀ (V.md.2.1 v) (norm_nonneg _) (hMs.2.1 v)
    · rw [Units.val_mul, map_mul, norm_mul, V.md.2.2 v hv, hMs.2.2 v hv, mul_one]
  obtain ⟨μ, M', U, hM', hμ, hU, hU4, hΛ⟩ := hcut k (m + 1) c S (M * Ms) 0 m hc (Nat.zero_le _) (Nat.lt_succ_self m) hS hM₀
  obtain ⟨r, hmg, hsm⟩ := V.mg
  have hon : ∀ y ∈ μ.support, IsTrivialOffPlaces S y := fun y hy => (hμ y hy).1
  have hl : Lev S (M * Ms) Θ₁ := fun y g hy => V.lev y g (near_mono hy (Set.subset_univ _) fun u => by
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hMs.2.1 u))
  refine ⟨M * Ms, M', act μ Θ₁, U, hM₀, fun u => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (V.md.2.1 u)
  exact
    { md := hM'
      mg := ⟨r, moderateGrowth_act K.ht μ hmg, smoothWeighted_act K.cmp K.ht hon hsm⟩
      inv := fun γ g hγ => by
        rw [act_eq, act_eq]
        exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, V.inv γ _ hγ]
      cen := fun z => by
        obtain ⟨w, hw⟩ := V.cen z
        refine ⟨w, fun g => ?_⟩
        rw [act_eq, act_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, hw]; ring
      lev := o_lev K.cmp hon hmg.1 V.md hM' V.lev (hΛ Θ₁ hl).1
      sat := fun u hu => ⟨o_sat K.cmp K.cos hon hu (V.sat u hu).1, (V.sat u hu).2⟩
      mgβ := V.mgβ
      z00 := z00 K hC hL hmg.1 V.inv hl fun Λ h g x hg hq hx => ((hΛ Λ h).2 g x hg hq hx).1
      w := coefficient_act_eq_mul_local_factors K hC hL hmg.1 V.inv hl hU V.w fun Λ h g x hg hq hx => ((hΛ Λ h).2 g x hg hq hx).2
      ne := V.ne
      aic := V.aic
      archWeightSupport := V.archWeightSupport
      us := hU
      u1 := by
        obtain ⟨b, η', hη', hb, hbn, e⟩ := hU4 1 (near_one _ _) ((K.mat _ _).qs m).1
        exact ⟨b, ((K.mat _ _).z0 b).1.2 hb, hbn, η', hη', e⟩ }

end GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
