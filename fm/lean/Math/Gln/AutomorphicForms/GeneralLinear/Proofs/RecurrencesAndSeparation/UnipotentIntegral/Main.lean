import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.UnipotentIntegral.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis

section
variable {K : Type} [NormedField K] {n : ℕ} [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem G_int (μ : Measure K) [μ.IsAddHaarMeasure] {Θ : (Tri n → K) → ℂ} (hΘ : IsLocallyConstant Θ) (hc : HasCompactSupport Θ)
    {L : GL (Fin n) K → ℂ} (hm : Measurable (ex0 L)) {C : ℝ} (hC : ∀ g, ‖L g‖ ≤ C) (s : ℂ) (hs : ((n : ℝ) + 1) / 2 ≤ s.re) :
    Integrable (fun b : Tri n → K => ex0 L (of.symm (tri b)) * Θ b * fac s fun i => b (dgT i)) (Measure.pi fun _ => μ) := by
  obtain ⟨R, R0, hR⟩ := bd_of hc
  obtain ⟨M, M0, hM⟩ := fac_bd (K := K) (n := n) s hs (le_max_right R 1)
  have hi : Integrable Θ (Measure.pi fun _ : Tri n => μ) := hΘ.continuous.integrable_of_hasCompactSupport hc
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  refine Integrable.mono' (hi.norm.const_mul (C * M)) ?_ (ae_of_all _ fun b => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine ((hm.comp tri_meas).mul hΘ.continuous.measurable).mul ((fac_meas s).comp ?_)
    exact measurable_pi_iff.2 fun i => measurable_pi_apply _
  · by_cases h : Θ b = 0
    · simp [h]
    · have h1 : ‖fun i => b (dgT i)‖ ≤ max R 1 :=
        (pi_norm_le_iff_of_nonneg (R0.le.trans (le_max_left _ _))).2 fun i => (norm_le_pi_norm b _).trans ((hR b h).trans (le_max_left _ _))
      rw [norm_mul, norm_mul]
      calc ‖ex0 L (of.symm (tri b))‖ * ‖Θ b‖ * ‖fac s fun i => b (dgT i)‖ ≤ C * ‖Θ b‖ * M := by
            gcongr
            · exact norm_extendByZero_le₃ hC _
            · exact hM _ h1
        _ = C * M * ‖Θ b‖ := by ring

theorem core (μ : Measure K) [μ.IsAddHaarMeasure] (χ : K → ℂ) {Θ : (Tri n → K) → ℂ} (hΘ : IsLocallyConstant Θ) (hc : HasCompactSupport Θ)
    {L : GL (Fin n) K → ℂ} (hm : Measurable (ex0 L)) {C : ℝ} (hC : ∀ g, ‖L g‖ ≤ C) (hW : ∀ y g, Uni y → L (y * g) = χ (sup 0 y) * L g)
    (s : ℂ) (hs : ((n : ℝ) + 1) / 2 ≤ s.re) :
    ∫ b : Tri n → K, ex0 L (of.symm (tri b)) * Θ b * fac s (fun i => b (dgT i)) ∂(Measure.pi fun _ => μ) =
    ∫ d : Fin n → K, (if h : ∀ i, d i ≠ 0 then L (dg fun i => Units.mk0 (d i) (h i)) else 0) *
      th (fun p : (Fin n → K) × (Off n → K) => ∫ o, Θ (glue (p.1, o)) * χ (∑ j, o j * p.2 j) ∂Measure.pi fun _ => μ) d * fac s d ∂Measure.pi fun _ => μ := by
  have hG := G_int μ hΘ hc hm hC s hs
  set G : (Tri n → K) → ℂ := fun b => ex0 L (of.symm (tri b)) * Θ b * fac s fun i => b (dgT i) with hGd
  have e0 : (fun p => G (glue p)) ∘ (splitE (K := K) (n := n)) = G := funext fun b => by
    simp only [Function.comp, splitE_ap, glue_split]
  have hG' : Integrable (fun p => G (glue p)) ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Off n => μ)) := by
    rw [← (split_mp μ).integrable_comp_emb splitE.measurableEmbedding, e0]; exact hG
  have e1 : ∫ b, G b ∂(Measure.pi fun _ => μ) = ∫ p, G (glue p) ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Off n => μ)) := by
    rw [← (split_mp μ).integral_comp' fun p => G (glue p)]
    exact integral_congr_ae (ae_of_all _ fun b => (congrFun e0 b).symm)
  rw [e1, integral_prod _ hG']
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have hf : ∀ o : Off n → K, (fun i => glue (d, o) (dgT i)) = d := fun o => funext fun i => glue_diagonalIndex (d, o) i
  by_cases h : ∀ i, d i ≠ 0
  · have e2 : ∀ o : Off n → K, G (glue (d, o)) = (L (dg fun i => Units.mk0 (d i) (h i)) * fac s d) * (Θ (glue (d, o)) * χ (∑ j, o j * xi d j)) := by
      intro o
      simp only [hGd, hf]
      rw [extendByZero_triangular_glue hW (d, o) h]
      ring
    simp only [e2]
    rw [integral_const_mul, dif_pos h]
    unfold th
    rw [if_pos fun i _ => h i]
    ring
  · have e2 : ∀ o : Off n → K, G (glue (d, o)) = 0 := by
      intro o
      simp only [hGd]
      rw [extendByZero_triangular_eq_zero L _ (by simpa only [glue_diagonalIndex] using h)]
      ring
    simp only [e2]
    rw [dif_neg h]; simp
end

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → GodementJacquet.ZetaIntegrandIntegrable → PartialFourierSchwartzBruhat → ZetaIntegralUnipotentReduction := by
  intro bas _ _ lcF lcF2 _ _ zi pft k _ _ v μ _ n t Θ ht hΘ hc
  have := (lcF k v).1
  obtain ⟨p1, p2⟩ := pft k v μ (Fin n) (Off n) (fun p => Θ (glue p)) (hΘ.comp_continuous gH.continuous) (hc.comp_homeomorph gH)
  refine ⟨_, locallyConstant_compactSupport_norm_lowerBound p1 p2, fun Λ hW hL s hs => ?_⟩
  obtain ⟨hW, C, hC⟩ := hW
  exact core μ (fun x => psi (ev v x)) hΘ hc ((zi _ μ _ _ (lcF2 k v μ inferInstance) n 0).1 Λ (GeneralLinearForms.Proofs₂.BigCellSupportInduction.continuous_of_Lj_id (bas k) ht hL)) hC hW s hs

end GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
