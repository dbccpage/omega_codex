import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InvariantSums.LevelAndIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantSumMap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.Proofs₂.PoincareSumExpansion

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → ConverseTheoremPreliminaries.UnfoldingNonnegative → ConverseTheoremPreliminaries.WhittakerSumNonvanishing → ModerateGrowthHeightBound → ExistsMapOfFamily := by
  intro hb hw hun hz hmg k _ _ _ T m a 𝒲 hFw
  obtain ⟨⟨ha, a1⟩, ⟨M, hMd, hA⟩, hmem⟩ := hFw
  have : Countable (RationalUnipotentCosets k m) := (hun k m).1
  have hK : ∀ W ∈ 𝒲, ∀ δ, Cong T M (rat δ : G k (m + 1)) → ∀ x, uw a W (rat δ * x) = uw a W x := by
    intro W hW δ hδ x
    have := hA _ ((hmem W hW).2.2.1 x) δ hδ
    simp only [uw, ← mul_assoc]
    exact this
  refine ⟨InvariantExtendedSum hw T M a, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro W hW
    obtain ⟨hFW, hWc, -, ⟨MW, hMW, hLW⟩, hbd, hgro⟩ := hmem W hW
    have hΦ : ∀ g γ, Cong T M (rat γ * g) → InvariantExtendedSum hw T M a W g = uw a W (rat γ * g) :=
      fun g γ h => th_eq hw T M _ (hK W hW) g γ h
    exact ⟨hmg k (m + 1) _ (M * MW) (phi_cont hw hΦ (continuous_uw hWc hbd)) (phi_inv hw hΦ)
        (lev_th hw (hK W hW) hMd.2.1 hMW.2.1 hLW) (exists_polynomial_growth_extension hw hΦ hb hgro),
      phi_inv hw hΦ, nz_th hb hw hz (hK W hW) hFW ha a1 (summable_uw_term hbd)⟩
  · intro W y hy hW
    refine ⟨(hmem W hW).2.2.1 y, funext fun g => ?_⟩
    have hc : Cong T M (rat (cg hw T M g) * (g * y)) :=
      congruent_of_localComponent_eq (fun v hv => by simp only [map_mul, hy v hv, mul_one]) (cg_spec hw T M g)
    show uw a (fun g => W (g * y)) (rat (cg hw T M g) * g) = InvariantExtendedSum hw T M a W (g * y)
    unfold InvariantExtendedSum
    rw [uw_right_translate, th_eq hw T M _ (hK W hW) (g * y) _ hc, ← mul_assoc]
  · intro ι s c W hW
    funext g
    simp only [InvariantExtendedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact uw_sum_smul s c a W _ fun r hr => summable_uw_term (hmem _ (hW r hr)).2.2.2.2.1 _
  · intro X _ ν y β C hC hβ hm hy W hW
    exact int_th hw (hK W hW) (hmem W hW).2.1 (hmem W hW).2.2.2.2.1 X ν y β C hC hβ hm hy

end GeneralLinearForms.Proofs₂.InvariantSumMap
