import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.WhittakerIntegralProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → MirabolicCoefficientProperties → FourierCoefficientSlowlyIncreasing → EisensteinSums.St_sh → BigCellFactorsUnique → BigCellSectionContinuous → BigCellSectionWellDefined → BigCellSectionInvariance → BigCellSectionLevel → BigCellSectionSatake → EisensteinSumMajorant → EisensteinSumAutomorphic → St_big →
  EisensteinSums.BigCellUnfolding₃ → BigCellSectionWhittaker → WhittakerIntegrandFactorisation → St_split → St_cc → St_wf → EisensteinWhittakerDataExists → RightLineFamilyIsEisensteinSum := by
  intro _ hb _ hc _ hps _ havg hm _ hht _ hcoM hsh hU hsC _ hsI hsL hsS heM heA norms_le_uniformBound hunf hsW hfac hsplit hcc hwf he3 k _ _ _ _ i l c S a b Φ Φ' ω ω' hS hUn hA hA' hω hω'
  obtain ⟨M, b₀, E1, E2⟩ := he3 k i l c S a b Φ Φ' hS hUn hA hA'
  obtain ⟨r1, hr1⟩ := hA.mg
  obtain ⟨r2, hr2⟩ := hA'.mg
  have g1 : HasModerateGrowthOfOrder (max r1 r2) Φ := moderateGrowth_mono₂ hht (le_max_left _ _) hr1
  have g2 : HasModerateGrowthOfOrder (max r1 r2) Φ' := moderateGrowth_mono₂ hht (le_max_right _ _) hr2
  have gW := (hcoM k i _ c Φ 0 g1).1
  have gW' := (hcoM k l _ c Φ' 0 g2).1
  obtain ⟨ε₀, hW⟩ := hwf k i l c S M b₀ _ _ E2 hA.one hA'.one
  obtain ⟨Rc, hRc⟩ := hcc k i l c S M b₀ _ _ _ E2 gW gW' hA.one hA'.one
  obtain ⟨Re, hRe⟩ := heM k i l S M b₀ Φ Φ' _ E1.toSecD g1 g2 hA.inv hA'.inv
  refine ⟨M, b₀, ε₀, max Rc Re, E1, E2, hW, fun R hR => ?_⟩
  obtain ⟨U, r', hU1, hU2⟩ := hRe R (le_trans (le_max_right _ _) hR)
  have hI := fun z => hsI k i l S M b₀ Φ Φ' z E1.toSecD
  have hPQ : ∀ z, ∀ γ ∈ RationalParabolicSubgroup k i l, ∀ g, sec S M b₀ Φ Φ' z (rat γ * g) = sec S M b₀ Φ Φ' z g := fun z => (hI z).2.1 hA.inv hA'.inv
  have hcont : ∀ z, Continuous (sec S M b₀ Φ Φ' z) := fun z => (hsC k i l S M b₀ Φ Φ' E1.toSecD).comp (continuous_const.prodMk continuous_id)
  have hV : ∀ (z : ℂ) (ξ : Blk (i + l) l → k) h, z.re = R → ‖sec S M b₀ Φ Φ' z (rat (wb i l * uni ξ) * h)‖ ≤ U (cls (wb i l * uni ξ)) * hh h ^ r' := by
    intro z ξ h hz
    rw [← sec_out _ (hPQ z)]
    exact hU2 _ _ z hz
  have hVs : Summable fun ξ : Blk (i + l) l → k => U (cls (wb i l * uni ξ)) := hU1.comp_injective (cls_inj hU)
  have hEA := fun (z : ℂ) (hz : z.re = R) => heA k i l (sec S M b₀ Φ Φ' z) U r' (hcont z) (hPQ z) hU1 (fun γ g => hU2 γ g z hz)
  refine ⟨∑' γ, U γ, r', _, hVs, hV, ?_⟩
  refine
    { cont := fun z hz => (hEA z hz).1
      le := fun z hz => (hEA z hz).2.1
      inv := fun z hz => (hEA z hz).2.2.1
      lev := fun z hz => (hEA z hz).2.2.2.2.1 _ (hsL k i l S M b₀ Φ Φ' z E1.toSecD)
      sat := fun z hz u hu => (hEA z hz).2.2.2.1 u _ (hsS k i l S M b₀ Φ Φ' z u _ _ E1.toSecD hu (hA.sat u hu).1 (hA'.sat u hu).1)
      cen := fun z hz t g => (hEA z hz).2.2.2.2.2 t _ ((hI z).2.2 t _ _ (hω t) (hω' t)) g
      cge := fun z hz => ?_
      wh := fun z hz t _ => ?_ }
  · have h1 := (hRc z (by rw [hz]; exact_mod_cast le_trans (le_max_left _ _) hR)).2
    have h2 := norm_sub_norm_le (1 : ℂ) (cF c S M b₀ (co c 0 Φ) (co c 0 Φ') z)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  · have u1 := hunf k i l c (sec S M b₀ Φ Φ' z) _ r' (jE t) (hcont z) (hI z).1 (hPQ z) hVs (fun ξ h => hV z ξ h hz)
    rw [hsW k i l c S M b₀ Φ Φ' z E1.toSecD] at u1
    rw [co_congr hm hc c S _ _ (fun g hg => norms_le_uniformBound k i l S M b₀ Φ Φ' z E1.toSecD hS hA.inv hA'.inv g hg) t, u1.2]
    exact integral_bigCell_eq_mul hb havg hfac hsplit c S M b₀ _ _ z E2 hA.one hA'.one (mult hsh c S a Φ hUn hA) (mult hsh c S b Φ' hUn hA') t (integrable_whittakerIntegrand hps c S M b₀ _ _ z _ u1.1)

end GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine
