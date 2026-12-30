import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.Data
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ArchimedeanFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonZetaStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence GeneralLinearForms.Proofs₂.GodementJacquetComparison
open GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂
open GeneralLinearForms.ArchimedeanModels (tE RDe bT ArchimedeanZetaIntegral₃ ZIi)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → RankinSelbergIntegrals.St_log → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_T → LocalZetaFunction.DeeplyRamifiedTwistTransform → LocalZetaFunction.ClassFormIsLevelVector → LocalZetaFunction.SatakeParametersUnique → LocalZetaFunction.St_unit → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.SchwartzBruhatProductContinuous → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.St_pi → LocalZetaFunction.TransformOfTestFunctionIsTest → LocalZetaFunction.ZetaFactorEntireNonzero → ClassAdmissibility.ClassInnerProductProperties →
  ArchimedeanModels.InvariantSpaceUnitaryCentralCharacter → ArchimedeanModels.GlobalGodementJacquetContinuation → ArchimedeanModels.AdelicFourierTransformOfProduct → ArchimedeanModels.GlobalZetaIntegralFactorisation → ArchimedeanModels.DualZetaIntegralFactorisation → ArchimedeanModels.St_bTs → ArchimedeanModels.ArchimedeanZetaFactorIntegral → ArchimedeanModels.DualArchimedeanZetaFactorIntegral → ArchimedeanModels.CompactSupportPoissonEquation := by
  intro hbas hdif _ _ hlog hlcF hT hdpT hvecC hsatU hunit hsbM hsbC hintg _ _ hfvT ha0D _ hcenU hgzB hftC hgjR0 hgjL0 hbTs hpoA hpoB
    k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 M₀ T a hSD hEx _ hMd hCS hSat
  choose μ' hμ' using fun u : Pl k => (hlcF k u).2.1
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨ω, -, hω⟩ := hcenU k f M 𝒰 hCS
  obtain ⟨c₀, hc₀, hA⟩ := hpoA k 𝕜 μ ι A f M 𝒰 T hSD.1 hMd hCS
  obtain ⟨c₂, hc₂, hB⟩ := hpoB k 𝕜 μ ι A f M 𝒰 T hSD hMd hCS
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 ((eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun l => ‖pv l D.val‖).and (eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun _ => 1))
  refine ⟨max j₁ 1, fun j hj χ hχ => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨ha, hb⟩ := hj₁ j (le_trans (le_max_left _ _) hj)
  obtain ⟨N, a', χ', hDp, hch, hN⟩ := hT k M₀ j T χ hEx (by omega) hχ
  have hTl : ∀ l ∈ T, ‖pv l M.val‖ ≤ 1 := fun l _ => hMd.2.1 l
  have hND : ∀ l ∈ T, ‖pv l (N * D).val‖ < ‖pv l M.val‖ := fun l hl => by
    rw [Units.val_mul, map_mul, norm_mul, hN l hl, norm_pow]; exact ha l hl
  have hN1 : ∀ l ∈ T, ‖pv l N.val‖ < ‖pv l M.val‖ := fun l hl => by
    have := hb l hl
    rw [mul_one] at this
    rw [hN l hl, norm_pow]; exact this
  have hdp := fun l (hl : l ∈ T) => by
    haveI := hμ' l
    exact hdpT k l f.n (μ' l) T N a' D M χ' hl hDp hD ((hND l hl).trans_le (hTl l hl)) ((hN1 l hl).trans_le (hTl l hl)) (hND l hl).le
  have tw : UnitaryTwistSeveralPlaces ∅ T M N μ' f.n χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) :=
    ⟨hDp.ch, ⟨Finset.disjoint_empty_left T, exNe M₀ T hEx⟩, fun u hu => absurd hu (Finset.notMem_empty u), tr0 (hbas k) T N a' χ' hDp, fun u hu => hch u fun hh => hu (Finset.mem_union_right _ hh), fun l hl => ⟨(hN1 l hl).le, hTl l hl⟩, fun l hl => (hdp l hl).1, fun l hl => (hdp l hl).2⟩
  obtain ⟨c₁, d, hc₁, hdinf, hdP, -, hΦ⟩ := hftC k f.n D T μ' hD hμ'
  obtain ⟨κ, hκ, hR⟩ := hgjR0 k f.n μ' T M N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) f.pos tw
  obtain ⟨cL, b₁, hL⟩ := hgjL0 k f.n μ' T M N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) ω d f.pos hμ' tw hdinf hdP
  have he1 : ∀ u ∉ T, ‖(DeepCharacters.dc χ u : ℂ)‖ = 1 := fun u hu => chn tw.ch (hch u hu)
  have h2 : ∀ s : ℂ, (f.n : ℝ) * f.n + 2 < s.re → 2 < s.re := fun s hs => by nlinarith
  have hvec : ∀ φ ∈ 𝒰, φ ≠ 0 → ∃ g : Sys k, MatrixZetaIntegrals.Vec T M g (φ : G k f.n → ℂ) ∧ ∀ u ∉ T, g u = a u := fun φ hφ h0 => by
    obtain ⟨h1, hLev, -⟩ := hCS.2 φ hφ
    obtain ⟨g, hg⟩ := hvecC k f φ T M (h1.resolve_left h0) hMd hLev fun u hu => ⟨a u, hSat φ hφ u hu⟩
    exact ⟨g, hg, fun u hu => hsatU k u f.n φ _ _ hg.ne (hg.loc u hu).1 (hSat φ hφ u hu)⟩
  have hcore := fun (g : Sys k) (φ : G k f.n → ℂ) => core hintg hsbM hsbC hfvT hgzB μ' hμ' T M N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) f.pos tw c₁ d hdinf hdP hΦ κ hR ω cL b₁ hL g φ
  have hcL : ∀ φ ∈ 𝒰, φ ≠ 0 → cL ≠ 0 := by
    intro φ hφ h0 hc
    obtain ⟨g, vec, -⟩ := hvec φ hφ h0
    obtain ⟨ε, b, hB, hAd, w₀, hw₀⟩ := ha0D k f.n T M g φ f.pos vec
    have bsupp : HasCompactSupport b := by
      refine HasCompactSupport.intro (isCompact_closedBall (GeneralLinearForms.MatrixZetaIntegrals.vec 1) ε) (fun x hx => ?_)
      by_contra h
      exact hx (mem_closedBall_iff_norm.mpr ((hB.2.2 x).2 h))
    obtain ⟨Z, bZ, hZ⟩ := hcore g φ vec (hω φ hφ).2.2 (fun x => (b x : ℂ)) (Complex.ofRealCLM.contDiff.comp hB.1) (bsupp.comp_left Complex.ofReal_zero)
    have h4 := entire_eq_zero_of_eq_zero_on_halfPlane (fun s => Z (1 - s + (f.n - 1) / 2)) (bZ.1.comp ((differentiable_id.const_sub 1).add_const _)) _ fun s hs => by
      obtain ⟨L', -, hLp'⟩ := (exists_hasProd_inv_eulerFactor_ne_zero hlog hunit f.pos vec _ he1 s (h2 s hs)).2
      rw [(hZ s hs).2 L' hLp', hc]; ring
    have hZ0 : ∀ s, Z s = 0 := fun s => by
      have := congrFun h4 (1 - s + (f.n - 1) / 2)
      simp only [Pi.zero_apply] at this
      rw [← this]; congr 1; ring
    have h5 := entire_eq_zero_of_eq_zero_on_halfPlane _ hAd ((f.n : ℝ) * f.n + 2 + ((f.n : ℝ) - 1) / 2) fun w hw => by
      have hs : (f.n : ℝ) * f.n + 2 < (w - ((f.n : ℂ) - 1) / 2).re := by simp; linarith
      obtain ⟨L, hL0, hLp⟩ := (exists_hasProd_inv_eulerFactor_ne_zero hlog hunit f.pos vec _ he1 _ (h2 _ hs)).1
      have h6 := (hZ _ hs).1 L hLp
      rw [hZ0, sub_add_cancel] at h6
      have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
      exact (mul_eq_zero.1 h6.symm).resolve_left (mul_ne_zero hκ' hL0)
    exact hw₀ (congrFun h5 w₀)
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hc₀' : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
  have hc₁' : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
  refine ⟨if cL = 0 then 1 else c₁ * cL * c₂ / (κ * c₀), b₁, (f.n : ℝ) * f.n + 2, ?_, fun Ψ hΨ φ hφ => ?_⟩
  · split_ifs with h
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero hc₁' h) hc₂) (mul_ne_zero hκ' hc₀')
  by_cases h0 : φ = 0
  · subst h0
    refine ⟨fun _ => 0, ⟨differentiable_const _, fun _ _ => ⟨0, fun _ _ _ => by simp⟩⟩, fun s _ L L' _ _ => ?_⟩
    have e : ∀ (Θ : ι → GodementJacquet.Mx f.n 𝕜 → ℂ) (m : (ι → GL (Fin f.n) 𝕜) → ℂ), (∀ x, m x = 0) → ArchimedeanZetaIntegral₃ μ Θ m s = 0 := fun Θ m hm => by
      unfold ArchimedeanZetaIntegral₃ ZIi
      simp [hm]
    rw [e _ _ fun x => by simp [GodementJacquet.ip], e _ _ fun x => by simp [GodementJacquet.ip]]
    simp
  have hcL0 := hcL φ hφ h0
  obtain ⟨g, vec, hga⟩ := hvec φ hφ h0
  obtain ⟨hs1, hs2⟩ := hbTs k 𝕜 ι A f.n Ψ hΨ
  obtain ⟨Z, bZ, hZ⟩ := hcore g φ vec (hω φ hφ).2.2 _ hs1 hs2
  refine ⟨_, boundedOnStrips_comp_add_div_const Z bZ (((f.n : ℂ) - 1) / 2) (κ * c₀), fun s hs L L' hLp hLp' => ?_⟩
  have hLg : HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial (g u) (DeepCharacters.dc χ u.1 * qs u.1 s))⁻¹) L := by
    unfold LR at hLp
    convert hLp using 2 with u
    rw [hga u.1 u.2]
  have hLg' : HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((DeepCharacters.dc χ u.1)⁻¹ * qs u.1 s))⁻¹) L' := by
    unfold LR iv at hLp'
    convert hLp' using 2 with u
    rw [hga u.1 u.2]
  refine ⟨?_, ?_⟩
  · show Z (s + (f.n - 1) / 2) / (κ * c₀) = _
    rw [(hZ s hs).1 L hLg, hA (fun i => Ψ i) (fun i => (Ψ i).continuous) φ hφ s _ rfl]
    field_simp
  · show Z (1 - s + (f.n - 1) / 2) / (κ * c₀) = _
    rw [(hZ s hs).2 L' hLg', hB μ' Ψ φ hφ s _ rfl, if_neg hcL0]
    field_simp

end GeneralLinearForms.Proofs₂.PoissonZetaStripBound
