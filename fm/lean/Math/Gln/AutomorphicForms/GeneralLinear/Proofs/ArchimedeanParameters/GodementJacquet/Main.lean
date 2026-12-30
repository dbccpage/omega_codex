import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterGodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

theorem norm_dirichletCharacter_and_inv_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ZMod N) : ‖χ x‖ ≤ 1 ∧ ‖(χ x)⁻¹‖ ≤ 1 := by
  refine ⟨DirichletCharacter.norm_le_one χ x, ?_⟩
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    rw [norm_inv, χ.unit_norm_eq_one u, inv_one]
  · rw [χ.map_nonunit h]; simp

theorem exists_Fm_eq (hfm : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion) {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hSD : IsSelfDualMeasure μ) (n : ℕ) (β : 𝓢(Mx n 𝕜, ℂ)) :
    ∃ Ψ : 𝓢(Mx n 𝕜, ℂ), MatrixFourierTransform₂ μ Ψ = β := by
  obtain ⟨Ψ1, -, h1⟩ := hfm 𝕜 μ hSD n β
  obtain ⟨Ψ2, g2, -⟩ := hfm 𝕜 μ hSD n Ψ1
  obtain ⟨Ψ3, -, h3⟩ := hfm 𝕜 μ hSD n Ψ2
  refine ⟨Ψ3, funext fun x => ?_⟩
  rw [h3, g2, h1, neg_neg]

theorem main : ArchimedeanModels.PoissonTwistedGodementJacquetEquation → St_cs → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → MatrixCoefficientProperties → InfinitePlacesFunctionalEquation → CompactSupportZetaEntireNonzero → TwistedEulerProductEntireProperties → GodementJacquetRamifiedTwist := by
  intro hpois hcs hfm heb hGAc hGAl hGAe hGAu k _ _ _ _ 𝕜 _ _ _ ι _ A μ hSD M₀ T f a L hEx hPar hIsL
  obtain ⟨M, 𝒰, hMd, hCS, hne, hSat⟩ := hcs k f T a hPar
  obtain ⟨j₀, hj⟩ := hpois k 𝕜 μ ι A f M 𝒰 M₀ T a hSD hEx hPar hMd hCS hSat
  refine ⟨j₀, fun j hjj χ hχ => ?_⟩
  obtain ⟨c, b, σ, hc, hP⟩ := hj j hjj χ hχ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hinv, hone, hpos, hvv⟩ := hGAc k 𝕜 ι A μ hSD f M 𝒰 L hCS hIsL
  obtain ⟨hmc, hmb, hmG⟩ := hvv v hv v hv
  set m : (ι → GL (Fin f.n) 𝕜) → ℂ := fun x => ip (fun g => v (g * pj A x)) v with hm
  have hm1 : m 1 ≠ 0 := by
    simp only [hm, hone, mul_one]; exact hpos v hv hv0
  have hmic : Continuous fun x : ι → GL (Fin f.n) 𝕜 => m x⁻¹ := hmc.comp continuous_inv
  choose I hBS hI using fun Ψ => hP Ψ v hv v hv
  let l : ℂ → ℂ := fun s => ∏' u : {u // u ∉ T}, (eulerFactorPolynomial (a u.1) (DeepCharacters.dc χ u.1 * qs u.1 s))⁻¹
  let l' : ℂ → ℂ := fun s => ∏' u : {u // u ∉ T}, (eulerFactorPolynomial (GammaMultiplicativity.iv a u.1) ((DeepCharacters.dc χ u.1)⁻¹ * qs u.1 s))⁻¹
  have hI' : ∀ Ψ s, σ < s.re → GammaMultiplicativity.LR T a (DeepCharacters.dc χ) s (l s) ∧ GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u)⁻¹) s (l' s) ∧
      I Ψ s = l s * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) m s ∧ I Ψ (1 - s) = c * exp (b * s) * l' s * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => m x⁻¹) s := by
    intro Ψ s hs
    obtain ⟨L1, L2, h1, h2, -, -, h3, h4⟩ := hI Ψ s hs
    have e1 : l s = L1 := HasProd.tprod_eq h1
    have e2 : l' s = L2 := HasProd.tprod_eq h2
    simp only [hinv] at h4
    rw [e1, e2]
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hE1, hE2⟩ := hGAe 𝕜 μ ι f.n m hSD.1 hmc
  obtain ⟨hF1, hF2⟩ := hGAe 𝕜 μ ι f.n (fun x => m x⁻¹) hSD.1 hmic
  obtain ⟨H, hHd, hHI, hHl⟩ := glue (α := {Ψ : ι → 𝓢(Mx f.n 𝕜, ℂ) // ∀ i, Cpt (Ψ i)}) (fun Ψ => I Ψ.1) (fun Ψ => ArchimedeanZetaIntegral₃ μ (fun i => Ψ.1 i) m) l σ
    (fun Ψ => (hBS Ψ.1).1) (fun Ψ => hE1 _ Ψ.2) (fun Ψ s hs => (hI' Ψ.1 s hs).2.2.1)
    (fun s₀ => by obtain ⟨Ψ, h1, -, h3⟩ := hE2 hm1 s₀; exact ⟨⟨Ψ, h1⟩, h3⟩)
  have h1s : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have hd1 : Differentiable ℂ fun s : ℂ => c * exp (b * s) := by fun_prop
  have hd2 : Differentiable ℂ fun s : ℂ => c * exp b * exp (-b * s) := by fun_prop
  have hce : ∀ s : ℂ, c * exp (b * s) ≠ 0 := fun s => mul_ne_zero hc (exp_ne_zero _)
  obtain ⟨H', hH'd, -, hH'l⟩ := glue (α := {Ψ : ι → 𝓢(Mx f.n 𝕜, ℂ) // ∀ i, Cpt (MatrixFourierTransform₂ μ (Ψ i))}) (fun Ψ s => I Ψ.1 (1 - s) / (c * exp (b * s)))
    (fun Ψ => ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ.1 i)) (fun x => m x⁻¹)) l' σ
    (fun Ψ => ((hBS Ψ.1).1.comp h1s).div hd1 hce)
    (fun Ψ => hF1 _ Ψ.2) (fun Ψ s hs => by
      rw [(hI' Ψ.1 s hs).2.2.2, mul_assoc (c * exp (b * s)), mul_div_cancel_left₀ _ (hce s)])
    (fun s₀ => by
      obtain ⟨β, h1, -, h3⟩ := hF2 (by simpa using hm1) s₀
      choose Ψ hΨ using fun i => exists_Fm_eq hfm μ hSD f.n (β i)
      refine ⟨⟨Ψ, fun i => by rw [hΨ i]; exact h1 i⟩, ?_⟩
      simp only [hΨ]; exact h3)
  obtain ⟨σ₁, hl⟩ := hGAl 𝕜 μ ι f.n L m hSD hmc hmb hmG
  have hER : Differentiable ℂ fun s => ∏ i, GaussianGammaProductRight 𝕜 (L i) s := Differentiable.fun_finsetProd fun i _ => (heb 𝕜 (L i)).2.1
  have hEL : Differentiable ℂ fun s => ∏ i, GaussianGammaProductLeft 𝕜 (L i) s := Differentiable.fun_finsetProd fun i _ => (heb 𝕜 (L i)).1
  have key : (fun s => H s * ∏ i, GaussianGammaProductRight 𝕜 (L i) s) = fun s => c * exp b * exp (-b * s) * H' (1 - s) * ∏ i, GaussianGammaProductLeft 𝕜 (L i) s := by
    refine id_left (hHd.mul hER) ((hd2.mul (hH'd.comp h1s)).mul hEL) (min (-σ₁) (1 - σ)) fun s hs => ?_
    have hs1 : s.re < -σ₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : σ < (1 - s).re := by
      have := lt_of_lt_of_le hs (min_le_right _ _)
      simp only [sub_re, one_re]; linarith
    obtain ⟨Ψ, h1, -, h3⟩ := hE2 hm1 s
    have a1 := hHI ⟨Ψ, h1⟩ s
    have a2 := (hI' Ψ (1 - s) hs2).2.2.2
    have a3 := hl Ψ h1 s hs1
    have a4 := hH'l (1 - s) hs2
    rw [sub_sub_cancel] at a2
    have hexp : exp (b * (1 - s)) = exp b * exp (-b * s) := by rw [← exp_add]; ring_nf
    refine mul_right_cancel₀ h3 ?_
    beta_reduce at a1 ⊢
    rw [a4, mul_assoc c, ← hexp]
    linear_combination (-(∏ i, GaussianGammaProductRight 𝕜 (L i) s)) * a1 + (∏ i, GaussianGammaProductRight 𝕜 (L i) s) * a2 - (c * exp (b * (1 - s)) * l' (1 - s)) * a3
  obtain ⟨hu1, hu2⟩ := hGAu k f T a (DeepCharacters.dc χ) H H' σ hPar (fun u => norm_dirichletCharacter_and_inv_le_one χ _) hHd hH'd (fun s hs => by
    rw [hHl s hs, hH'l s hs]
    exact ⟨(hI' (fun _ => 0) s hs).1, (hI' (fun _ => 0) s hs).2.1⟩)
  exact ⟨H, H', c * exp b, -b, hHd, hH'd, mul_ne_zero hc (exp_ne_zero _), hu1, hu2, fun s => congrFun key s⟩
end GeneralLinearForms.Proofs₂.ParameterGodementJacquet
