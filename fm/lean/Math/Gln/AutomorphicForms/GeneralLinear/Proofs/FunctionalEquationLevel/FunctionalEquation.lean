import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.FiniteOrder
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConjugateZeros.EulerFactorConjugate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.FunctionalEquationLevel

theorem tensor_singleton_one₂ (a : Multiset ℂ) : ten a {1} = a := by
  simp only [ten, Multiset.map_singleton, mul_one]
  exact (Multiset.bind_singleton a id).trans (Multiset.map_id a)

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → ConverseTheoremPreliminaries.FiniteOrderInStripsRules → ArchimedeanConverse.FiniteOrderInStripsOfMulExpType → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanParameters.MatrixCoefficientProperties → ArchimedeanParameters.CompactSupportZetaEntireNonzero → ArchimedeanParameters.InfinitePlacesFunctionalEquation → EisensteinSums.CompactSupportZetaIntegral → EisensteinSums.RealPlaceTestFunctionsExist → FunctionalEquationLevel.ExistsClosedSpaceOfFormsOfLevel → FunctionalEquationLevel.PoissonSummationAnyLevel → FunctionalEquationLevel.StandardFunctionalEquationAnyLevel := by
  intro q1 ok fo foq eb cliffordGenerator_anticommute gae gal xt tf csV poV k _ _ _ _ μ A hsd
  obtain ⟨B, hB⟩ := poV k μ A hsd
  refine ⟨B, ?_⟩
  intro f S a L μ' c P Q H u m hpar hL hμ' hS hH hPF
  obtain ⟨M, 𝒰, φ, hφ, hMd, hCS, hSat, hφ0, hSm⟩ := csV k f S a hpar
  obtain ⟨c₁, b, σ, hb, hpo⟩ := hB f S M 𝒰 a μ' c P Q φ hφ hMd hCS hSat hφ0 hμ'
    (fun u hu => ⟨(hSm u hu).1, (hSm u hu).2, (hS u hu).1, (hS u hu).2.1⟩)
  obtain ⟨hinv, h1, hip, hall⟩ := cliffordGenerator_anticommute k ℝ _ A μ hsd f M 𝒰 L hCS hL
  obtain ⟨hc, hbd, hgg⟩ := hall φ hφ φ hφ
  have hm1 : (fun x : (k →+* ℂ) → GL (Fin f.n) ℝ => ip (fun g => φ (g * pj A x)) φ) 1 ≠ 0 := by
    simpa [h1] using hip φ hφ hφ0
  obtain ⟨Ψ, hC, hF, s0, hs0⟩ := tf μ _ f.n L _ hsd hc hbd hgg hm1
  obtain ⟨J, hBS, hJ⟩ := hpo Ψ hC hF
  obtain ⟨σ₁, hl⟩ := gal ℝ μ _ f.n L _ hsd hc hbd hgg
  have hq : ∀ v : Pl k, 2 ≤ q v := (q1 k).1
  have hE := hPF.1.2.2
  have LA : ∀ s : ℂ, 2 < s.re → LR S a 1 s (H s / (s - 1 - u * I) ^ m) := by
    intro s hs
    have := hE s hs
    simpa [LR, SatakeSystemBackground.one, tensor_singleton_one₂] using this
  have LB : ∀ s : ℂ, 2 < s.re → LR S (iv a) 1 s (conj (H (conj s) / (conj s - 1 - u * I) ^ m)) := by
    intro s hs
    have hp := (hE (conj s) (by simpa using hs)).map (starRingEnd ℂ) Complex.continuous_conj
    unfold LR
    convert hp using 1
    funext v
    simp only [Function.comp, map_inv₀, Proofs₂.EulerFactorConjugation.eul_conj, Proofs₂.EulerFactorConjugation.conj_residueCard_cpow_conj, SatakeSystemBackground.one, tensor_singleton_one₂, Pi.one_apply, one_mul, iv]
    rw [((ok.api k).uni S a ⟨f, hpar⟩ v.1 v.2).1]
  have key : ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips H ∧ StandardFunctionalEquationIdentity H u m (pe S P) (pe S Q) (fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s) (fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s) c₁ b := ?_
  · exact ⟨key.1, c₁, b, hb, key.2⟩
  refine core fo foq H J (ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => φ (g * pj A x)) φ))
    (ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => φ (g * pj A x⁻¹)) φ)) (pe S P) (pe S Q)
    (fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s) (fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s) u b (max (max σ 2) (σ₁ + 1)) m c₁
    (le_trans (by norm_num) ((le_max_right σ 2).trans (le_max_left _ _))) hH hBS
    ((gae ℝ μ _ f.n _ hsd.1 hc).1 (fun i => Ψ i) hC) ⟨s0, hs0⟩ (xt ℝ μ _ f.n (fun i => Ψ i) _ hsd.1 hC hbd)
    (prod_diff S (fun u => pq (q u) (P u)) fun u => differentiable_polynomial_cpow _ (hq u) _)
    (boundedInStrips_prod S (fun u => pq (q u) (Q u)) fun u => bs_pq _ (hq u) _)
    (prod_diff _ (fun i => GaussianGammaProductLeft ℝ (L i)) fun i => (eb ℝ (L i)).1)
    (prod_diff _ (fun i => GaussianGammaProductRight ℝ (L i)) fun i => (eb ℝ (L i)).2.1)
    (strip foq S (fun u => pq (q u) (P u)) (fun u => differentiable_polynomial_cpow _ (hq u) _) (fun u => exists_norm_pq_le_mul_exp _ (hq u) _)
      fun u hu => exists_pq_ne_zero _ (hq u) _ (hS u hu).2.2)
    ?_ ?_ ?_
  · intro s hs
    have a1 : σ < s.re := lt_of_le_of_lt ((le_max_left σ 2).trans (le_max_left _ _)) hs
    have a2 : 2 < s.re := lt_of_le_of_lt ((le_max_right σ 2).trans (le_max_left _ _)) hs
    exact (hJ s a1 _ _ (LA s a2) (LB s a2)).1
  · intro s hs
    have a1 : σ < s.re := lt_of_le_of_lt ((le_max_left σ 2).trans (le_max_left _ _)) hs
    have a2 : 2 < s.re := lt_of_le_of_lt ((le_max_right σ 2).trans (le_max_left _ _)) hs
    have e2 := (hJ s a1 _ _ (LA s a2) (LB s a2)).2
    simp only [hinv] at e2
    exact e2
  · intro s hs
    have h3 := hl Ψ hC (1 - s) (by
      have := lt_of_le_of_lt (le_max_right _ _) hs
      simp only [Complex.sub_re, Complex.one_re]; linarith)
    rw [sub_sub_cancel] at h3
    exact h3

end GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃
