import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.Polarisation.Expansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelPolarisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.St_ser → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.LocalTransformsPreserveTestFunctions → LocalZetaFunction.St_chr → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.St_bit → LocalZetaFunction.MatrixCoefficientSeriesRational → WhittakerRays.St_o0 → LocalZetaFunction.SeriesQuotientWithOrders → GeneralLinearForms.LocalLevelBound.St_irr → GeneralLinearForms.LocalLevelBound.LocalFunctionalEquationAtLevel → GeneralLinearForms.LocalLevelBound.St_pol := by
  intro _ hq1 hclsp hcau hpi hfsum hser hlevj hloc2 hchr hmod hmodv hbit hras ho0 hgso hirr hlfe k _ _ _ _ v μ _ f c φ M κ hCl hM hSmp hG Ψ hΨ ψ hψ ψ' hψ' hκ
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  have lvl : ∀ x ∈ spn {v} φ, ∃ Mx : (Ad k)ˣ, Lev Set.univ Mx x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨1, fun _ _ _ => rfl⟩
    · obtain ⟨-, -, Mx, -, h⟩ := hclsp k f φ x {v} hCl hx hx0
      exact ⟨Mx, h⟩
  obtain ⟨hcf, hSame, M₁, -, hL₁⟩ := id hCl
  obtain ⟨M₂, hL₂⟩ := lvl ψ hψ
  obtain ⟨M₃, hL₃⟩ := lvl ψ' hψ'
  obtain ⟨tΨ, htΨ0, htΨ1, hBi⟩ := hbit k v f.n Ψ hΨ
  obtain ⟨Ma, -, hMa⟩ := hmodv k v tΨ htΨ0 htΨ1.le
  obtain ⟨-, Mα, -, -, hα, -⟩ := hmod k {v} M₁ M₂
  obtain ⟨-, Mβ, -, -, hβ, -⟩ := hmod k {v} Mα M₃
  obtain ⟨S, N, -, hMd, hN, hlt'⟩ := hmod k {v} Mβ Ma
  have hlt : ‖pv v N.val‖ < 1 := hlt' v (by simp)
  have ht0 : pv v N.val ≠ 0 := (N.isUnit.map (pv v)).ne_zero
  have hΨB : IsCongruenceBiInvariant v (pv v N.val) Ψ := hBi _ ((hN v).2.trans (by rw [hMa]))
  have hLφ : Lev Set.univ N φ := levMono hL₁ fun u => ((hN u).1.trans (hβ u).1).trans (hα u).1
  have hLψ : Lev Set.univ N ψ := levMono hL₂ fun u => ((hN u).1.trans (hβ u).1).trans (hα u).2
  have hLψ' : Lev Set.univ N ψ' := levMono hL₃ fun u => (hN u).1.trans (hβ u).2
  have hE : ψ ∈ LevelPartOfTranslateSpan v N φ := ⟨hψ, level_singleton_of_level_univ hLψ v⟩
  have hE' : ψ' ∈ LevelPartOfTranslateSpan v N φ := ⟨hψ', level_singleton_of_level_univ hLψ' v⟩
  have hSmpN : IsSimpleVector v N φ := ⟨level_singleton_of_level_univ hLφ v, fun x hx hx0 => hirr k v f φ M hCl hM hSmp x hx.1 hx0⟩
  have hEig : Eigen f := hSame.mono fun u ⟨a, h, _⟩ => ⟨a, h⟩
  obtain ⟨o, ho⟩ := ho0 k v f hEig
  obtain ⟨Pg, Qg, σ, -, hQg, -, hsg⟩ := hgso k v μ f o c φ hCl ho hG
  have hRg : Rep v f.n c Pg Qg := ⟨hQg, σ, hsg⟩
  obtain ⟨C, hC, hfe⟩ := hlfe k v μ f c φ S N Pg Qg hCl hMd hLφ hlt hSmpN hG hRg
  obtain ⟨ρ, hρ⟩ := hchr k v
  have hFb : ConjTransposeFourierTransform v μ Ψ ∈ TsF (v.adicCompletion k) f.n := ((hloc2 k v f.n μ (pv v N.val) ρ hρ ht0 hlt).1 Ψ hΨ).2.1
  have fe : ∀ x ∈ LevelPartOfTranslateSpan v N φ, RationalFunctionalEquation v f.n C Pg Qg (tc v μ Ψ x) (tc v μ (ConjTransposeFourierTransform v μ Ψ) x) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have z : ∀ Ψ' : Mx f.n (v.adicCompletion k) → ℂ, tc v μ Ψ' (0 : G k f.n → ℂ) = fun _ => 0 := by
        intro Ψ'; funext e; simp [tc, TranslatedInnerProduct, per]
      rw [z, z]
      have r0 : Rep v f.n (fun _ => 0) 0 1 := ⟨one_ne_zero, 0, fun s _ => by simp [hasSum_zero]⟩
      exact ⟨0, 1, 0, 1, r0, r0, fun X _ => by simp⟩
    · have hClx := hclsp k f φ x {v} hCl hx.1 hx0
      obtain ⟨P, Q, hR, -⟩ := hras k v μ f x hClx Ψ hΨ
      obtain ⟨P', Q', hR', -⟩ := hras k v μ f x hClx (ConjTransposeFourierTransform v μ Ψ) hFb
      exact ⟨P, Q, P', Q', hR, hR', hfe x hx Ψ hΨ hΨB P Q P' Q' hR hR'⟩
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  have X1 := fun u e => sesquilinear_expansion_add_smul hfsum hlevj hpi v f.n f.pos μ N φ ω hω hAu Ψ hΨ ψ ψ' hE hE' u e
  have X2 := fun u e => sesquilinear_expansion_add_smul hfsum hlevj hpi v f.n f.pos μ N φ ω hω hAu (ConjTransposeFourierTransform v μ Ψ) hFb ψ ψ' hE hE' u e
  have F := ((fe _ (emLin hE hE' 1)).comb (fe _ (emLin hE hE' I)) 1 I).comb ((fe _ (emLin hE hE' (-1))).comb (fe _ (emLin hE hE' (-I))) (-1) (-I)) 1 1
  have hT : (fun e => 1 * (1 * tc v μ Ψ (ψ + (1 : ℂ) • ψ') e + I * tc v μ Ψ (ψ + I • ψ') e) + 1 * (-1 * tc v μ Ψ (ψ + (-1 : ℂ) • ψ') e + -I * tc v μ Ψ (ψ + (-I) • ψ') e))
      = fun e => 4 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ) ψ' 1 := by
    funext e
    simp only [X1, map_one, map_neg, Complex.conj_I]
    linear_combination (2 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ') ψ 1 - 2 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ) ψ' 1) * Complex.I_sq
  obtain ⟨-, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (spn {v} φ) hAu
  have hκ' : ∀ e, TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ Ψ)) ψ') ψ 1 = if e = 0 then κ * TranslatedInnerProduct ψ' ψ 1 else 0 := by
    intro e
    have : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ Ψ)) ψ' = (if e = 0 then κ else 0) • ψ' := by
      funext g; rw [hκ e g]; by_cases he : e = 0 <;> simp [he]
    rw [this, p2 _ _ _ hψ' hψ]
    by_cases he : e = 0 <;> simp [he]
  have hT' : (fun e => conj (1 : ℂ) * (conj (1 : ℂ) * tc v μ (ConjTransposeFourierTransform v μ Ψ) (ψ + (1 : ℂ) • ψ') e + conj I * tc v μ (ConjTransposeFourierTransform v μ Ψ) (ψ + I • ψ') e) + conj (1 : ℂ) * (conj (-1 : ℂ) * tc v μ (ConjTransposeFourierTransform v μ Ψ) (ψ + (-1 : ℂ) • ψ') e + conj (-I) * tc v μ (ConjTransposeFourierTransform v μ Ψ) (ψ + (-I) • ψ') e))
      = fun e => if e = 0 then 4 * (κ * TranslatedInnerProduct ψ' ψ 1) else 0 := by
    funext e
    have : (if e = 0 then 4 * (κ * TranslatedInnerProduct ψ' ψ 1) else 0) = 4 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ Ψ)) ψ') ψ 1 := by
      rw [hκ' e]; by_cases he : e = 0 <;> simp [he]
    rw [this]
    simp only [X2, map_one, map_neg, Complex.conj_I]
    linear_combination (2 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ Ψ)) ψ) ψ' 1 - 2 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ Ψ)) ψ') ψ 1) * Complex.I_sq
  rw [hT, hT'] at F
  obtain ⟨e₁, he₁⟩ := (hser k v f.n μ (G k f.n) (finitePlaceEmbedding v) 0 1 0 one_ne_zero (fun _ _ _ => rfl) (by simp) Ψ hΨ).1
  obtain ⟨e₂, he₂⟩ := hG.1
  have hfin := F.fin hq hRg (min e₁ e₂) (fun e he => by
    show 4 * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ψ) ψ' 1 = 0
    rw [he₁ e (lt_of_lt_of_le he (min_le_left _ _))]
    have : LocalMatrixIntegral μ (finitePlaceEmbedding v) (0 : Mx f.n (v.adicCompletion k) → ℂ) ψ = 0 := by funext g; simp [LocalMatrixIntegral]
    rw [this]; simp [TranslatedInnerProduct, per]) (fun e he => he₂ e (lt_of_lt_of_le he (min_le_right _ _)))
  have hcj : conj (TranslatedInnerProduct ψ' ψ 1) = TranslatedInnerProduct ψ ψ' 1 := by
    have := (hpi k f.n ω ψ' ψ' ψ f.pos hω (hAu _ hψ') (hAu _ hψ') (hAu _ hψ)).2.2.1 1
    simpa using this
  refine ⟨C, hC, fun e => ?_⟩
  have := hfin e
  simp only [map_mul, hcj] at this
  have h4 : conj (4 : ℂ) = 4 := Complex.conj_ofNat 4
  rw [h4] at this
  linear_combination this / 4

end GeneralLinearForms.Proofs₂.LocalLevelPolarisation
