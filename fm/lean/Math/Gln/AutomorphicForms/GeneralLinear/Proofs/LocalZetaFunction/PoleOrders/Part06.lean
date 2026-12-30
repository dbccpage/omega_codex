import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Sesquilinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.PoleOrderIdentity

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerRays.St_half → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → SeriesQuotientWithOrders → LocalTransformsPreserveTestFunctions → St_chr → MatrixCoefficientSeriesRational → LocalFunctionalEquationEigenform → ClassClosedUnderSpan → St_cau → St_pi → TruncatedOperatorFiniteSum → IntegralOperatorLevel → LevelIffLocalLevel → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable →
    St_mod → ModulusWithGivenComponent → TranslatesPreserveClass → St_shift → St_bit → CongruenceIndicatorIsTestFunction → EigenformClassNonempty → CoefficientSeriesRational → St_o2q → LocalFunctionalEquationOfLevel → St_o2E := by
  intro _ _ hadm1 _ hgs1 hgs2 _ _ _ _ _ _ hcau hpi hfsum hiolev hlevj hcmp _ _ _ _ _ _ _ _ _ _ hclne _ ho2q hlfeL k _ _ _ _ v μ _ f o A M₀ hf hg hA
  obtain ⟨φ₀, hφ₀⟩ := hclne k f hf
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := hgs1 k v μ f φ₀ hφ₀
  have hG := hgs2 k v μ f ψ₀ c hψ₀ hev
  obtain ⟨M, φ, hle, hlt, hCl, hLev, hSmp, C, hC, hL⟩ := hlfeL k v μ f c M₀ hf hG
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  refine ⟨M, φ, hle, hlt, ht0, hCl, fun Ψ hΨ hΨB => ?_⟩
  let W : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := LevelPartOfTranslateSpan v M φ
      add_mem' := fun {a b} ha hb => ⟨(spn {v} φ).add_mem ha.1 hb.1, fun y g hy => by show a (g * y) + b (g * y) = a g + b g; rw [ha.2 y g hy, hb.2 y g hy]⟩
      zero_mem' := ⟨(spn {v} φ).zero_mem, fun y g _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨(spn {v} φ).smul_mem c ha.1, fun y g hy => by show c • a (g * y) = c • a g; rw [ha.2 y g hy]⟩ }
  have hWm : ∀ x, x ∈ W ↔ x ∈ LevelPartOfTranslateSpan v M φ := fun x => Iff.rfl
  have hfd : FiniteDimensional ℂ W := by
    have h1 := hadm1 k f φ {v} M hCl
    have h2 : {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ} = (W : Set (G k f.n → ℂ)) := by
      ext ψ; simp only [Finset.coe_singleton]; rfl
    rw [h2, Submodule.span_eq] at h1
    exact h1
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional W).2 hfd
  have hsW : ∀ x ∈ s, x ∈ W := fun x hx => hs ▸ Submodule.subset_span hx
  obtain ⟨B, hB⟩ := exists_uniform_bound_finset ((s ×ˢ s ×ˢ ({1, I, -1, -I} : Finset ℂ)).image fun p => p.1 + p.2.2 • p.2.1) (fun w e => TranslatedInnerProduct (TA v μ A Ψ e w) w 1 = 0) (by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_product] at hp
    exact ho2q k v μ f o A c M φ C hg hG hA hCl hLev hSmp hlt hC hL Ψ hΨ hΨB _ (W.add_mem (hsW _ hp.1) (W.smul_mem _ (hsW _ hp.2.1))))
  refine ⟨B, fun e he => ?_⟩
  choose m _ hm using fun e' : ℤ => hfsum k v f.n μ (pv v M.val) e' ht0 Ψ hΨ
  have hLj : ∀ x ∈ W, HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) x := fun x hx => (hlevj k v f.n M x).1 hx.2
  have ioE : ∀ x ∈ W, ∀ e', LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) x = ∑ y ∈ (m e').support, m e' y • fun g => x (g * finitePlaceEmbedding v y) := by
    intro x hx e'
    funext g; rw [hm e' (G k f.n) (finitePlaceEmbedding v) x (hLj x hx) g, Finsupp.sum, Finset.sum_apply]; rfl
  have hOn : ∀ y : GL (Fin f.n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := by
    intro y
    obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y
    exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
  have ioW : ∀ x ∈ W, ∀ e', LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) x ∈ W := by
    intro x hx e'
    refine ⟨?_, (hlevj k v f.n M _).2 (hiolev k v f.n μ (pv v M.val) (G k f.n) (finitePlaceEmbedding v) x (restrictToDetValuation e' Ψ) hlt.le ?_)⟩
    · rw [ioE x hx e']
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ x _ (hOn y) hx.1)
    · intro κ hκ z
      unfold restrictToDetValuation
      have hd : Valued.v (of (of.symm (κ.val * of z))).det = Valued.v (of z).det := by
        rw [Equiv.apply_symm_apply, Matrix.det_mul, map_mul, valued_det_of_mem_maximalCompact hκ.1, one_mul]
      rw [hd, (hΨB κ hκ z).1]
  have TW : ∀ x ∈ W, TA v μ A Ψ e x ∈ W := fun x hx => W.sum_mem fun i _ => W.smul_mem _ (ioW x hx _)
  have Tadd : ∀ x ∈ W, ∀ x' ∈ W, TA v μ A Ψ e (x + x') = TA v μ A Ψ e x + TA v μ A Ψ e x' := by
    intro x hx x' hx'
    unfold TA
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_add, ioE _ (W.add_mem hx hx'), ioE x hx, ioE x' hx', ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← smul_add]; rfl
  have Tsm : ∀ (a : ℂ), ∀ x ∈ W, TA v μ A Ψ e (a • x) = a • TA v μ A Ψ e x := by
    intro a x hx
    unfold TA
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm a, ioE _ (W.smul_mem a hx), ioE x hx]
    refine congrArg (fun z : G k f.n → ℂ => ((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ))) • z) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_comm a]; rfl
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  obtain ⟨p1, p2, p3, p4⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω W (fun a ha => hAu a ha.1)
  have hz := sesquilinear_eq_zero_of_polarization W (fun x y => TranslatedInnerProduct (TA v μ A Ψ e x) y 1)
    (fun x x' y hx hx' hy => by show TranslatedInnerProduct (TA v μ A Ψ e (x + x')) y 1 = _; rw [Tadd x hx x' hx', p1 _ _ _ (TW x hx) (TW x' hx') hy])
    (fun a x y hx hy => by show TranslatedInnerProduct (TA v μ A Ψ e (a • x)) y 1 = _; rw [Tsm a x hx, p2 _ _ _ (TW x hx) hy])
    (fun x y y' hx hy hy' => p3 _ _ _ (TW x hx) hy hy') (fun a x y hx hy => p4 _ _ _ (TW x hx) hy) (s : Set (G k f.n → ℂ)) hs (by
      intro x hx y hy a ha
      refine hB _ (Finset.mem_image.2 ⟨(x, y, a), ?_, rfl⟩) e he
      simp only [Finset.mem_product]
      exact ⟨hx, hy, by simpa using ha⟩)
  intro ψ hψ
  have h0 := hz ψ hψ _ (TW ψ hψ)
  have hA' := hAu _ (TW ψ hψ).1
  exact (hpi k f.n ω _ _ _ f.pos hω hA' hA' hA').2.2.2.2.1 h0

end GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm
