import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealPlacePoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseDataOutsideRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.St_lcR → GodementJacquet.RealPlaceAdelicEmbedding → GodementJacquet.OrthogonalPolynomialVectorsSpan → GodementJacquet.RealPrincipalSeriesLeadingTerm → GodementJacquet.ContinuousFunctionalCoefficients → GodementJacquet.ExistsRealWhittakerFunctional → GodementJacquet.St_den → GodementJacquet.St_a0 → GodementJacquet.St_end → St_outS := by
  intro hb hlc hgl hsrc hld hcv hwh hden ha0 hend k _ _ _ n T S 𝒲 Θ τ s L c j a W' hbd hpos hmn hc hPh hLd hLs hEnt hW1 hWs hWi hWw
  haveI := hb.adl k
  obtain ⟨e, ι, hι, hG⟩ := hgl k τ
  have gja : GJa volume PolynomialGaussianFunctions ι L := ⟨hLd, hLs, fun f hf Ψ hΨ => by rw [(hι f.n).1]; exact hEnt f hf e Ψ hΨ⟩
  obtain ⟨l, hcts, heq, hne⟩ := hwh n c hbd
  obtain ⟨p, hp, g₀, hpg⟩ := hden n c l hbd hcts hne
  obtain ⟨hspan, hS⟩ := hsrc n c hbd
  have hinv : ∀ g x, W' (g * emb ι x) = W' g := fun g x =>
    hWi g _ (fun τ' h => (hι n).2 τ' h x) (fun v => (hG.pr.2 n x).2.1 v (by simp))
  have hmem : ∀ f, f ∈ Submodule.span ℂ (OrthogonalPolynomialVectors n c) → f ∈ OrthogonalPolynomialVectors n c := fun f hf => by
    have : f ∈ (Submodule.span ℂ (OrthogonalPolynomialVectors n c) : Set _) := hf
    rwa [hspan] at this
  obtain ⟨𝒜, hF, hQ⟩ := ha0 k ℝ volume OO PolynomialGaussianFunctions ι (grA τ) ∅ hlc.2 hG n T (T ∪ S) 𝒲 Θ (fun i => realQuasiCharacter₂ (c i))
    (Submodule.span ℂ (OrthogonalPolynomialVectors n c)) l W' (fun f g => l (fun x => f (x * GeneralLinearGroup.map (grA τ) g)) * W' g) a s
    j hPh (by simp) (by simp) Finset.subset_union_left hS hinv
    (fun v hv => hWs v fun h => hv (Finset.mem_union_right _ h)) (fun _ _ => rfl)
    ⟨p, Submodule.subset_span hp, fun h0 => by
      have := congrFun h0 (emb ι g₀)
      simp only [(hG.pr.2 n g₀).1] at this
      have h1 : W' (emb ι g₀) = W' 1 := by simpa using hinv 1 g₀
      rw [h1] at this
      exact mul_ne_zero hpg hW1 this⟩
    (fun f hf => ⟨hWw l hcts heq f (hmem f hf).1,
      hld n _ c s hpos hmn hc f (hmem f hf),
      fun f' β hβ hcn => ((hcv n c l hbd hcts f (hmem f hf).1).2 f' β hβ hcn).2⟩)
  exact hend k ℝ volume OO PolynomialGaussianFunctions ι (grA τ) ∅ hlc.2 hG L gja n (T ∪ S) a s _ (fun _ => 1) 𝒜 (by simp) (differentiable_const _) hF hQ

end GeneralLinearForms.Proofs₂.ConverseDataOutsideRamified
