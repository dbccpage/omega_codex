import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.PrecompositionBijective

noncomputable section
namespace PadicSections
namespace G

open SemidirectIntRepresentation ConjugationTraceFormula FiniteLevelTraceDefs in
theorem universalCocycleTrace_holds : PadicSections.G.SemidirectIntRepresentation.StF := by
  intro l _ D _ _ _ _ d x hx U _ hUo Dc hDc α hα hα' hS s hs hsD k _ _ hk M _ _ _ _ _ _ ρ Φ hU hΦ T hT
  have := Subgroup.quotient_finite_of_isOpen U hUo
  let E := LinearEquiv.ofBijective _ (precompUniversalCocycle_bijective (hs := hs) (hU := hU) (hΦ := hΦ) hx hk hDc)
  have hE : E.conj (conjHom (sGam_normal (D ⧸ U) (qAut α U hS))
      (mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs)
      (mkRep (qAut α U hS) (rhoBar ρ U hU) Φ (semi_rhoBar ρ U hU α hS Φ hΦ))
      (sSig (D ⧸ U) (qAut α U hS))) = T := by
    apply LinearMap.ext; intro z
    obtain ⟨φ, rfl⟩ := E.surjective z
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact precompUniversalCocycle_conj (hΦ := hΦ) hk hDc hsD T hT φ
  rw [← hE, LinearMap.trace_conj']

end G
end PadicSections
