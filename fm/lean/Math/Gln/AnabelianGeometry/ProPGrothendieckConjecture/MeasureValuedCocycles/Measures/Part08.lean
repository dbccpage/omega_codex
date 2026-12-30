import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.Part18

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem cocycleExtensionPair_of_commonKernelExtension : ExtensionPairFirstProperty → CocycleCommonKernelExtension → CommonKernelExtensionComparison → CocycleExtensionPair := by
  intro hID hGV hGX p _ G P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' l W J w₀ α U hl hχ hU hle hA h hα
  obtain ⟨M'', hc, H⟩ := hID p G P E P' E' n χ s M M' l (J w₀) α hl hα
  have e : α.trans α.symm = .refl P := by ext; simp
  have h1 := hGV p G P E E' n χ s M M'' W J w₀ U hc hχ hA hU (fun e he => markedExtension_closure_perm_ker M hχ e (hle he)) (fun e he => markedExtension_closure_perm_ker M'' hχ e (hle he)) (fun w => by
    obtain ⟨β, hβ⟩ := h w
    exact ⟨_, (H _ _).1 hβ⟩) (e ▸ (H _ _).1 hα)
  obtain ⟨g, -, hg⟩ := hA.1 w₀
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  have h2 := hGX p G P E E' n χ s M M'' U.normalCore hc inferInstance ⟨g.1 ^ U.normalCore.index, U.normalCore.pow_index_mem g.1, by
    rw [map_pow, isOfFinOrder_pow]
    rintro (h | h)
    · exact hg h
    · exact Subgroup.FiniteIndex.index_ne_zero h⟩ ⟨h1.1, fun e he => h1.2 e (U.normalCore_le he)⟩
  exact (H _ _).2 (e ▸ h2)

theorem commonKernelExtensionLemma_of_localCocycleLemma : LocalSubgroupFamilyLemma → LocalCocycleLemma → CocycleCommonKernelExtension → CommonKernelExtensionLemma := by
  intro hNR hWA hGV p _ G P E E' _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' W J w₀ U hc hA hU k1 k2 h h0
  exact hGV p G P E E' n χ s M M' W J w₀ U hc hA.1 (hWA p U W _ _ ((hNR p G W χ J hA).1 U hU)) hU k1 k2 h h0
end ProPGrothendieck.MeasureValuedCocycles
