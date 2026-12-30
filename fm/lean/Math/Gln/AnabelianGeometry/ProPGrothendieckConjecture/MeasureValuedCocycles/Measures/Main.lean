import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise

theorem thA0 : ExtensionPairTheorem → ExtensionPairSecondProperty → CyclotomicArithmeticCondition → LocalSubgroupFamilyLemma → A0 := by
  intro hGT hTR hAR hNR p _ K Ω P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n s M M' l hl h
  have := isProfiniteGroup_galoisGroup K Ω
  have := gal_int K Ω
  have key : ∀ w : {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w}, ∃ J : Subgroup (Ω ≃ₐ[K] Ω),
      J.relIndex (w.1.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ α, Eqv M M' l J α := by
    rintro ⟨w, hw, hp⟩
    obtain ⟨w', J, hw', e, hJ, hL⟩ := h (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w)
      (by simpa [Ideal.mem_comap] using hp)
    obtain ⟨g, rfl⟩ := gal_trans K Ω w' w e
    obtain ⟨α, hα⟩ := (hTR p _ P E P' E' n _ s M M' l J).1 hL
    refine ⟨_, ?_, (hTR p _ P E P' E' n _ s M M' l J).2 hl α g hα⟩
    rwa [gal_inertia, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
  choose J hJ hE using key
  have : Nonempty {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w} := by
    obtain ⟨v, hv, hp⟩ := gal_place K p
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
    exact ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩
  exact hGT p _ P E P' E' n _ s M M' l _ J hl ((hNR p _ _ _ _ (hAR p K Ω)).2 J hJ) hE
end ProPGrothendieck.MeasureValuedCocycles
