import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.BoundaryOfCocycle

noncomputable section
namespace PadicSections
namespace G

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.AugmentationCocycleBasics PadicSections.G.AugmentationUniversalCocycle

lemma inv_mul_symm_eq_iff {Q : Type} [Group Q] (e : Q ≃* Q) (q y z : Q) :
    q⁻¹ * e.symm y = z ↔ (e q)⁻¹ * y = e z := by
  rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, MulEquiv.symm_apply_eq, map_mul]

open Classical in
theorem augmentationOnUniversalCocycle_holds : PadicSections.G.SemidirectIntRepresentation.AugmentationOnUniversalCocycle := by
  intro l _ D _ _ _ _ d x hx U _ hU _ Dc hDc α hS s hs hsD
  have hi := generatorBoundaryMap_universalCocycle l hx U hU Dc hDc
  refine ⟨hi, ?_, fun q => eps_lt _ q, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      exact LinearMap.mem_ker.mpr (aug_eps _ p)
    · intro f hf
      have hf' : ∑ r, f r = 0 := hf
      have hfe : f = ∑ r, f r • (Pi.single r 1 - Pi.single 1 1 : D ⧸ U → ℤ_[l]) := by
        funext c
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        by_cases hc : c = 1 <;> simp [hc, hf']
      rw [hfe]
      refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
      exact ⟨Dc g, hi g⟩
  · apply LinearMap.pi_ext
    intro c t
    have ht : (Pi.single c t : (D ⧸ U) × Fin d → ℤ_[l]) = t • Pi.single c 1 := by
      funext y; simp [Pi.single_apply]
    rw [ht, map_smul, map_smul]
    congr 1
    obtain ⟨q, i⟩ := c
    have he : (Pi.single (q, i) (1 : ℤ_[l]) : (D ⧸ U) × Fin d → ℤ_[l]) =
        leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) q (Dc (x i)) := by
      rw [hDc.2.1 i]
      funext c'
      simp only [leftTranslationProdRep_apply, Pi.single_apply, Prod.ext_iff, inv_mul_eq_one]
      rcases c' with ⟨c1, c2⟩
      by_cases h1 : q = c1
      · subst h1; by_cases h2 : c2 = i <;> simp [h2]
      · simp [h1, Ne.symm h1]
    rw [he]
    have h3 := LinearMap.congr_fun (hs q) (Dc (x i))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h3 ⊢
    rw [h3, hsD]
    have he2 : ∀ (q' : D ⧸ U) (v : (D ⧸ U) × Fin d → ℤ_[l]), generatorBoundaryMap l U x (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) q' v) =
        lt1 ℤ_[l] (D ⧸ U) q' (generatorBoundaryMap l U x v) := fun q' v => LinearMap.congr_fun (eps_lt _ q') v
    rw [he2, he2, hi, hi]
    funext y
    simp only [leftTranslation_apply₂, automorphismTransport_apply, Pi.sub_apply, Pi.single_apply, inv_mul_symm_eq_iff, qAut_mk, map_one]

end G
end PadicSections
