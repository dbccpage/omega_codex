import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.ValuationsAndInertia
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.IntermediateFieldImage
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.PlacesAndStabilisers

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

variable {k L A LN AN : Type} [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] [Field LN] [Field AN]
  [Algebra k LN] [Algebra LN AN]

theorem intermediateFieldImage_mem_definingFamily (Si : Set ℕ) (S0 : Set (HPlace k L)) (S0' : Set (HPlace k LN)) (thL : L ≃+* LN)
    (Φ : A ≃+* AN) (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y))
    (hk : ∀ x : k, ∃ y : k, thL (algebraMap k L x) = algebraMap k LN y)
    (hS : ∀ V ∈ S0, ∃ V' ∈ S0', V'.1 = V.1.comap thL.symm.toRingHom) (E : IntermediateField L A)
    (hE : FiniteDimensional L E ∧ IsGalois L E ∧ IsSigmaNumber Si (Module.finrank L E) ∧ twUnramOff k L A S0 E) :
    FiniteDimensional LN (intermediateFieldImageRingEquiv₂ thL Φ hΦ E) ∧ IsGalois LN (intermediateFieldImageRingEquiv₂ thL Φ hΦ E) ∧
      IsSigmaNumber Si (Module.finrank LN (intermediateFieldImageRingEquiv₂ thL Φ hΦ E)) ∧
      twUnramOff k LN AN S0' (intermediateFieldImageRingEquiv₂ thL Φ hΦ E) := by
  obtain ⟨hfd, hgal, hsi, hun⟩ := hE
  set ψ := ringEquivRestrictIntermediateField₂ thL Φ hΦ E
  have hψ : ∀ y, ψ (algebraMap L E y) = algebraMap LN _ (thL y) := ringEquivRestrictIntermediateField₂_alg thL Φ hΦ E
  have hψs := galConjMulEquiv_symm thL ψ hψ
  obtain ⟨h1, h2⟩ := isGalois_of_semilinear_ringEquiv thL ψ hψ
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← finrank_eq_of_semilinear_ringEquiv thL ψ hψ]
    exact hsi
  · intro W' hW' hc hno
    have hWW : (W'.comap ψ.toRingHom).comap ψ.symm.toRingHom = W' := by
      ext x
      simp [ValuationSubring.mem_comap]
    obtain ⟨g1, g2⟩ := comap_ne_top_and_constants_mem thL ψ hψ hk W' hW' hc
    have hno' : ¬ twOverSet k L S0 E (W'.comap ψ.toRingHom) := by
      rintro ⟨V, hV, hVe⟩
      apply hno
      obtain ⟨V', hV', hV'e⟩ := hS V hV
      refine ⟨V', hV', ?_⟩
      rw [← hWW, comap_comap_algebraMap_of_semilinear thL.symm ψ.symm hψs, hVe, hV'e]
    have hI := hun _ g1 g2 hno'
    ext τ
    constructor
    · intro hτ
      have h := galConjMulEquiv_mem_galoisInertiaSet thL.symm ψ.symm hψs W' τ hτ
      rw [RingEquiv.symm_symm, hI] at h
      have h' : galConjMulEquiv thL.symm ψ.symm hψs τ = 1 := h
      exact (map_eq_one_iff _ (galConjMulEquiv thL.symm ψ.symm hψs).injective).1 h'
    · intro hτ
      rw [Set.mem_singleton_iff] at hτ
      subst hτ
      have h := galConjMulEquiv_mem_galoisInertiaSet thL ψ hψ (W'.comap ψ.toRingHom) 1 (by rw [hI]; rfl)
      rw [hWW, map_one] at h
      exact h

end ProSigmaTower
end G
end PadicSections
