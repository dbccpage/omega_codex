import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.Main

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.Gal

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField

theorem embeddingInducedByInertia_holds (p : ℕ) [Fact p.Prime] : embeddingInducedByInertia p := by
  intro E hE φ
  have hE' : ∀ y : E, IsIntegral (completedMaxUnramified p) (y : ℂ_[p]) := fun y => (hE y).map E.val
  obtain ⟨hL, ψ, hψ⟩ := exists_algHom_extend_algebraicOverUnramifiedClosure E hE' φ
  obtain ⟨σ, hσ⟩ := exists_inertia_smul_eq_algHom ψ
  refine ⟨σ, fun y => ?_⟩
  rw [hσ ⟨y, hL y.2⟩, ← hψ]
  rfl

theorem galoisAutInducedByInertia_holds (p : ℕ) [Fact p.Prime] : galoisAutInducedByInertia p := by
  intro L hL _ e
  obtain ⟨σ, hσ⟩ := embeddingInducedByInertia_holds p L (fun y => IsIntegral.of_finite _ y) (L.val.comp e.toAlgHom)
  exact ⟨σ, fun y => hσ y⟩

theorem relEmbeddingInducedByInertia_holds (p : ℕ) [Fact p.Prime] : relEmbeddingInducedByInertia p := by
  intro F E hFE hE φ hφ
  obtain ⟨σ, hσ⟩ := embeddingInducedByInertia_holds p E (fun y => IsIntegral.of_finite _ y) φ
  refine ⟨σ, fun x hx => ?_, hσ⟩
  have h := hσ ⟨x, hFE hx⟩
  rw [hφ ⟨x, hFE hx⟩ hx] at h
  exact h

theorem relAutInducedByInertia_holds (p : ℕ) [Fact p.Prime] : relAutInducedByInertia p := by
  intro F E hFE hE e he
  obtain ⟨σ, hσF, hσ⟩ := relEmbeddingInducedByInertia_holds p F E hFE hE (E.val.comp e.toAlgHom) he
  exact ⟨σ, hσF, fun y => hσ y⟩

theorem conjugateInducedByInertia_holds (p : ℕ) [Fact p.Prime] : conjugateInducedByInertia p := by
  intro F hF t y ht hy
  have hK : ∀ s ∈ ({t} : Set ℂ_[p]),
      IsIntegral F s ∧ ((minpoly F s).map (algebraMap F ℂ_[p])).Splits := by
    intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    exact ⟨ht, IsAlgClosed.splits _⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits_of_aeval hK (subset_adjoin F {t} rfl) hy
  have : FiniteDimensional F (adjoin F {t}) := adjoin.finiteDimensional ht
  have : Algebra.IsIntegral (completedMaxUnramified p) F := Algebra.IsIntegral.of_finite _ _
  let E : IntermediateField (completedMaxUnramified p) ℂ_[p] := (adjoin F {t}).restrictScalars (completedMaxUnramified p)
  have hint : ∀ z : E, IsIntegral (completedMaxUnramified p) z := by
    intro z
    have h1 : IsIntegral F (z : ℂ_[p]) :=
      (IsIntegral.of_finite F (⟨z.1, z.2⟩ : adjoin F {t})).map (adjoin F {t}).val
    exact (isIntegral_algHom_iff E.val E.val.injective).1 (isIntegral_trans _ h1)
  obtain ⟨σ, hσ⟩ := embeddingInducedByInertia_holds p E hint (φ.restrictScalars (completedMaxUnramified p))
  refine ⟨σ, fun x hx => ?_, ?_⟩
  · have hxE : x ∈ E := (adjoin F {t}).algebraMap_mem ⟨x, hx⟩
    rw [hσ ⟨x, hxE⟩]
    exact φ.commutes ⟨x, hx⟩
  · rw [hσ ⟨t, subset_adjoin F {t} rfl⟩]
    exact hφ

end AbsoluteGrothendieck.PadicGaloisTowers.Gal
