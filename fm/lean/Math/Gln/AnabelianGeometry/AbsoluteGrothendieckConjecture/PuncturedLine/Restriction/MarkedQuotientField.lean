import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.FixedFieldPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.AffineCoordinateChange

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

open AbsoluteGrothendieck.L0 (Qb)

theorem field_of_marked_quotient (p : ℕ) [Fact p.Prime] : At_Cut p := by
  intro E _ _ _ _ _ _ π0 m x y Ω _ _ _ _ _ ι0 ζ φ _ h
  obtain ⟨h0, hc, hs, hπ, ho, hζ, hA, hI⟩ := h
  obtain ⟨KK, _, ac, j, hf⟩ := exists_isOntoKernelFixedField hc hs
  have hι : ∀ z : Ω, IsAlgebraic ℚ_[p] z ↔ ∃ s : Qb p, ι0 s = z := fun z =>
    ⟨exists_embedding_eq_of_isAlgebraic₂ (k := ℚ_[p]) (ι := ι0) h0, fun ⟨s, e⟩ => e ▸ isAlgebraic_embedding (k := ℚ_[p]) (ι := ι0) h0 s⟩
  have hF : ∀ γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω, φ γ ∈ π0.ker ↔ γ ∈ Geo ℚ_[p] Ω := fun γ => by
    constructor
    · intro e z hz
      obtain ⟨s, rfl⟩ := (hι z).1 hz
      rw [← hπ, show π0 (φ γ) = 1 from e]
      rfl
    · intro e
      exact Subtype.ext (AlgEquiv.ext fun s => ι0.injective ((hπ γ s).trans (e _ ((hι _).2 ⟨s, rfl⟩))))
  obtain ⟨i, hi⟩ := exists_ringHom_lift_of_range_subset j ι0 fun s => hf.onto _ fun γ hγ =>
    (hF γ).1 (hγ ▸ π0.ker.one_mem) _ ((hι _).2 ⟨s, rfl⟩)
  let _ : Algebra (Qb p) KK := i.toAlgebra
  refine ⟨KK, inferInstance, inferInstance, ac, j, ⟨fun e s => ?_, isOpen_stabilizer_fixedField_action hc hs hf,
    geometricTower_fixedField_genus_zero ι0 hι hi hc hs hf hF hζ ho hA hI⟩, hi, hf.eqv, hf.onto⟩
  obtain ⟨γ, rfl⟩ := hs e
  exact j.injective ((hf.eqv γ _).trans ((congrArg γ (hi s)).trans ((hπ γ s).symm.trans (hi _).symm)))

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
