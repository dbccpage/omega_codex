module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralClosure
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameJacobiansUnitIdeal
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Depth
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Boundary
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ReductionModuloPrimes

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

open TensorProduct

theorem integralClosureFinite_of (h₁ : IntegralClosureModuleFinite)
    (h₂ : IntegralClosureNormalOfFinite) : IntegralClosureFinite := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem framesGenerateUnitIdeal_of (h₁ : RadicalOfIntegralOverIdeal)
    (h₂ : UnitIdealOfRadicalMembership) : FramesGenerateUnitIdeal := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem associatedPrimeHeightOne_of (h₁ : LocalMaximalIdealPrincipal)
    (h₂ : AssociatedPrimeHeightOneOfLocal) : AssociatedPrimeHeightOne :=
  h₂ h₁

theorem normalCodimTwoRegular_of (h₁ : AssociatedPrimeHeightOne)
    (h₂ : RegularOutsideSubspaces) (h₃ : ExistsOutsideSubspaces) : NormalCodimTwoRegular := by
  intro k A _ _ _ _ _ _ _ σ χ hcod ch₁ hch₁ hne
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {ch₁}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP hVP
    have hP1 : P.height = 1 := h₁ A ch₁ P hne hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => hVP (Submodule.subset_span hx)
    have h2 := hcod P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {ch₁}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    hne ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, hcV, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, hcV, hc0, hreg c hcV hcF⟩

theorem regularPairIntersection_of (h₁ : RegularPairDvd)
    (h₂ : LocalizationIntersectionOfDvd) : RegularPairIntersection := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem codimTwoOfBoundary_of (h₁ : QuotientPrincipalKrullDim)
    (h₂ : KrullDimOfIntegralInjective) (h₃ : AffineHeightOneCoheightOf)
    (h₄ : CodimTwoOfBoundaryOf) : CodimTwoOfBoundary :=
  h₄ (h₃ h₁ h₂) h₂

theorem regularPairModP_of (h₁ : GenericFlatnessAway) (h₂ : NonZeroDivisorBaseChange)
    (h₃ : WeaklyRegularBaseChange) (h : RegularPairModPOf) : RegularPairModP :=
  h h₁ h₂ h₃

theorem intersectionModP_of (h₁ : RegularPairModP) (h₂ : RegularPairIntersection) :
    IntersectionModP := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end AbcNumberFields.ThetaHeights.Ring
