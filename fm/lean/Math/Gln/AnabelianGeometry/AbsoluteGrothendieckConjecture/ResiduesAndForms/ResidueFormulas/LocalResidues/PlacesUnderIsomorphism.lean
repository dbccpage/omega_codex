import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

section PM

variable {k : Type} [Field k] [CharZero k]
  {F₁ : Type} [Field F₁] [Algebra k F₁] [Algebra (RatFunc k) F₁]
  [FiniteDimensional (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  {F₂ : Type} [Field F₂] [Algebra k F₂] [Algebra (RatFunc k) F₂]
  [FiniteDimensional (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]

def placeComapAlgEquiv₄ {A B : Type} [Field A] [Algebra k A] [Algebra (RatFunc k) A]
    [FiniteDimensional (RatFunc k) A] [IsScalarTower k (RatFunc k) A]
    [Field B] [Algebra k B] [Algebra (RatFunc k) B]
    [FiniteDimensional (RatFunc k) B] [IsScalarTower k (RatFunc k) B]
    (f : B ≃ₐ[k] A) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k A) : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k B :=
  ⟨V.1.comap (f : B →+* A), by
    refine ⟨fun c => ?_, fun h => V.2.2 ?_⟩
    · rw [ValuationSubring.mem_comap]
      simpa using V.2.1 c
    · rw [eq_top_iff]
      intro x _
      have hx : f.symm x ∈ V.1.comap (f : B →+* A) := h ▸ ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at hx
      simpa using hx⟩

theorem placeComapAlgEquiv_val {A B : Type} [Field A] [Algebra k A] [Algebra (RatFunc k) A]
    [FiniteDimensional (RatFunc k) A] [IsScalarTower k (RatFunc k) A]
    [Field B] [Algebra k B] [Algebra (RatFunc k) B]
    [FiniteDimensional (RatFunc k) B] [IsScalarTower k (RatFunc k) B]
    (f : B ≃ₐ[k] A) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k A) :
    (placeComapAlgEquiv₄ f V).1 = V.1.comap (f : B →+* A) := rfl

theorem valuationSubring_comap_comap_symm {A B : Type} [Field A] [Algebra k A] [Field B] [Algebra k B]
    (f : B ≃ₐ[k] A) (V : ValuationSubring A) :
    (V.comap (f : B →+* A)).comap (f.symm : A →+* B) = V := by
  ext x
  simp [ValuationSubring.mem_comap]

end PM

theorem placesUnderIsomorphism_holds : placesUnderIsomorphism := by
  intro k _ _ F₁ _ _ _ _ _ F₂ _ _ _ _ _ e
  refine ⟨⟨placeComapAlgEquiv₄ e.symm, placeComapAlgEquiv₄ e, fun V => ?_, fun W => ?_⟩, fun V => ?_⟩
  · apply Subtype.ext
    simp only [placeComapAlgEquiv_val]
    simpa using valuationSubring_comap_comap_symm e.symm V.1
  · apply Subtype.ext
    simp only [placeComapAlgEquiv_val]
    simpa using valuationSubring_comap_comap_symm e W.1
  · show (placeComapAlgEquiv₄ e.symm V).1.comap (e : F₁ →+* F₂) = V.1
    rw [placeComapAlgEquiv_val]
    simpa using valuationSubring_comap_comap_symm e.symm V.1

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
