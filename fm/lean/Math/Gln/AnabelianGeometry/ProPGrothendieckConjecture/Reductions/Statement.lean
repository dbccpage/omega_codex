import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
def MaxProTwoQuotientKernel {G : Type} [Group G] [TopologicalSpace G] (I : Set G) : Subgroup G := sInf {U | U.Normal ∧ IsOpen (U : Set G) ∧ (∃ e, U.index = 2 ^ e) ∧ I ⊆ U}
section
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] (x y : Ω)
abbrev AuxiliaryObject₇ := Ω ≃ₐ[ℚ⟮x, y⟯] Ω
def Im : Set (AuxiliaryObject₇ x y) := {γ | ∃ O : ValuationSubring Ω, 2⁻¹ ∈ O ∧ x ∈ O ∧ y ∈ O ∧ ∀ z ∈ O, O.valuation (γ z - z) < 1}
def OverInertiaAwayFromTwo : Set (AuxiliaryObject₇ x y) := {γ | ∃ O : ValuationSubring Ω, 2⁻¹ ∈ O ∧ ∀ z ∈ O, IsAlgebraic ℚ z → O.valuation (γ z - z) < 1}
def GeometricProTwoKernel : Subgroup (AuxiliaryObject₇ x y) := (MaxProPUnramifiedKernel ℚ⟮x, y⟯ {V | ∀ z ∈ V, z.1 ≠ x} 2).map (Ge ℚ⟮x, y⟯).subtype
variable {x y} (S N : Subgroup (AuxiliaryObject₇ x y)) (V : ValuationSubring Ω)
def IsModelSectionPreimage : Prop := IsClosed (S : Set (AuxiliaryObject₇ x y)) ∧ S ⊓ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y) = MaxProTwoQuotientKernel (Im x y) ∧ S ⊔ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y) = ⊤
def IsRationalSectionPreimage : Prop := IsClosed (S : Set (AuxiliaryObject₇ x y)) ∧ S ⊓ Ge ℚ⟮x, y⟯ = GeometricProTwoKernel x y ∧ S ⊔ Ge ℚ⟮x, y⟯ = ⊤ ∧ ∀ γ ∈ S, γ ∈ OverInertiaAwayFromTwo x y → ∀ u ∈ Ge ℚ⟮x, y⟯, γ * u * γ⁻¹ * u⁻¹ ∈ GeometricProTwoKernel x y
def Lo (e : V →+* PadicAlgCl 2) : Prop := (∀ z, e z = 0 ↔ V.valuation z < 1) ∧ ∀ σ : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2, ∃ γ ∈ S, ∀ z : V, ∃ h : γ z ∈ V, e ⟨γ z, h⟩ = σ (e z)
def PreservesPlaceModuloSubgroup : Prop := ∀ γ ∈ S, ∃ n ∈ N, ∀ z ∈ V, (γ * n) z ∈ V
variable (x y) in
def LiesOverPoint₂ (c d : ℚ) : Prop := IsPlaceTrivialOnConstants ℚ V ∧ V.valuation (x - c) < 1 ∧ V.valuation (y - d) < 1
variable (x y) in
def LiesOverPoleOrIntegralPoint : Prop := IsPlaceTrivialOnConstants ℚ V ∧ x ∉ V ∨ ∃ (c d : ℚ) (k : ℕ), c.den * d.den ∣ 2 ^ k ∧ LiesOverPoint₂ x y V c d
end
def ForAllEllipticFunctionFields (a b : ℤ) (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω], Ω → Ω → Prop) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (x y : Ω),
  Transcendental ℚ x → Algebra.IsAlgebraic ℚ⟮x, y⟯ Ω → y ^ 2 = x * (x ^ 2 + a * x + b) → T Ω x y
def LawOnModelAwayFromTwo (a b : ℤ) : Prop := ForAllEllipticFunctionFields a b fun _ _ _ x y => ∀ S V e, IsModelSectionPreimage S → Lo S V e → LiesOverPoleOrIntegralPoint x y V ∧ PreservesPlaceModuloSubgroup S (MaxProTwoQuotientKernel (Im x y)) V
def SectionLawOverRat (a b : ℤ) : Prop := ForAllEllipticFunctionFields a b fun _ _ _ x y => ∀ S V e, IsRationalSectionPreimage S → Lo S V e → LiesOverPoleOrIntegralPoint x y V ∧ PreservesPlaceModuloSubgroup S (GeometricProTwoKernel x y) V
def CMCurveSectionPointOrCusp : Prop := LawOnModelAwayFromTwo 0 8
def MainSectionStatementOverRat : Prop := SectionLawOverRat 0 8
def HoldsAtIntegralPoints (P : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {x y : Ω}, Subgroup (AuxiliaryObject₇ x y) → Prop) : Prop := ∀ c d : ℤ, d ^ 2 = c ^ 3 + 8 * c → ¬ ForAllEllipticFunctionFields 0 8 fun _ _ _ x y => ∀ (S : Subgroup (AuxiliaryObject₇ x y)) V e, P S → Lo S V e → ¬ LiesOverPoint₂ x y V c d
def MM : Prop := HoldsAtIntegralPoints IsModelSectionPreimage
def IntegralPointExamples : Prop := HoldsAtIntegralPoints IsRationalSectionPreimage
def ReductionFinalStatement : Prop := {c : ℚ | ∃ d, d ^ 2 = c ^ 3 + 8 * c}.Infinite
end ProPGrothendieck.ProTwoSectionsEllipticCurve
