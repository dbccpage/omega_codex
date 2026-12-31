import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (F : IntermediateField κ Ω) (A : Set Ω) (V : ValuationSubring Ω) (τ : Ω → Ω)
def IsInertiaOfPlace : Prop := ∀ z ∈ V, V.valuation (τ z - z) < 1
variable (κ) in
def ReductionFieldCondition : Prop := ∀ c, algebraMap κ Ω c ∈ V
def MaximalUnramifiedTwoExtension : Set Ω := fixedField (MaxProTwoQuotientKernel {γ : Ω ≃ₐ[F] Ω | ∃ V, ReductionFieldCondition κ V ∧ A ⊆ V ∧ IsInertiaOfPlace V γ})
def CommutesWithGaloisGroupOn (T : Set Ω) : Prop := ∀ δ : Ω ≃ₐ[F] Ω, ∀ z ∈ T, τ (δ z) = δ (τ z)
def PuncturedLineRing (t : Ω) (B : Finset κ) : Set Ω := insert t ((fun b => (t - algebraMap κ Ω b)⁻¹) '' B)
def KeepsConstantsAndFixes (t : Ω) (B : Finset κ) : Prop := τ '' Set.range (algebraMap κ Ω) = Set.range (algebraMap κ Ω) ∧ τ t = t ∧ ∀ b ∈ B, τ (algebraMap κ Ω b) = algebraMap κ Ω b
end
def ForAllFieldsWithElement (T : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], Ω → Prop) : Prop := ∀ (κ Ω : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] (t : Ω), Transcendental κ t → Algebra.IsAlgebraic κ⟮t⟯ Ω → T κ Ω t
def TM : Prop := ForAllFieldsWithElement fun κ Ω _ _ _ t => ∀ (F F' : IntermediateField κ Ω) (A A' : Set Ω), t ∈ F → F ≤ F' → F'.FG → (F' : Set Ω) ⊆ MaximalUnramifiedTwoExtension F A → (∀ V : ValuationSubring Ω, ReductionFieldCondition κ V → (A ⊆ V ↔ A' ⊆ V)) → A ⊆ F → MaximalUnramifiedTwoExtension F' A' = MaximalUnramifiedTwoExtension F A
def ExistsSeparatingRoot : Prop := ForAllFieldsWithElement fun κ Ω _ _ _ t => ∀ (F : IntermediateField κ Ω) V W, t ∈ F → F.FG → ReductionFieldCondition κ V → ReductionFieldCondition κ W → V ≠ ⊤ → W ≠ ⊤ → (∃ f ∈ F, f ∈ V ∧ f ∉ W) → ∃ z, z ^ 2 ∈ F ∧ (∃ δ : Ω ≃ₐ[F] Ω, IsInertiaOfPlace V δ ∧ δ z ≠ z) ∧ ∀ δ : Ω ≃ₐ[F] Ω,
  (IsInertiaOfPlace V δ → δ z = z → ∀ w, w ^ 2 ∈ F → δ w = w) ∧ ∀ O, ReductionFieldCondition κ O → IsInertiaOfPlace O δ → (∃ f ∈ F, f ∈ O ∧ f ∉ V) → (∃ f ∈ F, f ∈ O ∧ f ∉ W) → δ z = z
def ForAllFieldsWithAutomorphism (T : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], Ω → Finset κ → (Ω ≃+* Ω) → Prop) : Prop := ForAllFieldsWithElement fun κ Ω _ _ _ t => ∀ (B : Finset κ) (τ : Ω ≃+* Ω), KeepsConstantsAndFixes τ t B → T κ Ω t B τ
def L1 : Prop := ForAllFieldsWithAutomorphism fun κ Ω _ _ _ t B τ => ∀ z ∈ MaximalUnramifiedTwoExtension κ⟮t⟯ (PuncturedLineRing t B), τ z ∈ MaximalUnramifiedTwoExtension κ⟮t⟯ (PuncturedLineRing t B) ∧ (z ^ 2 ∈ κ⟮t⟯ → ∃ J ⊆ B, ∃ w ∈ κ⟮t⟯, z ^ 2 = (∏ b ∈ J, (t - algebraMap κ Ω b)) * w ^ 2)
def L2 : Prop := ForAllFieldsWithAutomorphism fun κ Ω _ _ _ t _ τ => ∀ O : ValuationSubring κ, (∀ c ∈ O, ∀ c', algebraMap κ Ω c' = τ (algebraMap κ Ω c) → O.valuation (c' - c) < 1) → ∃ (R : _) (δ : Ω ≃ₐ[κ⟮t⟯] Ω), SurfaceActionWeightCriterion.LiesOverGaussPoint O t R ∧ IsInertiaOfPlace R (τ ∘ δ)
def L3 : Prop := ForAllFieldsWithAutomorphism fun κ _ _ _ _ t B τ => ∀ (O : ValuationSubring κ) R, 2⁻¹ ∈ O → (∀ b ∈ B, b ∈ O ∧ ∀ b' ∈ B, (b - b')⁻¹ ∈ O) → SurfaceActionWeightCriterion.LiesOverGaussPoint O t R → IsInertiaOfPlace R τ → CommutesWithGaloisGroupOn κ⟮t⟯ τ (MaximalUnramifiedTwoExtension κ⟮t⟯ (PuncturedLineRing t B))
def L4 : Prop := ForAllFieldsWithAutomorphism fun κ Ω _ _ _ t B τ => (∀ z, ∃ n ≠ (0 : ℕ), (τ ^ n) z = z) → ∀ z ∈ MaximalUnramifiedTwoExtension κ⟮t⟯ (PuncturedLineRing t B), ∃ n : ℕ, ∀ δ : Ω ≃ₐ[κ⟮t⟯] Ω, (τ ^ 2 ^ n) (δ ((τ ^ 2 ^ n).symm z)) = δ z
def L5 : Prop := ForAllFieldsWithElement fun κ Ω _ _ _ t => ∀ (B : Finset κ) (F : IntermediateField κ Ω) (τ : Ω ≃+* Ω) T, T = MaximalUnramifiedTwoExtension κ⟮t⟯ (PuncturedLineRing t B) → 2 ≤ B.card → t ∈ F → F.FG → (F : Set Ω) ⊆ T → τ '' T = T → τ '' Set.range (algebraMap κ Ω) = Set.range (algebraMap κ Ω) → CommutesWithGaloisGroupOn F τ T →
  (∀ V, ReductionFieldCondition κ V → ¬ PuncturedLineRing t B ⊆ V → ∀ z ∈ T, τ z ∈ V ↔ z ∈ V) ∧ ((∀ z ∈ κ⟮t⟯, τ z = z) → ∀ z ∈ T, τ z = z)
def ForAllGoodReductionOffTwo (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω], Ω → Ω → Prop) : Prop := ∀ (a b : ℤ) (k : ℕ), b * (a ^ 2 - 4 * b) ∣ 2 ^ k → ForAllEllipticFunctionFields a b T
def DoublingCoveringAndLine {Ω : Type} [Field Ω] [Algebra ℚ Ω] (x y u : Ω) (B : Finset (algebraicClosure ℚ Ω)) (F : IntermediateField (algebraicClosure ℚ Ω) Ω) (T : Set Ω) : Prop := T = MaximalUnramifiedTwoExtension (algebraicClosure ℚ Ω)⟮u⟯ (PuncturedLineRing u B) ∧ Transcendental (algebraicClosure ℚ Ω) u ∧ Algebra.IsAlgebraic (algebraicClosure ℚ Ω)⟮u⟯ Ω ∧ B.card = 3 ∧ u ∈ F ∧ x ∈ F ∧ y ∈ F ∧ F.FG ∧ (F : Set Ω) ⊆ T ∧
  (∀ γ : AuxiliaryObject₇ x y, γ '' F = F ∧ γ '' T = T ∧ KeepsConstantsAndFixes ⇑(γ ^ 4) u B ∧ (γ ∈ Im x y → KeepsConstantsAndFixes γ u B) ∧ (γ ∈ GeometricProTwoKernel x y ↔ ∀ z ∈ T, γ z = z) ∧ (γ ∈ Ge _ → ∀ V, IsPlaceTrivialOnConstants ℚ V → x ∉ V → (∀ z ∈ F, γ z ∈ V ↔ z ∈ V) → γ u = u)) ∧
  (∀ V : ValuationSubring Ω, 2⁻¹ ∈ V → (x ∈ V ↔ PuncturedLineRing u B ⊆ V) ∧ ∀ b ∈ B, b.1 ∈ V ∧ ∀ b' ∈ B, (b - b').1⁻¹ ∈ V) ∧ ∀ (O : ValuationSubring (algebraicClosure ℚ Ω)) R, 2⁻¹ ∈ O → SurfaceActionWeightCriterion.LiesOverGaussPoint O x R → SurfaceActionWeightCriterion.LiesOverGaussPoint O u R
def DoublingCoveringStatement : Prop := ForAllGoodReductionOffTwo fun _ _ _ x y => ∃ u B F T, DoublingCoveringAndLine x y u B F T
def CentralizesGeometricGroup {Ω : Type} [Field Ω] [Algebra ℚ Ω] {x y : Ω} (γ : AuxiliaryObject₇ x y) : Prop := ∀ u ∈ Ge ℚ⟮x, y⟯, γ * u * γ⁻¹ * u⁻¹ ∈ GeometricProTwoKernel x y
def FirstCentralizerAuxiliary : Prop := ForAllGoodReductionOffTwo fun _ _ _ x y => ∀ u B F T, DoublingCoveringAndLine x y u B F T → ∀ γ : AuxiliaryObject₇ x y, CentralizesGeometricGroup γ ↔ CommutesWithGaloisGroupOn F γ T
def SecondCentralizerAuxiliary : Prop := ForAllGoodReductionOffTwo fun _ _ _ x y => ∀ γ : AuxiliaryObject₇ x y, CentralizesGeometricGroup γ → (γ ∈ Ge _ → γ ∈ GeometricProTwoKernel x y) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ V → x ∉ V → ∃ n ∈ GeometricProTwoKernel x y, ∀ z ∈ V, (γ * n) z ∈ V
def FirstGeometricGroupAuxiliary : Prop := ForAllGoodReductionOffTwo fun _ _ _ x y => ∀ γ ∈ OverInertiaAwayFromTwo x y, ∃ u ∈ Ge ℚ⟮x, y⟯, γ * u ∈ Im x y ∧ CentralizesGeometricGroup (γ * u)
def ReductionAuxStatement : Prop := ForAllGoodReductionOffTwo fun _ _ _ x y => ∀ D : Subgroup (AuxiliaryObject₇ x y), IsClosed (D : Set (AuxiliaryObject₇ x y)) → D ⊔ Ge _ = ⊤ → (∀ γ ∈ D, γ ∈ OverInertiaAwayFromTwo x y → CentralizesGeometricGroup γ) → ∀ γ ∈ D ⊓ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y), CentralizesGeometricGroup γ
def SecondGeometricGroupAuxiliary : Prop := ForAllGoodReductionOffTwo fun _ _ _ x y => ∀ V (c d : ℚ) (k : ℕ), c.den * d.den ∣ 2 ^ k → LiesOverPoint₂ x y V c d → ∀ γ ∈ OverInertiaAwayFromTwo x y, (∀ z ∈ V, γ z ∈ V) → CentralizesGeometricGroup γ
def ModelToRationalCurve : Prop := ∀ (a b : ℤ) (k : ℕ), b * (a ^ 2 - 4 * b) ∣ 2 ^ k → LawOnModelAwayFromTwo a b → SectionLawOverRat a b
def OfQ : Prop := (SquareRootsStatement → SurjectivityStatement → InertiaFixesRootsOfUnits → L1 → L3) ∧ (L1 → L4) ∧ (SquareRootsStatement → TM → ExistsSeparatingRoot → L5) ∧ (SquareRootsStatement → InertiaFixesRootsOfUnits → TM → DoublingCoveringStatement) ∧ (L5 → FirstCentralizerAuxiliary) ∧ (L5 → DoublingCoveringStatement → FirstCentralizerAuxiliary → SecondCentralizerAuxiliary) ∧ (InertiaFixesRootsOfUnits → L2 → L3 → DoublingCoveringStatement → FirstCentralizerAuxiliary → FirstGeometricGroupAuxiliary) ∧ (SectionsOverRatToModel → L4 → DoublingCoveringStatement → FirstCentralizerAuxiliary → ReductionAuxStatement) ∧ (GroupOfPlaceOverPoint → L1 → L2 → L3 → L5 → DoublingCoveringStatement → FirstCentralizerAuxiliary → SecondGeometricGroupAuxiliary) ∧
  (SectionLocalizedAtTwo → GroupOfPlaceOverPoint → SectionsOverRatToModel → SecondCentralizerAuxiliary → FirstGeometricGroupAuxiliary → ReductionAuxStatement → SecondGeometricGroupAuxiliary → ModelToRationalCurve) ∧ (GroupOfPlaceOverPoint → SubfieldExists → SecondGeometricGroupAuxiliary → IntegralPointExamples) ∧ (ModelToRationalCurve → CMCurveSectionPointOrCusp → MainSectionStatementOverRat)
end ProPGrothendieck.ProTwoSectionsEllipticCurve
