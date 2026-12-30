import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statement

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
abbrev Q2 := PadicAlgCl 2
def I0 (κ : Type) [Field κ] [Algebra ℚ κ] : Set (κ ≃ₐ[ℚ] κ) := {γ | ∃ O : ValuationSubring κ, 2⁻¹ ∈ O ∧ ∀ z ∈ O, O.valuation (γ z - z) < 1}
section
variable (Λ : IntermediateField ℚ_[2] Q2)
def RootsLieInSubfield (a : Q2) : Prop := a ≠ 0 ∧ ∀ (n : ℕ) z, z ^ 2 ^ n = a → z ∈ Λ
def NormalWithThreeQuadraticSubfields (c : Q2 ≃ₐ[ℚ_[2]] Q2) : Prop := (∀ σ : Q2 ≃ₐ[ℚ_[2]] Q2, ∀ z ∈ Λ, σ z ∈ Λ) ∧ (∀ z ∈ Λ, ∀ k : ℚ_[2], z ^ 2 = algebraMap _ _ k → ∃ (i j : ℕ) (w : ℚ_[2]), k = (-1) ^ i * 2 ^ j * w ^ 2) ∧
  ∀ z ∈ Λ, c (c z) = z ∧ (z ^ 2 = -1 → c z = -z)
def ContainsRootsOfGlobalUnits : Prop := (∃ c, NormalWithThreeQuadraticSubfields Λ c) ∧ ∃ F ≤ Λ.toSubfield, ∀ z (k : ℕ), z ^ 2 ∈ F → IsIntegral ℤ (2 ^ k * z) → IsIntegral ℤ (2 ^ k / z) → z ∈ F
def DyadicAutomorphismCondition (c : Q2 ≃ₐ[ℚ_[2]] Q2) (θ : Q2) : Prop := NormalWithThreeQuadraticSubfields Λ c ∧ θ ^ 4 = 2 ∧ c θ = -θ ∧ RootsLieInSubfield Λ (-1) ∧ RootsLieInSubfield Λ θ ∧ RootsLieInSubfield Λ (1 + θ) ∧ RootsLieInSubfield Λ (1 - θ) ∧ ∀ a b, (RootsLieInSubfield Λ a → RootsLieInSubfield Λ b → RootsLieInSubfield Λ (a * b) ∧ RootsLieInSubfield Λ (a / b)) ∧ (RootsLieInSubfield Λ (a ^ 2) → RootsLieInSubfield Λ a)
end
def IsNearEvenPowers (θ ρ : Q2) : Prop := ∀ ε > 0, ∃ b : ℤ, ‖ρ - ((1 + θ) / (1 - θ)) ^ (2 * b)‖ < ε
def SquareRootsStatement : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω] (I : Set (Ω ≃ₐ[k] Ω)), (∀ g, ∀ γ ∈ I, g * γ * g⁻¹ ∈ I) → ∀ z, z ^ 2 ∈ fixedField (MaxProTwoQuotientKernel I) → (∀ γ ∈ I, γ z = z) → z ∈ fixedField (MaxProTwoQuotientKernel I)
def SurjectivityStatement : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (I : Set G) (D : Subgroup G), IsClosed (D : Set G) →
  (∀ U : Subgroup G, IsOpen (U : Set G) → U.index = 2 → I ⊆ U → ¬ D ≤ U) → ∀ g, ∃ d ∈ D, d⁻¹ * g ∈ MaxProTwoQuotientKernel I
def InertiaFixesRootsOfUnits : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (γ : Ω ≃+* Ω) z, 2⁻¹ ∈ O → z ∈ O → z⁻¹ ∈ O → O.valuation (γ z - z) < 1 → γ (z ^ 2) = z ^ 2 → γ z = z
def ForAllRationalAlgebraFields (T : ∀ (κ : Type) [Field κ] [Algebra ℚ κ], Prop) : Prop := ∀ (κ : Type) [Field κ] [Algebra ℚ κ] [IsAlgClosure ℚ κ], T κ
def Q0 : Prop := ForAllRationalAlgebraFields fun κ _ _ => ∀ U : Subgroup (κ ≃ₐ[ℚ] κ), IsOpen (U : Set (κ ≃ₐ[ℚ] κ)) → U.index = 2 → I0 κ ⊆ U → ∃ z : κ, z ^ 2 ∈ ({-1, 2, -2} : Set κ) ∧ ∀ γ, γ ∈ U ↔ γ z = z
def NoSquaresStatement : Prop := (∀ (i j : ℕ) (w : ℚ_[2]), w ^ 2 = (-1) ^ i * 2 ^ j → Even i ∧ Even j) ∧ ∀ z : Q2, z ^ 2 ∈ ({-1, 2, -2} : Set Q2) → ∃ σ : Q2 ≃ₐ[ℚ_[2]] Q2, σ z = -z
def LA : Prop := ForAllRationalAlgebraFields fun κ _ _ => ∀ ι : κ →+* Q2, ContainsRootsOfGlobalUnits (adjoin ℚ_[2] (ι '' fixedField (MaxProTwoQuotientKernel (I0 κ))))
def DyadicConstantsStatement : Prop := ∀ a b, ForAllEllipticFunctionFields a b fun Ω _ _ x y => ∃ r : AuxiliaryObject₇ x y →* (algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω), Continuous r ∧ Function.Surjective r ∧ (∀ γ z, (r γ z : Ω) = γ z) ∧ OverInertiaAwayFromTwo x y = r ⁻¹' I0 _ ∧ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y) = (MaxProTwoQuotientKernel (I0 _)).comap r
def SectionLocalizedAtTwo : Prop := ∀ a b, ForAllEllipticFunctionFields a b fun _ _ _ x y => ∀ (S : Subgroup (AuxiliaryObject₇ x y)) V e, IsClosed (S : Set (AuxiliaryObject₇ x y)) → Lo S V e → (∀ z, IsAlgebraic ℚ z → z ∈ V) ∧ ∀ γ, ∃ δ ∈ S, (∀ z ∈ V, δ z ∈ V) ∧ δ⁻¹ * γ ∈ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y)
def ValuesLieInSubfield : Prop := ∀ a b, ForAllEllipticFunctionFields a b fun _ _ _ x y => ∀ (S : Subgroup (AuxiliaryObject₇ x y)) V e, IsModelSectionPreimage S → Lo S V e → ∃ Λ, ContainsRootsOfGlobalUnits Λ ∧ ∀ z : V, (z.1 ∈ ℚ⟮x, y⟯ → e z ∈ (⊥ : IntermediateField ℚ_[2] Q2)) ∧ (z.1 ∈ fixedField (MaxProTwoQuotientKernel (Im x y)) → e z ∈ Λ)
def LR : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (V : ValuationSubring Ω) (e : V →+* Q2) (f : Polynomial V) z, f.Monic → f.eval₂ e z = 0 → ∃ w, f.eval w = 0 ∧ e w = z
def CoveringStatement : Prop := ForAllEllipticFunctionFields 0 8 fun _ _ _ x y => ∀ (n : ℕ) z G, 2 * G ^ 4 = x ^ 2 * (1 - G ^ 2) → z ^ 2 ^ n = 1 + G → z ∈ fixedField (MaxProTwoQuotientKernel (Im x y))
def AuxiliaryReductionStatement : Prop := ∀ Λ, ContainsRootsOfGlobalUnits Λ → ∃ c θ, DyadicAutomorphismCondition Λ c θ
def ForAllDyadicFieldData (T : IntermediateField ℚ_[2] Q2 → (Q2 ≃ₐ[ℚ_[2]] Q2) → Q2 → Prop) : Prop := ∀ Λ c θ, DyadicAutomorphismCondition Λ c θ → T Λ c θ
def DyadicCoordinatesAndNorms : Prop := ∀ θ : Q2, θ ^ 4 = 2 → (∀ a, a ∈ ℚ_[2]⟮θ ^ 2⟯ ↔ ∃ p q : ℚ_[2], a = p • 1 + q • θ ^ 2) ∧ (∀ a, a ∈ ℚ_[2]⟮θ⟯ ↔ ∃ A ∈ ℚ_[2]⟮θ ^ 2⟯, ∃ B ∈ ℚ_[2]⟮θ ^ 2⟯, a = A + θ * B) ∧
  (∀ p q : ℚ_[2], ‖p • 1 + q • θ ^ 2‖ = max ‖p‖ (‖q‖ * ‖θ‖ ^ 2)) ∧ ‖θ‖ ^ 4 = 2⁻¹ ∧ ∀ ε > 0, ∃ n : ℕ, ∀ u ∈ ℚ_[2]⟮θ⟯, ‖u‖ = 1 → ‖u ^ 2 ^ n - 1‖ < ε
def V1 : Prop := ForAllDyadicFieldData fun Λ _ θ => ∀ z ∈ Λ, (z ^ 2 ∈ ℚ_[2]⟮θ ^ 2⟯ → ∃ (i j k : ℕ), ∃ w ∈ ℚ_[2]⟮θ ^ 2⟯, z ^ 2 = (-1) ^ i * (θ ^ 2) ^ j * (1 - θ ^ 2) ^ k * w ^ 2) ∧
  (z ^ 2 ∈ ℚ_[2]⟮θ⟯ → ∃ (i j k l : ℕ), ∃ w ∈ ℚ_[2]⟮θ⟯, z ^ 2 = (-1) ^ i * θ ^ j * (1 + θ) ^ k * (1 - θ) ^ l * w ^ 2)
def PowersOfTwoAndUnitLimits : Prop := ForAllDyadicFieldData fun Λ c θ => (∀ a : ℚ_[2], RootsLieInSubfield Λ (algebraMap _ _ a) → ∃ k : ℤ, a = 2 ^ k ∨ a = -2 ^ k) ∧ ∀ z ∈ ℚ_[2]⟮θ⟯, RootsLieInSubfield Λ z → IsNearEvenPowers θ ((z / c z) ^ 2)
def ZerosStatement₂ : Prop := ∀ (θ G : Q2) (p q : ℚ_[2]), θ ^ 4 = 2 → G = θ * (p • 1 + q • θ ^ 2) → 4 * p * q + (p ^ 2 - 2 * q ^ 2) ^ 2 = 0 → IsNearEvenPowers θ ((1 + G) / (1 - G)) → p = -q ∧ (q = 0 ∨ q ^ 2 = 4)
def ForAllDyadicParameters (T : ℚ_[2] → Prop) : Prop := ForAllDyadicFieldData fun Λ _ _ => ∀ x y : ℚ_[2], y ^ 2 = x * (x ^ 2 + 8) → (∀ G : Q2, 2 * G ^ 4 = x ^ 2 • (1 - G ^ 2) → RootsLieInSubfield Λ (1 + G)) → T x
def A0 : Prop := ForAllDyadicParameters fun x => ∃ s, x = s ^ 2 ∨ x = 2 * s ^ 2
def A1 : Prop := ForAllDyadicParameters fun x => ∀ s, x = s ^ 2 → x = 0 ∨ x = 1
def A2 : Prop := ForAllDyadicParameters fun x => ∀ s, x = 2 * s ^ 2 → x = 0 ∨ x = 8
def GroupOfPlaceOverPoint : Prop := ∀ a b, b * (a ^ 2 - 4 * b) ≠ 0 → ForAllEllipticFunctionFields a b fun _ _ _ x y => ∀ (c d : ℚ) (k : ℕ), c.den * d.den ∣ 2 ^ k → (d ^ 2 = c * (c ^ 2 + a * c + b) → ∃ V, LiesOverPoint₂ x y V c d) ∧ ∀ V, LiesOverPoint₂ x y V c d → ∃ (e : _) (D : Subgroup (AuxiliaryObject₇ x y)),
  (∀ γ, γ ∈ D ↔ ∀ z ∈ V, γ z ∈ V) ∧ IsClosed (D : Set (AuxiliaryObject₇ x y)) ∧ Lo D V e ∧ D ⊔ Ge ℚ⟮x, y⟯ = ⊤ ∧ D ⊓ Ge ℚ⟮x, y⟯ ≤ GeometricProTwoKernel x y ∧ ∀ γ ∈ D, γ ∈ OverInertiaAwayFromTwo x y → γ ∈ Im x y
def SectionsOverRatToModelPreliminary : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (x y : Ω) [IsGalois ℚ⟮x, y⟯ Ω] (D : Subgroup (AuxiliaryObject₇ x y)), IsClosed (D : Set (AuxiliaryObject₇ x y)) → D ⊔ Ge ℚ⟮x, y⟯ = ⊤ → GeometricProTwoKernel x y ≤ MaxProTwoQuotientKernel (Im x y) ∧
  (∀ U : Subgroup (AuxiliaryObject₇ x y), U.Normal → IsOpen (U : Set (AuxiliaryObject₇ x y)) → (∃ e, U.index = 2 ^ e) → (∀ γ ∈ D, γ ∈ OverInertiaAwayFromTwo x y → γ ∈ U) → D ⊓ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y) ≤ U) ∧ ((∀ γ ∈ D, γ ∈ OverInertiaAwayFromTwo x y → γ ∈ MaxProTwoQuotientKernel (Im x y)) → IsModelSectionPreimage (D ⊔ MaxProTwoQuotientKernel (Im x y)))
def SubfieldExists : Prop := ∀ a b, ¬ ForAllEllipticFunctionFields a b fun _ _ _ _ _ => False
def ReductionImplications : Prop := (SquareRootsStatement → SurjectivityStatement → InertiaFixesRootsOfUnits → Q0 → NoSquaresStatement → LA) ∧ (SurjectivityStatement → Q0 → NoSquaresStatement → DyadicConstantsStatement → SectionLocalizedAtTwo) ∧ (LA → DyadicConstantsStatement → SectionLocalizedAtTwo → ValuesLieInSubfield) ∧ (SquareRootsStatement → InertiaFixesRootsOfUnits → CoveringStatement) ∧ (NoSquaresStatement → DyadicCoordinatesAndNorms → V1) ∧ (DyadicCoordinatesAndNorms → V1 → PowersOfTwoAndUnitLimits) ∧ (DyadicCoordinatesAndNorms → ZerosStatement₂) ∧ (NoSquaresStatement → PowersOfTwoAndUnitLimits → A1) ∧ (NoSquaresStatement → DyadicCoordinatesAndNorms → V1 → PowersOfTwoAndUnitLimits → ZerosStatement₂ → A2) ∧
  (SectionLocalizedAtTwo → ValuesLieInSubfield → LR → CoveringStatement → AuxiliaryReductionStatement → A0 → A1 → A2 → CMCurveSectionPointOrCusp) ∧ (DyadicConstantsStatement → GroupOfPlaceOverPoint) ∧ (GroupOfPlaceOverPoint → SectionsOverRatToModelPreliminary → SubfieldExists → MM)
end ProPGrothendieck.ProTwoSectionsEllipticCurve
