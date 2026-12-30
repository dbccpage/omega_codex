import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.Statement

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
open scoped commutatorElement
section
variable {p : ℕ} [Fact p.Prime] {K P E P₀ E₀ B : Type} [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group P₀] [TopologicalSpace P₀] [Group E₀] [TopologicalSpace E₀] [Group B] [TopologicalSpace B]
  (ε : ℕ → K) (a : (K ≃ₐ[ℚ] K) → ℤ_[p]) {χ : B →* ℤ_[p]ˣ}
def IsContinuousCyclotomicCocycle : Prop := Continuous a ∧ ∀ g h, a (g * h) = a g + cy p ℚ K g * a h
def IsLocalKummerCocycle (l : ℕ) [Fact l.Prime] (x : ℚ_[l]) : Prop := x ≠ 0 ∧ ∃ ι : K →+* PadicAlgCl l, ∀ n, ∃ y, y ^ p ^ n = algebraMap _ (PadicAlgCl l) x ∧
  ∀ (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (g : K ≃ₐ[ℚ] K), (∀ z, ι (g z) = σ (ι z)) → σ y = ι (ε n) ^ (a g).appr n * y
def IsUnramifiedCocycleAt (l : ℕ) : Prop := ∀ w : Ideal (𝓞 K), w.IsMaximal → (l : 𝓞 K) ∈ w → ∀ g ∈ w.inertia (K ≃ₐ[ℚ] K), a g = 0
def IsCuspAdditionAtSection (M : Mx χ 0 4 P E) {M₀ : Mx χ 0 3 P₀ E₀} {d : B →* E₀} (A : AddedCusp M₀ d P E) : Prop := PreservesCusps M₀ ∧ Continuous d ∧ (∀ g, M₀.π (d g) = g) ∧ A.N.S = M.S ∧ A.N.j = M.j ∧ A.N.π = M.π
variable (X : MovingFourthPointWithInvolution χ)
def IsEigenHomomorphism (θ : ℂ_[p]) (w : X.P → ℂ_[p]) : Prop := ContinuousOn w X.Φ.N ∧ ∀ n ∈ X.Φ.N, w (X.Φ.x (ofAdd 1) * n * (X.Φ.x (ofAdd 1))⁻¹) = θ * w n ∧ ∀ m ∈ X.Φ.N, w (n * m) = w n + w m
def AreIndependentCuspMovers (g h : X.E) : Prop := (∀ e ∈ ({g, h} : Set _), χ (X.M.π e) = 1 ∧ ⁅e, X.M.j (X.Φ.y (ofAdd 1))⁆ ∈ X.K2) ∧ ∃ θ w w' n n', θ ^ p = 1 ∧ IsEigenHomomorphism X θ w ∧ IsEigenHomomorphism X θ⁻¹ w' ∧
  X.M.j n = ⁅g, X.M.j (X.Φ.x (ofAdd 1))⁆ ∧ X.M.j n' = ⁅h, X.M.j (X.Φ.x (ofAdd 1))⁆ ∧ w n * w' n' ≠ w' n * w n'
end
variable (p : ℕ) [Fact p.Prime]
def CyclotomicCocycleAlgebraicPoint : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (ε : ℕ → K) (a : _ → ℤ_[p]) x, p ≠ 2 → IsCompatiblePrimitiveRootSystem₅ p ε → IsContinuousCyclotomicCocycle a → (∀ᶠ l in atTop, l.Prime → IsUnramifiedCocycleAt a l) → (∀ (l : ℕ) [Fact l.Prime], l ≠ p → (∃ y, IsLocalKummerCocycle ε a l y) ∨ IsUnramifiedCocycleAt a l) → IsLocalKummerCocycle ε a p x → IsAlgebraic ℚ x
def CrossRatioCocycle₂ : Prop := ForAllFourCuspExtensions p fun _ _ _ _ _ _ _ _ _ M ε => ∃ a : _ → ℤ_[p], IsContinuousCyclotomicCocycle a ∧ (∀ e, (∀ q, Commute e (M.j q)) → a (M.π e) = 0) ∧ ∀ (l : ℕ) [Fact l.Prime] (x : ℚ_[l]), IsFourPuncturedLineGroup M ε _ x → IsLocalKummerCocycle ε a l x
def LocallyGeometricPointAlgebraic : Prop := A0 p fun _ _ _ t S _ _ x => IsUnramifiedOrPointAwayFromP p t S → IsAlgebraic ℚ x
def IndependenceOfFieldAndEmbedding : Prop := ForAllFourCuspExtensions p fun K _ _ _ _ _ _ _ _ M ε => ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed F] (x : k) (u : F) (ι : K →+* F), IsFourPuncturedLineGroup M ε k x → Transcendental k u → Algebra.IsAlgebraic k⟮u⟯ F → ∃ h, IsFourPuncturedLineMap M ε k x u ι h
def ExistsCuspFilling : Prop := ForAllFourCuspExtensions p fun K P E _ _ _ _ _ _ M _ => ∃ (P₀ E₀ : Type) (_ : Group P₀) (_ : TopologicalSpace P₀) (_ : Pf P₀) (_ : Group E₀) (_ : TopologicalSpace E₀) (_ : Pf E₀) (M₀ : Mx (cy p ℚ K) 0 3 P₀ E₀) (d : _) (A : AddedCusp M₀ d P E), IsCuspAdditionAtSection M A
def BaseChangeOfConstants₂ : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] [Field F] [Algebra k F] [IsAlgClosed F] (t : Ω) (u : F) (θ : Ω →+* F), Nonempty (k →+* PadicAlgCl p) → θ t = u → Transcendental k u →
  Algebra.IsAlgebraic ℚ⟮t⟯ Ω → Algebra.IsAlgebraic k⟮u⟯ F → ∃ r : (F ≃ₐ[k⟮u⟯] F) →* (Ω ≃ₐ[ℚ⟮t⟯] Ω), Continuous r ∧ (∀ γ z, θ (r γ z) = γ (θ z)) ∧ (Ge k⟮u⟯).map r = Ge ℚ⟮t⟯ ∧
    ∀ (f : ℚ⟮t⟯) (f' : k⟮u⟯) (s : Ge k⟮u⟯) (s' : Ge ℚ⟮t⟯), θ f = f' → f ≠ 0 → r s = s' → (s ∈ MaxProPUnramifiedKernel _ {W | W.valuation f' ≠ 1} p ↔ s' ∈ MaxProPUnramifiedKernel _ {W | W.valuation f ≠ 1} p)
def ForAllFilledExtensions (T : ∀ (K P E P₀ E₀ Ω F : Type) [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group P₀] [TopologicalSpace P₀] [Group E₀] [TopologicalSpace E₀] [Field Ω] [Algebra ℚ Ω] [Field F] [Algebra ℚ_[p] F]
    (_ : Mx (cy p ℚ K) 0 4 P E) (_ : Mx (cy p ℚ K) 0 3 P₀ E₀) (_ : (K ≃ₐ[ℚ] K) →* E₀) (_ : ℚ_[p]) (t : Ω) (u : F), (Ω →+* F) → ((F ≃ₐ[ℚ_[p]⟮u⟯] F) →* E) → (((Ω ≃ₐ[ℚ⟮t⟯] Ω) →* E₀) → Prop) → Prop) : Prop :=
  ForAllFourCuspExtensions p fun K P E _ _ _ _ _ _ M ε => ∀ (P₀ E₀ Ω F : Type) [Group P₀] [TopologicalSpace P₀] [Pf P₀] [Group E₀] [TopologicalSpace E₀] [Pf E₀] [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] [Field F] [Algebra ℚ_[p] F] [IsAlgClosed F]
    (M₀ : Mx (cy p ℚ K) 0 3 P₀ E₀) d (A : AddedCusp M₀ d P E) x (t : Ω) (u : F) (ι : K →+* Ω) (θ : Ω →+* F) h, IsCuspAdditionAtSection M A → x ≠ 0 → x ≠ 1 → θ t = u → Transcendental ℚ_[p] u → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → Algebra.IsAlgebraic ℚ_[p]⟮u⟯ F →
    IsFourPuncturedLineMap M ε _ x u (θ.comp ι) h → T K P E P₀ E₀ Ω F M M₀ d x t u θ h fun j => Continuous j ∧ Function.Surjective j ∧ j.ker = ThricePuncturedProPKernel p t ∧ (∀ γ z, ι (M₀.π (j γ) z) = γ (ι z)) ∧ ∀ γ γ', (∀ z, θ (γ' z) = γ (θ z)) → j γ' = A.f (h γ)
def LocalMapExtends : Prop := ForAllFilledExtensions p fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J => ∃ j, J j
def SectionAndItsPoint : Prop := ForAllFilledExtensions p fun _ _ _ _ _ _ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ M M₀ d x t u θ _ J => ∀ j N, J j → IsUnramifiedAwayFrom M N → ∀ W : ValuationSubring F, IsPlaceTrivialOnConstants ℚ_[p] W → W.valuation (u - algebraMap _ F x) < 1 → ∃ e, IsPadicPlaceAtPoint t (W.comap θ) e x ∧
  (∃ φ : PadicAlgCl p →ₐ[ℚ_[p]] F, ∀ y, W.valuation (θ y.1 - φ (e y)) < 1) ∧ ∃ q, ∀ S, (∀ γ, γ ∈ S ↔ M₀.j q * j γ * (M₀.j q)⁻¹ ∈ d.range) → IsAlmostUnramifiedSectionPreimage p t S ∧ LocalGaloisElements t (W.comap θ) e ⊆ S
def RationalLineExists : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (ε : ℕ → K) (q : ℚ), p ≠ 2 → IsCompatiblePrimitiveRootSystem₅ p ε → q ≠ 0 → q ≠ 1 → ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (M : Mx (cy p ℚ K) 0 4 P E), PreservesCusps M ∧ IsFourPuncturedLineGroup M ε _ q
def RationalLineUnramifiedOutside : Prop := ForAllFourCuspExtensions p fun _ _ _ _ _ _ _ _ _ M ε => ∀ q : ℚ, IsFourPuncturedLineGroup M ε _ q → ∃ N, IsUnramifiedAwayFrom M N
def LC : Prop := ForAllFourCuspExtensions p fun _ _ _ _ _ _ _ _ _ M ε => ∀ q : ℚ, IsFourPuncturedLineGroup M ε _ q → ∀ (l : ℕ) [Fact l.Prime], IsFourPuncturedLineGroup M ε _ (q : ℚ_[l])
def IndependentMoversOnSlopeCharacters : Prop := ForallMovingPointData fun _ _ _ _ _ _ X => ∀ g h, AreIndependentCuspMovers X g h → ∀ᶠ β in atTop, ∀ᶠ m in atTop, ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m → X.SquaresOfActionsDoNotCommute ψ g h
def LocalMoversAtSixthRootOfUnity : Prop := A0 p fun _ _ _ t _ V e x => x ^ 2 - x + 1 = 0 → ∀ X j, ArisesFromFunctionField (p := p) (t := t) X j → ∃ g ∈ LocalGaloisElements t V e, ∃ h ∈ LocalGaloisElements t V e, AreIndependentCuspMovers X (j g) (j h)
def SectionComparisonAtAlgebraicPoints : Prop := A0 p fun _ _ _ t S V e x => IsAlgebraic ℚ x → ∀ X j S', ArisesFromFunctionField (p := p) (t := t) X j → (∀ γ, γ ∈ S' ↔ ∀ y ∈ V, γ y ∈ V) → ∀ g ∈ LocalGaloisElements t V e, ∀ h ∈ LocalGaloisElements t V e, cy p ℚ _ (X.M.π (j g)) = 1 → cy p ℚ _ (X.M.π (j h)) = 1 →
  ∃ᶠ β in atTop, ∀ᶠ m in atTop, ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m → X.SquaresOfActionsDoNotCommute ψ (j g) (j h) → IsNearSubgroup X j S S' fun n => ∃ c : ℂ_[p], X.LiftActsBy ψ n (c • 1)
def AlgebraicPointRationalityVariant : Prop := A0 p fun _ _ _ t S V _ x => IsAlgebraic ℚ x → ∀ X j S', ArisesFromFunctionField (p := p) (t := t) X j → (∀ γ, γ ∈ S' ↔ ∀ y ∈ V, γ y ∈ V) → IsNearSubgroup X j S S' (· ∈ X.K2) → ∃ q : ℚ, x = q
def AlgebraicPointsImplications : Prop := (CyclotomicCocycleAlgebraicPoint p → LocallyGeometricPointAlgebraic p) ∧ (BaseChangeOfConstants₂ p → LocalMapExtends p ∧ SectionAndItsPoint p ∧ LC p) ∧ (IndependentMoversOnSlopeCharacters → LocalMoversAtSixthRootOfUnity p → SectionComparisonAtAlgebraicPoints p → AlgebraicPointRationalityVariant p → Z6 p) ∧ (R2 p → Z6 p → LocallyGeometricPointAlgebraic p → S4 p) ∧ (R1 p → Z6 p → IndependenceOfFieldAndEmbedding p → ExistsCuspFilling p → LocalMapExtends p → SectionAndItsPoint p → E2 p) ∧
  (R2 p → Z6 p → CyclotomicCocycleAlgebraicPoint p → CrossRatioCocycle₂ p → ExistsCuspFilling p → LocalMapExtends p → SectionAndItsPoint p → RationalLineExists p → RationalLineUnramifiedOutside p → LC p → E2 p → E3 p) ∧ (CyclotomicCocycleAlgebraicPoint p → CrossRatioCocycle₂ p → RationalLineUnramifiedOutside p → LC p → E3 p → E4 p) ∧ (RationalLineExists p → RationalPointExamples p)
end ProPGrothendieck.FourPuncturedLine.Z
