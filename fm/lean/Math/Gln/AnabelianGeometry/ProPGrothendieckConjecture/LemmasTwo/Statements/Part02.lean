import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open scoped MvPowerSeries.WithPiTopology Classical
def E1 : Prop := ForallLocalTripods fun p _ _ _ K Ω P _ _ _ _ _ _ _ _ X _ Y => IsFreeLoopCase Y → LocalExtensionCondition X → ∃ (O : OpenSubgroup P) (h : ℕ) (l : O →* PadicCoordinateGroup p h) (i : Fin 3 → Y.D →* O) (s : Fin 3 → Fin 2 ↪ Fin h) (β : Fin h → O) (𝓖 : Filter (PadicCoordinateGroup p h →* ℂ_[p])), Continuous l ∧ FiniteOrderCharactersOffWalls 𝓖 ∧
  (∀ j, (∃ a, ∀ d, (i j d).1 = a * Y.i d * a⁻¹) ∧ l (i j (Y.c 0))⁻¹ = ofAdd (Pi.single (s j 0) 1) ∧ l (i j (Y.c 1)) = ofAdd (Pi.single (s j 1) 1) ∧ ∀ k ≠ j, ∃ t, s k t ∉ Set.range (s j)) ∧
  (∀ f ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O), ∀ y, f y = ∑ t, zC p ((l y).toAdd t) * f (β t)) ∧ (∃ f ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, f (i 0 (Y.c 1)) ≠ 0) ∧
  (∀ᶠ e in 𝓝 1, ∃ (c : O →* O) (M : PadicCoordinateGroup p h →* PadicCoordinateGroup p h) (w : Fin h → ℤ_[p]), Continuous c ∧ (∀ x : O, ActionSendsTo X e x (c x)) ∧ Continuous M ∧ Function.Injective M ∧ l.comp c = M.comp l ∧ ‖w‖ < 1 ∧
    ∀ j t, M (ofAdd (Pi.single (s j t) 1)) = ofAdd (Pi.single (s j t) (cy p K Ω (X.π e) : ℤ_[p]) + w)) ∧
  ∀ χ, IsUniversalCharacter₃ χ → ∀ t, ∃ d ∈ ContinuousTwistedCocycles (χ.comp l), (∀ y, MvPowerSeries.constantCoeff (d y) = (l y).toAdd t) ∧ ∃ (f : Fin 2 → O → MvPowerSeries (Fin h) ℤ_[p]), (∃ c ≠ (0 : MvPowerSeries (Fin h) ℤ_[p]), f 0 - f 1 = c • d) ∧
    ∀ k, f k ∈ ContinuousTwistedCocycles (χ.comp l) ∧ ∀ᶠ ω in 𝓖, ∀ v : _ →+* ℂ_[p], Continuous v → v.toMonoidHom.comp χ = ω → ∀ᶠ e in 𝓝 1, ∃ μ, IsEigenclass₂ X (ω.comp l) (v ∘ f k) e μ
def OfE : Prop := (TwoKummerClasses → SeveralTripodsClaim → E1) ∧ (RatioOftenRootOfUnity → PI → LocalGroupNonscalarOnTripod → E1 → ThirdTripodClaim)
end ProPGrothendieck.MotivicMarkedExtensions.G
