import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.FunctionsWithPoles

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open PowerSeries

structure TwistedRootModel (O Z B : Type) [CommRing O] [CommRing B] [Algebra O B] where
  (π : O) (p f N n : ℕ) (G : ℕ → Submodule O B) (F : B →ₐ[O] B) (t : B) (fr : Z ≃ Z) (ev : Z → (B →ₗ[O] O)) (rg : Z → Subalgebra O B) (ea eb : Fin n → B) (ps : Z → B) (al be : Z → O)
namespace TwistedRootModel
variable {O Z B : Type} (K : Type) [CommRing O] [Field K] [Algebra O K] [CommRing B] [Algebra O B] (M : TwistedRootModel O Z B)
def pe (z : Z) : ℕ := Function.minimalPeriod M.fr z
def HasLinearDegreeGrowthModUniformizer (c d : ℕ) (h : B) : Prop := ∀ m : ℕ, ∃ g ∈ M.G (d + c * m), algebraMap O B M.π ^ m ∣ h - g
def A (a : Z) : Subalgebra O B := ⨅ z : {z // z ≠ a}, M.rg z
def tau (n : ℕ) (T : Set Z) (L : ℕ) (h : B) : K := ∑ᶠ (z : Z) (_ : z ∉ T ∧ 0 < L ∧ M.pe z ∣ n * L), algebraMap O K ((M.al z ^ (n * L / M.pe z) + M.be z ^ (n * L / M.pe z)) * M.ev z h)
def ModelTraceSeries (n : ℕ) (T : Set Z) (h : B) : PowerSeries K := PowerSeries.mk fun L => tau K M n T L h
def IsModelLSeries (n : ℕ) (T : Set Z) (Λ : PowerSeries K) : Prop := coeff 0 Λ = 1 ∧ ∀ L : ℕ, (L : K) * coeff L Λ = coeff L (Λ * ModelTraceSeries K M n T 1)
def IsLinkedToModel (n C : ℕ) (a : Z) (D : FrobeniusSlopeData O K (M.A a) {z // z ≠ a}) (E : FunctionsWithPolesData O K (M.A a) {z // z ≠ a} B) : Prop := D.π = M.π ∧ D.p = M.p ∧ D.f = M.f * n ∧ E.N = M.N * n ∧ (∀ d h, h ∈ D.G d ↔ (h : B) ∈ M.G d) ∧
  (∀ h, E.ι h = h) ∧ (∀ h, E.F h = M.F^[n] h) ∧ (∀ h, (D.F h : B) = M.F^[n] h) ∧ (D.t : B) = M.t ∧ (∀ z, (D.fr z : Z) = M.fr^[n] z ∧ E.ev z = M.ev z ∧ E.rg z = M.rg z ∧ E.ps z = M.ps z ∧
    ∀ h, D.ev z h = M.ev z h) ∧ (∃ e : Fin D.n ≃ Fin M.n, ∀ x, (D.ea x : B) = M.ea (e x) ∧ (D.eb x : B) = M.eb (e x)) ∧ ∀ h k, E.lv h k ↔ ∃ c d, M.HasLinearDegreeGrowthModUniformizer c d h ∧ d + c + C ≤ D.q ^ k
def ModelRingsAndDegrees : Prop := (∀ z, 0 < M.pe z) ∧ (∀ n, {z | M.pe z = n}.Finite) ∧ ∀ n a, 0 < n → M.pe a ∣ n → ∃ C, (∃ D E, IsLinkedToModel K M n C a D E) ∧ ∀ D E, IsLinkedToModel K M n C a D E → C ≤ D.C → D.IsFrobeniusFilteredRing ∧ FunctionsWithPolesData.Fn D E ∧
  ∀ Δ δ g, ¬ D.w ∣ Δ → D.dg δ Δ → ∃ h ∈ D.G (D.C * (δ + 1)), ∃ u, (h : B) ∈ M.rg a ∧ M.ev a h = 0 ∧ D.w ∣ g - h - Δ * u
def TwistedRootProperties : Prop := 1 ≤ M.N ∧ ∀ z, M.ev z 1 = 1 ∧ M.al (M.fr z) = M.al z ∧ M.be (M.fr z) = M.be z ∧ M.al z ∣ M.be z ∧ Associated (M.al z * M.be z) (M.π ^ (M.N * M.pe z)) ∧
  {y | ∃ m ≥ 1, M.π * M.al z ^ (m * M.pe y) ∣ M.al z ^ (m * M.pe y) - M.al y ^ (m * M.pe z)}.Finite
def FixedPointLevelStatement : Prop := ∀ (n u v : ℕ) (η : ℚ) (T₁ : Finset Z), 0 < n → 0 < v → 0 < η → (∀ z, M.π ^ (u * M.N * M.pe z) ∣ M.al z ^ v) → (∀ z ∈ T₁, M.pe z ∣ n) → ∃ c : ℕ, ∀ (X : Finset Z) Λ,
  (X = ∅ ∨ ∃ z, ∀ y, y ∈ X ↔ ∃ i, M.fr^[n * i] z = y) → IsModelLSeries K M n (T₁ ∪ X : Finset Z) Λ → (∀ L : ℕ, HasOrderAtLeast₃ M.π (M.N * n * (L - X.card : ℚ) - c) (coeff L Λ)) ∧
  ∀ h (e d k : ℕ), (∀ z ∉ T₁ ∪ X, h ∈ M.rg z) → M.HasLinearDegreeGrowthModUniformizer e d h → d + e ≤ (M.p ^ M.f) ^ k → (∀ L : ℕ, HasOrderAtLeast₃ M.π (M.N * (u / v * (n * L) + max ((1 - (u : ℚ) / v) * (n * L) - k - n * X.card : ℚ) 0 / 3 : ℚ) - η * L - c)
    (coeff L (Λ * ModelTraceSeries K M n (T₁ ∪ X : Finset Z) h))) ∧ ∀ h', (∀ z ∉ T₁ ∪ X, h' ∈ M.rg z) → ∃ c' : ℕ, ∀ L : ℕ, HasOrderAtLeast₃ M.π (M.N * (u / v * (n * L) + (1 - u / v) * (n * L) / 5 : ℚ) - η * L - c')
      (coeff L (Λ * (ModelTraceSeries K M n (T₁ ∪ X : Finset Z) h * ModelTraceSeries K M n (T₁ ∪ X : Finset Z) h' + PowerSeries.mk fun i => ∑ j ∈ Finset.range i, tau K M n (T₁ ∪ X : Finset Z) i (h * M.F^[n * j] h'))))
end TwistedRootModel
def SlopeModelStatement : Prop := ∀ (O K Z B : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing B] [Algebra O B] (M : TwistedRootModel O Z B)
  [IsAdicComplete (Ideal.span {M.π}) O], Irreducible M.π → M.ModelRingsAndDegrees K → M.TwistedRootProperties → M.FixedPointLevelStatement K → (∃ z, ¬ M.π ^ (M.N * M.pe z) ∣ M.al z ^ 10) → {z | M.π ^ (2 * M.N * M.pe z) ∣ M.al z ^ 5}.Finite
def SlOf : Prop := Core → FrobeniusInvariantFunctionalBound → LwX → R1X → FunctionsWithPolesStatement → SlopeModelStatement

end FrobeniusSlopes
end G
end PadicSections
