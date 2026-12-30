import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.DivisorFunction

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open PowerSeries FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

def HasPowerSums {K : Type} [Field K] (S : PowerSeries K) (p : ℕ → K) : Prop := coeff 0 S = 1 ∧ ∀ L : ℕ, (L : K) * coeff L S = coeff L (S * PowerSeries.mk p)
def ForAllDiscreteValuationRings (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (_ : O), Prop) : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (π : O) [IsAdicComplete (Ideal.span {π}) O], Irreducible π → P O K π
def WeierstrassPreparationSmallSlope : Prop := ForAllDiscreteValuationRings fun _ K _ _ _ π => ∀ (Λ : PowerSeries K) (a c : ℚ) (u : ℤ) (v : ℕ), 0 < v → (u : ℚ) / v < a → coeff 0 Λ = 1 → (∀ L : ℕ, HasOrderAtLeast₃ π (a * L - c) (coeff L Λ)) →
  ∃ (P : Polynomial K) (E : PowerSeries K), coeff 0 E = 1 ∧ Λ * E = P ∧ ∀ L : ℕ, HasOrderAtLeast₃ π (u * L) (coeff L E ^ v)
def NewtonPowerSumsSeriesBound : Prop := ForAllDiscreteValuationRings fun _ K _ _ _ π => ∀ (E E' : PowerSeries K) (p : ℕ → K) (u : ℤ) (v n : ℕ), 0 < v → 0 < n → HasPowerSums E p → HasPowerSums E' (fun L => p (n * L)) → (∀ L : ℕ, HasOrderAtLeast₃ π (u * L) (coeff L E ^ v)) →
  ∀ L : ℕ, HasOrderAtLeast₃ π (u * n * L) (coeff L E' ^ v)
def NewtonPowerSumsPolynomial : Prop := ∀ (K : Type) [Field K] [CharZero K] (Q : Polynomial K) (p : ℕ → K) (n : ℕ), 0 < n → HasPowerSums (Q : PowerSeries K) p → ∃ Q' : Polynomial K, HasPowerSums (Q' : PowerSeries K) (fun L => p (n * L)) ∧
  Q ∣ Polynomial.expand K n Q' ∧ ∀ y, Q'.eval y = 0 → ∃ x : AlgebraicClosure K, Polynomial.aeval x Q = 0 ∧ x ^ n = algebraMap K _ y
def Inf : Prop := ForAllDiscreteValuationRings fun O K _ _ _ π => ∀ (I : Type) (dg : I → ℕ) (α : I → O) (Λ : PowerSeries K) (a c : ℚ) (u v : ℕ), EulerProductAndPowerSums.Adm dg → 0 < v → (u : ℚ) / v ≤ a →
  HasPowerSums Λ (fun L => ∑ᶠ (i : I) (_ : 0 < L ∧ dg i ∣ L), algebraMap O K (dg i * α i ^ (L / dg i))) → (∀ L : ℕ, HasOrderAtLeast₃ π (a * L - c) (coeff L Λ)) →
  {i | ¬ π ^ (u * dg i) ∣ α i ^ v}.Finite → ∀ i, π ^ (u * dg i) ∣ α i ^ v
def ExtendedValuationRingStatement : Prop := EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π₀ => ∃ (O' k k₁ : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Field k) (_ : Field k₁) (_ : Algebra k k₁) (π : O') (i : O →+* O')
  (r : O' →+* k₁) (y : k₁), IsAlgClosed k ∧ IsAlgClosed k₁ ∧ (∀ x : k, ∃ n ≥ 1, x ^ p ^ n = x) ∧ IsAdicComplete (Ideal.span {π}) O' ∧ Irreducible π ∧ r π = 0 ∧ Function.Surjective r ∧
    Function.Injective i ∧ π ∣ i π₀ ∧ Transcendental k y ∧ ∀ t d : O, d ≠ 0 → ∃ α β : O', α + β = i t ∧ α * β = i d ∧ α ∣ β ∧ ∃ (m : ℕ) (w : O'), α = π ^ m * w ∧ r w ≠ 0 ∧ r w ∈ (algebraMap k k₁).range
def FlatFunctionClosureStatement : Prop := ∀ (O A : Type) [CommRing O] [IsDomain O] [AddCommGroup A] [Fintype A] (π : O) (c c' : ℕ) (f f' : A → O), IsIntegralCharacterCombination π c f → IsIntegralCharacterCombination π c' f' →
  IsIntegralCharacterCombination π (c + c') (f * f') ∧ (Fintype.card A : O) ∣ π ^ c * ∑ x, f x
def SlOf2 : Prop := WeierstrassPreparationSmallSlope → NewtonPowerSumsSeriesBound → NewtonPowerSumsPolynomial → Inf → SlOf
def ScGOf2 : Prop := ExtendedValuationRingStatement → FlatFunctionClosureStatement → Inf → ScGOf

end FrobeniusSlopes
end G
end PadicSections
